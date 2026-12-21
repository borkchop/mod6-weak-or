// Wave 41D: F-first block-quotient search for mod-6 weak-OR pairs.
// For a swap-block profile, enumerate ternary F of degree <= d and solve
// the F2 system q = 1 on Z(F) \ {0} by incremental bitset row-echelon,
// scanning newly forced zeros from high weight downward.
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <functional>
#include <string>
#include <tuple>
#include <utility>
#include <vector>

#ifdef _OPENMP
#include <omp.h>
#endif

using std::vector;

static int C2[96][12];
static int C3[96][12];

static void init_binom() {
    for (int n = 0; n < 96; n++) {
        C2[n][0] = 1;
        C3[n][0] = 1;
        for (int k = 1; k < 12; k++) {
            if (k > n) {
                C2[n][k] = 0;
                C3[n][k] = 0;
            } else {
                long long c = 1;
                for (int i = 0; i < k; i++) c = c * (n - i) / (i + 1);
                C2[n][k] = (int)(c % 2);
                C3[n][k] = (int)(c % 3);
            }
        }
    }
}

struct Witness {
    vector<int> profile;
    int d = 0;
    vector<vector<int>> monos;
    vector<int> fcoeff;
    vector<int> qcoeff;
};

struct Engine {
    int K = 0, d = 0, m = 0, G = 0;
    vector<int> n, dims, stride;
    vector<vector<int>> monos;
    vector<uint8_t> mono, val;
    vector<uint64_t> qrow;
    vector<int> order, supp, weight;
    vector<int> frozen;  // -1 free, else fixed F coefficient
    uint64_t basis[80]{};
    uint8_t brhs[80]{};
    int pivots[80]{};
    int rank = 0;
    long long nodes = 0, prunes = 0, sats = 0, leaf_rejects = 0;
    int stop_on_sat = 1;
    int sat_cap = 0;  // 0 = unlimited recorded sats; search still stops if stop_on_sat
    Witness hit;
    vector<int> curF;

    int index_of(const vector<int>& w) const {
        int p = 0;
        for (int i = 0; i < K; i++) p += w[i] * stride[i];
        return p;
    }

    bool add_row(uint64_t rrow, uint8_t rrhs) {
        for (int r = 0; r < rank; r++) {
            if ((rrow >> pivots[r]) & 1ULL) {
                rrow ^= basis[r];
                rrhs ^= brhs[r];
            }
        }
        if (!rrow) return rrhs == 0;
        int pc = __builtin_ctzll(rrow);
        for (int r = 0; r < rank; r++) {
            if ((basis[r] >> pc) & 1ULL) {
                basis[r] ^= rrow;
                brhs[r] ^= rrhs;
            }
        }
        basis[rank] = rrow;
        brhs[rank] = rrhs;
        pivots[rank] = pc;
        rank++;
        return true;
    }

    void apply(int t, int c) {
        if (!c) return;
        const uint8_t* mt = &mono[(size_t)t * G];
        for (int p = 0; p < G; p++) {
            uint8_t mv = mt[p];
            if (!mv) continue;
            val[p] = (uint8_t)((val[p] + (unsigned)c * mv) % 3);
        }
    }

    int mono_f3(const vector<int>& w, const vector<int>& mo) const {
        int v = 1;
        for (int b = 0; b < K; b++) v = (v * C3[w[b]][mo[b]]) % 3;
        return v;
    }
    int mono_f2(const vector<int>& w, const vector<int>& mo) const {
        int v = 1;
        for (int b = 0; b < K; b++) v &= C2[w[b]][mo[b]];
        return v;
    }

    void decode(int p, vector<int>& w) const {
        for (int i = K - 1; i >= 0; i--) {
            w[i] = (p / stride[i]) % dims[i];
        }
    }

    bool solve_q_on_zeros(const vector<int>& fcoeff, vector<int>& qcoeff, int& nzero) const {
        // Independent rebuild: evaluate F, collect zeros high weight first, solve q.
        vector<int> zeros;
        vector<int> w(K);
        nzero = 0;
        for (int p : order) {
            decode(p, w);
            int fv = 0;
            for (int t = 0; t < m; t++) {
                if (!fcoeff[t]) continue;
                fv += fcoeff[t] * mono_f3(w, monos[t]);
            }
            if (fv % 3 == 0) zeros.push_back(p);
        }
        nzero = (int)zeros.size();
        uint64_t b[80]{};
        uint8_t rh[80]{};
        int pv[80]{};
        int rk = 0;
        auto add = [&](uint64_t rrow, uint8_t rrhs) -> bool {
            for (int r = 0; r < rk; r++) {
                if ((rrow >> pv[r]) & 1ULL) {
                    rrow ^= b[r];
                    rrhs ^= rh[r];
                }
            }
            if (!rrow) return rrhs == 0;
            int pc = __builtin_ctzll(rrow);
            for (int r = 0; r < rk; r++) {
                if ((b[r] >> pc) & 1ULL) {
                    b[r] ^= rrow;
                    rh[r] ^= rrhs;
                }
            }
            b[rk] = rrow;
            rh[rk] = rrhs;
            pv[rk] = pc;
            rk++;
            return true;
        };
        for (int p : zeros) {
            if (!add(qrow[p], 1)) return false;
        }
        qcoeff.assign(m, 0);
        // Free variables stay 0. After RREF the pivot column holds the rhs.
        for (int r = 0; r < rk; r++) qcoeff[pv[r]] = rh[r] ? 1 : 0;
        return true;
    }

    bool verify_pair(const vector<int>& fcoeff, const vector<int>& qcoeff) const {
        vector<int> w(K);
        for (int p : order) {
            decode(p, w);
            int qv = 0, fv = 0;
            for (int t = 0; t < m; t++) {
                if (qcoeff[t] && mono_f2(w, monos[t])) qv ^= 1;
                if (fcoeff[t]) fv += fcoeff[t] * mono_f3(w, monos[t]);
            }
            if (!qv && (fv % 3) == 0) return false;
        }
        return true;
    }

    bool leaf_accept() {
        vector<int> qcoeff;
        int nzero = 0;
        if (!solve_q_on_zeros(curF, qcoeff, nzero)) {
            leaf_rejects++;
            return false;
        }
        if (!verify_pair(curF, qcoeff)) {
            leaf_rejects++;
            return false;
        }
        sats++;
        if (hit.fcoeff.empty()) {
            hit.profile = n;
            hit.d = d;
            hit.monos = monos;
            hit.fcoeff = curF;
            hit.qcoeff = qcoeff;
        }
        return true;
    }

    bool dfs(int t) {
        nodes++;
        if (t == m) return leaf_accept();
        int c0 = 0, c1 = 2;
        if (frozen[t] >= 0) c0 = c1 = frozen[t];
        for (int c = c0; c <= c1; c++) {
            int saved = rank;
            apply(t, c);
            curF[t] = c;
            bool ok = true;
            // Newly forced zeros: support hits 0. Scan high weight first.
            vector<int> newly;
            for (int p = 0; p < G; p++) {
                if (!mono[(size_t)t * G + p]) continue;
                if (--supp[p] == 0 && val[p] == 0 && p != 0) newly.push_back(p);
            }
            std::sort(newly.begin(), newly.end(), [&](int a, int b) {
                if (weight[a] != weight[b]) return weight[a] > weight[b];
                return a > b;
            });
            for (int p : newly) {
                if (!add_row(qrow[p], 1)) {
                    ok = false;
                    break;
                }
            }
            if (!ok) {
                prunes++;
            } else if (dfs(t + 1)) {
                if (stop_on_sat) {
                    // leave state dirty; caller stops
                    return true;
                }
            }
            rank = saved;
            for (int p = 0; p < G; p++) {
                if (mono[(size_t)t * G + p]) supp[p]++;
            }
            apply(t, c ? 3 - c : 0);
            curF[t] = 0;
        }
        return sats > 0;
    }

    bool seed_forced() {
        rank = 0;
        vector<int> forced;
        for (int p : order) {
            if (supp[p] == 0 && val[p] == 0) forced.push_back(p);
        }
        std::sort(forced.begin(), forced.end(), [&](int a, int b) {
            if (weight[a] != weight[b]) return weight[a] > weight[b];
            return a > b;
        });
        for (int p : forced) {
            if (!add_row(qrow[p], 1)) return false;
        }
        return true;
    }
};

static int support_f3(const Engine& e, const vector<int>& mo) {
    int sp = 0;
    vector<int> w(e.K, 0);
    std::function<void(int)> go = [&](int i) {
        if (i == e.K) {
            int wt = 0;
            for (int x : w) wt += x;
            if (!wt) return;
            if (e.mono_f3(w, mo)) sp++;
            return;
        }
        for (int a = 0; a <= e.n[i]; a++) {
            w[i] = a;
            go(i + 1);
        }
    };
    go(0);
    return sp;
}

static void build_engine(Engine& e, const vector<int>& profile, int d) {
    e.n = profile;
    e.K = (int)profile.size();
    e.d = d;
    e.dims.resize(e.K);
    e.stride.resize(e.K);
    e.G = 1;
    for (int i = e.K - 1; i >= 0; i--) {
        e.dims[i] = profile[i] + 1;
        e.stride[i] = e.G;
        e.G *= e.dims[i];
    }
    vector<int> cur(e.K, 0);
    std::function<void(int, int)> rec = [&](int pos, int used) {
        if (pos == e.K) {
            if (used >= 1) e.monos.push_back(cur);
            return;
        }
        for (int a = 0; a <= profile[pos] && used + a <= d; a++) {
            cur[pos] = a;
            rec(pos + 1, used + a);
        }
    };
    rec(0, 0);
    std::sort(e.monos.begin(), e.monos.end(), [&](const vector<int>& A, const vector<int>& B) {
        int sa = support_f3(e, A), sb = support_f3(e, B);
        if (sa != sb) return sa > sb;
        return A < B;
    });
    e.m = (int)e.monos.size();
    if (e.m > 64) {
        std::fprintf(stderr, "too many monomials: %d\n", e.m);
        std::exit(2);
    }
    e.mono.assign((size_t)e.m * e.G, 0);
    e.qrow.assign(e.G, 0);
    e.val.assign(e.G, 0);
    e.supp.assign(e.G, 0);
    e.weight.assign(e.G, 0);
    e.frozen.assign(e.m, -1);
    e.curF.assign(e.m, 0);
    vector<int> w(e.K, 0);
    std::function<void(int)> walk = [&](int i) {
        if (i == e.K) {
            int p = e.index_of(w);
            int wt = 0;
            for (int x : w) wt += x;
            e.weight[p] = wt;
            if (wt) e.order.push_back(p);
            for (int t = 0; t < e.m; t++) {
                int v3 = e.mono_f3(w, e.monos[t]);
                int v2 = e.mono_f2(w, e.monos[t]);
                e.mono[(size_t)t * e.G + p] = (uint8_t)v3;
                if (v2) e.qrow[p] |= 1ULL << t;
                if (v3) e.supp[p]++;
            }
            return;
        }
        for (int a = 0; a <= profile[i]; a++) {
            w[i] = a;
            walk(i + 1);
        }
    };
    walk(0);
    std::sort(e.order.begin(), e.order.end(), [&](int a, int b) {
        if (e.weight[a] != e.weight[b]) return e.weight[a] > e.weight[b];
        return a > b;
    });
}

static void print_witness(const Witness& h) {
    std::printf("WITNESS d=%d profile=", h.d);
    for (size_t i = 0; i < h.profile.size(); i++) {
        if (i) std::printf(",");
        std::printf("%d", h.profile[i]);
    }
    std::printf("\n");
    for (int t = 0; t < (int)h.monos.size(); t++) {
        if (!h.qcoeff[t] && !h.fcoeff[t]) continue;
        std::printf("MONO");
        for (int x : h.monos[t]) std::printf(" %d", x);
        std::printf(" q=%d F=%d\n", h.qcoeff[t], h.fcoeff[t]);
    }
}

struct SearchResult {
    std::string status;
    long long nodes = 0, prunes = 0, sats = 0, leaf_rejects = 0;
    int m = 0;
    Witness hit;
};

static SearchResult run_profile(const vector<int>& profile, int d, int stop_on_sat,
                                const vector<int>* frozen_by_mono_index = nullptr) {
    Engine e;
    build_engine(e, profile, d);
    e.stop_on_sat = stop_on_sat;
    if (frozen_by_mono_index) e.frozen = *frozen_by_mono_index;
    SearchResult r;
    r.m = e.m;
    if (!e.seed_forced()) {
        r.status = "UNSAT";
        r.nodes = 0;
        return r;
    }
    e.dfs(0);
    r.nodes = e.nodes;
    r.prunes = e.prunes;
    r.sats = e.sats;
    r.leaf_rejects = e.leaf_rejects;
    r.hit = e.hit;
    if (e.leaf_rejects) {
        r.status = "ENGINE_BUG";
    } else if (e.sats > 0) {
        r.status = "SAT";
    } else {
        r.status = "UNSAT";
    }
    return r;
}

static vector<vector<int>> two_block_profiles(int N) {
    vector<vector<int>> out;
    for (int a = 1; a <= N / 2; a++) out.push_back({a, N - a});
    return out;
}

static vector<vector<int>> three_block_profiles(int N) {
    vector<vector<int>> out;
    for (int a = 1; a <= N / 3; a++) {
        for (int b = a; b <= (N - a) / 2; b++) {
            int c = N - a - b;
            if (c >= b) out.push_back({a, b, c});
        }
    }
    return out;
}

static int symmetric_q_bit(int d, int k) {
    // Standing witnesses: q = e1+...+ed.
    return (k >= 1 && k <= d) ? 1 : 0;
}

static int symmetric_f_coeff(int d, int k) {
    if (d == 4) {
        // F = e2+e3+e4
        if (k >= 2 && k <= 4) return 1;
        return 0;
    }
    if (d == 5) {
        // F = e1 + e3 + 2 e4 + e5
        if (k == 1 || k == 3 || k == 5) return 1;
        if (k == 4) return 2;
        return 0;
    }
    return 0;
}

static int binom_prod_expand_q(int d, const vector<int>& mo) {
    // Coefficient of block-elementary monomial in sum_{k=1}^d e_k(total).
    int s = 0;
    for (int x : mo) s += x;
    return symmetric_q_bit(d, s);
}

static int binom_prod_expand_f(int d, const vector<int>& mo) {
    int s = 0;
    for (int x : mo) s += x;
    return symmetric_f_coeff(d, s);
}

static bool apex_frozen_search(int d, int core, int stop_on_sat, SearchResult& out) {
    // Profile (core, 1): last coordinate is the apex. Freeze monomials that
    // do not touch the apex to the standing symmetric witness on `core` bits.
    vector<int> profile = {core, 1};
    Engine tmp;
    build_engine(tmp, profile, d);
    vector<int> frozen(tmp.m, -1);
    for (int t = 0; t < tmp.m; t++) {
        if (tmp.monos[t][1] == 0) frozen[t] = binom_prod_expand_f(d, tmp.monos[t]);
    }
    // F is frozen on the core; q is solved freely on the quotient, then the
    // verifier checks the apex slice. This searches every degree-d F coupling.
    out = run_profile(profile, d, stop_on_sat, &frozen);
    if (out.status == "SAT") {
        // Core slice must still match a valid pair; the free q solve already
        // enforces the whole quotient, including the frozen-F core zeros.
        return true;
    }
    return false;
}

static void emit_result(const char* kind, const vector<int>& profile, int d, const SearchResult& r) {
    int N = 0;
    for (int x : profile) N += x;
    std::printf("%s d=%d N=%d profile=", kind, d, N);
    for (size_t i = 0; i < profile.size(); i++) {
        if (i) std::printf(",");
        std::printf("%d", profile[i]);
    }
    std::printf(" status=%s m=%d nodes=%lld prunes=%lld sats=%lld leaf_rejects=%lld\n",
                r.status.c_str(), r.m, r.nodes, r.prunes, r.sats, r.leaf_rejects);
    if (r.status == "SAT") print_witness(r.hit);
}

static int cmd_twoblock(int d, int N, int stop_on_sat) {
    int captures = 0, bugs = 0;
    auto profiles = two_block_profiles(N);
#ifdef _OPENMP
    // Profiles are independent. Keep printing ordered by running sequentially
    // inside a parallel region only for the search, then emit in order.
    vector<SearchResult> results(profiles.size());
#pragma omp parallel for schedule(dynamic)
    for (int i = 0; i < (int)profiles.size(); i++) {
        results[i] = run_profile(profiles[i], d, stop_on_sat);
    }
    for (int i = 0; i < (int)profiles.size(); i++) {
        emit_result("TWOBLOCK", profiles[i], d, results[i]);
        if (results[i].status == "SAT") captures++;
        if (results[i].status == "ENGINE_BUG") bugs++;
    }
#else
    for (auto& p : profiles) {
        SearchResult r = run_profile(p, d, stop_on_sat);
        emit_result("TWOBLOCK", p, d, r);
        if (r.status == "SAT") captures++;
        if (r.status == "ENGINE_BUG") bugs++;
    }
#endif
    std::printf("SUMMARY twoblock d=%d N=%d profiles=%zu captures=%d bugs=%d\n",
                d, N, profiles.size(), captures, bugs);
    return bugs ? 2 : 0;
}

static int cmd_threeblock(int d, int N, int stop_on_sat) {
    int captures = 0, bugs = 0;
    auto profiles = three_block_profiles(N);
    vector<SearchResult> results(profiles.size());
#ifdef _OPENMP
#pragma omp parallel for schedule(dynamic)
#endif
    for (int i = 0; i < (int)profiles.size(); i++) {
        results[i] = run_profile(profiles[i], d, stop_on_sat);
    }
    for (int i = 0; i < (int)profiles.size(); i++) {
        emit_result("THREEBLOCK", profiles[i], d, results[i]);
        if (results[i].status == "SAT") captures++;
        if (results[i].status == "ENGINE_BUG") bugs++;
    }
    std::printf("SUMMARY threeblock d=%d N=%d profiles=%zu captures=%d bugs=%d\n",
                d, N, profiles.size(), captures, bugs);
    return bugs ? 2 : 0;
}

static int cmd_apex(int d, int N) {
    // N = core+1. Freeze the standing core witness and free apex couplings of F.
    SearchResult r;
    apex_frozen_search(d, N - 1, 1, r);
    vector<int> profile = {N - 1, 1};
    emit_result("APEX", profile, d, r);
    return r.status == "ENGINE_BUG" ? 2 : 0;
}

static int check_symmetric(int N, int d) {
    int fail = -1;
    for (int w = 1; w <= N; w++) {
        int q = 0, f = 0;
        for (int k = 1; k <= d; k++) {
            q ^= symmetric_q_bit(d, k) & C2[w][k];
            f = (f + symmetric_f_coeff(d, k) * C3[w][k]) % 3;
        }
        if (!q && !f) {
            fail = w;
            break;
        }
    }
    std::printf("SYM d=%d N=%d ok=%d fail_w=%d\n", d, N, fail < 0, fail);
    return fail < 0 ? 0 : 1;
}

int main(int argc, char** argv) {
    init_binom();
    setvbuf(stdout, nullptr, _IOLBF, 0);
    if (argc < 2) {
        std::fprintf(stderr,
                     "usage: search calib | twoblock d N | threeblock d N | apex d N | profile d n1 n2 ...\n");
        return 2;
    }
    std::string cmd = argv[1];
    if (cmd == "calib") {
        int bad = 0;
        if (check_symmetric(36, 4) != 0) bad++;
        if (check_symmetric(37, 4) == 0) bad++;  // N=37 must fail
        if (check_symmetric(53, 5) != 0) bad++;
        if (check_symmetric(54, 5) == 0) bad++;  // N=54 must fail
        SearchResult a = run_profile({5, 5}, 2, 1);
        emit_result("CALIB", {5, 5}, 2, a);
        if (a.status != "SAT") bad++;
        SearchResult b = run_profile({18, 18}, 4, 1);
        emit_result("CALIB", {18, 18}, 4, b);
        if (b.status != "SAT") bad++;
        SearchResult c = run_profile({26, 27}, 5, 1);
        emit_result("CALIB", {26, 27}, 5, c);
        if (c.status != "SAT") bad++;
        std::printf("CALIB %s\n", bad ? "FAIL" : "OK");
        return bad ? 1 : 0;
    }
    if (cmd == "sym") {
        return check_symmetric(atoi(argv[2]), atoi(argv[3]));
    }
    if (cmd == "twoblock") {
        int d = atoi(argv[2]), N = atoi(argv[3]);
        int stop = argc > 4 ? atoi(argv[4]) : 1;
        return cmd_twoblock(d, N, stop);
    }
    if (cmd == "threeblock") {
        int d = atoi(argv[2]), N = atoi(argv[3]);
        int stop = argc > 4 ? atoi(argv[4]) : 1;
        return cmd_threeblock(d, N, stop);
    }
    if (cmd == "apex") {
        return cmd_apex(atoi(argv[2]), atoi(argv[3]));
    }
    if (cmd == "profile") {
        int d = atoi(argv[2]);
        vector<int> profile;
        for (int i = 3; i < argc; i++) profile.push_back(atoi(argv[i]));
        SearchResult r = run_profile(profile, d, 1);
        emit_result("PROFILE", profile, d, r);
        return r.status == "ENGINE_BUG" ? 2 : 0;
    }
    std::fprintf(stderr, "unknown command\n");
    return 2;
}
