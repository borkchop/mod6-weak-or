// Independent reimplementation of the block-quotient F-first search.
// Does not link search.cpp. Monomials are ordered by F3 support, then
// reverse lexicographic order, and every reported SAT leaf is rechecked
// from the coefficient vectors.
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <functional>
#include <string>
#include <vector>

#ifdef _OPENMP
#include <omp.h>
#endif

using std::vector;

static int B2[96][12];
static int B3[96][12];

static void fill_binom() {
    for (int n = 0; n < 96; n++) {
        B2[n][0] = B3[n][0] = 1;
        for (int k = 1; k < 12; k++) {
            if (k > n) {
                B2[n][k] = B3[n][k] = 0;
                continue;
            }
            long long c = 1;
            for (int i = 0; i < k; i++) c = c * (n - i) / (i + 1);
            B2[n][k] = (int)(c % 2);
            B3[n][k] = (int)(c % 3);
        }
    }
}

struct Check {
    int blocks = 0, deg = 0, nm = 0, grid = 0;
    vector<int> size, dim, step;
    vector<vector<int>> mono;
    vector<uint8_t> f3, value;
    vector<uint64_t> qbit;
    vector<int> pts, supp, wt;
    uint64_t row[80]{};
    uint8_t rhs[80]{};
    int piv[80]{};
    int rk = 0;
    long long nodes = 0, sats = 0;
    vector<int> coeff;

    int pack(const vector<int>& w) const {
        int p = 0;
        for (int i = 0; i < blocks; i++) p += w[i] * step[i];
        return p;
    }
    void unpack(int p, vector<int>& w) const {
        for (int i = blocks - 1; i >= 0; i--) w[i] = (p / step[i]) % dim[i];
    }
    int f3_at(const vector<int>& w, const vector<int>& mo) const {
        int v = 1;
        for (int i = 0; i < blocks; i++) v = (v * B3[w[i]][mo[i]]) % 3;
        return v;
    }
    int f2_at(const vector<int>& w, const vector<int>& mo) const {
        int v = 1;
        for (int i = 0; i < blocks; i++) v &= B2[w[i]][mo[i]];
        return v;
    }

    bool insert(uint64_t r, uint8_t b) {
        for (int i = 0; i < rk; i++) {
            if ((r >> piv[i]) & 1ULL) {
                r ^= row[i];
                b ^= rhs[i];
            }
        }
        if (!r) return b == 0;
        int pc = __builtin_ctzll(r);
        for (int i = 0; i < rk; i++) {
            if ((row[i] >> pc) & 1ULL) {
                row[i] ^= r;
                rhs[i] ^= b;
            }
        }
        row[rk] = r;
        rhs[rk] = b;
        piv[rk] = pc;
        rk++;
        return true;
    }

    void add_term(int t, int c) {
        if (!c) return;
        const uint8_t* mt = &f3[(size_t)t * grid];
        for (int p = 0; p < grid; p++) {
            if (!mt[p]) continue;
            value[p] = (uint8_t)((value[p] + (unsigned)c * mt[p]) % 3);
        }
    }

    bool grid_ok(const vector<int>& qcoeff) const {
        vector<int> w(blocks);
        for (int p : pts) {
            unpack(p, w);
            int qv = 0, fv = 0;
            for (int t = 0; t < nm; t++) {
                if (qcoeff[t] && f2_at(w, mono[t])) qv ^= 1;
                if (coeff[t]) fv += coeff[t] * f3_at(w, mono[t]);
            }
            if (!qv && fv % 3 == 0) return false;
        }
        return true;
    }

    bool leaf() {
        // Rebuild the zero set from coefficients and solve q from scratch.
        vector<int> zeros;
        vector<int> w(blocks);
        for (int p : pts) {
            unpack(p, w);
            int fv = 0;
            for (int t = 0; t < nm; t++) if (coeff[t]) fv += coeff[t] * f3_at(w, mono[t]);
            if (fv % 3 == 0) zeros.push_back(p);
        }
        uint64_t rr[80]{};
        uint8_t rb[80]{};
        int rp[80]{};
        int rrk = 0;
        auto ins = [&](uint64_t r, uint8_t b) {
            for (int i = 0; i < rrk; i++) if ((r >> rp[i]) & 1ULL) { r ^= rr[i]; b ^= rb[i]; }
            if (!r) return b == 0;
            int pc = __builtin_ctzll(r);
            for (int i = 0; i < rrk; i++) if ((rr[i] >> pc) & 1ULL) { rr[i] ^= r; rb[i] ^= b; }
            rr[rrk] = r; rb[rrk] = b; rp[rrk] = pc; rrk++;
            return true;
        };
        for (int p : zeros) if (!ins(qbit[p], 1)) return false;
        vector<int> qcoeff(nm, 0);
        for (int i = 0; i < rrk; i++) qcoeff[rp[i]] = rb[i] ? 1 : 0;
        if (!grid_ok(qcoeff)) return false;
        sats++;
        return true;
    }

    bool dfs(int depth) {
        nodes++;
        if (depth == nm) return leaf();
        for (int c = 0; c < 3; c++) {
            int saved = rk;
            add_term(depth, c);
            coeff[depth] = c;
            vector<int> newly;
            bool ok = true;
            for (int p = 0; p < grid; p++) {
                if (!f3[(size_t)depth * grid + p]) continue;
                if (--supp[p] == 0 && value[p] == 0 && p != 0) newly.push_back(p);
            }
            std::sort(newly.begin(), newly.end(), [&](int a, int b) {
                if (wt[a] != wt[b]) return wt[a] > wt[b];
                return a > b;
            });
            for (int p : newly) {
                if (!insert(qbit[p], 1)) { ok = false; break; }
            }
            if (ok && dfs(depth + 1)) return true;
            rk = saved;
            for (int p = 0; p < grid; p++) if (f3[(size_t)depth * grid + p]) supp[p]++;
            add_term(depth, c ? 3 - c : 0);
            coeff[depth] = 0;
        }
        return false;
    }

    bool decide() {
        vector<int> forced;
        for (int p : pts) if (supp[p] == 0 && value[p] == 0) forced.push_back(p);
        std::sort(forced.begin(), forced.end(), [&](int a, int b) {
            if (wt[a] != wt[b]) return wt[a] > wt[b];
            return a > b;
        });
        for (int p : forced) if (!insert(qbit[p], 1)) return false;
        return dfs(0);
    }
};

static int f3_support(const Check& c, const vector<int>& mo) {
    int sp = 0;
    vector<int> w(c.blocks, 0);
    std::function<void(int)> go = [&](int i) {
        if (i == c.blocks) {
            int wt = 0;
            for (int x : w) wt += x;
            if (wt && c.f3_at(w, mo)) sp++;
            return;
        }
        for (int a = 0; a <= c.size[i]; a++) { w[i] = a; go(i + 1); }
    };
    go(0);
    return sp;
}

static bool decide_profile(const vector<int>& profile, int deg, long long& nodes) {
    Check c;
    c.size = profile;
    c.blocks = (int)profile.size();
    c.deg = deg;
    c.dim.resize(c.blocks);
    c.step.resize(c.blocks);
    c.grid = 1;
    for (int i = c.blocks - 1; i >= 0; i--) {
        c.dim[i] = profile[i] + 1;
        c.step[i] = c.grid;
        c.grid *= c.dim[i];
    }
    vector<int> cur(c.blocks, 0);
    std::function<void(int, int)> rec = [&](int pos, int used) {
        if (pos == c.blocks) {
            if (used >= 1) c.mono.push_back(cur);
            return;
        }
        for (int a = 0; a <= profile[pos] && used + a <= deg; a++) {
            cur[pos] = a;
            rec(pos + 1, used + a);
        }
    };
    rec(0, 0);
    std::sort(c.mono.begin(), c.mono.end(), [&](const vector<int>& A, const vector<int>& B) {
        int sa = f3_support(c, A), sb = f3_support(c, B);
        if (sa != sb) return sa > sb;
        return A < B;
    });
    c.nm = (int)c.mono.size();
    if (c.nm > 64) {
        std::fprintf(stderr, "monomial overflow\n");
        std::exit(2);
    }
    c.f3.assign((size_t)c.nm * c.grid, 0);
    c.qbit.assign(c.grid, 0);
    c.value.assign(c.grid, 0);
    c.supp.assign(c.grid, 0);
    c.wt.assign(c.grid, 0);
    c.coeff.assign(c.nm, 0);
    vector<int> w(c.blocks, 0);
    std::function<void(int)> walk = [&](int i) {
        if (i == c.blocks) {
            int p = c.pack(w);
            int wt = 0;
            for (int x : w) wt += x;
            c.wt[p] = wt;
            if (wt) c.pts.push_back(p);
            for (int t = 0; t < c.nm; t++) {
                int v3 = c.f3_at(w, c.mono[t]);
                c.f3[(size_t)t * c.grid + p] = (uint8_t)v3;
                if (c.f2_at(w, c.mono[t])) c.qbit[p] |= 1ULL << t;
                if (v3) c.supp[p]++;
            }
            return;
        }
        for (int a = 0; a <= profile[i]; a++) { w[i] = a; walk(i + 1); }
    };
    walk(0);
    std::sort(c.pts.begin(), c.pts.end(), [&](int a, int b) {
        if (c.wt[a] != c.wt[b]) return c.wt[a] > c.wt[b];
        return a > b;
    });
    bool sat = c.decide();
    nodes = c.nodes;
    return sat;
}

static vector<vector<int>> two_profiles(int n) {
    vector<vector<int>> out;
    for (int a = 1; a <= n / 2; a++) out.push_back({a, n - a});
    return out;
}
static vector<vector<int>> three_profiles(int n) {
    vector<vector<int>> out;
    for (int a = 1; a <= n / 3; a++)
        for (int b = a; b <= (n - a) / 2; b++) {
            int c = n - a - b;
            if (c >= b) out.push_back({a, b, c});
        }
    return out;
}

static int sweep(const char* kind, int deg, int n, const vector<vector<int>>& profiles, int expect_sat) {
    vector<int> sat(profiles.size(), 0);
    vector<long long> nodes(profiles.size(), 0);
#ifdef _OPENMP
#pragma omp parallel for schedule(dynamic)
#endif
    for (int i = 0; i < (int)profiles.size(); i++) {
        sat[i] = decide_profile(profiles[i], deg, nodes[i]) ? 1 : 0;
    }
    int captures = 0, bad = 0;
    for (int i = 0; i < (int)profiles.size(); i++) {
        std::printf("INDEP %s d=%d profile=", kind, deg);
        for (size_t k = 0; k < profiles[i].size(); k++) {
            if (k) std::printf(",");
            std::printf("%d", profiles[i][k]);
        }
        std::printf(" sat=%d nodes=%lld\n", sat[i], nodes[i]);
        captures += sat[i];
        if (expect_sat >= 0 && sat[i] != expect_sat) bad++;
    }
    std::printf("INDEP_SUMMARY %s d=%d N=%d profiles=%zu captures=%d mismatches=%d\n",
                kind, deg, n, profiles.size(), captures, bad);
    return bad ? 1 : 0;
}

int main(int argc, char** argv) {
    fill_binom();
    setvbuf(stdout, nullptr, _IOLBF, 0);
    if (argc < 2) {
        std::fprintf(stderr, "usage: verify_independent all | twoblock d N | threeblock d N\n");
        return 2;
    }
    std::string cmd = argv[1];
    int rc = 0;
    if (cmd == "twoblock") {
        int d = atoi(argv[2]), n = atoi(argv[3]);
        int expect = argc > 4 ? atoi(argv[4]) : -1;
        return sweep("twoblock", d, n, two_profiles(n), expect);
    }
    if (cmd == "threeblock") {
        int d = atoi(argv[2]), n = atoi(argv[3]);
        int expect = argc > 4 ? atoi(argv[4]) : -1;
        return sweep("threeblock", d, n, three_profiles(n), expect);
    }
    if (cmd == "all") {
        // Calibration: these profiles must be SAT.
        rc |= sweep("twoblock", 2, 10, {{5, 5}}, 1);
        rc |= sweep("twoblock", 4, 36, {{18, 18}}, 1);
        rc |= sweep("twoblock", 5, 53, {{26, 27}}, 1);
        // Target cliffs: every profile must be UNSAT.
        rc |= sweep("twoblock", 4, 37, two_profiles(37), 0);
        rc |= sweep("twoblock", 5, 54, two_profiles(54), 0);
        rc |= sweep("threeblock", 4, 37, three_profiles(37), 0);
        rc |= sweep("threeblock", 5, 54, three_profiles(54), 0);
        if (rc == 0) std::printf("INDEPENDENT_UNSAT_OK\n");
        return rc;
    }
    return 2;
}
