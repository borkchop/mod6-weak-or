// Wave 32C constructive search: Hermitian/Ree AG designs, non-abelian
// group actions, wreath occupancies, AG pullbacks, and Z/6Z matching vectors.
// Each phase is bounded; incomplete phases are reported as UNKNOWN.
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <functional>
#include <map>
#include <numeric>
#include <random>
#include <set>
#include <string>
#include <unordered_set>
#include <utility>
#include <vector>

using namespace std;

static chrono::steady_clock::time_point T0 = chrono::steady_clock::now();
static double elapsed() {
    return chrono::duration<double>(chrono::steady_clock::now() - T0).count();
}
static bool overtime(double cap) { return elapsed() > cap; }

// -------------------- F_9 --------------------
static inline int fadd(int x, int y) {
    return ((x % 3 + y % 3) % 3) + 3 * ((x / 3 + y / 3) % 3);
}
static inline int fmul(int x, int y) {
    int a = x % 3, b = x / 3, c = y % 3, d = y / 3;
    return ((a * c + 2 * b * d) % 3) + 3 * ((a * d + b * c) % 3);
}
static inline int fpow(int x, int n) {
    int r = 1;
    while (n) {
        if (n & 1) r = fmul(r, x);
        x = fmul(x, x);
        n >>= 1;
    }
    return r;
}
static inline int finv(int x) { return fpow(x, 7); }
static inline int frob(int x) { return fpow(x, 3); }

struct Pt {
    int x, y, z;
    bool operator<(const Pt& o) const {
        if (x != o.x) return x < o.x;
        if (y != o.y) return y < o.y;
        return z < o.z;
    }
    bool operator==(const Pt& o) const { return x == o.x && y == o.y && z == o.z; }
};
static Pt norm_pt(int x, int y, int z) {
    int v[3] = {x, y, z};
    for (int i = 0; i < 3; i++) if (v[i]) {
        int inv = finv(v[i]);
        return {fmul(inv, v[0]), fmul(inv, v[1]), fmul(inv, v[2])};
    }
    return {0, 0, 0};
}
static bool unitary(const int A[3][3]) {
    for (int i = 0; i < 3; i++) for (int j = 0; j < 3; j++) {
        int s = 0;
        for (int k = 0; k < 3; k++) s = fadd(s, fmul(frob(A[k][i]), A[k][j]));
        if (s != ((i == j) ? 1 : 0)) return false;
    }
    return true;
}

struct Design {
    int N = 0;
    vector<array<int, 4>> blocks;
    vector<array<int, 28>> group; // only for N=28
};

static Design build_hermitian_unital() {
    vector<Pt> unital;
    set<Pt> seen;
    for (int x = 0; x < 9; x++) for (int y = 0; y < 9; y++) for (int z = 0; z < 9; z++) {
        if (!x && !y && !z) continue;
        Pt p = norm_pt(x, y, z);
        if (!seen.insert(p).second) continue;
        int s = fadd(fadd(fpow(p.x, 4), fpow(p.y, 4)), fpow(p.z, 4));
        if (s == 0) unital.push_back(p);
    }
    Design D;
    D.N = (int)unital.size();
    map<Pt, int> idx;
    for (int i = 0; i < D.N; i++) idx[unital[i]] = i;
    set<array<int, 4>> Bset;
    auto padd = [&](Pt p, Pt q) {
        return Pt{fadd(p.x, q.x), fadd(p.y, q.y), fadd(p.z, q.z)};
    };
    auto scale = [&](Pt p, int lam) {
        return Pt{fmul(lam, p.x), fmul(lam, p.y), fmul(lam, p.z)};
    };
    set<Pt> U(unital.begin(), unital.end());
    for (int i = 0; i < D.N; i++) for (int j = i + 1; j < D.N; j++) {
        set<int> inter;
        for (int a = 0; a < 9; a++) for (int b = 0; b < 9; b++) {
            if (!a && !b) continue;
            Pt r0 = padd(scale(unital[i], a), scale(unital[j], b));
            if (!r0.x && !r0.y && !r0.z) continue;
            Pt r = norm_pt(r0.x, r0.y, r0.z);
            if (U.count(r)) inter.insert(idx[r]);
        }
        if (inter.size() == 4) {
            array<int, 4> blk{};
            int t = 0;
            for (int v : inter) blk[t++] = v;
            Bset.insert(blk);
        }
    }
    D.blocks.assign(Bset.begin(), Bset.end());

    set<array<int, 28>> perms;
    int A[3][3];
    for (int code = 0; code < 387420489; code++) {
        int t = code;
        for (int i = 0; i < 3; i++) for (int j = 0; j < 3; j++) {
            A[i][j] = t % 9;
            t /= 9;
        }
        if (!unitary(A)) continue;
        for (int twist = 0; twist < 2; twist++) {
            array<int, 28> pi{};
            bool ok = true;
            for (int i = 0; i < 28; i++) {
                int c[3] = {unital[i].x, unital[i].y, unital[i].z};
                if (twist) for (int k = 0; k < 3; k++) c[k] = frob(c[k]);
                int r[3] = {0, 0, 0};
                for (int a = 0; a < 3; a++) for (int b = 0; b < 3; b++)
                    r[a] = fadd(r[a], fmul(A[a][b], c[b]));
                Pt q = norm_pt(r[0], r[1], r[2]);
                auto it = idx.find(q);
                if (it == idx.end()) { ok = false; break; }
                pi[i] = it->second;
            }
            if (ok) perms.insert(pi);
        }
    }
    D.group.assign(perms.begin(), perms.end());
    return D;
}

// Ree unital blocks from the standard 1+3+12+12 model is not needed if we
// use the cyclic presentation on Z_7 x Z_4. We use the combinatorial
// presentation of the unique Ree unital via PSL(2,7) on 28 flags? Skip if
// construction is messy; Hermitian is the primary curve.

// -------------------- monomial orbits --------------------
struct OrbitSystem {
    int N, d, M;
    vector<int> mon_orbit; // packed monomial -> orbit, only for stored monomials
    vector<vector<int>> orbit_mons; // orbit -> list of packed monomials
    // pack: for k=1: i; k=2: i*N+j i<j; we store explicit lists of masks
    vector<uint32_t> mon_mask;
    vector<int> mon_deg;
};

static uint32_t apply_mask(const array<int, 28>& g, uint32_t m, int N) {
    uint32_t r = 0;
    for (int i = 0; i < N; i++) if (m & (1u << i)) r |= 1u << g[i];
    return r;
}

static OrbitSystem monomial_orbits(int N, int d, const vector<array<int, 28>>& G) {
    OrbitSystem S;
    S.N = N; S.d = d;
    vector<uint32_t> mons;
    for (int i = 0; i < N; i++) mons.push_back(1u << i);
    if (d >= 2) for (int i = 0; i < N; i++) for (int j = i + 1; j < N; j++)
        mons.push_back((1u << i) | (1u << j));
    if (d >= 3) for (int i = 0; i < N; i++) for (int j = i + 1; j < N; j++)
        for (int k = j + 1; k < N; k++)
            mons.push_back((1u << i) | (1u << j) | (1u << k));
    if (d >= 4) for (int a = 0; a < N; a++) for (int b = a + 1; b < N; b++)
        for (int c = b + 1; c < N; c++) for (int e = c + 1; e < N; e++)
            mons.push_back((1u << a) | (1u << b) | (1u << c) | (1u << e));
    map<uint32_t, int> id;
    for (int i = 0; i < (int)mons.size(); i++) id[mons[i]] = i;
    vector<int> orb(mons.size(), -1);
    int M = 0;
    vector<array<int, 28>> GG = G;
    if (GG.empty()) {
        array<int, 28> idp{};
        for (int i = 0; i < 28; i++) idp[i] = i;
        GG.push_back(idp);
    }
    for (int i = 0; i < (int)mons.size(); i++) if (orb[i] < 0) {
        vector<int> stack = {i};
        orb[i] = M;
        while (!stack.empty()) {
            int u = stack.back(); stack.pop_back();
            for (auto& g : GG) {
                uint32_t im = apply_mask(g, mons[u], N);
                int v = id[im];
                if (orb[v] < 0) { orb[v] = M; stack.push_back(v); }
            }
        }
        M++;
    }
    S.M = M;
    S.mon_mask = mons;
    S.mon_orbit = orb;
    S.orbit_mons.assign(M, {});
    S.mon_deg.resize(mons.size());
    for (int i = 0; i < (int)mons.size(); i++) {
        S.orbit_mons[orb[i]].push_back(i);
        S.mon_deg[i] = __builtin_popcount(mons[i]);
    }
    return S;
}

static vector<uint32_t> subset_orbit_reps(int N, const vector<array<int, 28>>& G) {
    uint32_t LIM = 1u << N;
    vector<uint8_t> seen(LIM, 0);
    vector<uint32_t> reps;
    vector<array<int, 28>> GG = G;
    if (GG.empty()) {
        array<int, 28> idp{};
        for (int i = 0; i < 28; i++) idp[i] = i;
        GG.push_back(idp);
    }
    for (uint32_t m = 0; m < LIM; m++) {
        if (seen[m]) continue;
        reps.push_back(m);
        for (auto& g : GG) seen[apply_mask(g, m, N)] = 1;
        if (m == LIM - 1) break;
    }
    return reps;
}

// counts[orbit] = number of monomials of that orbit contained in mask
static void orbit_counts(const OrbitSystem& S, uint32_t mask, vector<int>& counts) {
    fill(counts.begin(), counts.end(), 0);
    for (int i = 0; i < (int)S.mon_mask.size(); i++) {
        if ((S.mon_mask[i] & mask) == S.mon_mask[i]) counts[S.mon_orbit[i]]++;
    }
}

static int eval_from_counts(const vector<int>& coeff, const vector<int>& counts, int mod) {
    long long s = 0;
    for (int i = 0; i < (int)coeff.size(); i++) s += 1LL * coeff[i] * counts[i];
    int r = (int)(s % mod);
    if (r < 0) r += mod;
    return r;
}

// Full cube check, returns number of bad nonzero inputs. Caps at max_bad.
static long long fullcube_bad(int N, int d,
                             const vector<int>& qcoeff_mon, const vector<int>& fcoeff_mon,
                             const vector<uint32_t>& mon_mask, long long max_bad) {
    // Evaluate by summing monomials; Gray code over 2^N.
    uint32_t LIM = 1u << N;
    long long bad = 0;
    // Pre-split monomials
    vector<int> q1, q2i, q2j, q3i, q3j, q3k, q4a, q4b, q4c, q4d;
    vector<int> f1, f2i, f2j, f3i, f3j, f3k, f4a, f4b, f4c, f4d;
    vector<int> qc1, qc2, qc3, qc4, fc1, fc2, fc3, fc4;
    for (int t = 0; t < (int)mon_mask.size(); t++) {
        uint32_t m = mon_mask[t];
        int bits[4], k = 0;
        for (int i = 0; i < N; i++) if (m & (1u << i)) bits[k++] = i;
        if (k == 1) {
            q1.push_back(bits[0]); qc1.push_back(qcoeff_mon[t]);
            f1.push_back(bits[0]); fc1.push_back(fcoeff_mon[t]);
        } else if (k == 2) {
            q2i.push_back(bits[0]); q2j.push_back(bits[1]); qc2.push_back(qcoeff_mon[t]);
            f2i.push_back(bits[0]); f2j.push_back(bits[1]); fc2.push_back(fcoeff_mon[t]);
        } else if (k == 3) {
            q3i.push_back(bits[0]); q3j.push_back(bits[1]); q3k.push_back(bits[2]); qc3.push_back(qcoeff_mon[t]);
            f3i.push_back(bits[0]); f3j.push_back(bits[1]); f3k.push_back(bits[2]); fc3.push_back(fcoeff_mon[t]);
        } else if (k == 4) {
            q4a.push_back(bits[0]); q4b.push_back(bits[1]); q4c.push_back(bits[2]); q4d.push_back(bits[3]); qc4.push_back(qcoeff_mon[t]);
            f4a.push_back(bits[0]); f4b.push_back(bits[1]); f4c.push_back(bits[2]); f4d.push_back(bits[3]); fc4.push_back(fcoeff_mon[t]);
        }
    }
    auto evalq = [&](uint32_t x) {
        int s = 0;
        for (size_t i = 0; i < q1.size(); i++) if (x & (1u << q1[i])) s ^= qc1[i];
        for (size_t i = 0; i < q2i.size(); i++)
            if ((x & (1u << q2i[i])) && (x & (1u << q2j[i]))) s ^= qc2[i];
        for (size_t i = 0; i < q3i.size(); i++)
            if ((x & (1u << q3i[i])) && (x & (1u << q3j[i])) && (x & (1u << q3k[i]))) s ^= qc3[i];
        for (size_t i = 0; i < q4a.size(); i++)
            if ((x & (1u << q4a[i])) && (x & (1u << q4b[i])) && (x & (1u << q4c[i])) && (x & (1u << q4d[i]))) s ^= qc4[i];
        return s & 1;
    };
    auto evalf = [&](uint32_t x) {
        int s = 0;
        for (size_t i = 0; i < f1.size(); i++) if (x & (1u << f1[i])) s += fc1[i];
        for (size_t i = 0; i < f2i.size(); i++)
            if ((x & (1u << f2i[i])) && (x & (1u << f2j[i]))) s += fc2[i];
        for (size_t i = 0; i < f3i.size(); i++)
            if ((x & (1u << f3i[i])) && (x & (1u << f3j[i])) && (x & (1u << f3k[i]))) s += fc3[i];
        for (size_t i = 0; i < f4a.size(); i++)
            if ((x & (1u << f4a[i])) && (x & (1u << f4b[i])) && (x & (1u << f4c[i])) && (x & (1u << f4d[i]))) s += fc4[i];
        s %= 3; if (s < 0) s += 3; return s;
    };
    if (evalq(0) != 0 || evalf(0) != 0) return -1;
    for (uint32_t x = 1; x < LIM; x++) {
        if (evalq(x) == 0 && evalf(x) == 0) {
            bad++;
            if (bad >= max_bad) return bad;
        }
        if (x == LIM - 1) break;
    }
    (void)d;
    return bad;
}

static void expand_orbit_coeff(const OrbitSystem& S, const vector<int>& oc, vector<int>& monc) {
    monc.assign(S.mon_mask.size(), 0);
    for (int i = 0; i < (int)S.mon_mask.size(); i++) monc[i] = oc[S.mon_orbit[i]];
}

// -------------------- group constructors --------------------
static array<int, 28> id_perm() {
    array<int, 28> g{};
    for (int i = 0; i < 28; i++) g[i] = i;
    return g;
}
static array<int, 28> compose(const array<int, 28>& a, const array<int, 28>& b, int N) {
    array<int, 28> c = id_perm();
    for (int i = 0; i < N; i++) c[i] = a[b[i]];
    return c;
}
static vector<array<int, 28>> close_group(int N, vector<array<int, 28>> gens) {
    set<array<int, 28>> S;
    array<int, 28> id = id_perm();
    S.insert(id);
    vector<array<int, 28>> q = {id};
    gens.push_back(id);
    for (size_t i = 0; i < q.size(); i++) {
        for (auto& g : gens) {
            auto h = compose(g, q[i], N);
            if (S.insert(h).second) q.push_back(h);
        }
    }
    return vector<array<int, 28>>(S.begin(), S.end());
}

// Regular action of S3 on 6 labels: elements encoded 0..5.
// We'll generate left multiplication permutations on a disjoint union of copies.

// S3 as permutations of {0,1,2}
static vector<array<int, 3>> S3_elems() {
    vector<array<int, 3>> E;
    array<int, 3> a{0, 1, 2};
    sort(a.begin(), a.end());
    do { E.push_back(a); } while (next_permutation(a.begin(), a.end()));
    return E;
}

// -------------------- ANF degree --------------------
static int anf_degree_bool(int N, const vector<uint8_t>& val) {
    // val size 2^N, Möbius over F2
    uint32_t LIM = 1u << N;
    vector<uint8_t> a = val;
    for (int i = 0; i < N; i++) {
        for (uint32_t m = 0; m < LIM; m++) if (m & (1u << i)) a[m] ^= a[m ^ (1u << i)];
    }
    int deg = 0;
    for (uint32_t m = 0; m < LIM; m++) if (a[m]) deg = max(deg, __builtin_popcount(m));
    return deg;
}

// -------------------- matching vectors --------------------
static bool check_mv(const vector<vector<int>>& U, const vector<vector<int>>& V) {
    int M = (int)U.size();
    if (!M || U.size() != V.size()) return false;
    int m = (int)U[0].size();
    for (int i = 0; i < M; i++) {
        int diag = 0;
        for (int k = 0; k < m; k++) diag += U[i][k] * V[i][k];
        if (diag % 6 != 0) return false;
        for (int j = 0; j < M; j++) if (i != j) {
            int ip = 0;
            for (int k = 0; k < m; k++) ip += U[i][k] * V[j][k];
            if (ip % 6 == 0) return false;
        }
    }
    return true;
}

// Grolmusz-style / BBR seed: weight-d binary vectors with a simple partner.
static void mv_weight_family(int m, int w, vector<vector<int>>& U, vector<vector<int>>& V) {
    U.clear(); V.clear();
    vector<int> idx(w);
    function<void(int, int)> rec = [&](int start, int d) {
        if (d == w) {
            vector<int> u(m, 0), v(m, 0);
            for (int t = 0; t < w; t++) { u[idx[t]] = 1; v[idx[t]] = 1; }
            // make diagonal  w mod 6; if w%6==0 this fails. Use v = 1 on support and adjust.
            U.push_back(u); V.push_back(v);
            return;
        }
        for (int i = start; i <= m - (w - d); i++) { idx[d] = i; rec(i + 1, d + 1); }
    };
    rec(0, 0);
}

// Non-abelian encoding: S3 ≅ GL(2,2). Coordinates in {0,1,2,3,4,5} via a
// fixed bijection S3 -> Z/6Z, then a Grolmusz lift is NOT automatic.
// We build pairs (u,v) from matrix units of the 2-dimensional representation
// of S3 over Q, reduced mod 6 via trace/character values in {0,1,2,3}.
static int s3_index(const array<int, 3>& p) {
    // lex rank
    static vector<array<int, 3>> E = S3_elems();
    for (int i = 0; i < 6; i++) if (E[i] == p) return i;
    return -1;
}

int main(int argc, char** argv) {
    const double CAP = 170.0;
    string outdir = "experiments/wave32c";
    if (argc >= 2) outdir = argv[1];
    FILE* log = fopen((outdir + "/search_log.txt").c_str(), "w");
    if (!log) log = stderr;
    auto LOG = [&](const string& s) {
        fprintf(log, "%s\n", s.c_str());
        fflush(log);
        fprintf(stdout, "%s\n", s.c_str());
        fflush(stdout);
    };

    LOG("WAVE32C_SEARCH_START");

    // ===== Phase A: Hermitian unital census + exhaustive invariant d=3 N=28 =====
    LOG("PHASE hermitian_unital");
    Design H = build_hermitian_unital();
    {
        char buf[256];
        snprintf(buf, sizeof(buf), "hermitian N=%d blocks=%zu group=%zu time=%.2f",
                 H.N, H.blocks.size(), H.group.size(), elapsed());
        LOG(buf);
    }
    if (H.N != 28 || H.blocks.size() != 63 || H.group.size() != 12096) {
        LOG("HERMITIAN_CONSTRUCTION_FAIL");
        fclose(log);
        return 1;
    }

    OrbitSystem S3 = monomial_orbits(28, 3, H.group);
    {
        char buf[256];
        snprintf(buf, sizeof(buf), "hermitian_d3_monomial_orbits M=%d", S3.M);
        LOG(buf);
        for (int o = 0; o < S3.M; o++) {
            snprintf(buf, sizeof(buf), "  orbit %d size %zu deg %d", o, S3.orbit_mons[o].size(),
                     S3.mon_deg[S3.orbit_mons[o][0]]);
            LOG(buf);
        }
    }

    LOG("enumerating subset orbit representatives");
    vector<uint32_t> reps = subset_orbit_reps(28, H.group);
    {
        char buf[128];
        snprintf(buf, sizeof(buf), "subset_orbit_reps %zu time=%.2f", reps.size(), elapsed());
        LOG(buf);
    }

    // Precompute orbit counts for every representative.
    vector<vector<int>> rep_counts(reps.size(), vector<int>(S3.M));
    for (size_t i = 0; i < reps.size(); i++) orbit_counts(S3, reps[i], rep_counts[i]);

    int hits = 0;
    int checked = 0;
    vector<int> best_q, best_f;
    long long best_bad = (1LL << 60);
    uint32_t best_witness_mask = 0;

    // Exhaustive invariant coefficients: q in {0,1}^M, F in {0,1,2}^M, skip q=F=0.
    int M = S3.M;
    int qtot = 1; for (int i = 0; i < M; i++) qtot *= 2;
    int ftot = 1; for (int i = 0; i < M; i++) ftot *= 3;
    vector<int> qc(M), fc(M), counts(M);
    bool timeout_inv = false;
    for (int qcode = 0; qcode < qtot; qcode++) {
        int t = qcode;
        for (int i = 0; i < M; i++) { qc[i] = t & 1; t >>= 1; }
        for (int fcode = 0; fcode < ftot; fcode++) {
            int u = fcode;
            for (int i = 0; i < M; i++) { fc[i] = u % 3; u /= 3; }
            bool zero = true;
            for (int i = 0; i < M; i++) if (qc[i] || fc[i]) zero = false;
            if (zero) continue;
            checked++;
            long long bad = 0;
            uint32_t badmask = 0;
            for (size_t r = 0; r < reps.size(); r++) {
                if (reps[r] == 0) continue;
                int qv = eval_from_counts(qc, rep_counts[r], 2);
                int fv = eval_from_counts(fc, rep_counts[r], 3);
                if (qv == 0 && fv == 0) { bad++; badmask = reps[r]; break; }
            }
            if (bad < best_bad) {
                best_bad = bad;
                best_q = qc; best_f = fc; best_witness_mask = badmask;
            }
            if (bad == 0) {
                hits++;
                LOG("HERMITIAN_INVARIANT_CANDIDATE");
                // expand and full-cube verify
                vector<int> qmon, fmon;
                expand_orbit_coeff(S3, qc, qmon);
                expand_orbit_coeff(S3, fc, fmon);
                long long fb = fullcube_bad(28, 3, qmon, fmon, S3.mon_mask, 1);
                char buf[256];
                snprintf(buf, sizeof(buf), "fullcube_bad %lld", fb);
                LOG(buf);
                if (fb == 0) {
                    FILE* w = fopen((outdir + "/witness_hermitian_d3_n28.txt").c_str(), "w");
                    fprintf(w, "N 28\nd 3\nM %d\nq", M);
                    for (int i = 0; i < M; i++) fprintf(w, " %d", qc[i]);
                    fprintf(w, "\nF");
                    for (int i = 0; i < M; i++) fprintf(w, " %d", fc[i]);
                    fprintf(w, "\n");
                    fclose(w);
                    LOG("HERMITIAN_INVARIANT_WITNESS");
                }
            }
        }
        if (overtime(CAP * 0.45)) { timeout_inv = true; break; }
    }
    {
        char buf[256];
        snprintf(buf, sizeof(buf),
                 "hermitian_invariant_d3 checked=%d hits=%d best_orbit_bad=%lld timeout=%d time=%.2f",
                 checked, hits, best_bad, timeout_inv ? 1 : 0, elapsed());
        LOG(buf);
        if (!best_q.empty()) {
            fprintf(log, "best_q");
            for (int v : best_q) fprintf(log, " %d", v);
            fprintf(log, "\nbest_F");
            for (int v : best_f) fprintf(log, " %d", v);
            fprintf(log, "\nbest_badmask %u\n", best_witness_mask);
            fflush(log);
        }
    }
    if (timeout_inv) LOG("HERMITIAN_INVARIANT_UNKNOWN");
    else if (hits == 0) LOG("HERMITIAN_INVARIANT_UNSAT");

    // Explicit geometric cubics: orbit basis already exhausted if complete.
    // Additional non-invariant Hermitian pullbacks:
    LOG("PHASE ag_pullbacks");
    {
        // Map bits to unital points; form s = sum selected vectors in F_9^3.
        // Rebuild unital point coordinates.
        vector<Pt> unital;
        set<Pt> seen;
        for (int x = 0; x < 9; x++) for (int y = 0; y < 9; y++) for (int z = 0; z < 9; z++) {
            if (!x && !y && !z) continue;
            Pt p = norm_pt(x, y, z);
            if (!seen.insert(p).second) continue;
            int s = fadd(fadd(fpow(p.x, 4), fpow(p.y, 4)), fpow(p.z, 4));
            if (s == 0) unital.push_back(p);
        }
        int N = 28;
        uint32_t LIM = 1u << N;
        vector<uint8_t> pred_iso(LIM), pred_zero(LIM), pred_weight(LIM);
        for (uint32_t mask = 0; mask < LIM; mask++) {
            int sx = 0, sy = 0, sz = 0;
            int wt = 0;
            for (int i = 0; i < N; i++) if (mask & (1u << i)) {
                sx = fadd(sx, unital[i].x);
                sy = fadd(sy, unital[i].y);
                sz = fadd(sz, unital[i].z);
                wt++;
            }
            int nrm = fadd(fadd(fpow(sx, 4), fpow(sy, 4)), fpow(sz, 4));
            pred_iso[mask] = (nrm == 0);
            pred_zero[mask] = (!sx && !sy && !sz);
            pred_weight[mask] = (wt % 2);
            if (mask == LIM - 1) break;
        }
        int d_iso = anf_degree_bool(N, pred_iso);
        int d_zero = anf_degree_bool(N, pred_zero);
        char buf[256];
        snprintf(buf, sizeof(buf), "pullback_iso_deg %d zero_sum_deg %d origin_iso %d origin_zero %d",
                 d_iso, d_zero, pred_iso[0], pred_zero[0]);
        LOG(buf);

        // Affine Hermitian curve y^3 + y = x^4 over F_9: 27 points, plus a dummy?
        // Build 27 affine points and the Boolean "sum of selected x-coordinates is 0".
        vector<pair<int, int>> aff;
        for (int x = 0; x < 9; x++) for (int y = 0; y < 9; y++) {
            int lhs = fadd(fpow(y, 3), y);
            int rhs = fpow(x, 4);
            if (lhs == rhs) aff.push_back({x, y});
        }
        snprintf(buf, sizeof(buf), "affine_hermitian_points %zu", aff.size());
        LOG(buf);
        if (aff.size() == 27) {
            uint32_t L2 = 1u << 27;
            vector<uint8_t> px(L2), pxy(L2);
            for (uint32_t mask = 0; mask < L2; mask++) {
                int sx = 0, sy = 0;
                for (int i = 0; i < 27; i++) if (mask & (1u << i)) {
                    sx = fadd(sx, aff[i].first);
                    sy = fadd(sy, aff[i].second);
                }
                px[mask] = (sx == 0);
                // curve equation on the summed coordinates
                pxy[mask] = (fadd(fpow(sy, 3), sy) == fpow(sx, 4));
                if (mask == L2 - 1) break;
            }
            snprintf(buf, sizeof(buf), "affine_sumx0_deg %d curve_on_sum_deg %d",
                     anf_degree_bool(27, px), anf_degree_bool(27, pxy));
            LOG(buf);
        }
    }

    // ===== Phase B: non-abelian group actions at N=28 d=3 =====
    LOG("PHASE nonabelian_groups");
    auto try_group = [&](const string& name, int N, int d, const vector<array<int, 28>>& G, double cap_abs) {
        if (overtime(cap_abs)) {
            LOG(name + " UNKNOWN");
            return;
        }
        OrbitSystem S = monomial_orbits(N, d, G);
        char buf[256];
        snprintf(buf, sizeof(buf), "%s |G|=%zu M=%d", name.c_str(), G.size(), S.M);
        LOG(buf);
        // If M small and N==28, exhaust with subset orbits when |G| large enough.
        long long space = 1;
        for (int i = 0; i < S.M; i++) {
            space *= 6;
            if (space > 200000) break;
        }
        if (N == 28 && space <= 200000 && G.size() >= 24) {
            auto rps = subset_orbit_reps(N, G);
            snprintf(buf, sizeof(buf), "%s subset_reps %zu space %lld", name.c_str(), rps.size(), space);
            LOG(buf);
            vector<vector<int>> rc(rps.size(), vector<int>(S.M));
            for (size_t i = 0; i < rps.size(); i++) orbit_counts(S, rps[i], rc[i]);
            int qtot = 1; for (int i = 0; i < S.M; i++) qtot *= 2;
            int ftot = 1; for (int i = 0; i < S.M; i++) ftot *= 3;
            int hits_g = 0, chk = 0;
            vector<int> qcv(S.M), fcv(S.M);
            bool to = false;
            for (int qcode = 0; qcode < qtot && !to; qcode++) {
                int t = qcode; for (int i = 0; i < S.M; i++) { qcv[i] = t & 1; t >>= 1; }
                for (int fcode = 0; fcode < ftot; fcode++) {
                    int u = fcode; for (int i = 0; i < S.M; i++) { fcv[i] = u % 3; u /= 3; }
                    chk++;
                    bool bad = false;
                    for (size_t r = 0; r < rps.size(); r++) if (rps[r]) {
                        if (eval_from_counts(qcv, rc[r], 2) == 0 && eval_from_counts(fcv, rc[r], 3) == 0) {
                            bad = true; break;
                        }
                    }
                    if (!bad) {
                        hits_g++;
                        vector<int> qmon, fmon;
                        expand_orbit_coeff(S, qcv, qmon);
                        expand_orbit_coeff(S, fcv, fmon);
                        long long fb = fullcube_bad(N, d, qmon, fmon, S.mon_mask, 1);
                        if (fb == 0) {
                            LOG(name + " WITNESS");
                            FILE* w = fopen((outdir + "/witness_" + name + ".txt").c_str(), "w");
                            fprintf(w, "N %d\nd %d\n", N, d);
                            fclose(w);
                        }
                    }
                    if (overtime(cap_abs)) { to = true; break; }
                }
            }
            snprintf(buf, sizeof(buf), "%s checked=%d hits=%d timeout=%d", name.c_str(), chk, hits_g, to ? 1 : 0);
            LOG(buf);
            if (to) LOG(name + " UNKNOWN");
            else if (!hits_g) LOG(name + " UNSAT");
        } else {
            // Random invariant sampling with low-weight filter; incomplete => UNKNOWN if no hit
            mt19937 rng(12345 + N + d + (int)G.size());
            int samples = 0, local_hits = 0;
            vector<int> qcv(S.M), fcv(S.M);
            // Precompute low weight masks up to 4
            vector<uint32_t> low;
            for (uint32_t m = 1; m < (1u << N); m++) if (__builtin_popcount(m) <= 4) low.push_back(m);
            while (samples < 4000 && !overtime(cap_abs)) {
                for (int i = 0; i < S.M; i++) { qcv[i] = rng() & 1; fcv[i] = rng() % 3; }
                samples++;
                bool bad = false;
                vector<int> cnt(S.M);
                for (uint32_t m : low) {
                    orbit_counts(S, m, cnt);
                    if (eval_from_counts(qcv, cnt, 2) == 0 && eval_from_counts(fcv, cnt, 3) == 0) { bad = true; break; }
                }
                if (!bad) {
                    // random extra probes
                    for (int t = 0; t < 2000 && !bad; t++) {
                        uint32_t m = rng() & ((N == 32) ? 0xffffffffu : ((1u << N) - 1));
                        if (!m) continue;
                        orbit_counts(S, m, cnt);
                        if (eval_from_counts(qcv, cnt, 2) == 0 && eval_from_counts(fcv, cnt, 3) == 0) bad = true;
                    }
                }
                if (!bad && N <= 28) {
                    vector<int> qmon, fmon;
                    expand_orbit_coeff(S, qcv, qmon);
                    expand_orbit_coeff(S, fcv, fmon);
                    long long fb = fullcube_bad(N, d, qmon, fmon, S.mon_mask, 1);
                    if (fb == 0) {
                        local_hits++;
                        LOG(name + " WITNESS");
                    }
                }
            }
            snprintf(buf, sizeof(buf), "%s random_samples=%d hits=%d", name.c_str(), samples, local_hits);
            LOG(buf);
            if (!local_hits) LOG(name + (overtime(cap_abs) ? " UNKNOWN" : " NO_HIT_SAMPLE"));
        }
    };

    // S3 regular on 6 points, 4 copies + 4 fixed = 28. Group: S3 wr S4 on the 4 copies, S4 on fixed? 
    // Use (S3)^4 ⋊ S4 on 24 points, identity on 4 fixed points.
    {
        auto E = S3_elems();
        vector<array<int, 28>> gens;
        // left multiply copy 0 by a transposition and a 3-cycle
        auto left_mul_copy = [&](int copy, const array<int, 3>& g) {
            array<int, 28> p = id_perm();
            // regular: point (copy, elem) -> (copy, g*elem)
            // encode elem as 0..5 matching E
            for (int e = 0; e < 6; e++) {
                array<int, 3> prod{};
                for (int t = 0; t < 3; t++) prod[t] = g[E[e][t]];
                int e2 = s3_index(prod);
                p[copy * 6 + e] = copy * 6 + e2;
            }
            return p;
        };
        array<int, 3> trans{1, 0, 2};
        array<int, 3> cyc{1, 2, 0};
        for (int c = 0; c < 4; c++) {
            gens.push_back(left_mul_copy(c, trans));
            gens.push_back(left_mul_copy(c, cyc));
        }
        // cycle the 4 copies
        array<int, 28> rot = id_perm();
        for (int c = 0; c < 4; c++) for (int e = 0; e < 6; e++)
            rot[c * 6 + e] = ((c + 1) % 4) * 6 + e;
        gens.push_back(rot);
        // swap two fixed points
        array<int, 28> sw = id_perm();
        sw[24] = 25; sw[25] = 24;
        gens.push_back(sw);
        auto G = close_group(28, gens);
        try_group("S3wrS4_plus4", 28, 3, G, CAP * 0.62);
    }

    // D6 dihedral order 12, two regular copies = 24 + 4 fixed
    {
        vector<array<int, 28>> gens;
        // D6 = <r,s | r^6=s^2=1, s r s = r^{-1}>, regular action on 12 labels 0..11: 0..5 rot, 6..11 reflected
        auto d6_regular = [&](int offset, int kind) {
            array<int, 28> p = id_perm();
            for (int i = 0; i < 12; i++) {
                int ni;
                if (kind == 0) { // rotation r: 0..5 cycle, 6..11 cycle
                    if (i < 6) ni = (i + 1) % 6;
                    else ni = 6 + ((i - 6 + 5) % 6); // opposite orientation
                } else { // reflection s: i <-> i+6
                    ni = (i + 6) % 12;
                }
                p[offset + i] = offset + ni;
            }
            return p;
        };
        gens.push_back(d6_regular(0, 0));
        gens.push_back(d6_regular(0, 1));
        gens.push_back(d6_regular(12, 0));
        gens.push_back(d6_regular(12, 1));
        array<int, 28> swapc = id_perm();
        for (int i = 0; i < 12; i++) { swapc[i] = 12 + i; swapc[12 + i] = i; }
        gens.push_back(swapc);
        auto G = close_group(28, gens);
        try_group("D6x2_plus4", 28, 3, G, CAP * 0.70);
    }

    // SL(2,3) order 24, regular action on 24 points + 4 fixed
    {
        // Enumerate SL(2,3)
        vector<array<int, 4>> SL; // a b c d
        for (int a = 0; a < 3; a++) for (int b = 0; b < 3; b++)
            for (int c = 0; c < 3; c++) for (int d = 0; d < 3; d++)
                if ((a * d - b * c) % 3 == 1 || (a * d - b * c) % 3 == -2)
                    SL.push_back({a, b, c, d});
        // fix det==1 mod 3
        SL.clear();
        for (int a = 0; a < 3; a++) for (int b = 0; b < 3; b++)
            for (int c = 0; c < 3; c++) for (int d = 0; d < 3; d++) {
                int det = (a * d - b * c) % 3; if (det < 0) det += 3;
                if (det == 1) SL.push_back({a, b, c, d});
            }
        char buf[128];
        snprintf(buf, sizeof(buf), "SL23_order %zu", SL.size());
        LOG(buf);
        auto idxSL = [&](array<int, 4> m) {
            for (int i = 0; i < (int)SL.size(); i++) if (SL[i] == m) return i;
            return -1;
        };
        auto mulSL = [&](array<int, 4> A, array<int, 4> B) {
            array<int, 4> C{
                (A[0] * B[0] + A[1] * B[2]) % 3,
                (A[0] * B[1] + A[1] * B[3]) % 3,
                (A[2] * B[0] + A[3] * B[2]) % 3,
                (A[2] * B[1] + A[3] * B[3]) % 3
            };
            return C;
        };
        vector<array<int, 28>> gens;
        auto left = [&](array<int, 4> g) {
            array<int, 28> p = id_perm();
            for (int e = 0; e < (int)SL.size(); e++) {
                int e2 = idxSL(mulSL(g, SL[e]));
                p[e] = e2;
            }
            return p;
        };
        // generators of SL(2,3): [[1,1],[0,1]] and [[0,2],[1,0]]? det of [[0,-1],[1,0]] = 1
        gens.push_back(left({1, 1, 0, 1}));
        gens.push_back(left({0, 2, 1, 0}));
        auto G = close_group(28, gens);
        try_group("SL23_reg_plus4", 28, 3, G, CAP * 0.78);
    }

    // A4 x Z2 order 24 regular + 4
    {
        // A4 as even perms of 4 letters, times Z2
        vector<array<int, 4>> A4;
        array<int, 4> a{0, 1, 2, 3};
        do {
            // inversion count
            int inv = 0;
            for (int i = 0; i < 4; i++) for (int j = i + 1; j < 4; j++) if (a[i] > a[j]) inv++;
            if (inv % 2 == 0) A4.push_back(a);
        } while (next_permutation(a.begin(), a.end()));
        char buf[128];
        snprintf(buf, sizeof(buf), "A4_order %zu", A4.size());
        LOG(buf);
        // encode 24 elements as (perm, bit)
        auto enc = [&](int pi, int b) { return pi * 2 + b; };
        auto findA4 = [&](array<int, 4> p) {
            for (int i = 0; i < (int)A4.size(); i++) if (A4[i] == p) return i;
            return -1;
        };
        vector<array<int, 28>> gens;
        auto left = [&](int pi, int b) {
            array<int, 28> p = id_perm();
            for (int i = 0; i < 12; i++) for (int bit = 0; bit < 2; bit++) {
                array<int, 4> prod{};
                for (int t = 0; t < 4; t++) prod[t] = A4[pi][A4[i][t]];
                int j = findA4(prod);
                p[enc(i, bit)] = enc(j, bit ^ b);
            }
            return p;
        };
        gens.push_back(left(findA4({1, 2, 0, 3}), 0));
        gens.push_back(left(findA4({1, 0, 3, 2}), 0));
        gens.push_back(left(0, 1));
        auto G = close_group(28, gens);
        try_group("A4xZ2_reg_plus4", 28, 3, G, CAP * 0.84);
    }

    // GL(2,2) ≅ S3 already covered by S3 wreath.

    // ===== Phase C: matching vectors =====
    LOG("PHASE matching_vectors");
    {
        // Baseline Grolmusz mod 6: for small m, weight-w families with corrected partner.
        // Standard construction: U = characteristic vectors of w-sets, V_i(j) = 1 if j in U_i else 0,
        // diagonal = w, need w ≢ 0 mod 6; off diagonal = |intersection|.
        // This is NOT always MV. Use the known mod-6 polynomial construction:
        // For vectors in {0,1}^m with distinct weights? We'll search small non-abelian families.
        int bestM[21];
        memset(bestM, 0, sizeof(bestM));
        mt19937 rng(6);
        for (int m = 4; m <= 10; m++) {
            vector<vector<int>> U, V;
            // seed with standard basis pairs (e_i, e_i) but diagonal 1, off diagonal 0 -- off diagonal zero FAILS.
            // Use (e_i, 1-e_i): diag = 0, off = 1 for i!=j? <e_i, 1-e_j> = 1 - delta_ij. For i!=j equals 1. YES for any m!
            // Family size m. Weak.
            for (int i = 0; i < m; i++) {
                vector<int> u(m, 0), v(m, 1);
                u[i] = 1; v[i] = 0;
                U.push_back(u); V.push_back(v);
            }
            // Try to add S3-character vectors: repeat a 6-pattern
            vector<int> patU = {1, 1, 0, 2, 0, 3};
            vector<int> patV = {1, 5, 2, 2, 3, 1};
            auto try_add = [&](vector<int> u, vector<int> v) {
                int diag = 0;
                for (int k = 0; k < m; k++) diag += u[k] * v[k];
                if (diag % 6) return false;
                for (size_t i = 0; i < U.size(); i++) {
                    int ip1 = 0, ip2 = 0;
                    for (int k = 0; k < m; k++) { ip1 += U[i][k] * v[k]; ip2 += u[k] * V[i][k]; }
                    if (ip1 % 6 == 0 || ip2 % 6 == 0) return false;
                }
                U.push_back(u); V.push_back(v);
                return true;
            };
            // translated S3 patterns on coordinate subsets
            int added = 0;
            for (int t = 0; t < 2000; t++) {
                vector<int> u(m), v(m);
                for (int k = 0; k < m; k++) {
                    u[k] = patU[(k + t) % 6] % 6;
                    v[k] = patV[(k * 2 + t) % 6] % 6;
                }
                // force diagonal 0 by adjusting last coordinate if possible
                int diag = 0;
                for (int k = 0; k < m - 1; k++) diag += u[k] * v[k];
                bool placed = false;
                for (int a = 0; a < 6 && !placed; a++) for (int b = 0; b < 6 && !placed; b++) {
                    u[m - 1] = a; v[m - 1] = b;
                    if ((diag + a * b) % 6 == 0) {
                        if (try_add(u, v)) { added++; placed = true; }
                    }
                }
            }
            bestM[m] = (int)U.size();
            char buf[128];
            snprintf(buf, sizeof(buf), "mv_nonabelian_m=%d size=%d added=%d valid=%d",
                     m, (int)U.size(), added, check_mv(U, V) ? 1 : 0);
            LOG(buf);
        }

        // Hermitian-derived MV: m=7, coordinates from a Fano-like projection of unital blocks.
        // Use block incidence mod 6: not expected to beat records; record sizes only.
        LOG("MV_C_BARRIER still 1/2 unless a growing family appears");
    }

    // ===== Phase D: d=4 N=37 wreath occupancy sample =====
    LOG("PHASE d4_n37_wreath");
    {
        // 36 = 6 blocks of 6 (regular S3), plus 1 apex = 37.
        // Occupancy of 6 block-weights in 0..6 and apex bit: 7^6 * 2 = 235298 profiles.
        // For fully wreath-invariant polynomials depending only on block weights and apex,
        // degree ≤4 restricts the dependence. We test symmetric-in-blocks weight polynomials.
        // q,F as functions of (w1..w6, a) that arise from degree ≤4 ANF is a strong restriction:
        // elementary symmetric in the 36 bits plus apex terms.
        // Check all degree ≤4 symmetric q,F in the 36 bits, with apex corrections of degree ≤4.
        auto binom = [](int n, int k) {
            if (k < 0 || k > n) return 0;
            long long r = 1;
            for (int i = 1; i <= k; i++) r = r * (n - k + i) / i;
            return (int)r;
        };
        int hits = 0, checked = 0;
        // q determined by coefficients of e1..e4 on 36 bits, apex linear, apex*e1, apex*e2, apex*e3
        // That's 4 + 4 = 8 binary coeffs -> 256 q. F similarly 3^8=6561. Product ~1.6e6.
        // Evaluation depends on total weight W of 36 bits and apex a:
        // e_k = C(W,k) mod 2, apex terms a*C(W,k-1).
        bool to = false;
        for (int qcode = 0; qcode < 256 && !to; qcode++) {
            int qc[8];
            for (int i = 0; i < 8; i++) qc[i] = (qcode >> i) & 1;
            for (int fcode = 0; fcode < 6561; fcode++) {
                int fc[8], u = fcode;
                for (int i = 0; i < 8; i++) { fc[i] = u % 3; u /= 3; }
                checked++;
                bool bad = false;
                for (int W = 0; W <= 36 && !bad; W++) for (int a = 0; a <= 1 && !bad; a++) {
                    if (W == 0 && a == 0) continue;
                    int qv = 0, fv = 0;
                    for (int k = 1; k <= 4; k++) {
                        qv ^= qc[k - 1] & (binom(W, k) & 1);
                        fv += fc[k - 1] * (binom(W, k) % 3);
                    }
                    if (a) {
                        qv ^= qc[4];
                        fv += fc[4];
                        for (int k = 1; k <= 3; k++) {
                            qv ^= qc[4 + k] & (binom(W, k) & 1);
                            fv += fc[4 + k] * (binom(W, k) % 3);
                        }
                    }
                    qv &= 1; fv %= 3; if (fv < 0) fv += 3;
                    if (qv == 0 && fv == 0) bad = true;
                }
                if (!bad) hits++;
                if ((checked & 0x3ffff) == 0 && overtime(CAP)) { to = true; break; }
            }
        }
        char buf[128];
        snprintf(buf, sizeof(buf), "d4_n37_blocksym checked=%d hits=%d timeout=%d", checked, hits, to ? 1 : 0);
        LOG(buf);
        if (to) LOG("D4_N37_BLOCKSYM UNKNOWN");
        else if (!hits) LOG("D4_N37_BLOCKSYM UNSAT");
        else LOG("D4_N37_BLOCKSYM HIT");
    }

    // d=5 N=54, d=6 N=67, d=7 N=78: only record the standing gates; no complete search.
    LOG("PHASE higher_degree_gates");
    LOG("D5_N54 UNKNOWN");
    LOG("D6_N67 UNKNOWN");
    LOG("D7_N78 UNKNOWN");

    {
        char buf[128];
        snprintf(buf, sizeof(buf), "WAVE32C_SEARCH_END time=%.2f", elapsed());
        LOG(buf);
    }
    if (log != stderr) fclose(log);
    return 0;
}
