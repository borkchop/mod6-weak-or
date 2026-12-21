// Wave 28O: sparse-monomial / small-Newton-polytope local search + CEGAR
// for mod-6 weak-OR pairs.
//
// A pair (q, F) is valid when q in F2[x] deg<=d, F in F3[x] deg<=d, both
// vanish at 0, and no nonzero Boolean point is a common zero.
//
// Build:
//   g++ -O3 -march=native -std=c++17 -fopenmp engine.cpp -o engine
//
// Modes:
//   ./engine selftest
//   ./engine search D N MODE SECONDS SEED
// MODE: extend | circulant | newton | sparse | cegar | anneal

#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iostream>
#include <numeric>
#include <random>
#include <string>
#include <unordered_map>
#include <vector>

#ifdef _OPENMP
#include <omp.h>
#endif

using u64 = uint64_t;
using namespace std;

static double now_sec() {
    using clock = chrono::steady_clock;
    static const auto t0 = clock::now();
    return chrono::duration<double>(clock::now() - t0).count();
}

static int popcnt64(u64 x) { return __builtin_popcountll(x); }

struct Rng {
    u64 s;
    explicit Rng(u64 seed) : s(seed ? seed : 0x9E3779B97F4A7C15ULL) {}
    u64 next() {
        u64 x = s;
        x ^= x >> 12;
        x ^= x << 25;
        x ^= x >> 27;
        s = x;
        return x * 0x2545F4914F6CDD1DULL;
    }
    int operator()(int n) { return n <= 0 ? 0 : (int)(next() % (u64)n); }
    double u01() { return (next() >> 11) * (1.0 / 9007199254740992.0); }
};

static int binom_small(int n, int k) {
    if (k < 0 || n < k) return 0;
    if (k == 0) return 1;
    long long r = 1;
    for (int i = 1; i <= k; i++) r = r * (n - k + i) / i;
    return (int)r;
}

template <class Fn>
static void foreach_combination(int N, int k, Fn fn) {
    if (k < 0 || k > N) return;
    if (k == 0) {
        fn(0);
        return;
    }
    u64 x = (1ULL << k) - 1;
    u64 limit = (N == 64) ? ~0ULL : (1ULL << N);
    while (x < limit) {
        fn(x);
        u64 c = x & -x;
        u64 r = x + c;
        if (c == 0) break;
        x = (((r ^ x) >> 2) / c) | r;
        if (x == 0) break;
    }
}

template <class Fn>
static void foreach_monomial(int N, int D, Fn fn) {
    for (int k = 1; k <= D; k++) foreach_combination(N, k, fn);
}

// Bitsliced F3: value 0=(0,0), 1=(1,0), 2=(0,1).
static void f3_add_bits(u64 &a1, u64 &a2, u64 b1, u64 b2) {
    u64 a0 = ~(a1 | a2);
    u64 b0 = ~(b1 | b2);
    u64 z1 = (a0 & b1) | (a1 & b0) | (a2 & b2);
    u64 z2 = (a0 & b2) | (a2 & b0) | (a1 & b1);
    a1 = z1;
    a2 = z2;
}

// ---------------------------------------------------------------------------
// Witness I/O
// ---------------------------------------------------------------------------

struct Witness {
    int N = 0, D = 0;
    vector<pair<u64, int>> q;  // mask, coeff in {1}
    vector<pair<u64, int>> f;  // mask, coeff in {1,2}
};

static void write_witness(const string &path, const Witness &w) {
    ofstream out(path);
    out << w.N << " " << w.D << "\n";
    out << "q " << w.q.size() << "\n";
    for (auto [m, c] : w.q) out << m << " " << c << "\n";
    out << "f " << w.f.size() << "\n";
    for (auto [m, c] : w.f) out << m << " " << c << "\n";
}

static bool read_witness(const string &path, Witness &w) {
    ifstream in(path);
    if (!in) return false;
    in >> w.N >> w.D;
    string tag;
    int nq = 0, nf = 0;
    in >> tag >> nq;
    w.q.resize(nq);
    for (int i = 0; i < nq; i++) in >> w.q[i].first >> w.q[i].second;
    in >> tag >> nf;
    w.f.resize(nf);
    for (int i = 0; i < nf; i++) in >> w.f[i].first >> w.f[i].second;
    return true;
}

// ---------------------------------------------------------------------------
// Evaluation helpers
// ---------------------------------------------------------------------------

static int eval_q_list(const vector<pair<u64, int>> &q, u64 x) {
    int v = 0;
    for (auto [m, c] : q)
        if ((m & x) == m) v ^= c;
    return v;
}

static int eval_f_list(const vector<pair<u64, int>> &f, u64 x) {
    int v = 0;
    for (auto [m, c] : f)
        if ((m & x) == m) {
            v += c;
            if (v >= 3) v -= 3;
        }
    return v;
}

static void zeta_f2(uint8_t *a, int N) {
    u64 L = 1ULL << N;
    for (int i = 0; i < N; i++) {
        u64 bit = 1ULL << i;
        for (u64 m = 0; m < L; m++)
            if (m & bit) a[m] ^= a[m ^ bit];
    }
}

static void zeta_f3(uint8_t *a, int N) {
    u64 L = 1ULL << N;
    for (int i = 0; i < N; i++) {
        u64 bit = 1ULL << i;
        for (u64 m = 0; m < L; m++)
            if (m & bit) {
                int t = a[m] + a[m ^ bit];
                a[m] = (uint8_t)(t >= 3 ? t - 3 : t);
            }
    }
}

static void fill_coeff_from_list(uint8_t *cq, uint8_t *cf, int N,
                                 const vector<pair<u64, int>> &q,
                                 const vector<pair<u64, int>> &f) {
    u64 L = 1ULL << N;
    memset(cq, 0, L);
    memset(cf, 0, L);
    for (auto [m, c] : q) cq[m] = (uint8_t)c;
    for (auto [m, c] : f) cf[m] = (uint8_t)c;
}

// Exhaustive bad-count for N <= 28 using zeta. Returns bad, writes first bad.
static long long exhaustive_bad_zeta(int N, const vector<pair<u64, int>> &q,
                                     const vector<pair<u64, int>> &f,
                                     u64 *first_bad = nullptr) {
    if (N > 28) return -1;
    u64 L = 1ULL << N;
    vector<uint8_t> cq(L), cf(L);
    fill_coeff_from_list(cq.data(), cf.data(), N, q, f);
    zeta_f2(cq.data(), N);
    zeta_f3(cf.data(), N);
    long long bad = 0;
    u64 fb = 0;
    for (u64 x = 1; x < L; x++) {
        if (cq[x] == 0 && cf[x] == 0) {
            if (!bad) fb = x;
            bad++;
        }
    }
    if (first_bad) *first_bad = fb;
    return bad;
}

// Bitsliced inner-subcube scan. Inner = 18 for N>28 so 2^18 lanes pack into u64s
// across 64 outer assignments at a time.
static long long exhaustive_bad_subcube(int N, int D,
                                        const vector<pair<u64, int>> &q,
                                        const vector<pair<u64, int>> &f,
                                        u64 *first_bad = nullptr) {
    int inner = N <= 18 ? N : 18;
    int outer = N - inner;
    u64 innerL = 1ULL << inner;
    u64 outerL = outer >= 63 ? 0 : (1ULL << outer);
    if (outer == 0) return exhaustive_bad_zeta(N, q, f, first_bad);

    struct Mon {
        u64 lo, hi;
        int qc, fc;
    };
    vector<Mon> mons;
    {
        unordered_map<u64, pair<int, int>> acc;
        for (auto [m, c] : q) acc[m].first ^= (c & 1);
        for (auto [m, c] : f) acc[m].second = (acc[m].second + c) % 3;
        for (auto &kv : acc) {
            u64 m = kv.first;
            int qc = kv.second.first & 1;
            int fc = kv.second.second % 3;
            if (!qc && !fc) continue;
            mons.push_back({m & (innerL - 1), m >> inner, qc, fc});
        }
    }

    long long bad = 0;
    u64 fb = 0;
    u64 nbatch = (outerL + 63) >> 6;

#pragma omp parallel
    {
        vector<u64> qbits(innerL), f1(innerL), f2(innerL);
        long long local_bad = 0;
        u64 local_fb = 0;
#pragma omp for schedule(dynamic, 1)
        for (long long b = 0; b < (long long)nbatch; b++) {
            fill(qbits.begin(), qbits.end(), 0);
            fill(f1.begin(), f1.end(), 0);
            fill(f2.begin(), f2.end(), 0);
            u64 lane_outer[64];
            int lanes = 0;
            for (int lane = 0; lane < 64; lane++) {
                u64 ou = (u64)b * 64 + (u64)lane;
                if (ou >= outerL) break;
                lane_outer[lane] = ou;
                lanes++;
            }
            for (const Mon &mn : mons) {
                u64 match = 0;
                for (int lane = 0; lane < lanes; lane++)
                    if ((mn.hi & lane_outer[lane]) == mn.hi) match |= 1ULL << lane;
                if (!match) continue;
                if (mn.qc) qbits[mn.lo] ^= match;
                if (mn.fc == 1) f3_add_bits(f1[mn.lo], f2[mn.lo], match, 0);
                else if (mn.fc == 2) f3_add_bits(f1[mn.lo], f2[mn.lo], 0, match);
            }
            for (int i = 0; i < inner; i++) {
                u64 bit = 1ULL << i;
                for (u64 m = 0; m < innerL; m++)
                    if (m & bit) {
                        qbits[m] ^= qbits[m ^ bit];
                        f3_add_bits(f1[m], f2[m], f1[m ^ bit], f2[m ^ bit]);
                    }
            }
            for (int lane = 0; lane < lanes; lane++) {
                u64 high = lane_outer[lane];
                u64 start = (high == 0) ? 1 : 0;
                u64 bit = 1ULL << lane;
                for (u64 lo = start; lo < innerL; lo++) {
                    int qv = (int)((qbits[lo] >> lane) & 1ULL);
                    int fv = ((f1[lo] >> lane) & 1ULL) ? 1 : (((f2[lo] >> lane) & 1ULL) ? 2 : 0);
                    if (qv == 0 && fv == 0) {
                        u64 x = (high << inner) | lo;
                        if (!local_bad) local_fb = x;
                        local_bad++;
                    }
                }
                (void)bit;
            }
        }
#pragma omp critical
        {
            if (local_bad && !bad) fb = local_fb;
            bad += local_bad;
        }
    }
    (void)D;
    if (first_bad) *first_bad = fb;
    return bad;
}

static long long exhaustive_bad(int N, int D, const vector<pair<u64, int>> &q,
                                const vector<pair<u64, int>> &f,
                                u64 *first_bad = nullptr) {
    if (N <= 28) return exhaustive_bad_zeta(N, q, f, first_bad);
    return exhaustive_bad_subcube(N, D, q, f, first_bad);
}

static int q_sym_d3_wt(int wt) {
    return (binom_small(wt, 1) + binom_small(wt, 2) + binom_small(wt, 3)) & 1;
}
static int f_sym_d3_wt(int wt) {
    return (2 * binom_small(wt, 2) + binom_small(wt, 3)) % 3;
}
static int q_sym_d4_wt(int wt) {
    return (binom_small(wt, 1) + binom_small(wt, 2) + binom_small(wt, 3) + binom_small(wt, 4)) & 1;
}
static int f_sym_d4_wt(int wt) {
    return (2 * binom_small(wt, 2) + binom_small(wt, 3) + binom_small(wt, 4)) % 3;
}

static long long sample_bad(int N, const vector<pair<u64, int>> &q,
                            const vector<pair<u64, int>> &f, int samples, Rng &rng,
                            vector<u64> *bad_pts = nullptr, int keep = 64) {
    long long bad = 0;
    u64 mask = (N == 64) ? ~0ULL : ((1ULL << N) - 1);

    vector<uint8_t> cq, cf;
    bool use_table = false;

    u64 apex = (N >= 1) ? (1ULL << (N - 1)) : 0;
    vector<pair<u64, int>> q_ap, f_ap, q_old, f_old;
    bool dense_ext = false;
    int Dguess = 0;
    if (N >= 27 && (int)q.size() + (int)f.size() > 2000) {
        for (auto p : q) (p.first & apex ? q_ap : q_old).push_back(p);
        for (auto p : f) (p.first & apex ? f_ap : f_old).push_back(p);
        int n3 = 0, n4 = 0;
        for (auto p : q_old) {
            int pc = popcnt64(p.first);
            if (pc == 3) n3++;
            if (pc == 4) n4++;
        }
        if (n4 > 0) Dguess = 4;
        else if (n3 > 0) Dguess = 3;
        int need = (Dguess == 4) ? binom_small(N - 1, 4) : binom_small(N - 1, 3);
        int got = (Dguess == 4) ? n4 : n3;
        dense_ext = (Dguess != 0 && got * 10 >= need * 9);
    }

    auto qv = [&](u64 x) -> int {
        if (use_table) return cq[x];
        if (dense_ext) {
            u64 low = x & (apex - 1);
            int wt = popcnt64(low);
            int v = (Dguess == 4) ? q_sym_d4_wt(wt) : q_sym_d3_wt(wt);
            if (x & apex) v ^= eval_q_list(q_ap, x);
            return v;
        }
        return eval_q_list(q, x);
    };
    auto fv = [&](u64 x) -> int {
        if (use_table) return cf[x];
        if (dense_ext) {
            u64 low = x & (apex - 1);
            int wt = popcnt64(low);
            int v = (Dguess == 4) ? f_sym_d4_wt(wt) : f_sym_d3_wt(wt);
            if (x & apex) {
                int e = eval_f_list(f_ap, x);
                v += e;
                if (v >= 3) v -= 3;
            }
            return v;
        }
        return eval_f_list(f, x);
    };

    vector<u64> xs(samples);
    // Common random numbers: a fixed stream keyed by N so candidate scores
    // are comparable. The caller's rng still chooses the stream offset 0.
    Rng score_rng(0xC0FFEEULL + (u64)N * 1000003ULL);
    for (int i = 0; i < samples; i++) xs[i] = score_rng.next() & mask;
    (void)rng;
#pragma omp parallel for reduction(+ : bad) schedule(static)
    for (int i = 0; i < samples; i++) {
        u64 x = xs[i];
        if (!x) continue;
        if (qv(x) == 0 && fv(x) == 0) {
            bad++;
            if (bad_pts && (int)bad_pts->size() < keep) {
#pragma omp critical
                if ((int)bad_pts->size() < keep) bad_pts->push_back(x);
            }
        }
    }
    // Always include low-weight points: they are structured obstructions.
    int maxw = min(N, 6);
    for (int w = 1; w <= maxw; w++) {
        // Iterate combinations via Gosper if N<=37 and C(N,w) reasonable.
        if (binom_small(N, w) > 80000) break;
        u64 x = (1ULL << w) - 1;
        u64 limit = 1ULL << N;
        while (x < limit) {
            if (qv(x) == 0 && fv(x) == 0) {
                bad++;
                if (bad_pts && (int)bad_pts->size() < keep) bad_pts->push_back(x);
            }
            u64 c = x & -x;
            u64 r = x + c;
            x = (((r ^ x) >> 2) / c) | r;
        }
    }
    return bad;
}

// ---------------------------------------------------------------------------
// Symmetric seeds
// ---------------------------------------------------------------------------

static void add_sym_layer(vector<pair<u64, int>> &out, int N, int k, int coeff) {
    if (k <= 0 || k > N) return;
    u64 x = (1ULL << k) - 1;
    u64 limit = 1ULL << N;
    while (x < limit) {
        out.push_back({x, coeff});
        u64 c = x & -x;
        u64 r = x + c;
        if (c == 0) break;
        x = (((r ^ x) >> 2) / c) | r;
    }
}

static Witness symmetric_d3(int N) {
    Witness w;
    w.N = N;
    w.D = 3;
    add_sym_layer(w.q, N, 1, 1);
    add_sym_layer(w.q, N, 2, 1);
    add_sym_layer(w.q, N, 3, 1);
    add_sym_layer(w.f, N, 2, 2);
    add_sym_layer(w.f, N, 3, 1);
    return w;
}

static Witness symmetric_d4(int N) {
    Witness w;
    w.N = N;
    w.D = 4;
    add_sym_layer(w.q, N, 1, 1);
    add_sym_layer(w.q, N, 2, 1);
    add_sym_layer(w.q, N, 3, 1);
    add_sym_layer(w.q, N, 4, 1);
    add_sym_layer(w.f, N, 2, 2);
    add_sym_layer(w.f, N, 3, 1);
    add_sym_layer(w.f, N, 4, 1);
    return w;
}

// ---------------------------------------------------------------------------
// Sparse / Newton / circulant support
// ---------------------------------------------------------------------------

static int cyclic_diam(u64 m, int N) {
    vector<int> bits;
    for (int i = 0; i < N; i++)
        if (m & (1ULL << i)) bits.push_back(i);
    if (bits.size() <= 1) return 0;
    int best = N;
    int k = (int)bits.size();
    for (int i = 0; i < k; i++) {
        int span = (bits[(i + k - 1) % k] - bits[i] + N) % N;
        best = min(best, span);
    }
    return best;
}

static bool in_cyclic_window(u64 m, int N, int window) {
    if (window <= 0 || window >= N) return true;
    for (int s = 0; s < N; s++) {
        bool inside = true;
        u64 t = m;
        while (t) {
            int b = __builtin_ctzll(t);
            int rel = (b - s + N) % N;
            if (rel >= window) {
                inside = false;
                break;
            }
            t &= t - 1;
        }
        if (inside) return true;
    }
    return false;
}

static vector<u64> enumerate_monomials(int N, int D, int diam_cap, int window) {
    vector<u64> mons;
    foreach_monomial(N, D, [&](u64 m) {
        if (diam_cap >= 0 && cyclic_diam(m, N) > diam_cap) return;
        if (window > 0 && !in_cyclic_window(m, N, window)) return;
        mons.push_back(m);
    });
    return mons;
}

static u64 rotl_n(u64 x, int N) {
    u64 hibit = (x >> (N - 1)) & 1ULL;
    u64 mask = (N == 64) ? ~0ULL : ((1ULL << N) - 1);
    return ((x << 1) & mask) | hibit;
}

static vector<u64> circulant_orbit_reps(int N, int D) {
    vector<u64> reps;
    foreach_monomial(N, D, [&](u64 m) {
        u64 x = m, best = m;
        for (int r = 0; r < N; r++) {
            if (x < best) best = x;
            x = rotl_n(x, N);
        }
        if (best == m) reps.push_back(m);
    });
    sort(reps.begin(), reps.end());
    return reps;
}

static void expand_circulant(int N, const vector<u64> &reps, const vector<int> &qc,
                             const vector<int> &fc, vector<pair<u64, int>> &q,
                             vector<pair<u64, int>> &f) {
    q.clear();
    f.clear();
    u64 limit = 1ULL << N;
    for (size_t i = 0; i < reps.size(); i++) {
        u64 x = reps[i];
        for (int r = 0; r < N; r++) {
            if (qc[i]) q.push_back({x, 1});
            if (fc[i]) f.push_back({x, fc[i]});
            x = rotl_n(x, N);
            if (x == reps[i]) break;
        }
        (void)limit;
    }
}

// ---------------------------------------------------------------------------
// F2 linear algebra for q-feasibility given F
// Columns: listed monomials. Row for point x: q(x) must equal target.
// ---------------------------------------------------------------------------

struct F2Solver {
    int cols = 0, words = 0;
    vector<vector<u64>> basis;  // rows of length words+1 (rhs in extra bits packed at end)
    vector<int> pivot_of_col;
    int rank = 0;
    int drops = 0;

    void init(int c) {
        cols = c;
        words = (c + 64) >> 6;  // last bits unused; rhs stored separately
        basis.assign(c, vector<u64>(words + 1, 0));  // words for row, 1 for rhs bit0
        pivot_of_col.assign(c, -1);
        rank = 0;
        drops = 0;
    }

    static int getbit(const vector<u64> &row, int i) {
        return (int)((row[i >> 6] >> (i & 63)) & 1ULL);
    }
    static void xor_row(vector<u64> &a, const vector<u64> &b) {
        for (size_t i = 0; i < a.size(); i++) a[i] ^= b[i];
    }

    // row bits in [0,cols), rhs in bit 0 of last word
    bool add(vector<u64> row) {
        for (int c = cols - 1; c >= 0; c--) {
            if (!getbit(row, c)) continue;
            int p = pivot_of_col[c];
            if (p < 0) {
                pivot_of_col[c] = rank;
                basis[rank] = row;
                rank++;
                return true;
            }
            xor_row(row, basis[p]);
        }
        int rhs = (int)(row[words] & 1ULL);
        if (rhs) {
            drops++;
            return false;
        }
        return true;
    }

    vector<int> solve() const {
        vector<int> x(cols, 0);
        for (int i = rank - 1; i >= 0; i--) {
            int piv = -1;
            for (int c = cols - 1; c >= 0; c--)
                if (getbit(basis[i], c)) {
                    piv = c;
                    break;
                }
            if (piv < 0) continue;
            int rhs = (int)(basis[i][words] & 1ULL);
            for (int c = piv + 1; c < cols; c++)
                if (getbit(basis[i], c)) rhs ^= x[c];
            x[piv] = rhs;
        }
        return x;
    }
};

static vector<u64> monomials_upto(int N, int D) {
    vector<u64> mons;
    foreach_monomial(N, D, [&](u64 m) { mons.push_back(m); });
    return mons;
}

static void fill_row_from_point(vector<u64> &row, int words, const vector<u64> &mons,
                                const unordered_map<u64, int> &idx, u64 x, int rhs) {
    fill(row.begin(), row.end(), 0);
    // Enumerate submasks of x with popcount <= D by iterating mons that divide x.
    // For moderate |mons| this is fine.
    for (size_t i = 0; i < mons.size(); i++) {
        if ((mons[i] & x) == mons[i]) row[i >> 6] |= 1ULL << (i & 63);
    }
    row[words] = (u64)rhs;
    (void)idx;
}

// Collect zeros of F by exhaustive scan (N<=28) or sampling (N>28).
static void collect_f_zeros(int N, const vector<pair<u64, int>> &f, vector<u64> &zeros,
                            int sample_cap, Rng &rng) {
    zeros.clear();
    if (N <= 28) {
        u64 L = 1ULL << N;
        vector<uint8_t> cf(L, 0);
        for (auto [m, c] : f) cf[m] = (uint8_t)c;
        zeta_f3(cf.data(), N);
        for (u64 x = 1; x < L; x++)
            if (cf[x] == 0) zeros.push_back(x);
        return;
    }
    // Sample zeros plus all low-weight zeros.
    u64 mask = (1ULL << N) - 1;
    int tries = sample_cap * 4;
    for (int i = 0; i < tries && (int)zeros.size() < sample_cap; i++) {
        u64 x = rng.next() & mask;
        if (x && eval_f_list(f, x) == 0) zeros.push_back(x);
    }
    int maxw = min(N, 5);
    for (int w = 1; w <= maxw; w++) {
        if (binom_small(N, w) > 100000) break;
        u64 x = (1ULL << w) - 1;
        u64 limit = 1ULL << N;
        while (x < limit) {
            if (eval_f_list(f, x) == 0) zeros.push_back(x);
            u64 c = x & -x;
            u64 r = x + c;
            x = (((r ^ x) >> 2) / c) | r;
        }
    }
    sort(zeros.begin(), zeros.end());
    zeros.erase(unique(zeros.begin(), zeros.end()), zeros.end());
}

static int q_feasibility_drops(int N, int D, const vector<pair<u64, int>> &f,
                               vector<int> *qcoeff_out, Rng &rng, int row_cap) {
    auto mons = monomials_upto(N, D);
    // For N>=32, unrestricted columns explode; caller should not use this path.
    if ((int)mons.size() > 20000) return 1 << 30;
    unordered_map<u64, int> idx;
    idx.reserve(mons.size() * 2);
    for (int i = 0; i < (int)mons.size(); i++) idx[mons[i]] = i;
    F2Solver sol;
    sol.init((int)mons.size());
    vector<u64> zeros;
    collect_f_zeros(N, f, zeros, row_cap, rng);
    int words = sol.words;
    vector<u64> row(words + 1);
    int used = 0;
    for (u64 x : zeros) {
        fill_row_from_point(row, words, mons, idx, x, 1);
        sol.add(row);
        used++;
        if (used >= row_cap && N > 26) break;
    }
    if (qcoeff_out && sol.drops == 0) *qcoeff_out = sol.solve();
    return sol.drops;
}

static void q_from_coeff(const vector<u64> &mons, const vector<int> &qc,
                         vector<pair<u64, int>> &q) {
    q.clear();
    for (size_t i = 0; i < mons.size(); i++)
        if (qc[i]) q.push_back({mons[i], 1});
}

// ---------------------------------------------------------------------------
// Coefficient maps for local search
// ---------------------------------------------------------------------------

struct SparsePoly {
    int N = 0, D = 0;
    vector<u64> support;          // allowed monomials
    vector<int> q;                // 0/1
    vector<int> f;                // 0/1/2
    unordered_map<u64, int> pos;  // mask -> index

    void set_support(int n, int d, const vector<u64> &supp) {
        N = n;
        D = d;
        support = supp;
        q.assign(supp.size(), 0);
        f.assign(supp.size(), 0);
        pos.clear();
        pos.reserve(supp.size() * 2);
        for (int i = 0; i < (int)supp.size(); i++) pos[supp[i]] = i;
    }

    void from_witness(const Witness &w, const vector<u64> &supp) {
        set_support(w.N, w.D, supp);
        for (auto [m, c] : w.q) {
            auto it = pos.find(m);
            if (it != pos.end()) q[it->second] = c & 1;
        }
        for (auto [m, c] : w.f) {
            auto it = pos.find(m);
            if (it != pos.end()) f[it->second] = c % 3;
        }
    }

    void to_lists(vector<pair<u64, int>> &ql, vector<pair<u64, int>> &fl) const {
        ql.clear();
        fl.clear();
        for (size_t i = 0; i < support.size(); i++) {
            if (q[i]) ql.push_back({support[i], 1});
            if (f[i]) fl.push_back({support[i], f[i]});
        }
    }

    Witness to_witness() const {
        Witness w;
        w.N = N;
        w.D = D;
        to_lists(w.q, w.f);
        return w;
    }
};

static long long score_sparse(const SparsePoly &sp, int samples, Rng &rng,
                              vector<u64> *bads = nullptr) {
    vector<pair<u64, int>> q, f;
    sp.to_lists(q, f);
    if (sp.N <= 20) {
        return exhaustive_bad_zeta(sp.N, q, f, nullptr);
    }
    int ns = samples > 0 ? samples : (sp.N <= 28 ? 40000 : 50000);
    return sample_bad(sp.N, q, f, ns, rng, bads, 96);
}

static void mutate_sparse(SparsePoly &sp, Rng &rng, const vector<u64> *focus) {
    int n = (int)sp.support.size();
    if (!n) return;
    int kind = rng(10);
    int i = rng(n);
    if (focus && !focus->empty() && rng(3) != 0) {
        u64 x = (*focus)[rng((int)focus->size())];
        // Prefer a monomial contained in a bad point.
        for (int t = 0; t < 12; t++) {
            int j = rng(n);
            if ((sp.support[j] & x) == sp.support[j]) {
                i = j;
                break;
            }
        }
    }
    if (kind < 4) {
        sp.q[i] ^= 1;
    } else if (kind < 8) {
        sp.f[i] = (sp.f[i] + 1 + rng(2)) % 3;
    } else {
        // Swap: move an F3 coefficient to a nearby monomial (same degree).
        int pc = popcnt64(sp.support[i]);
        int j = rng(n);
        for (int t = 0; t < 16; t++) {
            int k = rng(n);
            if (popcnt64(sp.support[k]) == pc) {
                j = k;
                break;
            }
        }
        swap(sp.f[i], sp.f[j]);
        if (rng(2)) swap(sp.q[i], sp.q[j]);
    }
}

// ---------------------------------------------------------------------------
// One-bit extension of a seed witness
// ---------------------------------------------------------------------------

static vector<u64> extension_support(int Nold, int D) {
    // New variable is bit Nold. Monomials that contain it, degree <= D.
    vector<u64> supp;
    int N = Nold + 1;
    u64 apex = 1ULL << Nold;
    u64 limit = 1ULL << Nold;
    for (u64 m = 0; m < limit; m++) {
        int pc = popcnt64(m);
        if (pc <= D - 1) supp.push_back(m | apex);
    }
    (void)N;
    return supp;
}

static SparsePoly seed_extension(const Witness &seed) {
    int Nold = seed.N;
    int D = seed.D;
    auto extra = extension_support(Nold, D);
    // Full support = old monomials + extension monomials.
    vector<u64> supp;
    for (auto [m, c] : seed.q) supp.push_back(m);
    for (auto [m, c] : seed.f) supp.push_back(m);
    for (u64 m : extra) supp.push_back(m);
    sort(supp.begin(), supp.end());
    supp.erase(unique(supp.begin(), supp.end()), supp.end());
    SparsePoly sp;
    Witness w = seed;
    w.N = Nold + 1;
    sp.from_witness(w, supp);
    // Kill the immediate apex singleton zero: the old pair vanishes at 0,
    // so the new coordinate must appear in q or F.
    auto it = sp.pos.find(1ULL << Nold);
    if (it != sp.pos.end()) {
        sp.q[it->second] = 1;
        sp.f[it->second] = 1;
    }
    return sp;
}

// Restrict mutation to extension coordinates only (old seed frozen).
static void mutate_extension(SparsePoly &sp, int Nold, Rng &rng, const vector<u64> *focus) {
    u64 apex = 1ULL << Nold;
    vector<int> idx;
    idx.reserve(sp.support.size());
    for (int i = 0; i < (int)sp.support.size(); i++)
        if (sp.support[i] & apex) idx.push_back(i);
    if (idx.empty()) return;
    int i = idx[rng((int)idx.size())];
    if (focus && !focus->empty() && rng(2)) {
        u64 x = (*focus)[rng((int)focus->size())];
        for (int t = 0; t < 16; t++) {
            int j = idx[rng((int)idx.size())];
            if ((sp.support[j] & x) == sp.support[j]) {
                i = j;
                break;
            }
        }
    }
    int kind = rng(3);
    if (kind == 0) sp.q[i] ^= 1;
    else if (kind == 1) sp.f[i] = (sp.f[i] + 1 + rng(2)) % 3;
    else {
        sp.q[i] ^= 1;
        sp.f[i] = (sp.f[i] + 1) % 3;
    }
}

// ---------------------------------------------------------------------------
// CEGAR: fix F, solve q over F2, add counterexamples
// ---------------------------------------------------------------------------

static bool cegar_q_given_f(int N, int D, const vector<pair<u64, int>> &f,
                            vector<pair<u64, int>> &q_out, Rng &rng, double tlimit,
                            int &iters, int &drops_last) {
    auto mons = (N <= 28 && D <= 3) ? monomials_upto(N, D) : vector<u64>{};
    if (mons.empty()) {
        // Circulant / extension restricted columns handled elsewhere.
        return false;
    }
    unordered_map<u64, int> idx;
    for (int i = 0; i < (int)mons.size(); i++) idx[mons[i]] = i;
    F2Solver sol;
    sol.init((int)mons.size());
    int words = sol.words;
    vector<u64> row(words + 1);
    vector<u64> zeros;
    collect_f_zeros(N, f, zeros, 6000, rng);
    for (u64 x : zeros) {
        fill_row_from_point(row, words, mons, idx, x, 1);
        sol.add(row);
    }
    drops_last = sol.drops;
    iters = 0;
    double t0 = now_sec();
    while (now_sec() - t0 < tlimit) {
        iters++;
        if (sol.drops > 0) return false;
        auto qc = sol.solve();
        q_from_coeff(mons, qc, q_out);
        // Search for a counterexample: F=0, q=0, x!=0.
        u64 cex = 0;
        bool found = false;
        if (N <= 24) {
            u64 L = 1ULL << N;
            vector<uint8_t> cq(L, 0), cf(L, 0);
            fill_coeff_from_list(cq.data(), cf.data(), N, q_out, f);
            zeta_f2(cq.data(), N);
            zeta_f3(cf.data(), N);
            for (u64 x = 1; x < L; x++)
                if (cq[x] == 0 && cf[x] == 0) {
                    cex = x;
                    found = true;
                    break;
                }
        } else {
            u64 mask = (1ULL << N) - 1;
            for (int s = 0; s < 200000; s++) {
                u64 x = rng.next() & mask;
                if (!x) continue;
                if (eval_f_list(f, x) == 0 && eval_q_list(q_out, x) == 0) {
                    cex = x;
                    found = true;
                    break;
                }
            }
            if (!found && N <= 28) {
                long long bad = exhaustive_bad_zeta(N, q_out, f, &cex);
                found = bad > 0;
            }
        }
        if (!found) {
            // Sample found nothing. If N<=28 do exact scan.
            if (N <= 28) {
                long long bad = exhaustive_bad_zeta(N, q_out, f, &cex);
                if (bad == 0) return true;
                found = true;
            } else {
                long long bad = exhaustive_bad_subcube(N, D, q_out, f, &cex);
                if (bad == 0) return true;
                found = true;
            }
        }
        fill_row_from_point(row, words, mons, idx, cex, 1);
        bool ok = sol.add(row);
        if (!ok) {
            drops_last = sol.drops;
            return false;
        }
    }
    drops_last = sol.drops;
    return false;
}

// Restricted-column CEGAR (extension or circulant supports).
static bool cegar_restricted(const SparsePoly &proto, const vector<int> &f_fixed,
                             vector<int> &q_out, Rng &rng, double tlimit, int &drops) {
    SparsePoly sp = proto;
    sp.f = f_fixed;
    int cols = (int)sp.support.size();
    F2Solver sol;
    sol.init(cols);
    int words = sol.words;
    vector<u64> row(words + 1);
    vector<pair<u64, int>> ql, fl;
    sp.to_lists(ql, fl);
    vector<u64> zeros;
    collect_f_zeros(sp.N, fl, zeros, 8000, rng);
    auto add_point = [&](u64 x) {
        fill(row.begin(), row.end(), 0);
        for (int i = 0; i < cols; i++)
            if ((sp.support[i] & x) == sp.support[i]) row[i >> 6] |= 1ULL << (i & 63);
        row[words] = 1;
        return sol.add(row);
    };
    // Cap the active set: unrestricted zero sets at N=28 can exceed 1e8.
    if ((int)zeros.size() > 12000) {
        // Keep every low-weight zero, then a stride sample of the rest.
        vector<u64> kept;
        kept.reserve(12000);
        for (u64 x : zeros) {
            if ((int)kept.size() >= 4000) break;
            if (popcnt64(x) <= 5) kept.push_back(x);
        }
        int stride = max(1, (int)zeros.size() / 8000);
        for (size_t i = 0; i < zeros.size() && (int)kept.size() < 12000; i += stride)
            kept.push_back(zeros[i]);
        sort(kept.begin(), kept.end());
        kept.erase(unique(kept.begin(), kept.end()), kept.end());
        zeros.swap(kept);
    }
    fprintf(stderr, "cegar active zeros=%zu cols=%d\n", zeros.size(), cols);
    for (u64 x : zeros) add_point(x);
    drops = sol.drops;
    double t0 = now_sec();
    int guard = 0;
    while (now_sec() - t0 < tlimit && guard++ < 400) {
        if (sol.drops) {
            drops = sol.drops;
            return false;
        }
        q_out = sol.solve();
        sp.q = q_out;
        sp.to_lists(ql, fl);
        u64 cex = 0;
        bool found = false;
        if (sp.N <= 28) {
            long long bad = exhaustive_bad_zeta(sp.N, ql, fl, &cex);
            if (bad == 0) return true;
            found = true;
        } else {
            long long sb = sample_bad(sp.N, ql, fl, 300000, rng, nullptr);
            if (sb == 0) {
                long long bad = exhaustive_bad_subcube(sp.N, sp.D, ql, fl, &cex);
                if (bad == 0) return true;
                found = true;
            } else {
                // recover one cex by sampling
                u64 mask = (1ULL << sp.N) - 1;
                for (int s = 0; s < 400000; s++) {
                    u64 x = rng.next() & mask;
                    if (x && eval_q_list(ql, x) == 0 && eval_f_list(fl, x) == 0) {
                        cex = x;
                        found = true;
                        break;
                    }
                }
            }
        }
        if (!found) break;
        if (!add_point(cex)) {
            drops = sol.drops;
            return false;
        }
    }
    drops = sol.drops;
    return false;
}

// ---------------------------------------------------------------------------
// Annealing driver
// ---------------------------------------------------------------------------

struct SearchResult {
    bool found = false;
    long long best_bad = (1LL << 62);
    Witness best;
    string note;
};

static SearchResult anneal_sparse(SparsePoly start, double seconds, Rng &rng, int samples,
                                  bool extension_only, int Nold, const string &tag) {
    SearchResult res;
    SparsePoly cur = start, best = start;
    vector<u64> focus;
    long long cur_s = score_sparse(cur, samples, rng, &focus);
    long long best_s = cur_s;
    fprintf(stderr, "[%s] initial_score=%lld support=%zu\n", tag.c_str(), (long long)cur_s,
            cur.support.size());
    double t0 = now_sec();
    int it = 0, acc = 0;
    double T = 8.0;
    while (now_sec() - t0 < seconds) {
        it++;
        SparsePoly nxt = cur;
        focus.clear();
        score_sparse(cur, max(2000, samples / 4), rng, &focus);
        if (extension_only) mutate_extension(nxt, Nold, rng, &focus);
        else mutate_sparse(nxt, rng, &focus);
        long long ns = score_sparse(nxt, samples, rng, nullptr);
        bool take = ns <= cur_s || rng.u01() < exp((double)(cur_s - ns) / max(T, 1e-6));
        if (take) {
            cur = std::move(nxt);
            cur_s = ns;
            acc++;
        }
        if (cur_s < best_s) {
            best_s = cur_s;
            best = cur;
            fprintf(stderr, "[%s] it=%d best_sample_bad=%lld t=%.2f\n", tag.c_str(), it,
                    (long long)best_s, now_sec() - t0);
        }
        if (best_s == 0) {
            auto w = best.to_witness();
            u64 fb = 0;
            long long exact = exhaustive_bad(w.N, w.D, w.q, w.f, &fb);
            fprintf(stderr, "[%s] sample 0 -> exact bad=%lld first=%llu\n", tag.c_str(),
                    exact, (unsigned long long)fb);
            if (exact == 0) {
                res.found = true;
                res.best = w;
                res.best_bad = 0;
                res.note = tag + " exact witness";
                return res;
            }
            best_s = exact;
        }
        T *= 0.99992;
        if (T < 0.15) T = 3.0;
        if ((it & 4095) == 0) T = 2.0 + 4.0 * rng.u01();
        if ((it & 1023) == 0)
            fprintf(stderr, "[%s] it=%d cur=%lld best=%lld t=%.2f\n", tag.c_str(), it,
                    (long long)cur_s, (long long)best_s, now_sec() - t0);
    }
    res.best = best.to_witness();
    res.best_bad = best_s;
    res.note = tag + " best_sample_or_exact=" + to_string(best_s) + " iters=" + to_string(it) +
               " acc=" + to_string(acc);
    // Final exact check of the best candidate.
    u64 fb = 0;
    long long exact = exhaustive_bad(res.best.N, res.best.D, res.best.q, res.best.f, &fb);
    fprintf(stderr, "[%s] final exact bad=%lld first=%llu  %s\n", tag.c_str(), exact,
            (unsigned long long)fb, res.note.c_str());
    res.best_bad = exact;
    if (exact == 0) res.found = true;
    return res;
}

static SparsePoly random_sparse_poly(int N, int D, const vector<u64> &supp, Rng &rng,
                                     int q_density_pct, int f_density_pct) {
    SparsePoly sp;
    sp.set_support(N, D, supp);
    for (size_t i = 0; i < supp.size(); i++) {
        sp.q[i] = rng(100) < q_density_pct ? 1 : 0;
        sp.f[i] = rng(100) < f_density_pct ? (1 + rng(2)) : 0;
    }
    return sp;
}

static SparsePoly circulant_poly(int N, int D, Rng &rng, int diam_cap) {
    auto reps = circulant_orbit_reps(N, D);
    vector<u64> supp;
    // Expand all orbit members with diam cap as the support; coefficients tied later
    // by using orbit reps as "support" and storing one coeff per orbit. For annealing
    // we store expanded monomials but mutate whole orbits.
    vector<int> qc(reps.size()), fc(reps.size());
    for (size_t i = 0; i < reps.size(); i++) {
        if (diam_cap >= 0 && cyclic_diam(reps[i], N) > diam_cap) {
            qc[i] = 0;
            fc[i] = 0;
        } else {
            qc[i] = rng(2);
            fc[i] = rng(3);
        }
    }
    vector<pair<u64, int>> q, f;
    expand_circulant(N, reps, qc, fc, q, f);
    auto mons = enumerate_monomials(N, D, diam_cap, 0);
    SparsePoly sp;
    Witness w;
    w.N = N;
    w.D = D;
    w.q = q;
    w.f = f;
    sp.from_witness(w, mons);
    return sp;
}

static void mutate_circulant(SparsePoly &sp, Rng &rng) {
    // Flip an entire cyclic orbit.
    int N = sp.N;
    int i = rng((int)sp.support.size());
    u64 m = sp.support[i];
    int nq = rng(2);
    int nf = rng(3);
        u64 x = m;
        for (int r = 0; r < N; r++) {
            auto it = sp.pos.find(x);
            if (it != sp.pos.end()) {
                if (nq) sp.q[it->second] ^= 1;
                else sp.f[it->second] = (sp.f[it->second] + 1 + nf) % 3;
            }
            x = rotl_n(x, N);
            if (x == m) break;
        }
}

static SearchResult anneal_circulant(int N, int D, int diam_cap, double seconds, Rng &rng,
                                     int samples) {
    SparsePoly cur = circulant_poly(N, D, rng, diam_cap);
    SparsePoly best = cur;
    long long cur_s = score_sparse(cur, samples, rng, nullptr);
    long long best_s = cur_s;
    double t0 = now_sec();
    int it = 0;
    double T = 6.0;
    string tag = "circulant_d" + to_string(D) + "_N" + to_string(N);
    while (now_sec() - t0 < seconds) {
        it++;
        SparsePoly nxt = cur;
        mutate_circulant(nxt, rng);
        if (rng(5) == 0) mutate_circulant(nxt, rng);
        long long ns = score_sparse(nxt, samples, rng, nullptr);
        if (ns <= cur_s || rng.u01() < exp((cur_s - ns) / max(T, 1e-6))) {
            cur = std::move(nxt);
            cur_s = ns;
        }
        if (cur_s < best_s) {
            best_s = cur_s;
            best = cur;
            fprintf(stderr, "[%s] it=%d best=%lld t=%.2f\n", tag.c_str(), it,
                    (long long)best_s, now_sec() - t0);
        }
        if (best_s == 0) {
            auto w = best.to_witness();
            long long exact = exhaustive_bad(N, D, w.q, w.f, nullptr);
            if (exact == 0) {
                SearchResult r;
                r.found = true;
                r.best = w;
                r.best_bad = 0;
                r.note = tag;
                return r;
            }
            best_s = exact;
        }
        T *= 0.999;
        if ((it & 127) == 0) T = 3.0;
    }
    SearchResult r;
    r.best = best.to_witness();
    r.best_bad = exhaustive_bad(N, D, r.best.q, r.best.f, nullptr);
    r.found = r.best_bad == 0;
    r.note = tag + " exact=" + to_string(r.best_bad);
    fprintf(stderr, "[%s] final exact bad=%lld\n", tag.c_str(), r.best_bad);
    return r;
}

// Repair: given current F, try CEGAR solve for q; if it fails, keep going.
static SearchResult cegar_repair_loop(SparsePoly sp, double seconds, Rng &rng,
                                      const string &tag) {
    SearchResult res;
    double t0 = now_sec();
    long long best_bad = (1LL << 62);
    Witness bestw = sp.to_witness();
    int round = 0;
    while (now_sec() - t0 < seconds) {
        round++;
        vector<int> qsol;
        int drops = 0;
        double remain = seconds - (now_sec() - t0);
        bool ok = cegar_restricted(sp, sp.f, qsol, rng, min(8.0, remain), drops);
        if (ok) {
            sp.q = qsol;
            auto w = sp.to_witness();
            long long exact = exhaustive_bad(w.N, w.D, w.q, w.f, nullptr);
            fprintf(stderr, "[%s] CEGAR success round=%d exact=%lld\n", tag.c_str(), round,
                    exact);
            if (exact == 0) {
                res.found = true;
                res.best = w;
                res.best_bad = 0;
                res.note = tag;
                return res;
            }
        } else {
            fprintf(stderr, "[%s] CEGAR fail round=%d drops=%d t=%.2f\n", tag.c_str(), round,
                    drops, now_sec() - t0);
        }
        auto w = sp.to_witness();
        long long sc = score_sparse(sp, 20000, rng, nullptr);
        if (sc < best_bad) {
            best_bad = sc;
            bestw = w;
        }
        // Mutate F to try to kill dual/drops.
        vector<u64> focus;
        score_sparse(sp, 4000, rng, &focus);
        for (int k = 0; k < 3; k++) mutate_sparse(sp, rng, &focus);
        // Also try a few F coefficient repairs on low-weight zeros of current q? skip
        (void)drops;
    }
    res.best = bestw;
    res.best_bad = exhaustive_bad(bestw.N, bestw.D, bestw.q, bestw.f, nullptr);
    res.found = res.best_bad == 0;
    res.note = tag + " cegar_best_exact=" + to_string(res.best_bad);
    return res;
}

// ---------------------------------------------------------------------------
// Self-test / calibration
// ---------------------------------------------------------------------------

static int selftest() {
    int fails = 0;
    auto check = [&](const char *name, bool cond) {
        fprintf(stderr, "selftest %s: %s\n", name, cond ? "OK" : "FAIL");
        if (!cond) fails++;
    };

    {
        Witness w = symmetric_d3(27);
        long long bad = exhaustive_bad_zeta(27, w.q, w.f, nullptr);
        check("d3_N27_sym", bad == 0);
        // list eval vs zeta on random points
        Rng rng(1);
        int mism = 0;
        for (int i = 0; i < 2000; i++) {
            u64 x = rng.next() & ((1ULL << 27) - 1);
            int wt = popcnt64(x);
            int qv = (binom_small(wt, 1) + binom_small(wt, 2) + binom_small(wt, 3)) & 1;
            int fv = (2 * binom_small(wt, 2) + binom_small(wt, 3)) % 3;
            if (eval_q_list(w.q, x) != qv || eval_f_list(w.f, x) != fv) mism++;
        }
        check("d3_eval_match", mism == 0);
    }
    {
        Witness w = symmetric_d3(28);
        u64 fb = 0;
        long long bad = exhaustive_bad_zeta(28, w.q, w.f, &fb);
        check("d3_N28_sym_fails", bad > 0);
        fprintf(stderr, "  d3 N=28 symmetric bad=%lld first=%llu wt=%d\n", bad,
                (unsigned long long)fb, popcnt64(fb));
    }
    {
        Witness w = symmetric_d4(20);
        long long bad = exhaustive_bad_zeta(20, w.q, w.f, nullptr);
        check("d4_N20_sym", bad == 0);
    }
    {
        auto q4 = [](int w) {
            return (binom_small(w, 1) + binom_small(w, 2) + binom_small(w, 3) + binom_small(w, 4)) & 1;
        };
        auto f4 = [](int w) {
            return (2 * binom_small(w, 2) + binom_small(w, 3) + binom_small(w, 4)) % 3;
        };
        int bad36 = 0, bad37 = 0;
        for (int w = 1; w <= 36; w++)
            if (q4(w) == 0 && f4(w) == 0) bad36++;
        for (int w = 1; w <= 37; w++)
            if (q4(w) == 0 && f4(w) == 0) bad37++;
        check("d4_N36_sym_weights", bad36 == 0);
        check("d4_N37_sym_weights", bad37 > 0);
        Witness w = symmetric_d4(20);
        long long bad = exhaustive_bad_subcube(20, 4, w.q, w.f, nullptr);
        check("d4_N20_subcube", bad == 0);
    }
    {
        // Tamper: flip one q coefficient of the N=27 witness, expect bad>0.
        Witness w = symmetric_d3(27);
        w.q[0].second ^= 1;
        if (w.q[0].second == 0) {
            // keep list honest: coeff 0 monomials should not stay; evaluation treats 0 as absent
        }
        long long bad = exhaustive_bad_zeta(27, w.q, w.f, nullptr);
        check("tamper_d3_N27", bad > 0);
    }
    return fails ? 1 : 0;
}

static void usage() {
    fprintf(stderr,
            "usage:\n"
            "  engine selftest\n"
            "  engine search D N MODE SECONDS SEED [OUT]\n"
            "MODE = extend|circulant|newton|sparse|cegar|anneal\n");
}

int main(int argc, char **argv) {
    if (argc >= 2 && string(argv[1]) == "selftest") return selftest();
    if (argc < 7 || string(argv[1]) != "search") {
        usage();
        return 2;
    }
    int D = atoi(argv[2]);
    int N = atoi(argv[3]);
    string mode = argv[4];
    double seconds = atof(argv[5]);
    u64 seed = strtoull(argv[6], nullptr, 10);
    string out = argc >= 8 ? argv[7] : string("best_candidate.txt");
    Rng rng(seed);
    SearchResult res;

    fprintf(stderr, "search D=%d N=%d mode=%s seconds=%.1f seed=%llu\n", D, N, mode.c_str(),
            seconds, (unsigned long long)seed);

    if (mode == "extend") {
        Witness seedw = (D == 3) ? symmetric_d3(N - 1) : symmetric_d4(N - 1);
        SparsePoly sp = seed_extension(seedw);
        res = anneal_sparse(sp, seconds, rng, N <= 28 ? 40000 : 50000, true, N - 1, "extend");
        if (!res.found) {
            // CEGAR repair on the extension support, remaining time small slice already used.
        }
    } else if (mode == "circulant") {
        int diam = (D == 3) ? 8 : 7;
        res = anneal_circulant(N, D, diam, seconds, rng, N <= 20 ? 0 : 80000);
    } else if (mode == "newton") {
        int window = (D == 3) ? 7 : 6;
        auto supp = enumerate_monomials(N, D, -1, window);
        fprintf(stderr, "newton window=%d support=%zu\n", window, supp.size());
        SparsePoly sp = random_sparse_poly(N, D, supp, rng, 35, 40);
        // Also inject linear terms so every coordinate appears.
        for (int i = 0; i < N; i++) {
            auto it = sp.pos.find(1ULL << i);
            if (it != sp.pos.end() && rng(2)) sp.f[it->second] = 1 + rng(2);
        }
        res = anneal_sparse(sp, seconds, rng, N <= 20 ? 0 : 80000, false, 0, "newton");
    } else if (mode == "sparse") {
        auto supp = enumerate_monomials(N, D, D + 3, 0);
        // If diam filter too harsh, fall back to random subset of all monomials.
        if (supp.size() < 8) supp = enumerate_monomials(N, D, -1, 0);
        // Subsample support to keep |Z| evaluation cheap at N=37.
        if ((int)supp.size() > 4000) {
            shuffle(supp.begin(), supp.end(), std::mt19937_64(seed));
            supp.resize(4000);
            for (int i = 0; i < N; i++) supp.push_back(1ULL << i);
            sort(supp.begin(), supp.end());
            supp.erase(unique(supp.begin(), supp.end()), supp.end());
        }
        fprintf(stderr, "sparse support=%zu\n", supp.size());
        SparsePoly bestsp;
        long long bests = (1LL << 62);
        double t0 = now_sec();
        int restarts = 0;
        while (now_sec() - t0 < seconds) {
            restarts++;
            SparsePoly sp = random_sparse_poly(N, D, supp, rng, 25, 30);
            for (int i = 0; i < N; i++) {
                auto it = sp.pos.find(1ULL << i);
                if (it != sp.pos.end()) {
                    sp.q[it->second] = 1;
                    if (!sp.f[it->second]) sp.f[it->second] = 1;
                }
            }
            double slice = min(12.0, seconds - (now_sec() - t0));
            if (slice < 0.5) break;
            auto r = anneal_sparse(sp, slice, rng, N <= 20 ? 0 : 60000, false, 0, "sparse");
            if (r.found) {
                res = r;
                break;
            }
            if (r.best_bad < bests) {
                bests = r.best_bad;
                res = r;
            }
        }
        if (!res.found) res.note += " restarts=" + to_string(restarts);
    } else if (mode == "cegar") {
        Witness seedw = (D == 3) ? symmetric_d3(N - 1) : symmetric_d4(N - 1);
        SparsePoly sp = seed_extension(seedw);
        // Randomize extension F a bit, keep q seed.
        u64 apex = 1ULL << (N - 1);
        for (size_t i = 0; i < sp.support.size(); i++)
            if (sp.support[i] & apex) sp.f[i] = rng(3);
        res = cegar_repair_loop(sp, seconds, rng, "cegar_extend");
        if (!res.found) {
            // Also try unrestricted CEGAR from a sparse F at small N.
            if (N <= 26 && D <= 3) {
                auto mons = monomials_upto(N, D);
                SparsePoly rnd = random_sparse_poly(N, D, mons, rng, 40, 40);
                vector<pair<u64, int>> ql, fl;
                rnd.to_lists(ql, fl);
                int iters = 0, drops = 0;
                bool ok = cegar_q_given_f(N, D, fl, ql, rng, min(20.0, seconds), iters, drops);
                fprintf(stderr, "unrestricted cegar ok=%d drops=%d iters=%d\n", (int)ok, drops,
                        iters);
                if (ok) {
                    res.found = true;
                    res.best.N = N;
                    res.best.D = D;
                    res.best.q = ql;
                    res.best.f = fl;
                    res.best_bad = 0;
                }
            }
        }
    } else if (mode == "anneal") {
        // Mixed: start from extension seed, allow full sparse mutations on a Newton window.
        Witness seedw = (D == 3) ? symmetric_d3(N - 1) : symmetric_d4(N - 1);
        SparsePoly sp = seed_extension(seedw);
        res = anneal_sparse(sp, seconds * 0.55, rng, N <= 28 ? 40000 : 50000, true, N - 1,
                            "anneal_extend");
        if (!res.found) {
            int window = (D == 3) ? 8 : 6;
            auto supp = enumerate_monomials(N, D, -1, window);
            SparsePoly nw = random_sparse_poly(N, D, supp, rng, 40, 45);
            auto r2 = anneal_sparse(nw, seconds * 0.45, rng, N <= 20 ? 0 : 80000, false, 0,
                                    "anneal_newton");
            if (r2.found || r2.best_bad < res.best_bad) res = r2;
        }
    } else {
        usage();
        return 2;
    }

    write_witness(out, res.best.q.empty() && res.best.f.empty() ? Witness{N, D, {}, {}} : res.best);
    cout << (res.found ? "FOUND" : "NOT_FOUND") << " bad=" << res.best_bad << " " << res.note
         << " out=" << out << "\n";
    return res.found ? 0 : 1;
}
