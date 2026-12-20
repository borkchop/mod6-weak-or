// Fast exact B_3(q) over F_3 for binary q on N <= 20 bits.
//
// B_3(q) is the least K such that 1 lies in the F_3-column space of A_{K+3}(q):
//   rows U with |U| >= K+3,
//   columns nonempty T with 3 | |T| and q(T) = 1,
//   entry [T subset U].
//
// Solver uses the equivalent low-weight system:
//   f(U) = 1 for |U| >= K+3, free on |U| < K+3,
//   mu(f) vanishes off the column set.
//
// Build:
//   g++ -O3 -march=native -std=c++17 -o /tmp/b3_solver experiments/b3_cegar/b3_solver.cpp

#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iostream>
#include <random>
#include <string>
#include <vector>

using namespace std;

static int N = 0, L = 0;
static vector<uint8_t> WT;
static chrono::steady_clock::time_point DEADLINE;
static bool USE_DEADLINE = false;

static inline bool timed_out() {
    return USE_DEADLINE && chrono::steady_clock::now() >= DEADLINE;
}
static inline int popcnt(uint32_t x) { return __builtin_popcount(x); }
static inline int mod3(int x) {
    x %= 3;
    if (x < 0) x += 3;
    return x;
}

struct Block { uint64_t one, two; };

static inline int cell_get(const Block *a, int i) {
    const Block &b = a[i >> 6];
    return (int)((b.one >> (i & 63)) & 1u) + 2 * (int)((b.two >> (i & 63)) & 1u);
}
static inline void cell_set(Block *a, int i, int v) {
    uint64_t bit = 1ULL << (i & 63);
    Block &b = a[i >> 6];
    b.one &= ~bit;
    b.two &= ~bit;
    if (v == 1) b.one |= bit;
    else if (v == 2) b.two |= bit;
}
static inline int first_nz(const Block *a, int ncells) {
    int nb = (ncells + 63) >> 6;
    for (int j = 0; j < nb; ++j) {
        uint64_t m = a[j].one | a[j].two;
        if (!m) continue;
        int i = (j << 6) + __builtin_ctzll(m);
        if (i < ncells) return i;
    }
    return -1;
}

template <bool flip>
static void elim_blocks(Block *__restrict a, const Block *__restrict b, int nb) {
    for (int j = 0; j < nb; ++j) {
        uint64_t p = a[j].one, m = a[j].two;
        uint64_t s = flip ? b[j].one : b[j].two;
        uint64_t t = flip ? b[j].two : b[j].one;
        uint64_t z = ~(p | m), w = ~(s | t);
        a[j].one = (p & w) | (m & t) | (z & s);
        a[j].two = (m & w) | (p & s) | (z & t);
    }
}

static void mobius_down_f3(vector<uint8_t> &a) {
    for (int i = 0; i < N; ++i) {
        int bit = 1 << i;
        for (int m = 0; m < L; ++m) if (m & bit) {
            int t = (int)a[m] - (int)a[m ^ bit];
            a[m] = (uint8_t)mod3(t);
        }
    }
}
static void zeta_down_f3(vector<uint8_t> &a) {
    for (int i = 0; i < N; ++i) {
        int bit = 1 << i;
        for (int m = 0; m < L; ++m) if (m & bit) {
            int t = (int)a[m] + (int)a[m ^ bit];
            if (t >= 3) t -= 3;
            a[m] = (uint8_t)t;
        }
    }
}
static void zeta_up_f3(vector<uint8_t> &a) {
    for (int i = 0; i < N; ++i) {
        int bit = 1 << i;
        for (int m = 0; m < L; ++m) if ((m & bit) == 0) {
            int t = (int)a[m] + (int)a[m | bit];
            if (t >= 3) t -= 3;
            a[m] = (uint8_t)t;
        }
    }
}

static inline bool is_column(const vector<uint8_t> &q, int t) {
    return t != 0 && (WT[t] % 3) == 0 && q[t] == 1;
}

// Enumerate subsets of s with weight < M. Calls fn(t).
template <class Fn>
static void foreach_low_subset(int s, int M, Fn fn) {
    int bits[20], nb = 0;
    for (int i = 0; i < N; ++i) if (s & (1 << i)) bits[nb++] = i;
    int maxw = min(M - 1, nb);
    fn(0);
    // iterative combination
    vector<int> idx(maxw);
    for (int w = 1; w <= maxw; ++w) {
        for (int i = 0; i < w; ++i) idx[i] = i;
        while (true) {
            int t = 0;
            for (int i = 0; i < w; ++i) t |= 1 << bits[idx[i]];
            fn(t);
            int p = w - 1;
            while (p >= 0 && idx[p] == nb - w + p) --p;
            if (p < 0) break;
            ++idx[p];
            for (int i = p + 1; i < w; ++i) idx[i] = idx[i - 1] + 1;
        }
    }
}

struct PrimalGE {
    int nvars = 0, ncells = 0, nblocks = 0, rank = 0;
    bool contradiction = false;
    vector<vector<Block>> basis;
    vector<int> piv;
};

static void primal_insert(PrimalGE &S, vector<Block> &row) {
    if (S.contradiction) return;
    for (int r = 0; r < S.rank; ++r) {
        int pc = S.piv[r];
        int factor = cell_get(row.data(), pc);
        if (!factor) continue;
        if (factor == 1) elim_blocks<false>(row.data(), S.basis[r].data(), S.nblocks);
        else elim_blocks<true>(row.data(), S.basis[r].data(), S.nblocks);
    }
    int pc = first_nz(row.data(), S.nvars);
    if (pc < 0) {
        if (cell_get(row.data(), S.nvars)) S.contradiction = true;
        return;
    }
    if (cell_get(row.data(), pc) == 2) {
        for (int i = pc; i <= S.nvars; ++i) {
            int v = cell_get(row.data(), i);
            if (v) cell_set(row.data(), i, 3 - v);
        }
    }
    for (int r = 0; r < S.rank; ++r) {
        int factor = cell_get(S.basis[r].data(), pc);
        if (!factor) continue;
        if (factor == 1) elim_blocks<false>(S.basis[r].data(), row.data(), S.nblocks);
        else elim_blocks<true>(S.basis[r].data(), row.data(), S.nblocks);
    }
    S.piv.push_back(pc);
    S.basis.push_back(row);
    S.rank++;
}

struct LevelResult {
    bool solvable = false;
    bool timeout = false;
    int K = -1, M = -1, nvars = 0, rank = 0, constraints = 0;
    double seconds = 0;
    vector<uint8_t> v_full;
};

static LevelResult solve_level(const vector<uint8_t> &q, int K, bool want_witness) {
    auto t0 = chrono::steady_clock::now();
    LevelResult R;
    R.K = K;
    int M = K + 3;
    R.M = M;
    if (K < 0) {
        // M = K+3 still used by callers only for K>=0. Guard.
    }
    if (M > N) {
        R.solvable = true;
        if (want_witness) R.v_full.assign(L, 0);
        return R;
    }
    if (M < 0) {
        R.solvable = false;
        return R;
    }

    vector<int> low_index(L, -1), low_masks;
    for (int u = 0; u < L; ++u) if ((int)WT[u] < M) {
        low_index[u] = (int)low_masks.size();
        low_masks.push_back(u);
    }
    int nvars = (int)low_masks.size();
    R.nvars = nvars;

    vector<uint8_t> fhigh(L, 0);
    for (int u = 0; u < L; ++u) if ((int)WT[u] >= M) fhigh[u] = 1;
    vector<uint8_t> mu_high = fhigh;
    mobius_down_f3(mu_high);

    PrimalGE S;
    S.nvars = nvars;
    S.ncells = nvars + 1;
    S.nblocks = (S.ncells + 63) >> 6;
    vector<Block> row(S.nblocks);

    vector<int> order(L);
    for (int i = 0; i < L; ++i) order[i] = i;
    sort(order.begin(), order.end(), [](int a, int b) {
        if (WT[a] != WT[b]) return WT[a] < WT[b];
        return a < b;
    });

    int inserted = 0;
    for (int s : order) {
        if (timed_out()) { R.timeout = true; break; }
        if (is_column(q, s)) continue;
        fill(row.begin(), row.end(), Block{0, 0});
        foreach_low_subset(s, M, [&](int t) {
            int sign = (((int)WT[s] - (int)WT[t]) & 1) ? 2 : 1;
            cell_set(row.data(), low_index[t], sign);
        });
        cell_set(row.data(), nvars, mod3(-(int)mu_high[s]));
        primal_insert(S, row);
        inserted++;
        if (S.contradiction) break;
    }
    R.constraints = inserted;
    R.rank = S.rank;
    if (R.timeout) {
        R.seconds = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
        return R;
    }
    R.solvable = !S.contradiction;

    if (R.solvable && want_witness) {
        vector<uint8_t> f(L, 0), sol(nvars, 0);
        for (int u = 0; u < L; ++u) if ((int)WT[u] >= M) f[u] = 1;
        for (int r = 0; r < S.rank; ++r) sol[S.piv[r]] = (uint8_t)cell_get(S.basis[r].data(), nvars);
        for (int i = 0; i < nvars; ++i) f[low_masks[i]] = sol[i];
        vector<uint8_t> v = f;
        mobius_down_f3(v);
        for (int t = 0; t < L; ++t) if (!is_column(q, t) && v[t]) R.solvable = false;
        // Also require zeta(v) = 1 on high rows.
        vector<uint8_t> chk = v;
        zeta_down_f3(chk);
        for (int u = 0; u < L && R.solvable; ++u) if ((int)WT[u] >= M && chk[u] != 1) R.solvable = false;
        R.v_full.swap(v);
    }
    R.seconds = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    return R;
}

static int compute_B3(const vector<uint8_t> &q, int kmax, bool verbose, bool *timeout = nullptr) {
    if (kmax < 0) kmax = max(0, N - 2);
    for (int K = 0; K <= kmax; ++K) {
        LevelResult R = solve_level(q, K, false);
        if (verbose) {
            fprintf(stderr, "  K=%d M=%d nvars=%d rank=%d cons=%d solvable=%d time=%.4fs\n",
                    K, R.M, R.nvars, R.rank, R.constraints, (int)R.solvable, R.seconds);
        }
        if (R.timeout) { if (timeout) *timeout = true; return -2; }
        if (R.solvable) return K;
    }
    return -1;
}

static void build_constraint_row(int s, int M, const vector<int> &low_index,
                               const vector<uint8_t> &mu_high, vector<uint8_t> &row) {
    int nvars = (int)low_index.size() ? 0 : 0;
    (void)nvars;
    // low_index is length L; nvars inferred by caller via row size.
    fill(row.begin(), row.end(), 0);
    int n = (int)row.size() - 1;
    foreach_low_subset(s, M, [&](int t) {
        int sign = ((((int)WT[s] - (int)WT[t]) & 1) ? 2 : 1);
        row[low_index[t]] = (uint8_t)sign;
    });
    row[n] = (uint8_t)mod3(-(int)mu_high[s]);
}

// Dual obstruction w for an unsatisfiable level K (matrix A_{K+3}).
// Uses the contradictory primal dependence, then converts it to w.
static bool extract_dual(const vector<uint8_t> &q, int K, vector<uint8_t> &w_full, string &err) {
    w_full.assign(L, 0);
    int M = K + 3;
    if (M > N || M < 1) { err = "bad dual level"; return false; }

    vector<int> low_index(L, -1), low_masks;
    for (int u = 0; u < L; ++u) if ((int)WT[u] < M) {
        low_index[u] = (int)low_masks.size();
        low_masks.push_back(u);
    }
    int nvars = (int)low_masks.size();

    vector<uint8_t> fhigh(L, 0);
    for (int u = 0; u < L; ++u) if ((int)WT[u] >= M) fhigh[u] = 1;
    vector<uint8_t> mu_high = fhigh;
    mobius_down_f3(mu_high);

    vector<int> order(L);
    for (int i = 0; i < L; ++i) order[i] = i;
    sort(order.begin(), order.end(), [](int a, int b) {
        if (WT[a] != WT[b]) return WT[a] < WT[b];
        return a < b;
    });

    PrimalGE S;
    S.nvars = nvars;
    S.ncells = nvars + 1;
    S.nblocks = (S.ncells + 63) >> 6;
    vector<Block> prow(S.nblocks);
    vector<int> pivot_s;
    int contra_s = -1;

    for (int s : order) {
        if (timed_out()) { err = "timeout"; return false; }
        if (is_column(q, s)) continue;
        fill(prow.begin(), prow.end(), Block{0, 0});
        foreach_low_subset(s, M, [&](int t) {
            int sign = ((((int)WT[s] - (int)WT[t]) & 1) ? 2 : 1);
            cell_set(prow.data(), low_index[t], sign);
        });
        cell_set(prow.data(), nvars, mod3(-(int)mu_high[s]));
        int rank_before = S.rank;
        bool was_contra = S.contradiction;
        primal_insert(S, prow);
        if (!was_contra && S.contradiction) { contra_s = s; break; }
        if (S.rank > rank_before) pivot_s.push_back(s);
    }
    if (contra_s < 0) { err = "level is solvable, no dual"; return false; }

    // Dependent set: pivot constraints plus the contradictory constraint.
    vector<int> dep = pivot_s;
    dep.push_back(contra_s);
    int R = (int)dep.size();
    vector<vector<uint8_t>> rows(R, vector<uint8_t>(nvars + 1));
    for (int i = 0; i < R; ++i) build_constraint_row(dep[i], M, low_index, mu_high, rows[i]);

    // Left dependence via elimination that tracks combinations.
    vector<vector<uint8_t>> coef = rows;
    vector<vector<uint8_t>> comb(R, vector<uint8_t>(R, 0));
    for (int i = 0; i < R; ++i) comb[i][i] = 1;
    vector<int> pivcol(nvars, -1);
    int rank = 0;
    vector<uint8_t> lambda;
    bool found = false;
    for (int i = 0; i < R; ++i) {
        // reduce row i against previous pivots
        for (int c = 0; c < nvars; ++c) if (pivcol[c] >= 0 && coef[i][c]) {
            int pr = pivcol[c];
            int factor = coef[i][c]; // pivot rows are normalized to lead 1
            for (int j = 0; j <= nvars; ++j)
                coef[i][j] = (uint8_t)mod3((int)coef[i][j] - factor * (int)coef[pr][j]);
            for (int j = 0; j < R; ++j)
                comb[i][j] = (uint8_t)mod3((int)comb[i][j] - factor * (int)comb[pr][j]);
        }
        int pc = -1;
        for (int c = 0; c < nvars; ++c) if (coef[i][c]) { pc = c; break; }
        if (pc < 0) {
            if (coef[i][nvars]) {
                lambda = comb[i];
                found = true;
                break;
            }
            continue;
        }
        if (coef[i][pc] == 2) {
            for (int j = 0; j <= nvars; ++j) if (coef[i][j]) coef[i][j] = (uint8_t)(3 - coef[i][j]);
            for (int j = 0; j < R; ++j) if (comb[i][j]) comb[i][j] = (uint8_t)(3 - comb[i][j]);
        }
        pivcol[pc] = i;
        rank++;
    }
    (void)rank;
    if (!found) { err = "dependent set produced no rhs contradiction"; return false; }

    vector<uint8_t> lam_full(L, 0);
    for (int i = 0; i < R; ++i) if (lambda[i]) lam_full[dep[i]] = lambda[i];

    // alpha(t) = sum_{s supset t} lambda_s * (-1)^{|s|-|t|}
    vector<uint8_t> alpha = lam_full;
    for (int i = 0; i < N; ++i) {
        int bit = 1 << i;
        for (int t = 0; t < L; ++t) if ((t & bit) == 0) {
            alpha[t] = (uint8_t)mod3((int)alpha[t] - (int)alpha[t | bit]);
        }
    }

    auto check_w = [&](vector<uint8_t> &w) -> bool {
        for (int u = 0; u < L; ++u) if ((int)WT[u] < M) w[u] = 0;
        int sum = 0;
        for (int u = 0; u < L; ++u) sum += w[u];
        if (mod3(sum) == 0) return false;
        vector<uint8_t> up = w;
        zeta_up_f3(up);
        for (int t = 1; t < L; ++t) if (is_column(q, t) && up[t]) return false;
        return true;
    };

    vector<uint8_t> w(L, 0);
    for (int u = 0; u < L; ++u) if ((int)WT[u] >= M) w[u] = alpha[u];
    if (check_w(w)) { w_full.swap(w); return true; }
    for (int u = 0; u < L; ++u) if ((int)WT[u] >= M) w[u] = (uint8_t)mod3(2 * alpha[u]);
    if (check_w(w)) { w_full.swap(w); return true; }

    err = "converted dual failed the A^T w check";
    w_full.swap(w);
    return false;
}

static void init_n(int n) {
    N = n;
    L = 1 << n;
    WT.resize(L);
    for (int x = 0; x < L; ++x) WT[x] = (uint8_t)popcnt((uint32_t)x);
}

static void q_e123(vector<uint8_t> &q) {
    q.assign(L, 0);
    for (int x = 0; x < L; ++x) q[x] = ((int)WT[x] % 4) == 0 ? 0 : 1;
}

static void q_weight_mod(int modulus, vector<uint8_t> &q) {
    q.assign(L, 0);
    for (int x = 0; x < L; ++x) q[x] = ((int)WT[x] % modulus) == 0 ? 0 : 1;
}

static void q_subcube(int codim, vector<uint8_t> &q) {
    q.assign(L, 1);
    int mask = (1 << codim) - 1;
    for (int x = 0; x < L; ++x) if ((x & mask) == 0) q[x] = 0;
}

static void q_disjoint_monomials(int blocks, vector<uint8_t> &q) {
    q.assign(L, 0);
    int bs = max(1, N / blocks);
    for (int x = 1; x < L; ++x) {
        int s = 0;
        for (int b = 0; b < blocks; ++b) {
            int prod = 1;
            for (int i = 0; i < 3; ++i) {
                int bit = b * bs + i;
                if (bit >= N) { prod = 0; break; }
                prod &= (x >> bit) & 1;
            }
            s ^= prod;
        }
        q[x] = (uint8_t)s;
    }
}

static void collect_cubic_mons(vector<uint32_t> &mons) {
    mons.clear();
    for (int i = 0; i < N; ++i) mons.push_back(1u << i);
    for (int i = 0; i < N; ++i) for (int j = i + 1; j < N; ++j)
        mons.push_back((1u << i) | (1u << j));
    for (int i = 0; i < N; ++i) for (int j = i + 1; j < N; ++j) for (int k = j + 1; k < N; ++k)
        mons.push_back((1u << i) | (1u << j) | (1u << k));
}

static void anf_eval(const vector<uint32_t> &mons, const vector<uint8_t> &coef, vector<uint8_t> &q) {
    q.assign(L, 0);
    for (size_t i = 0; i < mons.size(); ++i) if (coef[i]) {
        uint32_t m = mons[i];
        for (int x = (int)m; x < L; ++x) if (((uint32_t)x & m) == m) q[x] ^= 1;
    }
    q[0] = 0;
}

static void flip_monomial(vector<uint8_t> &q, uint32_t m) {
    for (int x = (int)m; x < L; ++x) if (((uint32_t)x & m) == m) q[x] ^= 1;
    q[0] = 0;
}

static void q_from_bits(const string &bits, vector<uint8_t> &q) {
    q.assign(L, 0);
    for (int i = 0; i < L; ++i) q[i] = bits[i] == '1';
    q[0] = 0;
}

static string bits_of(const vector<uint8_t> &q) {
    string s(L, '0');
    for (int i = 0; i < L; ++i) s[i] = q[i] ? '1' : '0';
    return s;
}

static void write_q(const string &path, const vector<uint8_t> &q) {
    ofstream out(path);
    out << N << "\n" << bits_of(q) << "\n";
}
static void write_sparse(const string &path, const vector<uint8_t> &a, const char *tag) {
    ofstream out(path);
    int cnt = 0;
    for (uint8_t v : a) if (v) cnt++;
    out << tag << " " << N << " " << cnt << "\n";
    for (int i = 0; i < (int)a.size(); ++i) if (a[i]) out << i << " " << int(a[i]) << "\n";
}

static int zeros_of(const vector<uint8_t> &q) {
    int z = 0;
    for (uint8_t v : q) z += (v == 0);
    return z;
}
static int anf_degree_at_most_check_placeholder() { return 0; }

// Recover ANF degree by Moebius over F2.
static int anf_degree(const vector<uint8_t> &q) {
    vector<uint8_t> a = q;
    for (int i = 0; i < N; ++i) {
        int bit = 1 << i;
        for (int m = 0; m < L; ++m) if (m & bit) a[m] ^= a[m ^ bit];
    }
    int d = 0;
    for (int m = 1; m < L; ++m) if (a[m]) d = max(d, (int)WT[m]);
    return d;
}

static void random_cubic(mt19937 &rng, vector<uint8_t> &q, vector<uint32_t> *mons_out = nullptr, vector<uint8_t> *coef_out = nullptr) {
    vector<uint32_t> mons;
    collect_cubic_mons(mons);
    vector<uint8_t> coef(mons.size());
    for (auto &c : coef) c = (uint8_t)(rng() & 1u);
    // force at least one cubic monomial so the family is not accidentally quadratic
    bool any = false;
    for (size_t i = 0; i < mons.size(); ++i) if (popcnt(mons[i]) == 3 && coef[i]) any = true;
    if (!any) {
        for (size_t i = 0; i < mons.size(); ++i) if (popcnt(mons[i]) == 3) { coef[i] = 1; break; }
    }
    anf_eval(mons, coef, q);
    if (mons_out) *mons_out = mons;
    if (coef_out) *coef_out = coef;
}

static void e123_anf(vector<uint32_t> &mons, vector<uint8_t> &coef) {
    collect_cubic_mons(mons);
    coef.assign(mons.size(), 0);
    // e1+e2+e3 over F2 is exactly all monomials of degree 1,2,3.
    for (size_t i = 0; i < mons.size(); ++i) coef[i] = 1;
}

static int score_flip_against_dual(const vector<uint8_t> &q, uint32_t mon, const vector<uint8_t> &upw) {
    // A flip adds column T when q(T) goes 0 -> 1 and 3||T|. Dual breaks if upw[T] != 0.
    int score = 0;
    for (int x = (int)mon; x < L; ++x) if (((uint32_t)x & mon) == mon) {
        if ((WT[x] % 3) == 0 && x != 0 && q[x] == 0 && upw[x]) score += 1 + (upw[x] == 2);
    }
    return score;
}

struct SearchBest {
    int B = 1e9;
    vector<uint8_t> q;
    string family;
};

static void consider(SearchBest &best, const vector<uint8_t> &q, const string &family, int kmax_hint) {
    if (timed_out()) return;
    if (anf_degree(q) > 3) return;
    bool to = false;
    int B = -1;
    if (best.B < 1e8) {
        // Fast reject: cannot beat the incumbent unless level best.B-1 is solvable.
        LevelResult probe = solve_level(q, best.B - 1, false);
        if (probe.timeout) return;
        if (!probe.solvable) return;
        B = compute_B3(q, best.B - 1, false, &to);
    } else {
        B = compute_B3(q, kmax_hint, false, &to);
    }
    if (to || B < 0) return;
    if (B < best.B) {
        best.B = B;
        best.q = q;
        best.family = family;
        printf("NEWBEST N=%d B3=%d family=%s zeros=%d deg=%d\n", N, B, family.c_str(), zeros_of(q), anf_degree(q));
        fflush(stdout);
    }
}

static void run_structured(SearchBest &best) {
    vector<uint8_t> q;
    q_e123(q); consider(best, q, "e123", N);
    q_weight_mod(4, q); consider(best, q, "wt_mod4", N);
    q_subcube(3, q); consider(best, q, "subcube3", N);
    q_subcube(2, q); consider(best, q, "subcube2_quadratic", N);
    for (int b = 2; b <= 5; ++b) {
        q_disjoint_monomials(b, q);
        consider(best, q, "disjoint_monomials_" + to_string(b), N);
    }

    // low polar rank: cubic function of r linear forms, r=3..6
    // Use random linear forms and a random cubic on the image, sampled by evaluating forms.
    mt19937 rng(20261220u + N);
    for (int r = 3; r <= min(6, N); ++r) {
        for (int rep = 0; rep < 4 && !timed_out(); ++rep) {
            vector<uint32_t> forms(r);
            for (int i = 0; i < r; ++i) forms[i] = rng() & (L - 1);
            // random cubic truth table on r bits, zero at 0
            int lr = 1 << r;
            vector<uint8_t> tab(lr);
            tab[0] = 0;
            // random ANF degree <=3 on r bits
            vector<uint8_t> ac(lr, 0);
            for (int m = 1; m < lr; ++m) if (popcnt(m) <= 3) ac[m] = rng() & 1u;
            for (int y = 0; y < lr; ++y) {
                int v = 0;
                for (int m = 1; m < lr; ++m) if (ac[m] && (y & m) == m) v ^= 1;
                tab[y] = (uint8_t)v;
            }
            q.assign(L, 0);
            for (int x = 0; x < L; ++x) {
                int y = 0;
                for (int i = 0; i < r; ++i) if (popcnt((uint32_t)x & forms[i]) & 1) y |= 1 << i;
                q[x] = tab[y];
            }
            q[0] = 0;
            if (anf_degree(q) <= 3) consider(best, q, "lowrank_r" + to_string(r), N);
        }
    }

    // block-symmetric: two blocks, symmetric cubic on each plus a crossing monomial
    if (N >= 8) {
        int mid = N / 2;
        q.assign(L, 0);
        for (int x = 0; x < L; ++x) {
            int w1 = popcnt((uint32_t)x & ((1u << mid) - 1u));
            int w2 = popcnt((uint32_t)x >> mid);
            int v = 0;
            v ^= (w1 % 4) != 0;
            v ^= (w2 % 4) != 0;
            q[x] = (uint8_t)v;
        }
        consider(best, q, "blocksym_e123_xor", N);
        for (int x = 0; x < L; ++x) {
            int w1 = popcnt((uint32_t)x & ((1u << mid) - 1u));
            int w2 = popcnt((uint32_t)x >> mid);
            q[x] = (uint8_t)(((w1 + w2) % 4) != 0);
        }
        consider(best, q, "blocksym_weight", N);
    }

    // quadratic + sparse cubic perturbations, including bent-like quadratic (symplectic)
    // quadratic: sum_{i=0}^{N/2-1} x_{2i} x_{2i+1}
    q.assign(L, 0);
    for (int x = 0; x < L; ++x) {
        int v = 0;
        for (int i = 0; i + 1 < N; i += 2) v ^= ((x >> i) & 1) & ((x >> (i + 1)) & 1);
        q[x] = (uint8_t)v;
    }
    consider(best, q, "bent_quadratic_pairs", N);
    vector<uint32_t> mons; collect_cubic_mons(mons);
    vector<uint32_t> cubs;
    for (auto m : mons) if (popcnt(m) == 3) cubs.push_back(m);
    for (int sparse = 1; sparse <= 6 && !timed_out(); ++sparse) {
        vector<uint8_t> qq = q;
        for (int t = 0; t < sparse; ++t) flip_monomial(qq, cubs[(rng() % cubs.size())]);
        consider(best, qq, "quad_plus_" + to_string(sparse) + "cubics", N);
    }

    // e123 plus sparse cubic / hyperplane perturbations
    q_e123(q);
    for (int sparse = 1; sparse <= 8 && !timed_out(); ++sparse) {
        vector<uint8_t> qq = q;
        for (int t = 0; t < sparse; ++t) flip_monomial(qq, mons[rng() % mons.size()]);
        consider(best, qq, "e123_plus_" + to_string(sparse), N);
    }
    // hyperplane perturbation: add x_0 * e2_rest or multiply a coordinate
    {
        vector<uint8_t> qq = q;
        // flip all cubic monomials containing bit 0
        for (auto m : mons) if ((m & 1u) && popcnt(m) == 3) flip_monomial(qq, m);
        consider(best, qq, "e123_hyperplane_cubics_x0", N);
    }
    {
        vector<uint8_t> qq;
        q_e123(qq);
        // restrict-style: on x0=1 add a quadratic
        for (int x = 0; x < L; ++x) if (x & 1) {
            int v = 0;
            for (int i = 1; i + 1 < N; i += 2) v ^= ((x >> i) & 1) & ((x >> (i + 1)) & 1);
            qq[x] ^= v;
        }
        qq[0] = 0;
        if (anf_degree(qq) <= 3) consider(best, qq, "e123_hyperplane_quad", N);
    }
}

static void run_cegar(SearchBest &best, int budget_flips) {
    mt19937 rng(0xC0FFEEu + (unsigned)N);
    vector<uint32_t> mons;
    collect_cubic_mons(mons);

    vector<vector<uint8_t>> seeds;
    vector<string> seed_names;
    {
        vector<uint8_t> q; q_e123(q); seeds.push_back(q); seed_names.push_back("e123");
    }
    for (int i = 0; i < 6; ++i) {
        vector<uint8_t> q; random_cubic(rng, q); seeds.push_back(q); seed_names.push_back("rand");
    }
    if (!best.q.empty()) { seeds.push_back(best.q); seed_names.push_back(best.family); }

    int flips_done = 0;
    for (size_t s = 0; s < seeds.size() && !timed_out(); ++s) {
        vector<uint8_t> q = seeds[s];
        bool to = false;
        int B = compute_B3(q, N, false, &to);
        if (to || B < 0) continue;
        if (B < best.B) { best.B = B; best.q = q; best.family = "cegar_seed_" + seed_names[s]; 
            printf("NEWBEST N=%d B3=%d family=%s zeros=%d deg=%d\n", N, best.B, best.family.c_str(), zeros_of(q), anf_degree(q));
        }
        // Try to push strictly below current B.
        int target = B - 1;
        if (target < 0) continue;
        vector<uint8_t> w, upw;
        string err;
        if (!extract_dual(q, target, w, err)) {
            fprintf(stderr, "dual fail N=%d target=%d: %s\n", N, target, err.c_str());
            continue;
        }
        upw = w; zeta_up_f3(upw);

        for (int step = 0; step < budget_flips && !timed_out(); ++step) {
            int best_score = -1, best_i = -1;
            // score a sample of monomials, plus the top candidates among a scan
            int scan = (int)mons.size();
            for (int i = 0; i < scan; ++i) {
                int sc = score_flip_against_dual(q, mons[i], upw);
                // small random jitter
                if (sc > best_score || (sc == best_score && (rng() & 7u) == 0)) {
                    best_score = sc; best_i = i;
                }
            }
            if (best_i < 0) break;
            // If no flip breaks the dual, pick a random monomial (SA escape).
            if (best_score <= 0) best_i = (int)(rng() % mons.size());
            flip_monomial(q, mons[best_i]);
            flips_done++;
            // Does the current dual still obstruct?
            upw = w; zeta_up_f3(upw);
            bool still = true;
            int sum = 0; for (uint8_t v : w) sum += v;
            if (mod3(sum) == 0) still = false;
            for (int t = 1; t < L && still; ++t) if (is_column(q, t) && upw[t]) still = false;
            if (still) continue; // dual survives, keep flipping

            // Dual broken: recompute whether target is now solvable.
            LevelResult R = solve_level(q, target, false);
            if (R.timeout) return;
            if (R.solvable) {
                int nb = compute_B3(q, target, false, &to);
                if (!to && nb >= 0 && nb < best.B) {
                    best.B = nb; best.q = q; best.family = "cegar";
                    printf("NEWBEST N=%d B3=%d family=cegar zeros=%d deg=%d\n", N, nb, zeros_of(q), anf_degree(q));
                    fflush(stdout);
                }
                B = (nb >= 0 ? nb : B);
                target = B - 1;
                if (target < 0) break;
            }
            if (!extract_dual(q, target, w, err)) {
                // maybe target became solvable between checks
                LevelResult R2 = solve_level(q, target, false);
                if (R2.solvable) {
                    int nb = compute_B3(q, target, false, &to);
                    if (!to && nb >= 0 && nb < best.B) {
                        best.B = nb; best.q = q; best.family = "cegar";
                        printf("NEWBEST N=%d B3=%d family=cegar zeros=%d deg=%d\n", N, nb, zeros_of(q), anf_degree(q));
                    }
                } else {
                    fprintf(stderr, "dual fail after break: %s\n", err.c_str());
                }
                break;
            }
            upw = w; zeta_up_f3(upw);
        }
    }
    printf("CEGAR N=%d flips=%d bestB3=%d family=%s\n", N, flips_done, best.B, best.family.c_str());
}

static void run_sa(SearchBest &best, int steps) {
    mt19937 rng(0xA11CEu + N);
    vector<uint32_t> mons; collect_cubic_mons(mons);
    vector<uint8_t> q = best.q.empty() ? vector<uint8_t>() : best.q;
    if (q.empty()) q_e123(q);
    bool to = false;
    int cur = compute_B3(q, N, false, &to);
    if (to || cur < 0) return;
    for (int step = 0; step < steps && !timed_out(); ++step) {
        uint32_t m = mons[rng() % mons.size()];
        flip_monomial(q, m);
        int nb = compute_B3(q, cur, false, &to); // only care if <= cur; kmax=cur means if B>cur returns -1
        if (to) { flip_monomial(q, m); return; }
        bool accept = false;
        if (nb >= 0 && nb <= cur) accept = true;
        else if ((rng() % 20u) == 0) accept = true; // occasional escape; recompute exact later
        if (!accept) flip_monomial(q, m);
        else {
            if (nb < 0) {
                int exact = compute_B3(q, N, false, &to);
                if (to || exact < 0) { flip_monomial(q, m); return; }
                cur = exact;
            } else cur = nb;
            if (cur < best.B) {
                best.B = cur; best.q = q; best.family = "sa";
                printf("NEWBEST N=%d B3=%d family=sa zeros=%d deg=%d\n", N, cur, zeros_of(q), anf_degree(q));
                fflush(stdout);
            }
        }
    }
    printf("SA N=%d bestB3=%d family=%s\n", N, best.B, best.family.c_str());
}

int main(int argc, char **argv) {
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    if (argc < 2) {
        fprintf(stderr, "usage: b3_solver <bench|family|b3|dualtest|certify|search> ...\n");
        return 1;
    }
    string cmd = argv[1];
    if (cmd == "bench" || cmd == "family") {
        int n = atoi(argv[2]);
        init_n(n);
        vector<uint8_t> q;
        string name = (cmd == "bench") ? "e123" : argv[3];
        if (name == "e123") q_e123(q);
        else if (name == "subcube3") q_subcube(3, q);
        else if (name == "disjoint4") q_disjoint_monomials(4, q);
        else if (name == "mod4") q_weight_mod(4, q);
        else { fprintf(stderr, "unknown family\n"); return 1; }
        auto t0 = chrono::steady_clock::now();
        int B = compute_B3(q, n, true);
        double sec = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
        printf("%s N=%d B3=%d zeros=%d deg=%d total=%.4fs\n", name.c_str(), n, B, zeros_of(q), anf_degree(q), sec);
        return B < 0;
    }
    if (cmd == "level") {
        int n = atoi(argv[2]);
        int K = atoi(argv[3]);
        init_n(n);
        string bits; cin >> bits;
        if ((int)bits.size() != L) { fprintf(stderr, "bad q length\n"); return 1; }
        vector<uint8_t> q; q_from_bits(bits, q);
        LevelResult R = solve_level(q, K, false);
        printf("%d %.4f\n", (int)R.solvable, R.seconds);
        return R.timeout ? 3 : 0;
    }
    if (cmd == "dual") {
        int n = atoi(argv[2]);
        int K = atoi(argv[3]);
        init_n(n);
        string bits; cin >> bits;
        if ((int)bits.size() != L) { fprintf(stderr, "bad q length\n"); return 1; }
        vector<uint8_t> q; q_from_bits(bits, q);
        if (solve_level(q, K, false).solvable) { fprintf(stderr, "level solvable\n"); return 1; }
        vector<uint8_t> w; string err;
        if (!extract_dual(q, K, w, err)) { fprintf(stderr, "%s\n", err.c_str()); return 2; }
        int cnt = 0; for (uint8_t v : w) cnt += v != 0;
        printf("DUAL %d %d\n", N, cnt);
        for (int i = 0; i < L; ++i) if (w[i]) printf("%d %d\n", i, (int)w[i]);
        return 0;
    }
    if (cmd == "b3") {
        int n = atoi(argv[2]);
        init_n(n);
        string bits; cin >> bits;
        if ((int)bits.size() != L) { fprintf(stderr, "bad q length\n"); return 1; }
        vector<uint8_t> q; q_from_bits(bits, q);
        int B = compute_B3(q, n, false);
        printf("%d\n", B);
        return 0;
    }
    if (cmd == "dualtest") {
        int n = atoi(argv[2]);
        int K = atoi(argv[3]);
        string name = argv[4];
        init_n(n);
        vector<uint8_t> q;
        if (name == "e123") q_e123(q);
        else if (name == "disjoint4") q_disjoint_monomials(4, q);
        else q_subcube(3, q);
        bool sol = solve_level(q, K, false).solvable;
        printf("solvable K=%d: %d\n", K, (int)sol);
        if (!sol) {
            vector<uint8_t> w; string err;
            auto t0 = chrono::steady_clock::now();
            bool ok = extract_dual(q, K, w, err);
            double sec = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
            int nnz = 0, sum = 0;
            for (uint8_t v : w) { nnz += v != 0; sum += v; }
            printf("dual ok=%d err=%s nnz=%d sum=%d time=%.4fs\n", (int)ok, err.c_str(), nnz, mod3(sum), sec);
            return ok ? 0 : 2;
        }
        return 0;
    }
    if (cmd == "certify") {
        int n = atoi(argv[2]);
        string prefix = argv[3];
        init_n(n);
        string bits; cin >> bits;
        if ((int)bits.size() != L) { fprintf(stderr, "bad q\n"); return 1; }
        vector<uint8_t> q; q_from_bits(bits, q);
        write_q(prefix + ".q", q);
        int B = -1;
        LevelResult good;
        for (int K = 0; K <= n; ++K) {
            LevelResult R = solve_level(q, K, K >= 0);
            fprintf(stderr, "certify K=%d solvable=%d time=%.4f\n", K, (int)R.solvable, R.seconds);
            if (R.timeout) return 3;
            if (R.solvable) { B = K; good = move(R); break; }
        }
        if (B < 0 || !good.solvable) { fprintf(stderr, "certify failed\n"); return 1; }
        // recompute witness at B
        good = solve_level(q, B, true);
        if (!good.solvable) { fprintf(stderr, "witness rebuild failed\n"); return 1; }
        write_sparse(prefix + ".v", good.v_full, "PRIMAL");
        if (B >= 1) {
            vector<uint8_t> w; string err;
            if (!extract_dual(q, B - 1, w, err)) {
                fprintf(stderr, "dual extract failed: %s\n", err.c_str());
                return 2;
            }
            write_sparse(prefix + ".w", w, "DUAL");
        } else {
            // B=0 means A_3 is solvable. Dual obstruction for the previous matrix A_2
            // is not required by the K*+2 convention when K*=0; still try M=2 if unsatisfiable.
            ofstream out(prefix + ".w");
            out << "DUAL " << N << " 0\n";
        }
        printf("%d\n", B);
        return 0;
    }
    if (cmd == "search") {
        int n = atoi(argv[2]);
        int seconds = atoi(argv[3]);
        string outprefix = argv[4];
        init_n(n);
        USE_DEADLINE = true;
        DEADLINE = chrono::steady_clock::now() + chrono::seconds(seconds);
        SearchBest best;
        run_structured(best);
        if (!timed_out()) run_cegar(best, 80);
        if (!timed_out()) run_sa(best, 40);
        if (best.q.empty()) { fprintf(stderr, "no candidate\n"); return 1; }
        write_q(outprefix + ".q", best.q);
        printf("FINAL N=%d B3=%d family=%s zeros=%d deg=%d timeout=%d\n",
               N, best.B, best.family.c_str(), zeros_of(best.q), anf_degree(best.q), (int)timed_out());
        return 0;
    }
    fprintf(stderr, "unknown cmd\n");
    return 1;
}
