// Wave 8B: mod-3 Walsh moments, character Gram pivots, and f_alpha degree.
// Build: g++ -O3 -std=c++17 -march=native -fopenmp -o /tmp/wave8b_engine engine.cpp
#include <algorithm>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <iostream>
#include <numeric>
#include <random>
#include <string>
#include <utility>
#include <vector>
#ifdef _OPENMP
#include <omp.h>
#endif

using namespace std;
using u64 = uint64_t;

static int wt(unsigned x) { return __builtin_popcount(x); }
static int md(int x) {
    x %= 3;
    return x < 0 ? x + 3 : x;
}

struct Block {
    u64 one, two;
};
using Row = vector<Block>;

static int row_len(int m) { return (m + 63) >> 6; }

static int read_cell(const Row &a, int i) {
    const Block b = a[i >> 6];
    return (int)((b.one >> (i & 63)) & 1) + 2 * (int)((b.two >> (i & 63)) & 1);
}
static void write_cell(Row &a, int i, int v) {
    u64 bit = u64(1) << (i & 63);
    a[i >> 6].one &= ~bit;
    a[i >> 6].two &= ~bit;
    if (v == 1) a[i >> 6].one |= bit;
    else if (v == 2) a[i >> 6].two |= bit;
}
static void clear_row(Row &a) {
    for (auto &b : a) b = {0, 0};
}

template <bool flip>
static void eliminate(Block *__restrict a, const Block *__restrict b, int len) {
    for (int j = 0; j < len; ++j) {
        u64 p = a[j].one, m = a[j].two;
        u64 s = flip ? b[j].one : b[j].two;
        u64 t = flip ? b[j].two : b[j].one;
        u64 z = ~(p | m), w = ~(s | t);
        a[j] = {(p & w) | (m & t) | (z & s), (m & w) | (p & s) | (z & t)};
    }
}
static void eliminate_row(Block *a, const Block *b, int len, int f) {
    if (f == 1) eliminate<false>(a, b, len);
    else if (f == 2) eliminate<true>(a, b, len);
}
static void scale2(Block *a, int len) {
    for (int j = 0; j < len; j++) {
        u64 t = a[j].one;
        a[j].one = a[j].two;
        a[j].two = t;
    }
}

template <class F>
static void foreach_sub(int x, int n, int D, F fn) {
    int bits[32];
    int nb = 0;
    for (int i = 0; i < n; i++)
        if ((x >> i) & 1) bits[nb++] = i;
    struct Rec {
        static void go(int start, int left, int mask, int nb, const int *bits, F &fn) {
            fn(mask);
            if (left == 0) return;
            for (int i = start; i < nb; i++)
                go(i + 1, left - 1, mask | (1 << bits[i]), nb, bits, fn);
        }
    };
    Rec::go(0, D, 0, nb, bits, fn);
}

static int reduce_into(Row &row, vector<Row> &pivots, vector<int> &lead, int m) {
    int len = row_len(m);
    for (int i = 0; i < (int)pivots.size(); i++) {
        int c = lead[i];
        int v = read_cell(row, c);
        if (!v) continue;
        if (v == 1) eliminate_row(row.data(), pivots[i].data(), len, 1);
        else eliminate_row(row.data(), pivots[i].data(), len, 2);
    }
    int piv = -1;
    for (int j = 0; j < m; j++) {
        if (read_cell(row, j)) {
            piv = j;
            break;
        }
    }
    if (piv < 0) return -1;
    if (read_cell(row, piv) == 2) scale2(row.data(), len);
    for (int i = 0; i < (int)pivots.size(); i++) {
        int v = read_cell(pivots[i], piv);
        if (!v) continue;
        if (v == 1) eliminate_row(pivots[i].data(), row.data(), len, 1);
        else eliminate_row(pivots[i].data(), row.data(), len, 2);
    }
    pivots.push_back(row);
    lead.push_back(piv);
    return piv;
}

static vector<int> monomials(int n, int K) {
    vector<int> cols;
    cols.push_back(0);
    for (int d = 1; d <= K; d++) {
        for (int m = 1; m < (1 << n); m++)
            if (wt((unsigned)m) == d) cols.push_back(m);
    }
    return cols;
}

static string read_q(int n) {
    string q;
    if (!(cin >> q) || (int)q.size() != (1 << n)) {
        fprintf(stderr, "bad qbits\n");
        exit(1);
    }
    return q;
}

static vector<int> punctured_zeros(const string &q) {
    vector<int> pts;
    for (int x = 1; x < (int)q.size(); x++)
        if (q[x] == '0') pts.push_back(x);
    return pts;
}

static int eval_rank(int n, int K, const vector<int> &pts, const vector<int> &cols, int *o_gt) {
    int M = (int)cols.size();
    int len = row_len(M);
    vector<int> index(1 << n, -1);
    for (int i = 0; i < M; i++) index[cols[i]] = i;
    vector<Row> pivots;
    vector<int> lead;
    pivots.reserve(M);
    lead.reserve(M);
    vector<int> order = pts;
    mt19937 rng(1);
    shuffle(order.begin(), order.end(), rng);
    for (int x : order) {
        if ((int)pivots.size() == M) break;
        Row row(len);
        clear_row(row);
        write_cell(row, 0, 1);
        foreach_sub(x, n, K, [&](int mask) {
            int id = index[mask];
            if (id > 0) write_cell(row, id, 1);
        });
        reduce_into(row, pivots, lead, M);
    }
    if (o_gt) {
        // Origin separator of degree <=K exists iff the constant column is dependent
        // on the nonconstant evaluations, i.e. e_empty is NOT forced by the kernel.
        // Equivalent Wave 7 test: reduce evaluations with an extra constant slot.
        int M2 = M; // reuse: constant is column 0 already.
        (void)M2;
        vector<Row> p2;
        vector<int> l2;
        int const_col = M; // extra
        int len2 = row_len(M + 1);
        for (int x : order) {
            if ((int)p2.size() == M + 1) break;
            Row row(len2);
            clear_row(row);
            write_cell(row, const_col, 1);
            foreach_sub(x, n, K, [&](int mask) {
                int id = index[mask];
                if (id > 0) write_cell(row, id, 1);
            });
            reduce_into(row, p2, l2, M + 1);
        }
        int forced = 0;
        for (int c : l2)
            if (c == const_col) forced = 1;
        *o_gt = forced;
    }
    return (int)pivots.size();
}

static void zeta_superset(vector<int> &a, int n) {
    int L = 1 << n;
    for (int i = 0; i < n; i++) {
        int bit = 1 << i;
        for (int mask = 0; mask < L; mask++) {
            if ((mask & bit) == 0) a[mask] += a[mask | bit];
        }
    }
}

static void fill_signed(const string &q, int alpha, vector<int> &f) {
    int L = (int)q.size();
    f.assign(L, 0);
    for (int x = 1; x < L; x++) {
        if (q[x] != '0') continue;
        f[x] = (__builtin_parity((unsigned)(x & alpha))) ? -1 : 1;
    }
}

static void build_gram_from_zeta(const vector<int> &cols, const vector<int> &zeta, vector<Row> &G) {
    int M = (int)cols.size();
    int len = row_len(M);
    G.assign(M, Row(len));
    for (int i = 0; i < M; i++) {
        clear_row(G[i]);
        int Si = cols[i];
        for (int j = 0; j < M; j++) {
            int v = md(zeta[Si | cols[j]]);
            if (v) write_cell(G[i], j, v);
        }
    }
}

static void build_gram_from_rows(const vector<vector<int>> &A, vector<Row> &G) {
    int M = (int)A.size();
    int len = row_len(M);
    G.assign(M, Row(len));
    for (int i = 0; i < M; i++) {
        clear_row(G[i]);
        for (int j = 0; j < M; j++)
            if (A[i][j]) write_cell(G[i], j, A[i][j]);
    }
}

struct GramInfo {
    int rank = 0;
    int pivot = 0;
    int full = 0;
    int dimker = 0;
};

static GramInfo gram_rank_and_pivot(const vector<Row> &G) {
    int M = (int)G.size();
    vector<Row> pivots;
    vector<int> lead;
    pivots.reserve(M);
    lead.reserve(M);
    for (int r = 0; r < M; r++) {
        Row row = G[r];
        reduce_into(row, pivots, lead, M);
        if ((int)pivots.size() == M) break;
    }
    GramInfo info;
    info.rank = (int)pivots.size();
    info.full = (info.rank == M) ? 1 : 0;
    info.dimker = M - info.rank;
    if (info.full) {
        info.pivot = 1;
        return info;
    }
    int len = row_len(M);
    Row e(len);
    clear_row(e);
    write_cell(e, 0, 1);
    for (int i = 0; i < (int)pivots.size(); i++) {
        int c = lead[i];
        int v = read_cell(e, c);
        if (!v) continue;
        if (v == 1) eliminate_row(e.data(), pivots[i].data(), len, 1);
        else eliminate_row(e.data(), pivots[i].data(), len, 2);
    }
    bool zero = true;
    for (int j = 0; j < M; j++)
        if (read_cell(e, j)) {
            zero = false;
            break;
        }
    info.pivot = zero ? 1 : 0;
    return info;
}

static int reduce_into_rhs(Row &row, int &rhs, vector<Row> &pivots, vector<int> &lead,
                           vector<int> &prhs, int m) {
    int len = row_len(m);
    for (int i = 0; i < (int)pivots.size(); i++) {
        int c = lead[i];
        int v = read_cell(row, c);
        if (!v) continue;
        if (v == 1) eliminate_row(row.data(), pivots[i].data(), len, 1);
        else eliminate_row(row.data(), pivots[i].data(), len, 2);
        rhs = md(rhs - v * prhs[i]);
    }
    int piv = -1;
    for (int j = 0; j < m; j++) {
        if (read_cell(row, j)) {
            piv = j;
            break;
        }
    }
    if (piv < 0) return -1;
    if (read_cell(row, piv) == 2) {
        scale2(row.data(), len);
        rhs = md(2 * rhs);
    }
    for (int i = 0; i < (int)pivots.size(); i++) {
        int v = read_cell(pivots[i], piv);
        if (!v) continue;
        if (v == 1) eliminate_row(pivots[i].data(), row.data(), len, 1);
        else eliminate_row(pivots[i].data(), row.data(), len, 2);
        prhs[i] = md(prhs[i] - v * rhs);
    }
    pivots.push_back(row);
    lead.push_back(piv);
    prhs.push_back(rhs);
    return piv;
}

static vector<int> back_substitute(const vector<Row> &pivots, const vector<int> &lead,
                                   const vector<int> &prhs, int m) {
    vector<int> x(m, 0);
    for (int i = (int)pivots.size() - 1; i >= 0; i--) {
        int col = lead[i];
        int sum = prhs[i];
        for (int j = col + 1; j < m; j++) {
            int v = read_cell(pivots[i], j);
            if (v) sum = md(sum - v * x[j]);
        }
        x[col] = sum;
    }
    return x;
}

// Canonical f with G f = 0 and f(0) = 1, free variables set to 0.
static vector<int> solve_obstruction(const vector<Row> &G) {
    int M = (int)G.size();
    vector<Row> P;
    vector<int> L, R;
    for (int r = 0; r < M; r++) {
        Row row = G[r];
        int rhs = 0;
        reduce_into_rhs(row, rhs, P, L, R, M);
    }
    {
        Row row(row_len(M));
        clear_row(row);
        write_cell(row, 0, 1);
        int rhs = 1;
        int piv = reduce_into_rhs(row, rhs, P, L, R, M);
        if (piv < 0 && rhs) return {};
    }
    auto f = back_substitute(P, L, R, M);
    if (f[0] == 2)
        for (int &v : f) v = md(2 * v);
    if (f[0] != 1) return {};
    return f;
}

static void fwht(vector<int> &a) {
    int n = (int)a.size();
    for (int len = 1; len < n; len <<= 1) {
        for (int i = 0; i < n; i += len << 1) {
            for (int j = 0; j < len; j++) {
                int u = a[i + j], v = a[i + j + len];
                a[i + j] = u + v;
                a[i + j + len] = u - v;
            }
        }
    }
}

static double linf_dev(int c0, int c1, int c2, int tot) {
    double p0 = (double)c0 / tot, p1 = (double)c1 / tot, p2 = (double)c2 / tot;
    double t = 1.0 / 3.0;
    return max(fabs(p0 - t), max(fabs(p1 - t), fabs(p2 - t)));
}
static double tv_dev(int c0, int c1, int c2, int tot) {
    double p0 = (double)c0 / tot, p1 = (double)c1 / tot, p2 = (double)c2 / tot;
    double t = 1.0 / 3.0;
    return 0.5 * (fabs(p0 - t) + fabs(p1 - t) + fabs(p2 - t));
}

static int f3_rank_dense(vector<vector<int>> A) {
    if (A.empty()) return 0;
    int R = (int)A.size(), C = (int)A[0].size();
    int rank = 0;
    vector<int> used(R, 0);
    for (int col = 0; col < C && rank < R; col++) {
        int piv = -1;
        for (int r = rank; r < R; r++) {
            if (A[r][col]) {
                piv = r;
                break;
            }
        }
        if (piv < 0) continue;
        swap(A[piv], A[rank]);
        if (A[rank][col] == 2)
            for (int j = col; j < C; j++) A[rank][j] = md(2 * A[rank][j]);
        for (int r = 0; r < R; r++) {
            if (r == rank || !A[r][col]) continue;
            int f = A[r][col];
            for (int j = col; j < C; j++) A[r][j] = md(A[r][j] - f * A[rank][j]);
        }
        rank++;
    }
    (void)used;
    return rank;
}

static int mobius_degree_f3(vector<int> f, int n) {
    int L = 1 << n;
    for (int i = 0; i < n; i++) {
        int bit = 1 << i;
        for (int mask = 0; mask < L; mask++) {
            if (mask & bit) f[mask] = md(f[mask] - f[mask ^ bit]);
        }
    }
    int deg = -1;
    for (int mask = 0; mask < L; mask++)
        if (f[mask]) deg = max(deg, wt((unsigned)mask));
    return deg;
}

static int gf2_rank(vector<uint64_t> rows, int n) {
    int rank = 0;
    for (int col = 0; col < n; col++) {
        int piv = -1;
        for (int r = rank; r < (int)rows.size(); r++) {
            if ((rows[r] >> col) & 1ULL) {
                piv = r;
                break;
            }
        }
        if (piv < 0) continue;
        swap(rows[piv], rows[rank]);
        for (int r = 0; r < (int)rows.size(); r++) {
            if (r != rank && ((rows[r] >> col) & 1ULL)) rows[r] ^= rows[rank];
        }
        rank++;
    }
    return rank;
}

static void anf_inplace(vector<int> &q, int n) {
    for (int i = 0; i < n; i++) {
        int bit = 1 << i;
        for (int x = 0; x < (1 << n); x++)
            if (x & bit) q[x] ^= q[x ^ bit];
    }
}

static int quadratic_polar_rank(const vector<int> &truth, int n) {
    vector<int> a = truth;
    anf_inplace(a, n);
    vector<uint64_t> B(n, 0);
    for (int i = 0; i < n; i++) {
        for (int j = i + 1; j < n; j++) {
            int mask = (1 << i) | (1 << j);
            if (a[mask] & 1) {
                B[i] |= 1ULL << j;
                B[j] |= 1ULL << i;
            }
        }
    }
    return gf2_rank(B, n);
}

struct Workspace {
    vector<int> f;
    vector<int> zeta;
    vector<Row> G;
};

static GramInfo test_alpha(const string &q, int n, int alpha, const vector<int> &cols, Workspace &ws,
                           vector<int> *f_out) {
    fill_signed(q, alpha, ws.f);
    ws.zeta = ws.f;
    zeta_superset(ws.zeta, n);
    build_gram_from_zeta(cols, ws.zeta, ws.G);
    GramInfo info = gram_rank_and_pivot(ws.G);
    if (f_out && !info.pivot) *f_out = solve_obstruction(ws.G);
    return info;
}

static int interpolate_rank_on(int n, int D, const vector<int> &Fpts) {
    auto cols = monomials(n, D);
    int C = (int)cols.size();
    int len = row_len(C);
    vector<Row> pivots;
    vector<int> lead;
    for (int alpha : Fpts) {
        Row row(len);
        clear_row(row);
        for (int j = 0; j < C; j++)
            if ((alpha & cols[j]) == cols[j]) write_cell(row, j, 1);
        reduce_into(row, pivots, lead, C);
        if ((int)pivots.size() == C) break;
    }
    return (int)pivots.size();
}

// True iff every coordinate of fvals is a degree-<=D function on Fpts.
static bool interpolable(int n, int D, const vector<int> &Fpts, const vector<vector<int>> &fvals) {
    if (Fpts.empty()) return true;
    auto cols = monomials(n, D);
    int C = (int)cols.size();
    int M = (int)fvals[0].size();
    int width = C + M;
    int len = row_len(width);
    vector<Row> pivots;
    vector<int> lead;
    for (int i = 0; i < (int)Fpts.size(); i++) {
        Row row(len);
        clear_row(row);
        int alpha = Fpts[i];
        for (int j = 0; j < C; j++)
            if ((alpha & cols[j]) == cols[j]) write_cell(row, j, 1);
        for (int j = 0; j < M; j++)
            if (fvals[i][j]) write_cell(row, C + j, fvals[i][j]);
        reduce_into(row, pivots, lead, width);
    }
    for (int c : lead)
        if (c >= C) return false;
    return true;
}

static int min_interp_degree(int n, const vector<int> &Fpts, const vector<vector<int>> &fvals) {
    if (Fpts.empty()) return -1;
    int lo = 0, hi = n, ans = n;
    while (lo <= hi) {
        int mid = (lo + hi) / 2;
        if (interpolable(n, mid, Fpts, fvals)) {
            ans = mid;
            hi = mid - 1;
        } else {
            lo = mid + 1;
        }
    }
    return ans;
}

static int cmd_arank(int n) {
    string q = read_q(n);
    int s = 0;
    for (int x = 0; x < (1 << n); x++) s += (q[x] == '0') ? 1 : -1;
    int abs_s = abs(s);
    double bias = (double)abs_s / (double)(1 << n);
    if (abs_s == 0) printf("ARANK n=%d abs=%d bias=0 arank=inf zeros=%d\n", n, abs_s,
                           (int)count(q.begin(), q.end(), '0'));
    else
        printf("ARANK n=%d abs=%d bias=%.12f arank=%.6f zeros=%d\n", n, abs_s, bias, -log2(bias),
               (int)count(q.begin(), q.end(), '0'));
    return 0;
}

static int cmd_polar(int n) {
    string q = read_q(n);
    vector<int> truth(1 << n);
    for (int x = 0; x < (1 << n); x++) truth[x] = q[x] - '0';
    int samples = min(64, 1 << n);
    vector<int> ranks;
    ranks.reserve(samples);
    // Always include coordinate directions, then a deterministic stride.
    vector<int> dirs;
    for (int i = 0; i < n; i++) dirs.push_back(1 << i);
    for (int t = 1; t < samples && (int)dirs.size() < samples; t++) dirs.push_back((t * 17 + 3) & ((1 << n) - 1));
    for (int a : dirs) {
        if (a == 0) continue;
        vector<int> der(1 << n);
        for (int x = 0; x < (1 << n); x++) der[x] = truth[x] ^ truth[x ^ a];
        ranks.push_back(quadratic_polar_rank(der, n));
    }
    sort(ranks.begin(), ranks.end());
    int mn = ranks.front(), mx = ranks.back(), med = ranks[ranks.size() / 2];
    double avg = 0;
    for (int r : ranks) avg += r;
    avg /= ranks.size();
    int self = quadratic_polar_rank(truth, n);
    printf("POLAR n=%d samples=%d self=%d min=%d med=%d max=%d avg=%.3f\n", n, (int)ranks.size(), self, mn,
           med, mx, avg);
    return 0;
}

static int cmd_eval(int n, int K) {
    string q = read_q(n);
    auto pts = punctured_zeros(q);
    auto cols = monomials(n, K);
    int ogt = 0;
    int rankE = eval_rank(n, K, pts, cols, &ogt);
    printf("EVAL n=%d K=%d M=%d zeros=%d rankE=%d o_gt=%d\n", n, K, (int)cols.size(),
           (int)pts.size() + 1, rankE, ogt);
    return 0;
}

static int cmd_walsh(int n, int K, int corr_cap) {
    string q = read_q(n);
    int L = 1 << n;
    int twoK = min(n, 2 * K);
    auto Us = monomials(n, twoK);
    int nU = (int)Us.size();
    vector<uint8_t> W((size_t)nU * (size_t)L);
#ifdef _OPENMP
#pragma omp parallel for schedule(dynamic, 1)
#endif
    for (int ui = 0; ui < nU; ui++) {
        int U = Us[ui];
        vector<int> f(L, 0);
        for (int x = 1; x < L; x++) {
            if (q[x] != '0') continue;
            if ((x & U) == U) f[x] = 1;
        }
        fwht(f);
        uint8_t *dst = W.data() + (size_t)ui * (size_t)L;
        for (int a = 0; a < L; a++) dst[a] = (uint8_t)md(f[a]);
    }
    double tv_max = 0, tv_sum = 0, linf_max = 0, linf_sum = 0;
    int worst_U = 0, worst_c0 = 0, worst_c1 = 0, worst_c2 = 0;
    for (int ui = 0; ui < nU; ui++) {
        int c0 = 0, c1 = 0, c2 = 0;
        const uint8_t *dst = W.data() + (size_t)ui * (size_t)L;
        for (int a = 0; a < L; a++) {
            if (dst[a] == 0) c0++;
            else if (dst[a] == 1) c1++;
            else c2++;
        }
        double tv = tv_dev(c0, c1, c2, L);
        double lf = linf_dev(c0, c1, c2, L);
        tv_sum += tv;
        linf_sum += lf;
        if (tv > tv_max) {
            tv_max = tv;
            linf_max = max(linf_max, lf);
            worst_U = Us[ui];
            worst_c0 = c0;
            worst_c1 = c1;
            worst_c2 = c2;
        }
        linf_max = max(linf_max, lf);
    }
    // Pairwise correlation on a capped subset of moments.
    vector<int> pick;
    for (int ui = 0; ui < nU && (int)pick.size() < corr_cap; ui++) {
        if (wt((unsigned)Us[ui]) <= 1) pick.push_back(ui);
    }
    mt19937 rng(20261221u + (unsigned)n * 17u + (unsigned)K);
    vector<int> rest;
    for (int ui = 0; ui < nU; ui++)
        if (wt((unsigned)Us[ui]) > 1) rest.push_back(ui);
    shuffle(rest.begin(), rest.end(), rng);
    for (int ui : rest) {
        if ((int)pick.size() >= corr_cap) break;
        pick.push_back(ui);
    }
    double corr_max = 0, corr_sum = 0;
    int corr_pairs = 0;
    int P = (int)pick.size();
    for (int i = 0; i < P; i++) {
        const uint8_t *A = W.data() + (size_t)pick[i] * (size_t)L;
        double meanA = 0;
        for (int a = 0; a < L; a++) meanA += A[a];
        meanA /= L;
        double varA = 0;
        for (int a = 0; a < L; a++) {
            double d = A[a] - meanA;
            varA += d * d;
        }
        for (int j = i + 1; j < P; j++) {
            const uint8_t *B = W.data() + (size_t)pick[j] * (size_t)L;
            double meanB = 0;
            for (int a = 0; a < L; a++) meanB += B[a];
            meanB /= L;
            double varB = 0, cov = 0;
            for (int a = 0; a < L; a++) {
                double db = B[a] - meanB;
                varB += db * db;
                cov += (A[a] - meanA) * db;
            }
            double corr = 0;
            if (varA > 0 && varB > 0) corr = cov / sqrt(varA * varB);
            double ac = fabs(corr);
            corr_max = max(corr_max, ac);
            corr_sum += ac;
            corr_pairs++;
        }
    }
    double corr_mean = corr_pairs ? corr_sum / corr_pairs : 0;
    printf("WALSH n=%d K=%d twoK=%d nU=%d alphas=%d tv_max=%.6f tv_mean=%.6f linf_max=%.6f "
           "linf_mean=%.6f worstU=%d worst=%d,%d,%d corr_n=%d corr_pairs=%d corr_max=%.6f "
           "corr_mean=%.6f\n",
           n, K, twoK, nU, L, tv_max, tv_sum / nU, linf_max, linf_sum / nU, worst_U, worst_c0,
           worst_c1, worst_c2, P, corr_pairs, corr_max, corr_mean);
    return 0;
}

static int cmd_moment(int n, int U, int alpha) {
    string q = read_q(n);
    int acc = 0;
    for (int x = 1; x < (int)q.size(); x++) {
        if (q[x] != '0') continue;
        if ((x & U) != U) continue;
        acc += (__builtin_parity((unsigned)(x & alpha))) ? -1 : 1;
    }
    printf("MOMENT n=%d U=%d alpha=%d W=%d\n", n, U, alpha, md(acc));
    return 0;
}

static vector<int> sample_alphas(int n, int nsamp, unsigned seed) {
    int L = 1 << n;
    if (nsamp <= 0 || nsamp >= L) {
        vector<int> all(L);
        iota(all.begin(), all.end(), 0);
        return all;
    }
    vector<int> out;
    out.reserve(nsamp + n + 4);
    out.push_back(0);
    for (int i = 0; i < n; i++) out.push_back(1 << i);
    out.push_back(L - 1);
    int alt = 0;
    for (int i = 0; i < n; i += 2) alt |= 1 << i;
    out.push_back(alt);
    mt19937 rng(seed);
    uniform_int_distribution<int> dist(0, L - 1);
    while ((int)out.size() < nsamp) out.push_back(dist(rng));
    sort(out.begin(), out.end());
    out.erase(unique(out.begin(), out.end()), out.end());
    return out;
}

static int cmd_prand(int n, int K, int nsamp, unsigned seed) {
    string q = read_q(n);
    auto cols = monomials(n, K);
    auto alphas = sample_alphas(n, nsamp, seed);
    int na = (int)alphas.size();
    vector<int> pivots(na), fulls(na), ranks(na);
#ifdef _OPENMP
#pragma omp parallel
    {
        Workspace ws;
#pragma omp for schedule(dynamic, 1)
        for (int i = 0; i < na; i++) {
            auto info = test_alpha(q, n, alphas[i], cols, ws, nullptr);
            pivots[i] = info.pivot;
            fulls[i] = info.full;
            ranks[i] = info.rank;
        }
    }
#else
    Workspace ws;
    for (int i = 0; i < na; i++) {
        auto info = test_alpha(q, n, alphas[i], cols, ws, nullptr);
        pivots[i] = info.pivot;
        fulls[i] = info.full;
        ranks[i] = info.rank;
    }
#endif
    int n_piv = 0, n_full = 0;
    int rmin = cols.size(), rmax = 0;
    for (int i = 0; i < na; i++) {
        n_piv += pivots[i];
        n_full += fulls[i];
        rmin = min(rmin, ranks[i]);
        rmax = max(rmax, ranks[i]);
    }
    int exhaustive = (nsamp <= 0 || nsamp >= (1 << n)) ? 1 : 0;
    printf("PRAND n=%d K=%d M=%d samples=%d exhaustive=%d pivots=%d full=%d p_rand=%.8f p_full=%.8f "
           "rank_min=%d rank_max=%d\n",
           n, K, (int)cols.size(), na, exhaustive, n_piv, n_full, (double)n_piv / na,
           (double)n_full / na, rmin, rmax);
    return 0;
}

static int cmd_baseline(int n, int K, int trials, unsigned seed) {
    auto cols = monomials(n, K);
    auto Us = monomials(n, min(n, 2 * K));
    int M = (int)cols.size();
    int nU = (int)Us.size();
    vector<int> indexU(1 << n, -1);
    for (int i = 0; i < nU; i++) indexU[Us[i]] = i;
    mt19937 rng(seed);
    uniform_int_distribution<int> dist(0, 2);
    int piv_sym = 0, full_sym = 0, piv_han = 0, full_han = 0;
    vector<int> cor_sym(M + 1, 0), cor_han(M + 1, 0);
    for (int t = 0; t < trials; t++) {
        vector<vector<int>> A(M, vector<int>(M, 0));
        for (int i = 0; i < M; i++) {
            A[i][i] = dist(rng);
            for (int j = i + 1; j < M; j++) {
                int v = dist(rng);
                A[i][j] = A[j][i] = v;
            }
        }
        vector<Row> G;
        build_gram_from_rows(A, G);
        auto info = gram_rank_and_pivot(G);
        piv_sym += info.pivot;
        full_sym += info.full;
        cor_sym[info.dimker]++;
        vector<int> W(nU);
        for (int i = 0; i < nU; i++) W[i] = dist(rng);
        for (int i = 0; i < M; i++)
            for (int j = 0; j < M; j++) A[i][j] = W[indexU[cols[i] | cols[j]]];
        build_gram_from_rows(A, G);
        info = gram_rank_and_pivot(G);
        piv_han += info.pivot;
        full_han += info.full;
        cor_han[info.dimker]++;
    }
    printf("BASELINE n=%d K=%d M=%d nU=%d trials=%d piv_sym=%d full_sym=%d p_sym=%.8f "
           "p_full_sym=%.8f piv_hankel=%d full_hankel=%d p_hankel=%.8f p_full_hankel=%.8f\n",
           n, K, M, nU, trials, piv_sym, full_sym, (double)piv_sym / trials, (double)full_sym / trials,
           piv_han, full_han, (double)piv_han / trials, (double)full_han / trials);
    return 0;
}

static int cmd_failscan(int n, int K, int nsamp, unsigned seed, int dump) {
    string q = read_q(n);
    auto cols = monomials(n, K);
    int M = (int)cols.size();
    auto alphas = sample_alphas(n, nsamp, seed);
    int na = (int)alphas.size();
    int L = 1 << n;
    int exhaustive = (nsamp <= 0 || nsamp >= L) ? 1 : 0;
    vector<int> fail_flag(na, 0), dimker(na, 0);
    vector<vector<int>> fstore(na);
#ifdef _OPENMP
#pragma omp parallel
    {
        Workspace ws;
#pragma omp for schedule(dynamic, 1)
        for (int i = 0; i < na; i++) {
            vector<int> f;
            auto info = test_alpha(q, n, alphas[i], cols, ws, &f);
            dimker[i] = info.dimker;
            if (!info.pivot) {
                fail_flag[i] = 1;
                fstore[i] = std::move(f);
            }
        }
    }
#else
    Workspace ws;
    for (int i = 0; i < na; i++) {
        vector<int> f;
        auto info = test_alpha(q, n, alphas[i], cols, ws, &f);
        dimker[i] = info.dimker;
        if (!info.pivot) {
            fail_flag[i] = 1;
            fstore[i] = std::move(f);
        }
    }
#endif
    vector<int> Fpts;
    vector<vector<int>> fvals;
    vector<vector<int>> funique;
    int n_unique = 0, n_missing = 0, n_ker1 = 0;
    vector<int> indicator(exhaustive ? L : 0, 0);
    for (int i = 0; i < na; i++) {
        if (!fail_flag[i]) continue;
        if (fstore[i].empty() || fstore[i][0] != 1) {
            n_missing++;
            continue;
        }
        Fpts.push_back(alphas[i]);
        fvals.push_back(fstore[i]);
        if (exhaustive) indicator[alphas[i]] = 1;
        if (dimker[i] == 1) {
            n_ker1++;
            funique.push_back(fstore[i]);
        }
        n_unique++;
    }
    int degF = -1;
    if (exhaustive) degF = mobius_degree_f3(indicator, n);
    int rankF = 0, rankU = 0;
    if (!fvals.empty()) rankF = f3_rank_dense(fvals);
    if (!funique.empty()) rankU = f3_rank_dense(funique);
    int evalK = Fpts.empty() ? 0 : interpolate_rank_on(n, K, Fpts);
    int dmin = min_interp_degree(n, Fpts, fvals);
    int dmin_u = funique.empty() ? -1 : min_interp_degree(n, [&] {
        vector<int> pts;
        for (int i = 0; i < na; i++)
            if (fail_flag[i] && dimker[i] == 1 && !fstore[i].empty()) pts.push_back(alphas[i]);
        return pts;
    }(),
                                         funique);
    int vacuous = (!Fpts.empty() && evalK == (int)Fpts.size()) ? 1 : 0;
    printf("FAILSCAN n=%d K=%d M=%d samples=%d exhaustive=%d fail=%d missing=%d ker1=%d rankF=%d "
           "rankU=%d deg1F=%d evalK=%d dmin=%d dmin_ker1=%d vacuous=%d\n",
           n, K, M, na, exhaustive, (int)Fpts.size(), n_missing, n_ker1, rankF, rankU, degF, evalK,
           dmin, dmin_u, vacuous);
    if (dump) {
        int shown = 0;
        for (int i = 0; i < na && shown < dump; i++) {
            if (!fail_flag[i] || fstore[i].empty()) continue;
            printf("FROW alpha=%d dimker=%d FCOEFF", alphas[i], dimker[i]);
            for (int v : fstore[i]) printf(" %d", v);
            printf("\n");
            shown++;
        }
    }
    return n_missing ? 2 : 0;
}

static int cmd_checkf(int n, int K, int alpha) {
    string q = read_q(n);
    auto cols = monomials(n, K);
    vector<int> index(1 << n, -1);
    for (int i = 0; i < (int)cols.size(); i++) index[cols[i]] = i;
    vector<int> f(cols.size());
    for (int i = 0; i < (int)cols.size(); i++) {
        if (!(cin >> f[i])) return 1;
        f[i] = md(f[i]);
    }
    vector<int> mom(cols.size(), 0);
    for (int x = 1; x < (int)q.size(); x++) {
        if (q[x] != '0') continue;
        int fv = 0;
        foreach_sub(x, n, K, [&](int mask) {
            int id = index[mask];
            if (id >= 0) fv += f[id];
        });
        fv = md(fv);
        int w = (__builtin_parity((unsigned)(x & alpha))) ? 2 : 1;
        int mu = md(w * fv);
        if (!mu) continue;
        foreach_sub(x, n, K, [&](int mask) {
            int id = index[mask];
            if (id >= 0) mom[id] = md(mom[id] + mu);
        });
    }
    int ok = (f[0] == 1);
    for (int v : mom)
        if (v) ok = 0;
    printf("CHECKF ok=%d f0=%d\n", ok, f[0]);
    return ok ? 0 : 2;
}

int main(int argc, char **argv) {
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    if (argc < 2) {
        fprintf(stderr, "usage: engine arank|polar|eval|walsh|moment|prand|baseline|failscan|checkf\n");
        return 1;
    }
    string cmd = argv[1];
    if (cmd == "arank") return cmd_arank(atoi(argv[2]));
    if (cmd == "polar") return cmd_polar(atoi(argv[2]));
    if (cmd == "eval") return cmd_eval(atoi(argv[2]), atoi(argv[3]));
    if (cmd == "walsh") {
        int corr = (argc >= 5) ? atoi(argv[4]) : 64;
        return cmd_walsh(atoi(argv[2]), atoi(argv[3]), corr);
    }
    if (cmd == "moment") return cmd_moment(atoi(argv[2]), atoi(argv[3]), atoi(argv[4]));
    if (cmd == "prand") {
        int nsamp = (argc >= 5) ? atoi(argv[4]) : 0;
        unsigned seed = (argc >= 6) ? (unsigned)strtoul(argv[5], nullptr, 10) : 1u;
        return cmd_prand(atoi(argv[2]), atoi(argv[3]), nsamp, seed);
    }
    if (cmd == "baseline") {
        int trials = (argc >= 5) ? atoi(argv[4]) : 400;
        unsigned seed = (argc >= 6) ? (unsigned)strtoul(argv[5], nullptr, 10) : 1u;
        return cmd_baseline(atoi(argv[2]), atoi(argv[3]), trials, seed);
    }
    if (cmd == "failscan") {
        int nsamp = (argc >= 5) ? atoi(argv[4]) : 0;
        unsigned seed = (argc >= 6) ? (unsigned)strtoul(argv[5], nullptr, 10) : 1u;
        int dump = (argc >= 7) ? atoi(argv[6]) : 0;
        return cmd_failscan(atoi(argv[2]), atoi(argv[3]), nsamp, seed, dump);
    }
    if (cmd == "checkf") return cmd_checkf(atoi(argv[2]), atoi(argv[3]), atoi(argv[4]));
    fprintf(stderr, "unknown command\n");
    return 1;
}
