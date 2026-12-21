// Wave 6A punctured Gram engine.
// Exact F3 ranks of E and G' = E^T E, origin degree, separators, duals.
// Build: g++ -O3 -std=c++17 -fopenmp -o /tmp/wave6a_engine engine.cpp
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <iostream>
#include <string>
#include <vector>
#ifdef _OPENMP
#include <omp.h>
#endif

using namespace std;
using Word = uint64_t;
using Vec = vector<int>;

static int wt(int x) { return __builtin_popcount((unsigned)x); }
static int md(int x) {
    x %= 3;
    return x < 0 ? x + 3 : x;
}

static int choose3[32][32];
static void init_choose3() {
    for (int n = 0; n < 32; ++n) {
        choose3[n][0] = 1;
        for (int i = 1; i <= n; ++i)
            choose3[n][i] = (choose3[n - 1][i] + choose3[n - 1][i - 1]) % 3;
    }
}

struct Block {
    Word one, two;
};
using Row = vector<Block>;

static int nblocks(int m) { return (m + 63) >> 6; }

static int read_cell(const Row &a, int i) {
    const Block b = a[i >> 6];
    return (int)((b.one >> (i & 63)) & 1) + 2 * (int)((b.two >> (i & 63)) & 1);
}
static int read_cell_b(const Block *a, int i) {
    Block b = a[i >> 6];
    return (int)((b.one >> (i & 63)) & 1) + 2 * (int)((b.two >> (i & 63)) & 1);
}
static void write_cell(Row &a, int i, int v) {
    Word bit = Word(1) << (i & 63);
    a[i >> 6].one &= ~bit;
    a[i >> 6].two &= ~bit;
    if (v == 1) a[i >> 6].one |= bit;
    if (v == 2) a[i >> 6].two |= bit;
}
static void write_cell_b(Block *a, int i, int v) {
    Word bit = Word(1) << (i & 63);
    a[i >> 6].one &= ~bit;
    a[i >> 6].two &= ~bit;
    if (v == 1) a[i >> 6].one |= bit;
    if (v == 2) a[i >> 6].two |= bit;
}

template <bool flip>
static void eliminate(Block *__restrict a, const Block *__restrict b, int len) {
    for (int j = 0; j < len; ++j) {
        Word p = a[j].one, m = a[j].two;
        Word s = flip ? b[j].one : b[j].two;
        Word t = flip ? b[j].two : b[j].one;
        Word z = ~(p | m), w = ~(s | t);
        a[j] = {(p & w) | (m & t) | (z & s), (m & w) | (p & s) | (z & t)};
    }
}
static void eliminate_row(Block *a, const Block *b, int len, int f) {
    if (f == 1) eliminate<false>(a, b, len);
    else if (f == 2) eliminate<true>(a, b, len);
}
static void scale2(Block *a, int len) {
    for (int j = 0; j < len; j++) {
        Word t = a[j].one;
        a[j].one = a[j].two;
        a[j].two = t;
    }
}

static void transform_f3(Vec &v, int sign) {
    int n = (int)v.size();
    for (int b = 1; b < n; b *= 2)
        for (int x = 0; x < n; ++x)
            if (x & b) v[x] = md(v[x] + sign * v[x ^ b]);
}

static vector<uint32_t> monomials_upto(int N, int K) {
    vector<uint32_t> cols;
    cols.push_back(0);
    int idx[32];
    for (int d = 1; d <= K; d++) {
        for (int i = 0; i < d; i++) idx[i] = i;
        for (;;) {
            uint32_t m = 0;
            for (int i = 0; i < d; i++) m |= 1u << idx[i];
            cols.push_back(m);
            int t = d - 1;
            while (t >= 0 && idx[t] == N - d + t) t--;
            if (t < 0) break;
            idx[t]++;
            for (int i = t + 1; i < d; i++) idx[i] = idx[i - 1] + 1;
        }
    }
    return cols;
}

static string read_qbits(int n) {
    string q;
    if (!(cin >> q)) {
        fprintf(stderr, "missing qbits\n");
        exit(1);
    }
    if ((int)q.size() != (1 << n) || q[0] != '0') {
        fprintf(stderr, "bad qbits n=%d size=%zu q0=%c\n", n, q.size(), q.empty() ? '?' : q[0]);
        exit(1);
    }
    return q;
}

static vector<char> zeros_mask_punctured(const string &q) {
    vector<char> z(q.size(), 0);
    for (size_t x = 1; x < q.size(); x++) z[x] = (q[x] == '0');
    return z;
}

// Super-zeta: out[U] = |{x in Z' : U subset x}|
static vector<int> moment_counts(int n, const vector<char> &zp) {
    int L = 1 << n;
    vector<int> a(L);
    for (int x = 0; x < L; x++) a[x] = zp[x] ? 1 : 0;
    for (int i = 0; i < n; i++) {
        int bit = 1 << i;
        for (int mask = 0; mask < L; mask++)
            if ((mask & bit) == 0) a[mask] += a[mask | bit];
    }
    return a;
}

static vector<int> moment_counts_weighted(int n, const vector<char> &zp, const vector<int> &diag) {
    int L = 1 << n;
    vector<int> a(L);
    for (int x = 0; x < L; x++) a[x] = zp[x] ? diag[x] : 0;
    for (int i = 0; i < n; i++) {
        int bit = 1 << i;
        for (int mask = 0; mask < L; mask++)
            if ((mask & bit) == 0) a[mask] += a[mask | bit];
    }
    return a;
}

struct GramFactor {
    int M = 0;
    int rank = 0;
    int len = 0;
    vector<uint32_t> cols;
    vector<Block> A;          // row-major M x len, after elimination (not fully RREF)
    vector<int> pivots;       // pivot columns
    vector<int> free_cols;
    vector<int> where;        // where[col] = pivot row or -1
};

static GramFactor factor_gram(const vector<uint32_t> &cols, const vector<int> &mom) {
    GramFactor G;
    G.M = (int)cols.size();
    G.cols = cols;
    G.len = nblocks(G.M);
    G.A.assign((size_t)G.M * G.len, Block{0, 0});
    G.where.assign(G.M, -1);
    for (int i = 0; i < G.M; i++) {
        Block *row = G.A.data() + (size_t)i * G.len;
        for (int j = 0; j < G.M; j++) {
            int v = md(mom[cols[i] | cols[j]]);
            if (v) write_cell_b(row, j, v);
        }
    }
    for (int col = 0; col < G.M; col++) {
        int piv = -1;
        for (int r = G.rank; r < G.M; r++)
            if (read_cell_b(G.A.data() + (size_t)r * G.len, col)) {
                piv = r;
                break;
            }
        if (piv < 0) {
            G.free_cols.push_back(col);
            continue;
        }
        if (piv != G.rank) {
            Block *rp = G.A.data() + (size_t)piv * G.len;
            Block *rr = G.A.data() + (size_t)G.rank * G.len;
            for (int j = 0; j < G.len; j++) swap(rp[j], rr[j]);
        }
        Block *prow = G.A.data() + (size_t)G.rank * G.len;
        if (read_cell_b(prow, col) == 2) scale2(prow, G.len);
#ifdef _OPENMP
#pragma omp parallel for schedule(static)
#endif
        for (int r = 0; r < G.M; r++) {
            if (r == G.rank) continue;
            Block *row = G.A.data() + (size_t)r * G.len;
            int f = read_cell_b(row, col);
            if (f) eliminate_row(row, prow, G.len, f);
        }
        G.where[col] = G.rank;
        G.pivots.push_back(col);
        G.rank++;
    }
    return G;
}

static int rank_gram_only(const vector<uint32_t> &cols, const vector<int> &mom) {
    int M = (int)cols.size();
    int len = nblocks(M);
    vector<Block> A((size_t)M * len, Block{0, 0});
    for (int i = 0; i < M; i++) {
        Block *row = A.data() + (size_t)i * len;
        int j = 0;
        for (int b = 0; b < len; b++) {
            Word one = 0, two = 0;
            for (int t = 0; t < 64 && j < M; t++, j++) {
                int v = mom[cols[i] | cols[j]] % 3;
                if (v == 1) one |= Word(1) << t;
                else if (v == 2) two |= Word(1) << t;
            }
            row[b] = {one, two};
        }
    }
    int rank = 0;
    for (int col = 0; col < M; col++) {
        int piv = -1;
        int sb = col >> 6, st = col & 63;
        for (int r = rank; r < M; r++) {
            const Block &bb = A[(size_t)r * len + sb];
            if (((bb.one | bb.two) >> st) & 1) {
                piv = r;
                break;
            }
        }
        if (piv < 0) continue;
        if (piv != rank) {
            Block *rp = A.data() + (size_t)piv * len;
            Block *rr = A.data() + (size_t)rank * len;
            for (int j = sb; j < len; j++) swap(rp[j], rr[j]);
        }
        Block *prow = A.data() + (size_t)rank * len;
        if (read_cell_b(prow, col) == 2) scale2(prow + sb, len - sb);
#ifdef _OPENMP
#pragma omp parallel for schedule(static)
#endif
        for (int r = rank + 1; r < M; r++) {
            Block *row = A.data() + (size_t)r * len;
            int f = read_cell_b(row, col);
            if (f) eliminate_row(row + sb, prow + sb, len - sb, f);
        }
        rank++;
    }
    return rank;
}

// True iff G' y = e_empty is solvable, i.e. ker(G') is orthogonal to e_empty
// and G' therefore certifies that the constant column is independent.
static bool gram_certifies_constant(const vector<uint32_t> &cols, const vector<int> &mom) {
    int M = (int)cols.size();
    int width = M + 1;
    int len = nblocks(width);
    vector<Block> A((size_t)M * len, Block{0, 0});
    for (int i = 0; i < M; i++) {
        Block *row = A.data() + (size_t)i * len;
        int j = 0;
        for (int b = 0; b < len; b++) {
            Word one = 0, two = 0;
            for (int t = 0; t < 64 && j < width; t++, j++) {
                int v = 0;
                if (j < M) v = mom[cols[i] | cols[j]] % 3;
                else if (i == 0) v = 1;
                if (v == 1) one |= Word(1) << t;
                else if (v == 2) two |= Word(1) << t;
            }
            row[b] = {one, two};
        }
    }
    int rank = 0;
    for (int col = 0; col < M; col++) {
        int piv = -1;
        for (int r = rank; r < M; r++)
            if (read_cell_b(A.data() + (size_t)r * len, col)) {
                piv = r;
                break;
            }
        if (piv < 0) continue;
        if (piv != rank) {
            Block *rp = A.data() + (size_t)piv * len;
            Block *rr = A.data() + (size_t)rank * len;
            for (int j = 0; j < len; j++) swap(rp[j], rr[j]);
        }
        Block *prow = A.data() + (size_t)rank * len;
        if (read_cell_b(prow, col) == 2) scale2(prow, len);
        for (int r = 0; r < M; r++) {
            if (r == rank) continue;
            Block *row = A.data() + (size_t)r * len;
            int f = read_cell_b(row, col);
            if (f) eliminate_row(row, prow, len, f);
        }
        rank++;
    }
    for (int r = 0; r < M; r++) {
        Block *row = A.data() + (size_t)r * len;
        bool nz = false;
        for (int c = 0; c < M; c++)
            if (read_cell_b(row, c)) {
                nz = true;
                break;
            }
        if (!nz && read_cell_b(row, M)) return false;
    }
    return true;
}

// Evaluate coefficient vector on the cube via zeta, return values mod 3.
static Vec eval_poly(int n, const vector<uint32_t> &cols, const vector<uint8_t> &c) {
    int L = 1 << n;
    Vec a(L, 0);
    for (int j = 0; j < (int)cols.size(); j++) a[cols[j]] = c[j];
    // subset zeta: a[x] = sum_{S subset x} c_S
    for (int i = 0; i < n; i++) {
        int bit = 1 << i;
        for (int mask = 0; mask < L; mask++)
            if (mask & bit) a[mask] = md(a[mask] + a[mask ^ bit]);
    }
    return a;
}

static int rank_evals_on_zeros(const vector<Vec> &evals, const vector<char> &zp) {
    if (evals.empty()) return 0;
    int R = (int)zp.size();
    // Collect punctured zero positions.
    vector<int> pts;
    pts.reserve(R);
    for (int x = 1; x < R; x++)
        if (zp[x]) pts.push_back(x);
    int m = (int)evals.size();
    int cols = (int)pts.size();
    if (cols == 0) return 0;
    int len = nblocks(cols);
    vector<Block> A((size_t)m * len, Block{0, 0});
#ifdef _OPENMP
#pragma omp parallel for schedule(static)
#endif
    for (int i = 0; i < m; i++) {
        Block *row = A.data() + (size_t)i * len;
        for (int j = 0; j < cols; j++) {
            int v = evals[i][pts[j]];
            if (v) write_cell_b(row, j, v);
        }
    }
    int rank = 0;
    for (int col = 0; col < cols && rank < m; col++) {
        int piv = -1;
        for (int r = rank; r < m; r++)
            if (read_cell_b(A.data() + (size_t)r * len, col)) {
                piv = r;
                break;
            }
        if (piv < 0) continue;
        if (piv != rank) {
            Block *rp = A.data() + (size_t)piv * len;
            Block *rr = A.data() + (size_t)rank * len;
            for (int j = 0; j < len; j++) swap(rp[j], rr[j]);
        }
        Block *prow = A.data() + (size_t)rank * len;
        if (read_cell_b(prow, col) == 2) scale2(prow, len);
#ifdef _OPENMP
#pragma omp parallel for schedule(static)
#endif
        for (int r = rank + 1; r < m; r++) {
            Block *row = A.data() + (size_t)r * len;
            int f = read_cell_b(row, col);
            if (f) eliminate_row(row, prow, len, f);
        }
        rank++;
    }
    return rank;
}

static void build_eval_row(const vector<uint32_t> &cols, int x, Row &row) {
    int M = (int)cols.size();
    int len = nblocks(M);
    row.assign(len, Block{0, 0});
    int j = 0;
    for (int b = 0; b < len; b++) {
        Word one = 0;
        for (int t = 0; t < 64 && j < M; t++, j++)
            if ((cols[j] & ~x) == 0) one |= Word(1) << t;
        row[b].one = one;
    }
}

static int rank_E_by_rows(int n, const vector<uint32_t> &cols, const vector<char> &zp) {
    int M = (int)cols.size();
    int len = nblocks(M);
    vector<Row> pivots;
    vector<int> leading;
    pivots.reserve(M);
    leading.reserve(M);
    int L = 1 << n;
    Row row;
    for (int x = 1; x < L; x++) {
        if (!zp[x]) continue;
        build_eval_row(cols, x, row);
        for (int p = 0; p < (int)pivots.size(); p++) {
            int f = read_cell(row, leading[p]);
            if (f) eliminate_row(row.data(), pivots[p].data(), len, f);
        }
        int lead = -1;
        for (int b = 0; b < len; b++) {
            Word bits = row[b].one | row[b].two;
            if (bits) {
                lead = b * 64 + __builtin_ctzll(bits);
                break;
            }
        }
        if (lead < 0) continue;
        if (read_cell(row, lead) == 2) scale2(row.data(), len);
        pivots.push_back(row);
        leading.push_back(lead);
        if ((int)pivots.size() == M) break;
    }
    return (int)pivots.size();
}

// Solve E c = 0 on Z' with c_empty = 1, i.e. a separator. Returns ANF coeffs or empty.
static vector<uint8_t> solve_separator_coeffs(int n, const vector<uint32_t> &cols, const vector<char> &zp) {
    int M = (int)cols.size();
    int len = nblocks(M + 1);  // last column is RHS: constant column equals 2 * nonconst combination? 
    // Equation: 1 + sum_{j>=1} c_j x^{S_j} = 0 on Z'  =>  sum_{j>=1} c_j E_j = -1 = 2
    int Mc = M - 1;
    if (Mc < 0) return {};
    // Build matrix with rows = zeros, cols = nonconst monomials, augmented RHS=2.
    // Use column-elimination on the fly with packed rows of zeros? Better: incremental
    // Gaussian elimination of the evaluation rows of nonconst monomials, tracking RHS.
    vector<int> pts;
    int L = 1 << n;
    for (int x = 1; x < L; x++)
        if (zp[x]) pts.push_back(x);
    int R = (int)pts.size();
    // If R is large, eliminate in row-echelon of the Mc+1 columns by processing zeros.
    int width = Mc + 1;
    int wlen = nblocks(width);
    vector<Row> pivots;
    vector<int> leading;
    Row row;
    for (int r = 0; r < R; r++) {
        int x = pts[r];
        row.assign(wlen, Block{0, 0});
        for (int j = 1; j < M; j++)
            if ((cols[j] & ~x) == 0) write_cell(row, j - 1, 1);
        write_cell(row, Mc, 2);
        for (int p = 0; p < (int)pivots.size(); p++) {
            int f = read_cell(row, leading[p]);
            if (f) eliminate_row(row.data(), pivots[p].data(), wlen, f);
        }
        int lead = -1;
        for (int b = 0; b < wlen; b++) {
            Word bits = row[b].one | row[b].two;
            if (bits) {
                lead = b * 64 + __builtin_ctzll(bits);
                break;
            }
        }
        if (lead < 0) continue;
        if (lead == Mc) return {};  // 0 = 1 inconsistency? lead at RHS means 0 = nonzero
        if (read_cell(row, lead) == 2) scale2(row.data(), wlen);
        pivots.push_back(row);
        leading.push_back(lead);
        if ((int)pivots.size() == Mc) break;
    }
    // Check remaining consistency: if any pivot is RHS-only, fail. Already handled.
    // Back-substitute free vars = 0.
    vector<uint8_t> c(M, 0);
    c[0] = 1;
    vector<int> val(Mc, 0);
    // pivots may not be fully reduced; do reverse substitution using stored rows.
    // First, reduce to RREF-like by back elimination.
    for (int i = (int)pivots.size() - 1; i >= 0; --i) {
        for (int k = 0; k < i; k++) {
            int f = read_cell(pivots[k], leading[i]);
            if (f) eliminate_row(pivots[k].data(), pivots[i].data(), wlen, f);
        }
    }
    vector<char> assigned(Mc, 0);
    for (int i = 0; i < (int)pivots.size(); i++) {
        int lead = leading[i];
        int s = read_cell(pivots[i], Mc);
        val[lead] = s;
        assigned[lead] = 1;
        c[lead + 1] = (uint8_t)s;
    }
    // Verify
    for (int x : pts) {
        int s = 1;
        for (int j = 1; j < M; j++)
            if ((cols[j] & ~x) == 0) s += c[j];
        if (md(s) != 0) return {};
    }
    return c;
}

static Vec coeffs_to_values(int n, const vector<uint32_t> &cols, const vector<uint8_t> &c) {
    return eval_poly(n, cols, c);
}

// Dual on Z': nonconst moments vanish, total mass nonzero. mu(0) unused.
static vector<uint8_t> extract_dual_zp(int n, int K, const vector<char> &zp) {
    auto cols = monomials_upto(n, K);
    int M = (int)cols.size();
    vector<int> pts;
    int L = 1 << n;
    for (int x = 1; x < L; x++)
        if (zp[x]) pts.push_back(x);
    int nZ = (int)pts.size();
    if (nZ == 0) return {};
    // Unknowns: mu on each punctured zero. Equations: for each monomial S,
    // sum_{S subset x} mu(x) = 0 for S nonempty, and we want constant moment free/nonzero.
    // Matrix M rows x nZ cols. Cap memory.
    if ((long long)M * nZ > 400000000LL) return {};
    int width = nZ + 1;
    int len = nblocks(width);
    vector<Block> A((size_t)M * len, Block{0, 0});
    for (int e = 0; e < M; e++) {
        Block *row = A.data() + (size_t)e * len;
        uint32_t m = cols[e];
        for (int v = 0; v < nZ; v++)
            if ((pts[v] & m) == m) write_cell_b(row, v, 1);
        if (m == 0) write_cell_b(row, nZ, 1);  // want sum mu = 1
    }
    int rank = 0;
    vector<int> where(nZ, -1);
    for (int col = 0; col < nZ && rank < M; col++) {
        int piv = -1;
        for (int r = rank; r < M; r++)
            if (read_cell_b(A.data() + (size_t)r * len, col)) {
                piv = r;
                break;
            }
        if (piv < 0) continue;
        if (piv != rank) {
            Block *rp = A.data() + (size_t)piv * len;
            Block *rr = A.data() + (size_t)rank * len;
            for (int j = 0; j < len; j++) swap(rp[j], rr[j]);
        }
        Block *prow = A.data() + (size_t)rank * len;
        if (read_cell_b(prow, col) == 2) scale2(prow, len);
#ifdef _OPENMP
#pragma omp parallel for schedule(static)
#endif
        for (int r = 0; r < M; r++) {
            if (r == rank) continue;
            Block *row = A.data() + (size_t)r * len;
            int f = read_cell_b(row, col);
            if (f) eliminate_row(row, prow, len, f);
        }
        where[col] = rank++;
    }
    // If constant-moment equation is inconsistent with the others, no dual with sum=1.
    // Check whether RHS can be satisfied. After elimination, look at rows that are zero
    // on mu variables.
    bool ok = true;
    for (int r = 0; r < M; r++) {
        Block *row = A.data() + (size_t)r * len;
        bool nz = false;
        for (int c = 0; c < nZ; c++)
            if (read_cell_b(row, c)) {
                nz = true;
                break;
            }
        if (!nz && read_cell_b(row, nZ)) ok = false;
    }
    if (!ok) {
        // Try sum mu = 2
        // Rebuild quickly by flipping RHS: easier to re-extract not implemented; signal fail.
        return {};
    }
    vector<uint8_t> mu(L, 0);
    for (int c = 0; c < nZ; c++)
        if (where[c] >= 0) mu[pts[c]] = (uint8_t)read_cell_b(A.data() + (size_t)where[c] * len, nZ);
    int mass = 0;
    for (int x = 1; x < L; x++) mass += mu[x];
    if (md(mass) == 0) return {};
    return mu;
}

static Vec solve_sep(int n, const string &q, int k, char allowed) {
    const int L = 1 << n;
    Vec index(L, -1), col;
    for (int j = k; j > 0; --j)
        for (int u = 1; u < L; ++u)
            if (wt(u) == j && q[u] == allowed) {
                index[u] = (int)col.size();
                col.push_back(u);
            }
    int last = (int)col.size(), len = 1 + (last >> 6);
    index[0] = last;
    vector<Row> pivot(last);
    Vec leading(last);
    for (int w = k + 1; w <= n; ++w) {
        int coeff[32] = {};
        for (int i = 0; i <= k; ++i)
            coeff[i] = choose3[w - i - 1][k - i] * (1 + ((k - i) & 1)) % 3;
        for (int x = 1; x < L; ++x) {
            if (wt(x) != w || q[x] == allowed) continue;
            Row row(len);
            for (int u = x; u; u = (u - 1) & x)
                if (index[u] >= 0) write_cell(row, index[u], coeff[wt(u)]);
            write_cell(row, last, coeff[0]);
            int b = 0;
            while (true) {
                while (b < len && !(row[b].one | row[b].two)) ++b;
                if (b == len) break;
                int i = b * 64 + __builtin_ctzll(row[b].one | row[b].two);
                if (i == last) return {};
                int v = read_cell(row, i);
                if (!leading[i]) {
                    leading[i] = v;
                    pivot[i] = std::move(row);
                    break;
                }
                if (leading[i] == v)
                    eliminate<false>(row.data() + b, pivot[i].data() + b, len - b);
                else
                    eliminate<true>(row.data() + b, pivot[i].data() + b, len - b);
            }
        }
    }
    Vec values(L);
    values[0] = 1;
    if (allowed == '1')
        for (int i = last - 1; i >= 0 && wt(col[i]) == 1; --i) {
            if (!leading[i]) {
                values[col[i]] = 1;
                break;
            }
        }
    for (int i = last - 1; i >= 0; --i) {
        if (!leading[i]) continue;
        int s = read_cell(pivot[i], last);
        for (int j = i + 1; j < last; ++j)
            s += read_cell(pivot[i], j) * values[col[j]];
        values[col[i]] = s * (3 - leading[i]) % 3;
    }
    transform_f3(values, 2);
    for (int x = 0; x < L; ++x)
        if (wt(x) > k) values[x] = 0;
    transform_f3(values, 1);
    if (values[0] != 1) return {};
    for (int x = 1; x < L; ++x)
        if (q[x] != allowed && values[x]) return {};
    return values;
}

static int origin_degree(int n, const string &q, Vec *sep_out) {
    int k = n / 2;
    Vec p = solve_sep(n, q, k, '1'), g;
    if (p.empty()) {
        do {
            ++k;
            p = solve_sep(n, q, k, '1');
        } while (p.empty() && k < n);
        if (p.empty()) {
            k = n;
            p.assign(1 << n, 0);
            p[0] = 1;
        }
        g = solve_sep(n, q, n - k, '0');
    } else {
        while ((g = solve_sep(n, q, n - k, '0')).empty()) {
            --k;
            p = solve_sep(n, q, k, '1');
            if (p.empty() || k <= 0) break;
        }
    }
    if (sep_out) *sep_out = p;
    return k;
}

static int anf_degree_f3_values(const Vec &P) {
    Vec a = P;
    int L = (int)a.size();
    int n = 0;
    while ((1 << n) < L) n++;
    for (int i = 0; i < n; i++) {
        int bit = 1 << i;
        for (int m = 0; m < L; m++)
            if (m & bit) a[m] = md(a[m] - a[m ^ bit]);
    }
    int deg = 0;
    for (int m = 0; m < L; m++)
        if (a[m]) deg = max(deg, wt(m));
    return deg;
}

struct RankReport {
    int N, K, M, zeros;
    int rankE, rankG, delta;
    int o;
    int det_nonzero;
    int g_certifies;
    int const_in_span;
    int weighted_rank;
    int weighted_full;
};

static RankReport analyze_qk(int n, const string &q, int K, int known_o, bool do_weighted) {
    RankReport R{};
    R.N = n;
    R.K = K;
    auto cols = monomials_upto(n, K);
    R.M = (int)cols.size();
    auto zp = zeros_mask_punctured(q);
    R.zeros = 0;
    for (char v : zp) R.zeros += v;
    auto mom = moment_counts(n, zp);
    R.rankG = rank_gram_only(cols, mom);
    R.det_nonzero = (R.rankG == R.M);
    R.g_certifies = R.det_nonzero || gram_certifies_constant(cols, mom);

    if (R.rankG == R.M) R.rankE = R.M;
    else R.rankE = rank_E_by_rows(n, cols, zp);
    R.delta = R.rankE - R.rankG;
    if (R.delta < 0) {
        fprintf(stderr, "NEGATIVE_DELTA n=%d K=%d rankE=%d rankG=%d\n", n, K, R.rankE, R.rankG);
        R.delta = 0;
    }

    // constant in span of nonconst columns on Z' iff o <= K
    if (known_o >= 0) {
        R.o = known_o;
        R.const_in_span = (known_o <= K);
    } else {
        auto sep = solve_separator_coeffs(n, cols, zp);
        R.const_in_span = !sep.empty();
        R.o = -1;
    }

    R.weighted_rank = R.rankG;
    R.weighted_full = (R.rankG == R.M);
    if (do_weighted && R.rankG < R.rankE) {
        int L = 1 << n;
        int best = R.rankG;
        // Structured weights: a few coordinate characters in {1,2} = {+1,-1} in F3.
        int trials = min(n, 4);
        for (int t = 0; t < trials; t++) {
            vector<int> diag(L, 1);
            for (int x = 0; x < L; x++)
                if (x & (1 << t)) diag[x] = 2;
            auto wm = moment_counts_weighted(n, zp, diag);
            int wr = rank_gram_only(cols, wm);
            best = max(best, wr);
            if (best == R.rankE) break;
        }
        if (best < R.rankE && n >= 2) {
            vector<int> diag(L, 1);
            for (int x = 0; x < L; x++)
                if ((x & 1) && (x & 2)) diag[x] = 2;
            auto wm = moment_counts_weighted(n, zp, diag);
            best = max(best, rank_gram_only(cols, wm));
        }
        R.weighted_rank = best;
        R.weighted_full = (best == R.rankE);
    }
    return R;
}

static void print_report(const string &name, const RankReport &R) {
    printf("%s\t%d\t%d\t%d\t%d\t%d\t%d\t%d\t%d\t%d\t%d\t%d\t%d\t%d\n",
           name.c_str(), R.N, R.K, R.M, R.rankE, R.rankG, R.delta, R.o, R.zeros,
           R.det_nonzero, R.g_certifies, R.const_in_span, R.weighted_rank, R.weighted_full);
}

static void emit_separator(const string &path, int n, const Vec &P) {
    FILE *f = fopen(path.c_str(), "w");
    if (!f) return;
    fprintf(f, "SEP %d %d\n", n, (int)P.size());
    for (int v : P) fputc('0' + v, f);
    fputc('\n', f);
    fclose(f);
}

static void emit_dual(const string &path, int n, const vector<uint8_t> &mu) {
    int supp = 0;
    for (uint8_t v : mu) supp += v != 0;
    FILE *f = fopen(path.c_str(), "w");
    if (!f) return;
    fprintf(f, "DUAL %d %d\n", n, supp);
    for (int x = 0; x < (int)mu.size(); x++)
        if (mu[x]) fprintf(f, "%d %d\n", x, mu[x]);
    fclose(f);
}

static int cmd_origin(int n, const string &cert_prefix) {
    string q = read_qbits(n);
    Vec sep;
    int o = origin_degree(n, q, &sep);
    printf("ORIGIN %d %d degP %d\n", n, o, anf_degree_f3_values(sep));
    if (!cert_prefix.empty()) emit_separator(cert_prefix + ".sep", n, sep);
    return 0;
}

static int cmd_analyze(int n, int K, int known_o, int weighted, const string &name) {
    string q = read_qbits(n);
    auto R = analyze_qk(n, q, K, known_o, weighted);
    print_report(name, R);
    return 0;
}

static int cmd_cert(int n, int K, const string &prefix) {
    string q = read_qbits(n);
    auto cols = monomials_upto(n, K);
    auto zp = zeros_mask_punctured(q);
    auto sep = solve_separator_coeffs(n, cols, zp);
    if (!sep.empty()) {
        Vec P = coeffs_to_values(n, cols, sep);
        emit_separator(prefix + ".sepK", n, P);
        printf("CERT_SEP %d %d\n", n, K);
        return 0;
    }
    auto mu = extract_dual_zp(n, K, zp);
    if (mu.empty()) {
        // retry mass 2 by scaling later in verifier; try flipping nothing
        printf("CERT_FAIL %d %d\n", n, K);
        return 2;
    }
    emit_dual(prefix + ".dualK", n, mu);
    printf("CERT_DUAL %d %d\n", n, K);
    return 0;
}

static int cmd_header() {
    printf("family\tN\tK\tM\trank_E\trank_G\tDelta\to\tzeros\tdet_nonzero\tg_certifies\tconst_in_span\tweighted_rank\tweighted_full\n");
    return 0;
}

int main(int argc, char **argv) {
    init_choose3();
#ifdef _OPENMP
    if (!getenv("OMP_NUM_THREADS")) omp_set_num_threads(4);
#endif
    if (argc < 2) {
        fprintf(stderr, "usage: engine origin|analyze|cert|header ...\n");
        return 1;
    }
    string cmd = argv[1];
    if (cmd == "header") return cmd_header();
    if (cmd == "origin") {
        int n = atoi(argv[2]);
        string pref = argc >= 4 ? argv[3] : "";
        return cmd_origin(n, pref);
    }
    if (cmd == "analyze") {
        int n = atoi(argv[2]), K = atoi(argv[3]);
        int known_o = argc >= 5 ? atoi(argv[4]) : -1;
        int weighted = argc >= 6 ? atoi(argv[5]) : 1;
        string name = argc >= 7 ? argv[6] : "q";
        return cmd_analyze(n, K, known_o, weighted, name);
    }
    if (cmd == "cert") {
        int n = atoi(argv[2]), K = atoi(argv[3]);
        string pref = argv[4];
        return cmd_cert(n, K, pref);
    }
    fprintf(stderr, "unknown command\n");
    return 1;
}
