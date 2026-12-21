// Wave 6D: higher-degree origin scaling, punctured evaluation rank,
// and punctured Gram G' = E^T E over F_3.
// Build: g++ -O3 -std=c++17 -fopenmp -o /tmp/wave6d_engine engine.cpp
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <iostream>
#include <random>
#include <string>
#include <vector>
#ifdef _OPENMP
#include <omp.h>
#endif

using namespace std;
using u32 = uint32_t;
using u64 = uint64_t;

static int wt(u32 x) { return __builtin_popcount(x); }
static int md(int x) {
    x %= 3;
    return x < 0 ? x + 3 : x;
}

static int C2[81][81];
static int C3[81][81];
static void init_binom() {
    for (int n = 0; n <= 80; n++) {
        C2[n][0] = 1;
        C3[n][0] = 1;
        for (int k = 1; k <= n; k++) {
            C2[n][k] = (C2[n - 1][k] + C2[n - 1][k - 1]) & 1;
            C3[n][k] = (C3[n - 1][k] + C3[n - 1][k - 1]) % 3;
        }
    }
}

static int q_sym_weight(int w, int d) {
    int s = 0;
    for (int k = 1; k <= d; k++) s ^= C2[w][k];
    return s;
}

static int binom_ll_mod3(long long n, int k) {
    if (k < 0 || n < k) return 0;
    // Lucas mod 3, n up to 80.
    int r = 1;
    while (n || k) {
        int ni = (int)(n % 3), ki = k % 3;
        if (ki > ni) return 0;
        r = (r * C3[ni][ki]) % 3;
        n /= 3;
        k /= 3;
    }
    return r;
}

// -------------------- packed F_3 rows --------------------
struct Word {
    u64 p = 0, n = 0;
};
struct Row {
    vector<Word> w;
    void init(int m) { w.assign((m + 63) / 64, Word()); }
    int get(int j) const {
        const Word &b = w[j >> 6];
        return (int)((b.p >> (j & 63)) & 1) + 2 * (int)((b.n >> (j & 63)) & 1);
    }
    void set(int j, int c) {
        Word &b = w[j >> 6];
        u64 bit = 1ULL << (j & 63);
        b.p &= ~bit;
        b.n &= ~bit;
        if (c == 1) b.p |= bit;
        if (c == 2) b.n |= bit;
    }
};

static void addrow(Word *__restrict a, const Word *__restrict b, int len, bool minus) {
    for (int i = 0; i < len; i++) {
        u64 p = a[i].p, n = a[i].n, r = minus ? b[i].n : b[i].p, s = minus ? b[i].p : b[i].n;
        u64 z = ~(p | n), w = ~(r | s);
        a[i] = {(p & w) | (r & z) | (n & s), (n & w) | (s & z) | (p & r)};
    }
}

static int rank_rows(vector<Row> &a, int m, vector<Row> *kernel = nullptr) {
    int w = (m + 63) / 64;
    vector<int> piv, fre;
    int r = 0;
    for (int j = 0; j < m; j++) {
        int t = r;
        while (t < (int)a.size() && !a[t].get(j)) t++;
        if (t == (int)a.size()) {
            fre.push_back(j);
            continue;
        }
        swap(a[t], a[r]);
        if (a[r].get(j) == 2)
            for (auto &b : a[r].w) swap(b.p, b.n);
        int s = j >> 6;
        for (int i = r + 1; i < (int)a.size(); i++) {
            int v = a[i].get(j);
            if (v) addrow(a[i].w.data() + s, a[r].w.data() + s, w - s, v == 1);
        }
        piv.push_back(j);
        r++;
        if (r == (int)a.size()) {
            for (int k = j + 1; k < m; k++) fre.push_back(k);
            break;
        }
    }
    if (kernel) {
        kernel->clear();
        // Rebuild a dense RREF is unnecessary: free columns give a kernel
        // only after full RREF. Do a second clean RREF pass on a copy.
    }
    (void)piv;
    return r;
}

static int rank_matrix(vector<Row> a, int m) { return rank_rows(a, m, nullptr); }

// Full RREF kernel. Input rows are consumed.
static vector<Row> kernel_basis(vector<Row> a, int m) {
    int nrows = (int)a.size();
    int w = (m + 63) / 64;
    vector<int> piv_of_row(nrows, -1);
    vector<int> row_of_piv(m, -1);
    int r = 0;
    for (int j = 0; j < m && r < nrows; j++) {
        int t = r;
        while (t < nrows && !a[t].get(j)) t++;
        if (t == nrows) continue;
        swap(a[t], a[r]);
        if (a[r].get(j) == 2)
            for (auto &b : a[r].w) swap(b.p, b.n);
        int s = j >> 6;
        for (int i = 0; i < nrows; i++) {
            if (i == r) continue;
            int v = a[i].get(j);
            if (v) addrow(a[i].w.data() + s, a[r].w.data() + s, w - s, v == 1);
        }
        piv_of_row[r] = j;
        row_of_piv[j] = r;
        r++;
    }
    vector<Row> ker;
    for (int j = 0; j < m; j++) {
        if (row_of_piv[j] >= 0) continue;
        Row x;
        x.init(m);
        x.set(j, 1);
        for (int i = 0; i < r; i++) {
            int pc = piv_of_row[i];
            int v = a[i].get(j);
            // pivot row: x_pc + sum_{free} a[i,free] x_free = 0
            // so x_pc = - a[i,j] since x_j=1 and other free 0
            x.set(pc, md(-v));
        }
        ker.push_back(std::move(x));
    }
    return ker;
}

static vector<int> monomials_upto(int N, int K) {
    vector<int> cols;
    int L = 1 << N;
    cols.reserve(L);
    for (int s = 0; s < L; s++)
        if (wt((u32)s) <= K) cols.push_back(s);
    return cols;
}

static int M_of(int N, int K) {
    int m = 0;
    for (int s = 0; s < (1 << N); s++)
        if (wt((u32)s) <= K) m++;
    return m;
}

// -------------------- q families --------------------
static void anf_to_table(int N, vector<int> &a) {
    for (int i = 0; i < N; i++) {
        int bit = 1 << i;
        for (int x = 0; x < (1 << N); x++)
            if (x & bit) a[x] ^= a[x ^ bit];
    }
}

static int degree_of(int N, const vector<int> &q) {
    vector<int> a = q;
    // Mobius
    for (int i = 0; i < N; i++) {
        int bit = 1 << i;
        for (int x = 0; x < (1 << N); x++)
            if (x & bit) a[x] ^= a[x ^ bit];
    }
    int d = 0;
    for (int x = 0; x < (1 << N); x++)
        if (a[x]) d = max(d, wt((u32)x));
    return d;
}

static vector<int> make_sym(int N, int d) {
    vector<int> q(1 << N);
    for (int x = 0; x < (1 << N); x++) q[x] = q_sym_weight(wt((u32)x), d);
    q[0] = 0;
    return q;
}

static vector<int> make_e2(int N) {
    vector<int> q(1 << N);
    for (int x = 0; x < (1 << N); x++) q[x] = C2[wt((u32)x)][2];
    return q;
}

static vector<int> make_parity(int N) {
    vector<int> q(1 << N);
    for (int x = 0; x < (1 << N); x++) q[x] = wt((u32)x) & 1;
    return q;
}

static vector<int> make_random(int N, int d, uint64_t seed) {
    mt19937_64 rng(seed);
    vector<int> anf(1 << N, 0);
    vector<int> tops;
    for (int s = 1; s < (1 << N); s++) {
        int w = wt((u32)s);
        if (w > d) continue;
        anf[s] = (int)(rng() & 1);
        if (w == d) tops.push_back(s);
    }
    bool any = false;
    for (int s : tops) any |= anf[s];
    if (!any && !tops.empty()) anf[tops[rng() % tops.size()]] = 1;
    anf[0] = 0;
    anf_to_table(N, anf);
    anf[0] = 0;
    return anf;
}

static vector<int> make_lowcube(int N, int d, uint64_t seed) {
    mt19937_64 rng(seed);
    vector<int> anf(1 << N, 0);
    vector<int> coords(N);
    for (int i = 0; i < N; i++) coords[i] = i;
    shuffle(coords.begin(), coords.end(), rng);
    int blocks = max(1, N / d);
    for (int b = 0; b < blocks; b++) {
        int mask = 0;
        for (int j = 0; j < d; j++) {
            int idx = b * d + j;
            if (idx >= N) break;
            mask |= 1 << coords[idx];
        }
        if (wt((u32)mask) == d) anf[mask] = 1;
    }
    // sparse lower terms
    for (int s = 1; s < (1 << N); s++) {
        int w = wt((u32)s);
        if (w >= 1 && w < d && (rng() % 7 == 0)) anf[s] = 1;
    }
    anf[0] = 0;
    anf_to_table(N, anf);
    anf[0] = 0;
    return anf;
}

static vector<int> random_gl_rows(int N, uint64_t seed) {
    mt19937_64 rng(seed);
    while (true) {
        vector<int> rows(N);
        for (int i = 0; i < N; i++) rows[i] = 1 + (int)(rng() % ((1u << N) - 1));
        vector<int> basis;
        bool ok = true;
        for (int v : rows) {
            int x = v;
            for (int b : basis) x = min(x, x ^ b);
            if (!x) {
                ok = false;
                break;
            }
            basis.push_back(x);
            sort(basis.begin(), basis.end(), greater<int>());
        }
        if (ok) return rows;
    }
}

static vector<int> apply_gl(const vector<int> &q, int N, const vector<int> &rows) {
    vector<int> out(1 << N);
    for (int x = 0; x < (1 << N); x++) {
        int y = 0;
        for (int i = 0; i < N; i++)
            if (__builtin_parity((unsigned)(rows[i] & x))) y |= 1 << i;
        out[x] = q[y];
    }
    out[0] = 0;
    return out;
}

static vector<int> make_gl(int N, int d, uint64_t seed) {
    auto base = make_sym(N, d);
    auto rows = random_gl_rows(N, seed);
    return apply_gl(base, N, rows);
}

// -------------------- origin interpolation --------------------
static int choose3_small[21][21];
static void init_choose3_small() {
    for (int n = 0; n <= 20; n++) {
        choose3_small[n][0] = 1;
        for (int i = 1; i <= n; i++)
            choose3_small[n][i] = (choose3_small[n - 1][i] + choose3_small[n - 1][i - 1]) % 3;
    }
}

struct Block {
    u64 one, two;
};
using IRow = vector<Block>;

static int read_cell(const IRow &a, int i) {
    const Block b = a[i >> 6];
    return (int)((b.one >> (i & 63)) & 1) + 2 * (int)((b.two >> (i & 63)) & 1);
}
static void write_cell(IRow &a, int i, int v) {
    u64 bit = 1ULL << (i & 63);
    a[i >> 6].one &= ~bit;
    a[i >> 6].two &= ~bit;
    if (v == 1) a[i >> 6].one |= bit;
    if (v == 2) a[i >> 6].two |= bit;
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
static void transform(vector<int> &v, int sign) {
    for (int b = 1; b < (int)v.size(); b *= 2)
        for (int x = 0; x < (int)v.size(); ++x)
            if (x & b) v[x] = md(v[x] + sign * v[x ^ b]);
}

static vector<int> solve_sep(int n, const vector<int> &q, int k, int allowed) {
    const int M = 1 << n;
    vector<int> index(M, -1), col;
    for (int j = k; j > 0; --j)
        for (int u = 1; u < M; ++u)
            if (wt((u32)u) == j && q[u] == allowed) {
                index[u] = (int)col.size();
                col.push_back(u);
            }
    int last = (int)col.size(), len = 1 + (last >> 6);
    index[0] = last;
    vector<IRow> pivot(last);
    vector<int> leading(last, 0);
    for (int w = k + 1; w <= n; ++w) {
        int coeff[21] = {};
        for (int i = 0; i <= k; ++i)
            coeff[i] = choose3_small[w - i - 1][k - i] * (1 + ((k - i) & 1)) % 3;
        for (int x = 1; x < M; ++x) {
            if (wt((u32)x) != w || q[x] == allowed) continue;
            IRow row(len);
            for (int u = x; u; u = (u - 1) & x)
                if (index[u] >= 0) write_cell(row, index[u], coeff[wt((u32)u)]);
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
    vector<int> values(M);
    values[0] = 1;
    if (allowed == 1)
        for (int i = last - 1; i >= 0 && wt((u32)col[i]) == 1; --i) {
            if (!leading[i]) {
                values[col[i]] = 1;
                break;
            }
        }
    for (int i = last - 1; i >= 0; --i) {
        if (!leading[i]) continue;
        int s = read_cell(pivot[i], last);
        for (int j = i + 1; j < last; ++j) s += read_cell(pivot[i], j) * values[col[j]];
        values[col[i]] = md(s * (3 - leading[i]));
    }
    transform(values, 2);
    for (int x = 0; x < M; ++x)
        if (wt((u32)x) > k) values[x] = 0;
    transform(values, 1);
    if (values[0] != 1) return {};
    for (int x = 1; x < M; ++x)
        if (q[x] != allowed && values[x]) return {};
    return values;
}

static int origin_degree(int n, const vector<int> &q, vector<int> *sep_out = nullptr) {
    if (n < 1 || n > 20) return -1;
    // Scan upward. A separator of degree K exists iff the complementary
    // gate of degree n-K exists, but the upward scan avoids a huge first
    // system when the true degree is well below n/2.
    for (int k = 0; k <= n; k++) {
        auto p = solve_sep(n, q, k, 1);
        if (!p.empty()) {
            if (sep_out) *sep_out = p;
            return k;
        }
    }
    return -1;
}

// -------------------- ranks --------------------
struct RankInfo {
    int N = 0, K = 0, M = 0;
    int zeros = 0;
    int rankE = 0, rankG = 0, rankE0 = 0;
    int ker = 0, delta = 0;
    int sep = 0;  // 1 if origin separator of degree <=K exists
    int ker_trapped = 0;
};

static RankInfo compute_rank(int N, const vector<int> &q, int K, bool want_kernel,
                             vector<Row> *ker_out) {
    RankInfo R;
    R.N = N;
    R.K = K;
    auto cols = monomials_upto(N, K);
    int M = (int)cols.size();
    R.M = M;
    int L = 1 << N;
    vector<int> zeros;
    zeros.reserve(L);
    for (int x = 1; x < L; x++)
        if (!q[x]) zeros.push_back(x);
    R.zeros = (int)zeros.size();

    // rank(E) by incremental insertion, stop at full rank.
    vector<Row> ech;
    ech.reserve(M);
    int rankE = 0;
    auto reduce_insert = [&](Row row) {
        for (int i = 0; i < rankE; i++) {
            int pc = -1;
            // pivot column of ech[i] is the first nonzero; stored implicitly
            // by construction: we keep rows in pivot order and remember pivots.
        }
        (void)row;
    };
    (void)reduce_insert;

    vector<int> pivots;
    vector<Row> basis;
    basis.reserve(M);
    pivots.reserve(M);
    auto insert = [&](Row &row) {
        int wds = (M + 63) / 64;
        for (int i = 0; i < rankE; i++) {
            int pc = pivots[i];
            int v = row.get(pc);
            if (!v) continue;
            int s = pc >> 6;
            addrow(row.w.data() + s, basis[i].w.data() + s, wds - s, v == 1);
        }
        int pc = -1;
        for (int j = 0; j < M; j++)
            if (row.get(j)) {
                pc = j;
                break;
            }
        if (pc < 0) return;
        if (row.get(pc) == 2)
            for (auto &b : row.w) swap(b.p, b.n);
        // clear this pivot from previous basis rows
        int s = pc >> 6;
        for (int i = 0; i < rankE; i++) {
            int v = basis[i].get(pc);
            if (v) addrow(basis[i].w.data() + s, row.w.data() + s, wds - s, v == 1);
        }
        pivots.push_back(pc);
        basis.push_back(std::move(row));
        rankE++;
    };

    for (int x : zeros) {
        if (rankE == M) break;
        Row row;
        row.init(M);
        for (int j = 0; j < M; j++)
            if ((x & cols[j]) == cols[j]) row.set(j, 1);
        insert(row);
    }
    R.rankE = rankE;
    R.ker = M - rankE;

    // origin row
    int rankE0 = rankE;
    {
        Row origin;
        origin.init(M);
        origin.set(0, 1);  // constant monomial is cols[0]==0
        int wds = (M + 63) / 64;
        for (int i = 0; i < rankE; i++) {
            int pc = pivots[i];
            int v = origin.get(pc);
            if (!v) continue;
            int s = pc >> 6;
            addrow(origin.w.data() + s, basis[i].w.data() + s, wds - s, v == 1);
        }
        bool nonzero = false;
        for (int j = 0; j < M; j++)
            if (origin.get(j)) {
                nonzero = true;
                break;
            }
        if (nonzero) rankE0 = rankE + 1;
    }
    R.rankE0 = rankE0;
    R.sep = (rankE0 > rankE) ? 1 : 0;
    R.ker_trapped = (R.ker > 0 && !R.sep) ? 1 : 0;

    // G' via superset zeta of the punctured zero indicator, values mod 3.
    vector<int> f(L, 0);
    for (int x : zeros) f[x] = 1;
    for (int i = 0; i < N; i++) {
        int bit = 1 << i;
        for (int mask = 0; mask < L; mask++)
            if (!(mask & bit)) f[mask] += f[mask | bit];
    }
    for (int mask = 0; mask < L; mask++) f[mask] %= 3;

    vector<Row> G(M);
    for (int i = 0; i < M; i++) {
        G[i].init(M);
        for (int j = 0; j < M; j++) G[i].set(j, f[cols[i] | cols[j]]);
    }
    R.rankG = rank_matrix(G, M);
    R.delta = R.rankE - R.rankG;

    if (want_kernel && ker_out && R.ker > 0 && R.ker <= 12 && M <= 4000) {
        vector<Row> rows;
        rows.reserve(zeros.size());
        for (int x : zeros) {
            Row row;
            row.init(M);
            for (int j = 0; j < M; j++)
                if ((x & cols[j]) == cols[j]) row.set(j, 1);
            rows.push_back(std::move(row));
        }
        *ker_out = kernel_basis(std::move(rows), M);
    }
    return R;
}

// -------------------- symmetric o_sym and block Gram --------------------
static int o_sym(int N, int d) {
    vector<int> zeros;
    for (int w = 1; w <= N; w++)
        if (!q_sym_weight(w, d)) zeros.push_back(w);
    if (zeros.empty()) return 0;
    for (int K = 1; K <= N; K++) {
        // variables c1..cK, rhs = -1 = 2
        vector<vector<int>> A(zeros.size(), vector<int>(K + 1));
        for (size_t i = 0; i < zeros.size(); i++) {
            for (int j = 1; j <= K; j++) A[i][j - 1] = C3[zeros[i]][j];
            A[i][K] = 2;
        }
        int r = 0;
        for (int c = 0; c < K; c++) {
            int piv = -1;
            for (int i = r; i < (int)A.size(); i++)
                if (A[i][c]) {
                    piv = i;
                    break;
                }
            if (piv < 0) continue;
            swap(A[r], A[piv]);
            int inv = A[r][c] == 1 ? 1 : 2;
            for (int j = c; j <= K; j++) A[r][j] = (A[r][j] * inv) % 3;
            for (int i = 0; i < (int)A.size(); i++) {
                if (i == r || !A[i][c]) continue;
                int f = A[i][c];
                for (int j = c; j <= K; j++) A[i][j] = md(A[i][j] - f * A[r][j]);
            }
            r++;
        }
        bool ok = true;
        for (auto &row : A) {
            bool z = true;
            for (int j = 0; j < K; j++)
                if (row[j]) z = false;
            if (z && row[K]) ok = false;
        }
        if (ok) return K;
    }
    return N;
}

static int rank_small(vector<vector<int>> A) {
    if (A.empty()) return 0;
    int n = (int)A.size(), m = (int)A[0].size();
    int r = 0;
    for (int c = 0; c < m && r < n; c++) {
        int piv = -1;
        for (int i = r; i < n; i++)
            if (A[i][c]) {
                piv = i;
                break;
            }
        if (piv < 0) continue;
        swap(A[r], A[piv]);
        int inv = A[r][c] == 1 ? 1 : 2;
        for (int j = c; j < m; j++) A[r][j] = (A[r][j] * inv) % 3;
        for (int i = 0; i < n; i++) {
            if (i == r || !A[i][c]) continue;
            int f = A[i][c];
            for (int j = c; j < m; j++) A[i][j] = md(A[i][j] - f * A[r][j]);
        }
        r++;
    }
    return r;
}

struct SymGram {
    int rankE = 0, rankG = 0, M = 0, sep = 0;
};

static SymGram sym_gram(int N, int d, int K) {
    SymGram S;
    S.M = K + 1;
    vector<int> zeros;
    for (int w = 1; w <= N; w++)
        if (!q_sym_weight(w, d)) zeros.push_back(w);
    vector<vector<int>> E;
    for (int w : zeros) {
        vector<int> row(K + 1);
        for (int j = 0; j <= K; j++) row[j] = C3[w][j];
        E.push_back(row);
    }
    S.rankE = rank_small(E);
    // origin separable iff some kernel vector has nonzero constant, i.e.
    // origin row increases rank.
    vector<vector<int>> E0 = E;
    vector<int> origin(K + 1, 0);
    origin[0] = 1;
    E0.push_back(origin);
    int r0 = rank_small(E0);
    S.sep = r0 > S.rankE ? 1 : 0;

    vector<vector<int>> G(K + 1, vector<int>(K + 1, 0));
    for (int w : zeros) {
        int mult = 1;
        // C(N,w) mod 3 via Lucas
        mult = binom_ll_mod3(N, w);
        if (!mult) continue;
        for (int i = 0; i <= K; i++)
            for (int j = 0; j <= K; j++)
                G[i][j] = md(G[i][j] + mult * C3[w][i] * C3[w][j]);
    }
    S.rankG = rank_small(G);
    return S;
}

static int symmetric_pair_ceiling(int d, int Nmax, int *last_b_code) {
    int last = 0;
    int last_code = 0;
    int total = 1;
    for (int i = 0; i < d; i++) total *= 3;
    for (int N = 1; N <= Nmax; N++) {
        int found = 0;
        for (int code = 1; code < total; code++) {
            int coeffs[8];
            int x = code;
            for (int k = 0; k < d; k++) {
                coeffs[k] = x % 3;
                x /= 3;
            }
            bool ok = true;
            for (int w = 1; w <= N && ok; w++) {
                if (q_sym_weight(w, d)) continue;
                int b = 0;
                for (int k = 1; k <= d; k++) b += coeffs[k - 1] * C3[w][k];
                if (b % 3 == 0) ok = false;
            }
            if (ok) {
                found = code;
                break;
            }
        }
        if (found) {
            last = N;
            last_code = found;
        }
    }
    if (last_b_code) *last_b_code = last_code;
    return last;
}

// -------------------- suite --------------------
static void emit_rank_header() {
    cout << "family\td\tN\tseed\tK\tM\tzeros\trankE\trankG\tdelta\tker\tsep\tker_trapped\tdeg\n";
}

static void emit_rank(const string &fam, int d, int seed, const RankInfo &R, int deg) {
    cout << fam << '\t' << d << '\t' << R.N << '\t' << seed << '\t' << R.K << '\t' << R.M << '\t'
         << R.zeros << '\t' << R.rankE << '\t' << R.rankG << '\t' << R.delta << '\t' << R.ker << '\t'
         << R.sep << '\t' << R.ker_trapped << '\t' << deg << '\n';
}

static int max_K_for(int N, int Mcap) {
    int best = 0;
    for (int K = 0; K <= N; K++) {
        if (M_of(N, K) <= Mcap) best = K;
        else break;
    }
    return best;
}

int main(int argc, char **argv) {
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    init_binom();
    init_choose3_small();
    string mode = argc > 1 ? argv[1] : "suite";
    int Mcap = argc > 2 ? atoi(argv[2]) : 7000;

    if (mode == "sym") {
        cout << "d\tN\tosym\tpair_ok\trankE\trankG\tdelta\tKgram\tsep_at_osym\n";
        struct Range {
            int d, lo, hi;
        } ranges[] = {{2, 6, 20}, {3, 10, 36}, {4, 16, 56}, {5, 20, 80}};
        for (auto rg : ranges) {
            int code = 0;
            int ceil = symmetric_pair_ceiling(rg.d, rg.hi, &code);
            cerr << "pair_ceiling d=" << rg.d << " N=" << ceil << " bcode=" << code << "\n";
            for (int N = rg.lo; N <= rg.hi; N++) {
                int os = o_sym(N, rg.d);
                // pair existence for this q_d
                int total = 1;
                for (int i = 0; i < rg.d; i++) total *= 3;
                int pair_ok = 0;
                for (int c = 1; c < total && !pair_ok; c++) {
                    int coeffs[8], x = c;
                    for (int k = 0; k < rg.d; k++) {
                        coeffs[k] = x % 3;
                        x /= 3;
                    }
                    bool ok = true;
                    for (int w = 1; w <= N && ok; w++) {
                        if (q_sym_weight(w, rg.d)) continue;
                        int b = 0;
                        for (int k = 1; k <= rg.d; k++) b += coeffs[k - 1] * C3[w][k];
                        if (b % 3 == 0) ok = false;
                    }
                    if (ok) pair_ok = 1;
                }
                int K = min(os, 12);
                auto g = sym_gram(N, rg.d, K);
                int Kgram = -1;
                for (int k = 0; k <= min(N, 12); k++) {
                    auto gg = sym_gram(N, rg.d, k);
                    if (gg.rankG == gg.M) Kgram = k;
                    else break;
                }
                cout << rg.d << '\t' << N << '\t' << os << '\t' << pair_ok << '\t' << g.rankE << '\t'
                     << g.rankG << '\t' << (g.rankE - g.rankG) << '\t' << Kgram << '\t'
                     << g.sep << '\n';
            }
        }
        return 0;
    }

    if (mode == "qbits") {
        int N = atoi(argv[2]);
        string fam = argv[3];
        int d = atoi(argv[4]);
        uint64_t seed = argc > 5 ? strtoull(argv[5], nullptr, 10) : 1;
        vector<int> q;
        if (fam == "gl") q = make_gl(N, d, seed);
        else if (fam == "rand") q = make_random(N, d, seed);
        else if (fam == "lowcube") q = make_lowcube(N, d, seed);
        else if (fam == "sym") q = make_sym(N, d);
        else return 2;
        for (int v : q) cout << v;
        cout << "\n";
        return 0;
    }

    if (mode == "sep") {
        int N = atoi(argv[2]);
        string fam = argv[3];
        int d = atoi(argv[4]);
        int K = atoi(argv[5]);
        uint64_t seed = argc > 6 ? strtoull(argv[6], nullptr, 10) : 1;
        vector<int> q;
        if (fam == "sym") q = make_sym(N, d);
        else if (fam == "rand") q = make_random(N, d, seed);
        else if (fam == "lowcube") q = make_lowcube(N, d, seed);
        else if (fam == "gl") q = make_gl(N, d, seed);
        else return 2;
        auto p = solve_sep(N, q, K, 1);
        cout << (p.empty() ? 0 : 1) << " cols_cap_unused\n";
        return 0;
    }

    if (mode == "origin") {
        int N = atoi(argv[2]);
        string fam = argv[3];
        int d = atoi(argv[4]);
        uint64_t seed = argc > 5 ? strtoull(argv[5], nullptr, 10) : 1;
        vector<int> q;
        if (fam == "sym") q = make_sym(N, d);
        else if (fam == "e2") q = make_e2(N);
        else if (fam == "rand") q = make_random(N, d, seed);
        else if (fam == "lowcube") q = make_lowcube(N, d, seed);
        else if (fam == "gl") q = make_gl(N, d, seed);
        else if (fam == "parity") q = make_parity(N);
        else return 2;
        vector<int> sep;
        int o = origin_degree(N, q, &sep);
        cout << o << ' ' << degree_of(N, q) << '\n';
        return 0;
    }

    if (mode == "one") {
        int N = atoi(argv[2]);
        string fam = argv[3];
        int d = atoi(argv[4]);
        int K = atoi(argv[5]);
        uint64_t seed = argc > 6 ? strtoull(argv[6], nullptr, 10) : 1;
        vector<int> q;
        if (fam == "sym") q = make_sym(N, d);
        else if (fam == "e2") q = make_e2(N);
        else if (fam == "rand") q = make_random(N, d, seed);
        else if (fam == "lowcube") q = make_lowcube(N, d, seed);
        else if (fam == "gl") q = make_gl(N, d, seed);
        else return 2;
        vector<Row> ker;
        auto R = compute_rank(N, q, K, true, &ker);
        cout << "M " << R.M << " rankE " << R.rankE << " rankG " << R.rankG << " delta " << R.delta
             << " ker " << R.ker << " sep " << R.sep << " trapped " << R.ker_trapped << "\n";
        auto cols = monomials_upto(N, K);
        for (size_t t = 0; t < ker.size(); t++) {
            int p0 = ker[t].get(0);
            int deg = 0, supp = 0;
            for (int j = 0; j < R.M; j++)
                if (ker[t].get(j)) {
                    supp++;
                    deg = max(deg, wt((u32)cols[j]));
                }
            cout << "KER " << t << " P0 " << p0 << " deg " << deg << " supp " << supp << "\n";
        }
        return 0;
    }

    if (mode == "suite") {
        emit_rank_header();
        struct Inst {
            string fam;
            int d, N;
            uint64_t seed;
        };
        vector<Inst> insts;
        // symmetric controls at moderate N
        for (int d = 2; d <= 5; d++)
            for (int N : {12, 14, 16}) insts.push_back({"sym", d, N, 0});
        insts.push_back({"e2", 2, 12, 0});
        insts.push_back({"e2", 2, 14, 0});
        insts.push_back({"e2", 2, 16, 0});
        for (int d = 2; d <= 5; d++) {
            for (int N : {12, 14, 16, 18}) {
                insts.push_back({"rand", d, N, 1000ull * d + N});
                insts.push_back({"rand", d, N, 2000ull * d + N});
                insts.push_back({"lowcube", d, N, 3000ull * d + N});
                insts.push_back({"gl", d, N, 4000ull * d + N});
            }
            insts.push_back({"rand", d, 20, 1000ull * d + 20});
            insts.push_back({"lowcube", d, 20, 3000ull * d + 20});
            insts.push_back({"gl", d, 20, 4000ull * d + 20});
        }

        for (auto &ins : insts) {
            vector<int> q;
            if (ins.fam == "sym") q = make_sym(ins.N, ins.d);
            else if (ins.fam == "e2") q = make_e2(ins.N);
            else if (ins.fam == "rand") q = make_random(ins.N, ins.d, ins.seed);
            else if (ins.fam == "lowcube") q = make_lowcube(ins.N, ins.d, ins.seed);
            else q = make_gl(ins.N, ins.d, ins.seed);
            int deg = degree_of(ins.N, q);
            int Kmax = max_K_for(ins.N, Mcap);
            if (ins.N >= 18) Kmax = min(Kmax, 4);
            if (ins.N == 16) Kmax = min(Kmax, 5);
            if (ins.N == 14) Kmax = min(Kmax, 6);
            if (ins.N == 12) Kmax = min(Kmax, 7);
            int o = -1;
            if (ins.N <= 16) o = origin_degree(ins.N, q, nullptr);
            cerr << ins.fam << " d=" << ins.d << " N=" << ins.N << " seed=" << ins.seed
                 << " deg=" << deg << " o=" << o << " Kmax=" << Kmax << "\n";
            for (int K = 1; K <= Kmax; K++) {
                auto R = compute_rank(ins.N, q, K, false, nullptr);
                emit_rank(ins.fam, ins.d, (int)ins.seed, R, deg);
            }
        }
        return 0;
    }

    if (mode == "origins") {
        cout << "family\td\tN\tseed\tdeg\to\n";
        struct Inst {
            string fam;
            int d, N;
            uint64_t seed;
        };
        vector<Inst> insts;
        for (int d = 2; d <= 5; d++)
            for (int N : {12, 14, 16}) insts.push_back({"sym", d, N, 0});
        for (int d = 2; d <= 5; d++) {
            for (int N : {12, 14, 16}) {
                insts.push_back({"rand", d, N, 1000ull * d + N});
                insts.push_back({"rand", d, N, 2000ull * d + N});
                insts.push_back({"lowcube", d, N, 3000ull * d + N});
                insts.push_back({"gl", d, N, 4000ull * d + N});
            }
        }
        insts.push_back({"e2", 2, 11, 0});
        insts.push_back({"e2", 2, 10, 0});
        insts.push_back({"sym", 2, 10, 0});
        insts.push_back({"sym", 2, 11, 0});
        insts.push_back({"sym", 3, 23, 0});  // may be skipped if N>20
        for (auto &ins : insts) {
            if (ins.N > 20) continue;
            vector<int> q;
            if (ins.fam == "sym") q = make_sym(ins.N, ins.d);
            else if (ins.fam == "e2") q = make_e2(ins.N);
            else if (ins.fam == "rand") q = make_random(ins.N, ins.d, ins.seed);
            else if (ins.fam == "lowcube") q = make_lowcube(ins.N, ins.d, ins.seed);
            else q = make_gl(ins.N, ins.d, ins.seed);
            int o = origin_degree(ins.N, q, nullptr);
            cout << ins.fam << '\t' << ins.d << '\t' << ins.N << '\t' << ins.seed << '\t'
                 << degree_of(ins.N, q) << '\t' << o << '\n';
            cerr << "origin " << ins.fam << " d=" << ins.d << " N=" << ins.N << " o=" << o << "\n";
        }
        return 0;
    }

    cerr << "unknown mode\n";
    return 2;
}
