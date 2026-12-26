// Wave 8C: adversarial min p_rand and min origin-degree kill search.
// Build: g++ -O3 -std=c++17 -march=native -fopenmp -o /tmp/wave8c_engine engine.cpp
#include <algorithm>
#include <chrono>
#include <cmath>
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
using u64 = uint64_t;
using u32 = uint32_t;

static int wt(u32 x) { return __builtin_popcount(x); }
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
static int binom_sum(int n, int k) {
    if (k < 0) return 0;
    if (k > n) k = n;
    long long s = 0, c = 1;
    for (int i = 0; i <= k; ++i) {
        s += c;
        c = c * (n - i) / (i + 1);
    }
    return (int)s;
}

struct Block { u64 one, two; };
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
static void row_zero(Row &a, int m) { a.assign(row_len(m), Block{0, 0}); }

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
static void row_submul_from(Row &a, const Row &b, int factor, int from) {
    int len = (int)a.size();
    if (factor != 1 && factor != 2) return;
    for (int j = from; j < len; ++j) {
        u64 p = a[j].one, m = a[j].two;
        u64 s = (factor == 2) ? b[j].one : b[j].two;
        u64 t = (factor == 2) ? b[j].two : b[j].one;
        u64 z = ~(p | m), w = ~(s | t);
        a[j] = {(p & w) | (m & t) | (z & s), (m & w) | (p & s) | (z & t)};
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
        if (read_cell(row, j)) { piv = j; break; }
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
        vector<int> idx(d);
        for (int i = 0; i < d; i++) idx[i] = i;
        while (true) {
            int m = 0;
            for (int i = 0; i < d; i++) m |= 1 << idx[i];
            cols.push_back(m);
            int t = d - 1;
            while (t >= 0 && idx[t] == n - d + t) t--;
            if (t < 0) break;
            idx[t]++;
            for (int i = t + 1; i < d; i++) idx[i] = idx[i - 1] + 1;
        }
    }
    return cols;
}

static string q_to_bits(const vector<char> &q) {
    string s(q.size(), '0');
    for (size_t i = 0; i < q.size(); i++) s[i] = q[i] ? '1' : '0';
    return s;
}
static vector<char> bits_to_q(const string &s) {
    vector<char> q(s.size());
    for (size_t i = 0; i < s.size(); i++) q[i] = s[i] == '1';
    return q;
}
static string read_qbits_stdin(int n) {
    string q;
    if (!(cin >> q) || (int)q.size() != (1 << n)) {
        fprintf(stderr, "bad qbits\n");
        exit(1);
    }
    if (q[0] != '0') {
        fprintf(stderr, "q(0)!=0\n");
        exit(1);
    }
    return q;
}

static void anf_to_truth(int n, vector<char> &a) {
    for (int i = 0; i < n; i++) {
        int bit = 1 << i;
        for (int x = 0; x < (1 << n); x++)
            if (x & bit) a[x] ^= a[x ^ bit];
    }
    a[0] = 0;
}
static int anf_degree_f2(vector<char> q, int n) {
    for (int i = 0; i < n; i++) {
        int bit = 1 << i;
        for (int x = 0; x < (1 << n); x++)
            if (x & bit) q[x] ^= q[x ^ bit];
    }
    int deg = 0;
    for (int m = 1; m < (1 << n); m++)
        if (q[m]) deg = max(deg, wt((u32)m));
    return deg;
}
static int anf_degree_f3(vector<int> a) {
    int L = (int)a.size();
    int n = 0;
    while ((1 << n) < L) ++n;
    for (int i = 0; i < n; ++i) {
        int bit = 1 << i;
        for (int m = 0; m < L; ++m)
            if (m & bit) a[m] = md(a[m] - a[m ^ bit]);
    }
    int deg = 0;
    for (int m = 0; m < L; ++m)
        if (a[m]) deg = max(deg, wt((u32)m));
    return deg;
}

static vector<int> punctured_zeros(const vector<char> &q) {
    vector<int> pts;
    for (int x = 1; x < (int)q.size(); x++)
        if (!q[x]) pts.push_back(x);
    return pts;
}

struct EvalInfo { int rank = 0; int o_gt = 0; int M = 0; };
static EvalInfo eval_rank(int n, int K, const vector<int> &pts, const vector<int> &cols) {
    int M = (int)cols.size();
    int len = row_len(M);
    vector<int> col_of_mask(1 << n, -1);
    for (int i = 1; i < M; i++) col_of_mask[cols[i]] = i - 1;
    int const_col = M - 1;
    vector<Row> pivots;
    vector<int> lead;
    pivots.reserve(M);
    lead.reserve(M);
    vector<int> order = pts;
    sort(order.begin(), order.end(), [](int a, int b) {
        int wa = wt((u32)a), wb = wt((u32)b);
        return wa != wb ? wa > wb : a < b;
    });
    for (int x : order) {
        if ((int)pivots.size() == M) break;
        Row row(len);
        clear_row(row);
        write_cell(row, const_col, 1);
        foreach_sub(x, n, K, [&](int mask) {
            if (mask && col_of_mask[mask] >= 0) write_cell(row, col_of_mask[mask], 1);
        });
        reduce_into(row, pivots, lead, M);
    }
    EvalInfo info;
    info.rank = (int)pivots.size();
    info.M = M;
    for (int c : lead)
        if (c == const_col) info.o_gt = 1;
    return info;
}

static void zeta_superset(vector<int> &a, int n) {
    int L = 1 << n;
    for (int i = 0; i < n; i++) {
        int bit = 1 << i;
        for (int mask = 0; mask < L; mask++)
            if ((mask & bit) == 0) a[mask] += a[mask | bit];
    }
}
static void fill_signed(const vector<char> &q, int alpha, vector<int> &f) {
    int L = (int)q.size();
    f.assign(L, 0);
    for (int x = 1; x < L; x++) {
        if (q[x]) continue;
        f[x] = (__builtin_parity((unsigned)(x & alpha))) ? -1 : 1;
    }
}
static void build_gram(const vector<int> &cols, const vector<int> &zeta, vector<Row> &G) {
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
struct GramInfo { int rank = 0; int pivot = 0; int full = 0; };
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
    if (info.full) { info.pivot = 1; return info; }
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
        if (read_cell(e, j)) { zero = false; break; }
    info.pivot = zero ? 1 : 0;
    return info;
}
static vector<int> solve_pivot(const vector<Row> &G) {
    int M = (int)G.size();
    int M2 = M + 1;
    int len2 = row_len(M2);
    vector<Row> P;
    vector<int> L;
    P.reserve(M);
    L.reserve(M);
    for (int r = 0; r < M; r++) {
        Row row(len2);
        clear_row(row);
        for (int j = 0; j < M; j++) {
            int v = read_cell(G[r], j);
            if (v) write_cell(row, j, v);
        }
        if (r == 0) write_cell(row, M, 1);
        reduce_into(row, P, L, M2);
    }
    for (int i = 0; i < (int)P.size(); i++) {
        bool zero = true;
        for (int j = 0; j < M; j++)
            if (read_cell(P[i], j)) { zero = false; break; }
        if (zero && read_cell(P[i], M)) return {};
    }
    vector<int> c(M, 0);
    for (int i = 0; i < (int)P.size(); i++) {
        int col = L[i];
        if (col < M) c[col] = read_cell(P[i], M);
    }
    return c;
}

struct Workspace { vector<int> f, zeta; vector<Row> G; };
static GramInfo test_alpha(const vector<char> &q, int n, int alpha, const vector<int> &cols,
                           Workspace &ws, bool want_solve, vector<int> *coeff) {
    fill_signed(q, alpha, ws.f);
    ws.zeta = ws.f;
    zeta_superset(ws.zeta, n);
    build_gram(cols, ws.zeta, ws.G);
    GramInfo info = gram_rank_and_pivot(ws.G);
    if (want_solve && info.pivot && coeff) *coeff = solve_pivot(ws.G);
    return info;
}

static void transform_pm(vector<int> &v, int sign) {
    int L = (int)v.size();
    for (int b = 1; b < L; b *= 2)
        for (int x = 0; x < L; ++x)
            if (x & b) v[x] = md(v[x] + sign * v[x ^ b]);
}

static vector<int> solve_sep(int n, const vector<char> &q, int k, int allowed) {
    const int L = 1 << n;
    if (k < 0) return {};
    if (k >= n) {
        vector<int> f(L, 0);
        f[0] = 1;
        return f;
    }
    vector<int> index(L, -1), col;
    for (int j = k; j > 0; --j)
        for (int u = 1; u < L; ++u)
            if (wt((u32)u) == j && q[u] == allowed) {
                index[u] = (int)col.size();
                col.push_back(u);
            }
    int last = (int)col.size();
    int len = 1 + (last >> 6);
    index[0] = last;
    vector<Row> pivot(last);
    vector<int> leading(last, 0);
    for (int w = k + 1; w <= n; ++w) {
        int coeff[32] = {};
        for (int i = 0; i <= k; ++i)
            coeff[i] = choose3[w - i - 1][k - i] * (1 + ((k - i) & 1)) % 3;
        for (int x = 1; x < L; ++x) {
            if (wt((u32)x) != w || q[x] == allowed) continue;
            Row row(len);
            clear_row(row);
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
                row_submul_from(row, pivot[i], v == leading[i] ? 1 : 2, b);
            }
        }
    }
    vector<int> values(L, 0);
    values[0] = 1;
    if (allowed == 1)
        for (int i = last - 1; i >= 0 && wt((u32)col[i]) == 1; --i) {
            if (!leading[i]) { values[col[i]] = 1; break; }
        }
    for (int i = last - 1; i >= 0; --i) {
        if (!leading[i]) continue;
        int s = read_cell(pivot[i], last);
        for (int j = i + 1; j < last; ++j) s += read_cell(pivot[i], j) * values[col[j]];
        values[col[i]] = md(s * (3 - leading[i]));
    }
    transform_pm(values, 2);
    for (int x = 0; x < L; ++x)
        if (wt((u32)x) > k) values[x] = 0;
    transform_pm(values, 1);
    if (values[0] != 1) return {};
    for (int x = 1; x < L; ++x)
        if (q[x] != allowed && values[x]) return {};
    return values;
}

static int origin_degree(int n, const vector<char> &q, int kmax, vector<int> *sep) {
    for (int k = 0; k <= kmax; ++k) {
        auto p = solve_sep(n, q, k, 1);
        if (!p.empty()) {
            if (sep) *sep = std::move(p);
            return k;
        }
    }
    return -1;
}
static int gate_degree(int n, const vector<char> &q, int kmax, vector<int> *gate) {
    for (int k = 0; k <= kmax; ++k) {
        auto p = solve_sep(n, q, k, 0);
        if (!p.empty()) {
            if (gate) *gate = std::move(p);
            return k;
        }
    }
    return -1;
}

static double bias_of(const vector<char> &q) {
    int L = (int)q.size();
    int s = 0;
    for (int x = 0; x < L; x++) s += q[x] ? -1 : 1;
    return fabs((double)s) / (double)L;
}
static double arank_of(const vector<char> &q) {
    double b = bias_of(q);
    if (b <= 0) return 1e9;
    return -log2(b);
}

// -------------------- families --------------------
static vector<char> fam_e123(int n) {
    vector<char> q(1 << n);
    for (int x = 0; x < (1 << n); x++) q[x] = (wt((u32)x) % 4) != 0;
    q[0] = 0;
    return q;
}
static vector<char> fam_e2(int n) {
    vector<char> q(1 << n);
    for (int x = 0; x < (1 << n); x++) {
        int w = wt((u32)x);
        q[x] = ((w * (w - 1) / 2) & 1);
    }
    q[0] = 0;
    return q;
}
static vector<char> fam_dickson(int n) {
    vector<char> anf(1 << n, 0);
    for (int i = 0; i + 1 < n; i += 2) anf[(1 << i) | (1 << (i + 1))] = 1;
    anf_to_truth(n, anf);
    return anf;
}
static vector<char> fam_bent(int n) {
    int m = n / 2;
    vector<char> q(1 << n);
    for (int x = 0; x < (1 << n); x++) {
        int y = x & ((1 << m) - 1);
        int z = x >> m;
        int s = wt((u32)(y & z)) & 1;
        if (n % 2) s ^= (x >> (n - 1)) & 1;
        q[x] = s;
    }
    q[0] = 0;
    return q;
}
static vector<char> fam_bent_cubic(int n) {
    auto q = fam_bent(n);
    for (int x = 0; x < (1 << n); x++)
        q[x] ^= ((x & 1) & ((x >> 1) & 1) & ((x >> 2) & 1));
    q[0] = 0;
    return q;
}
static vector<char> fam_block_bbr(int n) {
    vector<char> q(1 << n, 0);
    for (int x = 0; x < (1 << n); x++) {
        int s = 0, i = 0;
        while (i + 2 < n) {
            s ^= ((x >> i) & 1) & ((x >> (i + 1)) & 1) & ((x >> (i + 2)) & 1);
            i += 3;
        }
        while (i < n) { s ^= (x >> i) & 1; i++; }
        q[x] = s;
    }
    q[0] = 0;
    return q;
}
static vector<char> fam_block_e123(int n, int blk) {
    vector<char> q(1 << n, 0);
    for (int x = 0; x < (1 << n); x++) {
        int s = 0;
        for (int base = 0; base < n; base += blk) {
            int w = 0;
            for (int i = 0; i < blk && base + i < n; i++) w += (x >> (base + i)) & 1;
            s ^= (w % 4) != 0;
        }
        q[x] = s;
    }
    q[0] = 0;
    return q;
}
static vector<char> random_cubic(int n, uint64_t seed) {
    mt19937_64 rng(seed);
    vector<char> anf(1 << n, 0);
    vector<int> tops;
    for (int m = 1; m < (1 << n); m++) {
        if (wt((u32)m) <= 3) {
            anf[m] = rng() & 1;
            if (wt((u32)m) == 3) tops.push_back(m);
        }
    }
    bool any = false;
    for (int t : tops) any |= anf[t];
    if (!any && !tops.empty()) anf[tops[rng() % tops.size()]] = 1;
    anf_to_truth(n, anf);
    return anf;
}
static vector<char> schmidt_cubic(int n, int r, uint64_t seed) {
    mt19937_64 rng(seed + 17 * r + n);
    vector<char> anf(1 << n, 0);
    for (int t = 0; t < r; t++) {
        int lin = t % n;
        vector<int> bits;
        for (int j = 0; j < min(6, n); j++) bits.push_back((t + 1 + j) % n);
        bool any = false;
        for (int a = 0; a < (int)bits.size(); a++)
            for (int b = a + 1; b < (int)bits.size(); b++)
                if (rng() & 1) {
                    int m = (1 << lin) | (1 << bits[a]) | (1 << bits[b]);
                    if (wt((u32)m) >= 2) { anf[m] ^= 1; any = true; }
                }
        if (!any) {
            int m = (1 << lin) | (1 << bits[0]) | (1 << bits[1 % bits.size()]);
            anf[m] ^= 1;
        }
    }
    anf_to_truth(n, anf);
    return anf;
}
static vector<char> xor_sparse_cubic(vector<char> q, int n, int nterms, uint64_t seed) {
    mt19937_64 rng(seed);
    vector<int> triples;
    for (int i = 0; i < n; i++)
        for (int j = i + 1; j < n; j++)
            for (int k = j + 1; k < n; k++)
                triples.push_back((1 << i) | (1 << j) | (1 << k));
    vector<char> anf = q;
    // recover ANF
    for (int i = 0; i < n; i++) {
        int bit = 1 << i;
        for (int x = 0; x < (1 << n); x++)
            if (x & bit) anf[x] ^= anf[x ^ bit];
    }
    for (int t = 0; t < nterms && !triples.empty(); t++) {
        int id = rng() % triples.size();
        anf[triples[id]] ^= 1;
    }
    anf_to_truth(n, anf);
    return anf;
}
static vector<char> fam_quad_times_lin(int n, uint64_t seed) {
    return schmidt_cubic(n, 1, seed);
}
static vector<char> load_family(const string &name, int n, uint64_t seed) {
    if (name == "e123") return fam_e123(n);
    if (name == "e2") return fam_e2(n);
    if (name == "dickson") return fam_dickson(n);
    if (name == "bent") return fam_bent(n);
    if (name == "bentcubic") return fam_bent_cubic(n);
    if (name == "blockbbr") return fam_block_bbr(n);
    if (name == "blocke123") return fam_block_e123(n, 6);
    if (name == "rand") return random_cubic(n, seed);
    if (name == "schmidt1") return schmidt_cubic(n, 1, seed);
    if (name == "schmidt2") return schmidt_cubic(n, 2, seed);
    if (name == "schmidt3") return schmidt_cubic(n, 3, seed);
    if (name == "schmidt4") return schmidt_cubic(n, 4, seed);
    if (name == "e123sparse") return xor_sparse_cubic(fam_e123(n), n, 3, seed);
    if (name == "dicksonsparse") return xor_sparse_cubic(fam_dickson(n), n, 4, seed);
    if (name == "bentsparse") return xor_sparse_cubic(fam_bent(n), n, 4, seed);
    if (name == "lowhigh") return xor_sparse_cubic(schmidt_cubic(n, 1, seed), n, 5, seed + 9);
    if (name == "qtl") return fam_quad_times_lin(n, seed);
    fprintf(stderr, "unknown family %s\n", name.c_str());
    exit(1);
}

static vector<int> cubic_monomials(int n) {
    vector<int> ms;
    for (int m = 1; m < (1 << n); m++)
        if (wt((u32)m) <= 3) ms.push_back(m);
    return ms;
}
static vector<char> truth_from_anf_bits(int n, const vector<char> &anf) {
    vector<char> q = anf;
    anf_to_truth(n, q);
    return q;
}
static vector<char> anf_of(const vector<char> &q, int n) {
    vector<char> a = q;
    for (int i = 0; i < n; i++) {
        int bit = 1 << i;
        for (int x = 0; x < (1 << n); x++)
            if (x & bit) a[x] ^= a[x ^ bit];
    }
    a[0] = 0;
    return a;
}

struct PrandInfo {
    int samples = 0, pivots = 0, full = 0;
    int win_alpha = -1;
    vector<int> win_c;
};
static PrandInfo measure_prand(const vector<char> &q, int n, int K, const vector<int> &alphas,
                               bool want_witness) {
    auto cols = monomials(n, K);
    int na = (int)alphas.size();
    vector<int> pivots(na), fulls(na);
#ifdef _OPENMP
#pragma omp parallel
    {
        Workspace ws;
#pragma omp for schedule(dynamic, 1)
        for (int i = 0; i < na; i++) {
            auto info = test_alpha(q, n, alphas[i], cols, ws, false, nullptr);
            pivots[i] = info.pivot;
            fulls[i] = info.full;
        }
    }
#else
    Workspace ws;
    for (int i = 0; i < na; i++) {
        auto info = test_alpha(q, n, alphas[i], cols, ws, false, nullptr);
        pivots[i] = info.pivot;
        fulls[i] = info.full;
    }
#endif
    PrandInfo out;
    out.samples = na;
    for (int i = 0; i < na; i++) {
        out.pivots += pivots[i];
        out.full += fulls[i];
        if (want_witness && out.win_alpha < 0 && pivots[i]) out.win_alpha = alphas[i];
    }
    if (want_witness && out.win_alpha >= 0) {
        Workspace ws;
        test_alpha(q, n, out.win_alpha, cols, ws, true, &out.win_c);
    }
    return out;
}

static vector<int> make_alphas(int n, int samples, uint64_t seed, bool exhaustive) {
    vector<int> a;
    if (exhaustive) {
        int L = 1 << n;
        a.resize(L);
        for (int i = 0; i < L; i++) a[i] = i;
        return a;
    }
    mt19937_64 rng(seed);
    a.reserve(samples);
    for (int i = 0; i < samples; i++) a.push_back((int)(rng() & ((1u << n) - 1)));
    return a;
}

static bool timed_out(const chrono::steady_clock::time_point &dead) {
    return chrono::steady_clock::now() >= dead;
}

static void print_qbits(const vector<char> &q) {
    printf("QBITS %s\n", q_to_bits(q).c_str());
}

int main(int argc, char **argv) {
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    init_choose3();
    if (argc < 2) {
        fprintf(stderr, "usage: engine cmd ...\n");
        return 1;
    }
    string cmd = argv[1];
    if (cmd == "family") {
        int n = atoi(argv[2]);
        string name = argv[3];
        uint64_t seed = argc > 4 ? strtoull(argv[4], nullptr, 10) : 1;
        auto q = load_family(name, n, seed);
        printf("%s\n", q_to_bits(q).c_str());
        return 0;
    }
    if (cmd == "deg") {
        int n = atoi(argv[2]);
        string qb = read_qbits_stdin(n);
        auto q = bits_to_q(qb);
        printf("DEG %d zeros=%d bias=%.8f arank=%.4f\n", anf_degree_f2(q, n),
               (int)count(q.begin(), q.end(), 0), bias_of(q), arank_of(q));
        return 0;
    }
    if (cmd == "eval") {
        int n = atoi(argv[2]), K = atoi(argv[3]);
        auto q = bits_to_q(read_qbits_stdin(n));
        auto pts = punctured_zeros(q);
        auto cols = monomials(n, K);
        auto info = eval_rank(n, K, pts, cols);
        printf("EVAL n=%d K=%d M=%d zeros=%d rankE=%d o_gt=%d arank=%.4f bias=%.8f\n",
               n, K, info.M, (int)pts.size() + 1, info.rank, info.o_gt, arank_of(q), bias_of(q));
        return 0;
    }
    if (cmd == "origin") {
        int n = atoi(argv[2]);
        int kmax = argc > 3 ? atoi(argv[3]) : n;
        int want_gate = argc > 4 ? atoi(argv[4]) : 0;
        auto q = bits_to_q(read_qbits_stdin(n));
        vector<int> sep, gate;
        int o = origin_degree(n, q, kmax, &sep);
        int dH = -1, deg_sep = -1, deg_gate = -1;
        if (o >= 0) deg_sep = anf_degree_f3(sep);
        if (want_gate && o >= 0) {
            dH = gate_degree(n, q, n, &gate);
            deg_gate = anf_degree_f3(gate);
        }
        printf("ORIGIN n=%d o=%d dH=%d deg_sep=%d deg_gate=%d zeros=%d deg2=%d arank=%.4f\n",
               n, o, dH, deg_sep, deg_gate, (int)count(q.begin(), q.end(), 0),
               anf_degree_f2(q, n), arank_of(q));
        if (o >= 0) {
            printf("SEP ");
            for (int v : sep) printf("%d", v);
            printf("\n");
        }
        if (want_gate && dH >= 0) {
            printf("GATE ");
            for (int v : gate) printf("%d", v);
            printf("\n");
        }
        return o >= 0 ? 0 : 2;
    }
    if (cmd == "septry") {
        int n = atoi(argv[2]), k = atoi(argv[3]);
        auto q = bits_to_q(read_qbits_stdin(n));
        auto p = solve_sep(n, q, k, 1);
        printf("SEPTRY n=%d k=%d ok=%d\n", n, k, p.empty() ? 0 : 1);
        return 0;
    }
    if (cmd == "prand") {
        int n = atoi(argv[2]), K = atoi(argv[3]), samples = atoi(argv[4]);
        uint64_t seed = strtoull(argv[5], nullptr, 10);
        int exhaustive = atoi(argv[6]);
        int want_w = argc > 7 ? atoi(argv[7]) : 0;
        auto q = bits_to_q(read_qbits_stdin(n));
        auto alphas = make_alphas(n, samples, seed, exhaustive);
        auto pr = measure_prand(q, n, K, alphas, want_w);
        printf("PRAND n=%d K=%d M=%d samples=%d pivots=%d full=%d p=%.8f exhaustive=%d seed=%llu\n",
               n, K, binom_sum(n, K), pr.samples, pr.pivots, pr.full,
               pr.samples ? (double)pr.pivots / pr.samples : 0.0, exhaustive,
               (unsigned long long)seed);
        if (want_w && pr.win_alpha >= 0 && !pr.win_c.empty()) {
            printf("DUAL %d", pr.win_alpha);
            for (int v : pr.win_c) printf(" %d", v);
            printf("\n");
        }
        return 0;
    }
    if (cmd == "checkdual") {
        int n = atoi(argv[2]), K = atoi(argv[3]), alpha = atoi(argv[4]);
        string qb = read_qbits_stdin(n);
        auto q = bits_to_q(qb);
        auto cols = monomials(n, K);
        vector<int> c(cols.size()), index(1 << n, -1), mom(cols.size(), 0);
        for (int i = 0; i < (int)cols.size(); i++) {
            if (!(cin >> c[i])) return 1;
            c[i] = md(c[i]);
            index[cols[i]] = i;
        }
        int total = 0;
        for (int x = 1; x < (int)q.size(); x++) {
            if (q[x]) continue;
            int Q = 0;
            foreach_sub(x, n, K, [&](int mask) {
                int id = index[mask];
                if (id >= 0) Q = md(Q + c[id]);
            });
            int w = (__builtin_parity((unsigned)(x & alpha))) ? 2 : 1;
            int mu = md(w * Q);
            total = md(total + mu);
            foreach_sub(x, n, K, [&](int mask) {
                int id = index[mask];
                if (id >= 0) mom[id] = md(mom[id] + mu);
            });
        }
        int ok = total != 0;
        for (int i = 1; i < (int)mom.size(); i++)
            if (mom[i]) ok = 0;
        printf("CHECKDUAL ok=%d sum=%d\n", ok, total);
        return ok ? 0 : 2;
    }
    if (cmd == "hillprand") {
        int n = atoi(argv[2]), K = atoi(argv[3]), steps = atoi(argv[4]);
        uint64_t seed = strtoull(argv[5], nullptr, 10);
        string start = argv[6];
        int rank_eq = atoi(argv[7]);
        int budget_ms = atoi(argv[8]);
        int climb_samples = argc > 9 ? atoi(argv[9]) : 32;
        auto dead = chrono::steady_clock::now() + chrono::milliseconds(budget_ms);
        vector<char> q;
        if (start == "stdin") q = bits_to_q(read_qbits_stdin(n));
        else q = load_family(start, n, seed);
        auto anf = anf_of(q, n);
        auto mons = cubic_monomials(n);
        mt19937_64 rng(seed ^ 0x9e3779b97f4a7c15ULL);
        auto cols = monomials(n, K);
        int M = (int)cols.size();
        bool exhaustive_climb = climb_samples <= 0;
        auto alphas = make_alphas(n, exhaustive_climb ? 0 : climb_samples, seed + 99, exhaustive_climb);
        int denom = (int)alphas.size();

        auto score = [&](const vector<char> &qq, int &o_gt, int &rankE, int &piv) {
            auto pts = punctured_zeros(qq);
            auto ev = eval_rank(n, K, pts, cols);
            o_gt = ev.o_gt;
            rankE = ev.rank;
            if (!o_gt) { piv = denom; return; }
            if (rank_eq && rankE != M) { piv = denom; return; }
            auto pr = measure_prand(qq, n, K, alphas, false);
            piv = pr.pivots;
        };

        int best_ogt = 0, best_rank = 0, best_piv = climb_samples + 1;
        score(q, best_ogt, best_rank, best_piv);
        auto best_q = q;
        auto best_anf = anf;
        printf("HILL0 n=%d K=%d start=%s o_gt=%d rankE=%d M=%d piv=%d/%d rank_eq=%d\n",
               n, K, start.c_str(), best_ogt, best_rank, M, best_piv, denom, rank_eq);

        int done = 0;
        for (int step = 0; step < steps; step++) {
            if (timed_out(dead)) break;
            auto cand_anf = best_anf;
            int flips = 1 + (rng() % 3 == 0);
            for (int f = 0; f < flips; f++) {
                int m = mons[rng() % mons.size()];
                cand_anf[m] ^= 1;
            }
            bool anytop = false;
            for (int m : mons) if (wt((u32)m) == 3 && cand_anf[m]) anytop = true;
            if (!anytop) continue;
            auto cand = truth_from_anf_bits(n, cand_anf);
            int ogt, rk, piv;
            score(cand, ogt, rk, piv);
            done++;
            bool better = ogt && (!rank_eq || rk == M) && piv < best_piv;
            if (better || (ogt && best_ogt == 0)) {
                best_piv = piv;
                best_ogt = ogt;
                best_rank = rk;
                best_q = cand;
                best_anf = cand_anf;
                printf("HILL step=%d piv=%d/%d o_gt=%d rankE=%d\n", step, best_piv, denom, ogt, rk);
            }
        }
        printf("HILLBEST n=%d K=%d piv=%d/%d o_gt=%d rankE=%d M=%d steps=%d arank=%.4f zeros=%d\n",
               n, K, best_piv, denom, best_ogt, best_rank, M, done, arank_of(best_q),
               (int)count(best_q.begin(), best_q.end(), 0));
        print_qbits(best_q);
        return 0;
    }
    if (cmd == "hillorigin") {
        int n = atoi(argv[2]), steps = atoi(argv[3]);
        uint64_t seed = strtoull(argv[4], nullptr, 10);
        string start = argv[5];
        int budget_ms = atoi(argv[6]);
        int known_o = argc > 7 ? atoi(argv[7]) : -1;
        auto dead = chrono::steady_clock::now() + chrono::milliseconds(budget_ms);
        auto q = load_family(start, n, seed);
        auto anf = anf_of(q, n);
        auto mons = cubic_monomials(n);
        mt19937_64 rng(seed ^ 0xD1B54A32D192ED03ULL);
        vector<int> sep;
        int best_o = known_o;
        if (best_o < 0) {
            best_o = origin_degree(n, q, min(n, 8), &sep);
            if (best_o < 0) best_o = n;
        }
        auto best_q = q;
        auto best_anf = anf;
        printf("HILL0 n=%d start=%s o=%d zeros=%d\n", n, start.c_str(), best_o,
               (int)count(q.begin(), q.end(), 0));
        int done = 0;
        for (int step = 0; step < steps; step++) {
            if (timed_out(dead)) break;
            auto cand_anf = best_anf;
            int flips = 1 + (rng() % 2);
            for (int f = 0; f < flips; f++)
                cand_anf[mons[rng() % mons.size()]] ^= 1;
            bool anytop = false;
            for (int m : mons) if (wt((u32)m) == 3 && cand_anf[m]) anytop = true;
            if (!anytop) continue;
            auto cand = truth_from_anf_bits(n, cand_anf);
            // succeed only if a separator of degree best_o-1 exists
            if (best_o <= 0) break;
            auto p = solve_sep(n, cand, best_o - 1, 1);
            done++;
            if (!p.empty()) {
                int o = origin_degree(n, cand, best_o - 1, &sep);
                if (o >= 0 && o < best_o) {
                    best_o = o;
                    best_q = cand;
                    best_anf = cand_anf;
                    printf("HILL step=%d o=%d zeros=%d\n", step, best_o,
                           (int)count(best_q.begin(), best_q.end(), 0));
                }
            }
        }
        printf("HILLBEST n=%d o=%d steps=%d zeros=%d deg2=%d arank=%.4f\n",
               n, best_o, done, (int)count(best_q.begin(), best_q.end(), 0),
               anf_degree_f2(best_q, n), arank_of(best_q));
        print_qbits(best_q);
        return 0;
    }
    fprintf(stderr, "unknown command\n");
    return 1;
}
