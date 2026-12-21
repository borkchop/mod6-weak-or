// Wave 12B: exact unrestricted F_3 origin degree, separators, and dimensions.
// o(Z(q)) is the least K such that some multilinear F over F_3 of degree <= K
// has F(0)=1 and F=0 on Z(q)\{0}.
// Build: g++ -O3 -march=native -std=c++17 -o /tmp/wave12b_engine engine.cpp
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>

using namespace std;
using u32 = uint32_t;
using u64 = uint64_t;

static double now_s(chrono::steady_clock::time_point t0) {
    return chrono::duration<double>(chrono::steady_clock::now() - t0).count();
}

static int wt(u32 x) { return __builtin_popcount(x); }

static int binom2(int n, int k) {
    if (k < 0 || k > n) return 0;
    return ((k & ~n) == 0) ? 1 : 0;  // Lucas mod 2
}

static int binom3_small(int n, int k) {
    if (k < 0 || k > n) return 0;
    int r = 1;
    while (n || k) {
        int ni = n % 3, ki = k % 3;
        if (ki > ni) return 0;
        int c = 1;
        for (int i = 1; i <= ki; ++i) c = c * (ni - ki + i) / i;
        r = (r * c) % 3;
        n /= 3;
        k /= 3;
    }
    return r;
}

static int choose3[25][25];
static int choose3_ready = 0;
static void init_choose3() {
    if (choose3_ready) return;
    for (int n = 0; n <= 24; ++n) {
        choose3[n][0] = 1;
        for (int i = 1; i <= n; ++i)
            choose3[n][i] = (choose3[n - 1][i] + choose3[n - 1][i - 1]) % 3;
    }
    choose3_ready = 1;
}

static int q_sym_mask(int mask, int w) {
    int s = 0;
    for (int i = 1; i <= 16; ++i)
        if (mask & (1 << (i - 1))) s ^= binom2(w, i);
    return s;
}

static vector<int> load_q_bits(const string &s, int n) {
    int L = 1 << n;
    if ((int)s.size() != L) {
        cerr << "bad q length " << s.size() << " expected " << L << "\n";
        exit(1);
    }
    vector<int> q(L);
    for (int i = 0; i < L; ++i) q[i] = s[i] == '1';
    if (q[0] != 0) {
        cerr << "q(0) != 0\n";
        exit(1);
    }
    return q;
}

static string read_q_file(const string &path, int n) {
    ifstream in(path);
    string s;
    in >> s;
    if ((int)s.size() != (1 << n)) {
        cerr << "bad q file\n";
        exit(1);
    }
    return s;
}

// -------------------- packed F_3 vectors --------------------

struct Vec {
    vector<u64> one, two;
};

static int nblocks_of(int m) { return (m + 63) >> 6; }

static Vec zero_vec(int nblk) {
    Vec v;
    v.one.assign(nblk, 0);
    v.two.assign(nblk, 0);
    return v;
}

static int read_cell(const Vec &a, int i) {
    int b = i >> 6, s = i & 63;
    return (int)((a.one[b] >> s) & 1) + 2 * (int)((a.two[b] >> s) & 1);
}

static void write_cell(Vec &a, int i, int v) {
    int b = i >> 6, s = i & 63;
    u64 bit = 1ULL << s;
    a.one[b] &= ~bit;
    a.two[b] &= ~bit;
    if (v == 1) a.one[b] |= bit;
    else if (v == 2) a.two[b] |= bit;
}

static void mask_tail(Vec &a, int m) {
    int r = m & 63;
    if (!r) return;
    u64 keep = (1ULL << r) - 1;
    a.one.back() &= keep;
    a.two.back() &= keep;
}

static int first_nonzero(const Vec &a, int m) {
    int nblk = (int)a.one.size();
    for (int b = 0; b < nblk; ++b) {
        u64 bits = a.one[b] | a.two[b];
        if (!bits) continue;
        int i = b * 64 + __builtin_ctzll(bits);
        if (i < m) return i;
    }
    return -1;
}

static void scale2(Vec &a) {
    for (size_t i = 0; i < a.one.size(); ++i) swap(a.one[i], a.two[i]);
}

static void submul(Vec &a, const Vec &b, int factor) {
    if (factor != 1 && factor != 2) return;
    int nblk = (int)a.one.size();
    for (int j = 0; j < nblk; ++j) {
        u64 p = a.one[j], m = a.two[j];
        u64 s = (factor == 2) ? b.one[j] : b.two[j];
        u64 t = (factor == 2) ? b.two[j] : b.one[j];
        u64 z = ~(p | m), w = ~(s | t);
        a.one[j] = (p & w) | (m & t) | (z & s);
        a.two[j] = (m & w) | (p & s) | (z & t);
    }
}

struct Span {
    int m = 0, nblk = 0;
    vector<Vec> rows;
    vector<int> row_pivot;
};

static void span_init(Span &S, int m) {
    S.m = m;
    S.nblk = nblocks_of(m);
    S.rows.clear();
    S.row_pivot.clear();
}

static void reduce_against(const Span &S, Vec &v) {
    for (int r = 0; r < (int)S.rows.size(); ++r) {
        int p = S.row_pivot[r];
        int val = read_cell(v, p);
        if (val) submul(v, S.rows[r], val);
    }
    mask_tail(v, S.m);
}

static bool add_column(Span &S, Vec v) {
    mask_tail(v, S.m);
    reduce_against(S, v);
    int p = first_nonzero(v, S.m);
    if (p < 0) return false;
    int lead = read_cell(v, p);
    if (lead == 2) scale2(v);
    int new_r = (int)S.rows.size();
    for (int r = 0; r < new_r; ++r) {
        int val = read_cell(S.rows[r], p);
        if (val) submul(S.rows[r], v, val);
    }
    S.row_pivot.push_back(p);
    S.rows.push_back(std::move(v));
    return true;
}

static bool in_span(const Span &S, Vec v) {
    mask_tail(v, S.m);
    reduce_against(S, v);
    return first_nonzero(v, S.m) < 0;
}

static vector<int> monomials_upto(int n, int k) {
    vector<int> mons;
    int L = 1 << n;
    mons.reserve(L);
    for (int m = 0; m < L; ++m)
        if (wt((u32)m) <= k) mons.push_back(m);
    sort(mons.begin(), mons.end(), [](int a, int b) {
        int da = wt((u32)a), db = wt((u32)b);
        return da < db || (da == db && a < b);
    });
    return mons;
}

static vector<int> zeros_of(const vector<int> &q) {
    vector<int> Z;
    Z.push_back(0);
    for (int x = 1; x < (int)q.size(); ++x)
        if (!q[x]) Z.push_back(x);
    return Z;
}

// Degree-k separator existence / reconstruction by low-weight interpolation.
// A multilinear F of degree <= k is determined by its values on wt <= k.
// Free values sit on {q=1} plus the origin; every other zero is constrained.
struct IBlock { u64 one, two; };
using IRow = vector<IBlock>;

static int iread(const IRow &a, int i) {
    const IBlock b = a[i >> 6];
    return (int)((b.one >> (i & 63)) & 1) + 2 * (int)((b.two >> (i & 63)) & 1);
}

static void iwrite(IRow &a, int i, int v) {
    u64 bit = 1ULL << (i & 63);
    a[i >> 6].one &= ~bit;
    a[i >> 6].two &= ~bit;
    if (v == 1) a[i >> 6].one |= bit;
    if (v == 2) a[i >> 6].two |= bit;
}

template <bool flip>
static void ielim(IBlock *a, const IBlock *b, int len) {
    for (int j = 0; j < len; ++j) {
        u64 p = a[j].one, m = a[j].two;
        u64 s = flip ? b[j].one : b[j].two;
        u64 t = flip ? b[j].two : b[j].one;
        u64 z = ~(p | m), w = ~(s | t);
        a[j] = {(p & w) | (m & t) | (z & s), (m & w) | (p & s) | (z & t)};
    }
}

static void itransform(vector<int> &v, int sign) {
    int M = (int)v.size();
    for (int b = 1; b < M; b *= 2)
        for (int x = 0; x < M; ++x)
            if (x & b) {
                int t = v[x] + sign * v[x ^ b];
                t %= 3;
                if (t < 0) t += 3;
                v[x] = t;
            }
}

// Returns empty string if no degree-<=k separator exists.
static string solve_separator(const vector<int> &q, int n, int k, bool build) {
    init_choose3();
    const int M = 1 << n;
    vector<int> index(M, -1), col;
    for (int j = k; j > 0; --j)
        for (int u = 1; u < M; ++u)
            if (wt((u32)u) == j && q[u] == 1) {
                index[u] = (int)col.size();
                col.push_back(u);
            }
    int last = (int)col.size();
    int len = 1 + (last >> 6);
    index[0] = last;
    vector<IRow> pivot(last);
    vector<int> leading(last, 0);
    for (int w = k + 1; w <= n; ++w) {
        int coeff[25] = {};
        for (int i = 0; i <= k; ++i)
            coeff[i] = choose3[w - i - 1][k - i] * (1 + ((k - i) & 1)) % 3;
        for (int x = 1; x < M; ++x) {
            if (wt((u32)x) != w || q[x] == 1) continue;
            IRow row(len, IBlock{0, 0});
            for (int u = x; u; u = (u - 1) & x)
                if (index[u] >= 0) iwrite(row, index[u], coeff[wt((u32)u)]);
            iwrite(row, last, coeff[0]);
            int b = 0;
            while (true) {
                while (b < len && !(row[b].one | row[b].two)) ++b;
                if (b == len) break;
                int i = b * 64 + __builtin_ctzll(row[b].one | row[b].two);
                if (i == last) return {};
                int v = iread(row, i);
                if (!leading[i]) {
                    leading[i] = v;
                    pivot[i] = std::move(row);
                    break;
                }
                if (leading[i] == v)
                    ielim<false>(row.data() + b, pivot[i].data() + b, len - b);
                else
                    ielim<true>(row.data() + b, pivot[i].data() + b, len - b);
            }
        }
    }
    if (!build) return string(1, '1');  // exists
    vector<int> values(M, 0);
    values[0] = 1;
    for (int i = last - 1; i >= 0 && wt((u32)col[i]) == 1; --i) {
        if (!leading[i]) {
            values[col[i]] = 1;
            break;
        }
    }
    for (int i = last - 1; i >= 0; --i) {
        if (!leading[i]) continue;
        int s = iread(pivot[i], last);
        for (int j = i + 1; j < last; ++j)
            s += iread(pivot[i], j) * values[col[j]];
        values[col[i]] = s * (3 - leading[i]) % 3;
    }
    itransform(values, 2);
    for (int x = 0; x < M; ++x)
        if (wt((u32)x) > k) values[x] = 0;
    itransform(values, 1);
    if (values[0] != 1) return {};
    for (int x = 1; x < M; ++x)
        if (!q[x] && values[x]) return {};
    string P(M, '0');
    for (int x = 0; x < M; ++x) P[x] = char('0' + values[x]);
    return P;
}

static bool separator_exists(const vector<int> &q, int n, int k) {
    if (k < 0) return false;
    if (k >= n) return true;
    // only origin is a zero: constant 1 works at degree 0
    bool only0 = true;
    for (int x = 1; x < (1 << n); ++x)
        if (!q[x]) {
            only0 = false;
            break;
        }
    if (only0) return true;
    return !solve_separator(q, n, k, false).empty();
}

static int origin_degree(const vector<int> &q, int n) {
    bool only0 = true;
    for (int x = 1; x < (1 << n); ++x)
        if (!q[x]) {
            only0 = false;
            break;
        }
    if (only0) return 0;
    int lo = 0, hi = n;
    while (lo < hi) {
        int mid = (lo + hi) >> 1;
        if (separator_exists(q, n, mid)) hi = mid;
        else lo = mid + 1;
    }
    return lo;
}

static string reconstruct_separator(const vector<int> &q, int n, int o) {
    string P = solve_separator(q, n, o, true);
    if (P.empty() || (int)P.size() != (1 << n)) {
        cerr << "separator reconstruction failed\n";
        exit(1);
    }
    return P;
}

static int anf_degree_f3_table(const string &P, int n) {
    int L = 1 << n;
    vector<int> a(L);
    for (int i = 0; i < L; ++i) a[i] = P[i] - '0';
    for (int i = 0; i < n; ++i) {
        int bit = 1 << i;
        for (int m = 0; m < L; ++m)
            if (m & bit) {
                int t = a[m] - a[m ^ bit];
                t %= 3;
                if (t < 0) t += 3;
                a[m] = t;
            }
    }
    int deg = 0;
    for (int m = 0; m < L; ++m)
        if (a[m]) deg = max(deg, wt((u32)m));
    return deg;
}

static int anf_degree_f2_q(vector<int> q, int n) {
    int L = 1 << n;
    for (int i = 0; i < n; ++i) {
        int bit = 1 << i;
        for (int x = 0; x < L; ++x)
            if (x & bit) q[x] ^= q[x ^ bit];
    }
    int deg = 0;
    for (int m = 1; m < L; ++m)
        if (q[m]) deg = max(deg, wt((u32)m));
    return deg;
}

// -------------------- dimensions --------------------

static int dim_coord_exact(const vector<int> &q_in, int n, u32 *best_mask) {
    vector<int> q = q_in;
    int L = 1 << n;
    for (int i = 0; i < n; ++i) {
        int bit = 1 << i;
        for (int x = 0; x < L; ++x)
            if (x & bit) q[x] ^= q[x ^ bit];
    }
    vector<int> edges;
    for (int m = 1; m < L; ++m)
        if (q[m]) edges.push_back(m);
    int best = 0;
    u32 bestS = 0;
    // greedy seed
    vector<int> order(n);
    iota(order.begin(), order.end(), 0);
    vector<int> degv(n, 0);
    for (int e : edges)
        for (int i = 0; i < n; ++i)
            if (e & (1 << i)) degv[i]++;
    sort(order.begin(), order.end(), [&](int a, int b) { return degv[a] < degv[b]; });
    u32 gS = 0;
    for (int v : order) {
        u32 S2 = gS | (1u << v);
        bool ok = true;
        for (int e : edges)
            if (((u32)e & S2) == (u32)e) {
                ok = false;
                break;
            }
        if (ok) gS = S2;
    }
    best = wt(gS);
    bestS = gS;
    struct Rec {
        int n, best;
        u32 bestS;
        const vector<int> *edges;
        void go(int i, u32 S, int taken, int remain) {
            if (taken + remain <= best) return;
            if (i == n) {
                if (taken > best) {
                    best = taken;
                    bestS = S;
                }
                return;
            }
            u32 S2 = S | (1u << i);
            bool ok = true;
            for (int e : *edges)
                if ((e & S2) == (u32)e) {
                    ok = false;
                    break;
                }
            if (ok) go(i + 1, S2, taken + 1, remain - 1);
            go(i + 1, S, taken, remain - 1);
        }
    } rec{n, best, bestS, &edges};
    rec.go(0, 0, 0, n);
    if (best_mask) *best_mask = rec.bestS;
    return rec.best;
}

static int g_best_disj;
static vector<u32> g_best_blocks;
static const vector<int> *g_q;
static chrono::steady_clock::time_point g_disj_t0;
static double g_disj_limit;
static int g_disj_timeout;

static bool block_compatible(const vector<u32> &blocks, u32 S) {
    int k = (int)blocks.size();
    int lim = 1 << k;
    for (int mask = 0; mask < lim; ++mask) {
        u32 x = 0;
        for (int i = 0; i < k; ++i)
            if (mask & (1 << i)) x |= blocks[i];
        x |= S;
        if ((*g_q)[x]) return false;
    }
    return true;
}

static void disj_rec(u32 unused, vector<u32> &blocks) {
    if (g_disj_timeout) return;
    if (now_s(g_disj_t0) > g_disj_limit) {
        g_disj_timeout = 1;
        return;
    }
    int k = (int)blocks.size();
    if (k > g_best_disj) {
        g_best_disj = k;
        g_best_blocks = blocks;
    }
    int rem = wt(unused);
    if (k + rem <= g_best_disj) return;
    if (!unused) return;
    int u = __builtin_ctz(unused);
    disj_rec(unused & ~(1u << u), blocks);
    u32 rest = unused & ~(1u << u);
    u32 sub = rest;
    while (true) {
        u32 S = sub | (1u << u);
        if (!(*g_q)[S] && block_compatible(blocks, S)) {
            blocks.push_back(S);
            disj_rec(unused ^ S, blocks);
            blocks.pop_back();
            if (g_disj_timeout) return;
        }
        if (sub == 0) break;
        sub = (sub - 1) & rest;
    }
}

static int dim_disjoint_exact(const vector<int> &q, int n, double limit, int *exact,
                             vector<u32> *blocks_out) {
    g_q = &q;
    g_best_disj = 0;
    g_best_blocks.clear();
    g_disj_t0 = chrono::steady_clock::now();
    g_disj_limit = limit;
    g_disj_timeout = 0;
    vector<u32> seed;
    u32 unused = (n == 32) ? 0xffffffffu : ((1u << n) - 1u);
    disj_rec(unused, seed);
    if (exact) *exact = g_disj_timeout ? 0 : 1;
    if (blocks_out) *blocks_out = g_best_blocks;
    return g_best_disj;
}

// -------------------- symmetric o_sym (upper bound) --------------------

static int o_sym_mask(int mask, int N) {
    vector<int> zs;
    for (int w = 1; w <= N; ++w)
        if (q_sym_mask(mask, w) == 0) zs.push_back(w);
    for (int k = 0; k <= N; ++k) {
        int m = (int)zs.size();
        int cols = k;  // unknowns c_1..c_k, c_0 fixed to 1
        vector<vector<int>> A(m, vector<int>(cols + 1, 0));
        for (int i = 0; i < m; ++i) {
            int w = zs[i];
            for (int j = 1; j <= k; ++j) A[i][j - 1] = binom3_small(w, j);
            A[i][cols] = 2;  // rhs = -1
        }
        int used = 0;
        for (int c = 0; c < cols; ++c) {
            int piv = -1;
            for (int r = used; r < m; ++r)
                if (A[r][c]) {
                    piv = r;
                    break;
                }
            if (piv < 0) continue;
            swap(A[used], A[piv]);
            int inv = A[used][c] == 1 ? 1 : 2;
            for (int j = c; j <= cols; ++j) A[used][j] = (inv * A[used][j]) % 3;
            for (int r = 0; r < m; ++r) {
                if (r == used || !A[r][c]) continue;
                int f = A[r][c];
                for (int j = c; j <= cols; ++j) {
                    int t = A[r][j] - f * A[used][j];
                    t %= 3;
                    if (t < 0) t += 3;
                    A[r][j] = t;
                }
            }
            ++used;
        }
        bool ok = true;
        for (int r = 0; r < m; ++r) {
            bool zero = true;
            for (int c = 0; c < cols; ++c)
                if (A[r][c]) zero = false;
            if (zero && A[r][cols]) {
                ok = false;
                break;
            }
        }
        if (ok) return k;
    }
    return N;
}

static string mask_name(int mask) {
    string s;
    for (int i = 1; i <= 16; ++i)
        if (mask & (1 << (i - 1))) {
            if (!s.empty()) s += "+";
            s += "e" + to_string(i);
        }
    if (s.empty()) s = "0";
    return s;
}

static int mask_f2_degree_cap(int mask, int N) {
    int d = 0;
    for (int i = 1; i <= N; ++i)
        if (mask & (1 << (i - 1))) d = i;
    return d;
}

static vector<int> q_from_sym_mask(int mask, int N) {
    vector<int> q(1 << N);
    for (int x = 0; x < (1 << N); ++x) q[x] = q_sym_mask(mask, wt((u32)x));
    return q;
}

static void print_sep_stats(const string &P, int n) {
    int L = 1 << n;
    int supp = 0, n2 = 0;
    for (int x = 0; x < L; ++x) {
        if (P[x] != '0') ++supp;
        if (P[x] == '2') ++n2;
    }
    int deg = anf_degree_f3_table(P, n);
    // symmetry: constant on weights?
    vector<int> seen(n + 1, -1);
    int symmetric = 1;
    for (int x = 0; x < L; ++x) {
        int w = wt((u32)x);
        int v = P[x] - '0';
        if (seen[w] < 0) seen[w] = v;
        else if (seen[w] != v) symmetric = 0;
    }
    cout << "SEP deg " << deg << " supp " << supp << " n2 " << n2
         << " symmetric " << symmetric << " origin " << P[0] << "\n";
    cout << "SEPWT";
    for (int w = 0; w <= n; ++w) cout << " " << w << ":" << (seen[w] < 0 ? -1 : seen[w]);
    cout << "\n";
}

int main(int argc, char **argv) {
    if (argc < 2) {
        cerr << "usage:\n"
                "  engine odeg N qpath\n"
                "  engine ole N qpath K     # 1 if o<=K else 0\n"
                "  engine sep N qpath outpath\n"
                "  engine anatomy N qpath seppath [disj_limit]\n"
                "  engine batch N   # stdin q bitstrings, one per line; prints o\n"
                "  engine symscan d Nmax          # o_sym table\n"
                "  engine symunres d N            # unrestricted o for all deg<=d masks\n"
                "  engine selftest\n";
        return 1;
    }
    string cmd = argv[1];
    if (cmd == "selftest") {
        // even weight on 3 bits: Z even, known small
        int n = 4;
        vector<int> q(1 << n);
        for (int x = 0; x < (1 << n); ++x) q[x] = wt((u32)x) & 1;
        int o = origin_degree(q, n);
        auto P = reconstruct_separator(q, n, o);
        if (P[0] == '0') return 2;
        for (int x = 1; x < (1 << n); ++x)
            if (!q[x] && P[x] != '0') return 3;
        if (anf_degree_f3_table(P, n) != o) return 4;
        // e123 N=8 o=2
        n = 8;
        q = q_from_sym_mask(0b111, n);
        o = origin_degree(q, n);
        if (o != 2) {
            cerr << "e123 N=8 o=" << o << "\n";
            return 5;
        }
        cout << "SELFTEST_OK\n";
        return 0;
    }
    if (cmd == "symscan") {
        int d = atoi(argv[2]);
        int nmax = atoi(argv[3]);
        cout << "mask name deg N o_sym Zwt\n";
        for (int N = 1; N <= nmax; ++N) {
            for (int mask = 1; mask < (1 << d); ++mask) {
                int deg = mask_f2_degree_cap(mask, N);
                if (deg > d) continue;
                int o = o_sym_mask(mask, N);
                cout << mask << " " << mask_name(mask) << " " << deg << " " << N << " " << o << " ";
                for (int w = 0; w <= N; ++w)
                    if (q_sym_mask(mask, w) == 0) cout << w << ",";
                cout << "\n";
            }
        }
        return 0;
    }
    if (cmd == "symunres") {
        int d = atoi(argv[2]);
        int N = atoi(argv[3]);
        cout << "mask\tname\tdeg\tN\tZ\to\to_sym\n";
        for (int mask = 1; mask < (1 << d); ++mask) {
            auto q = q_from_sym_mask(mask, N);
            int Z = 0;
            for (int v : q) Z += !v;
            int o = origin_degree(q, N);
            int os = o_sym_mask(mask, N);
            int deg = anf_degree_f2_q(q, N);
            cout << mask << "\t" << mask_name(mask) << "\t" << deg << "\t" << N
                 << "\t" << Z << "\t" << o << "\t" << os << "\n";
            cout.flush();
        }
        return 0;
    }
    if (cmd == "batch") {
        int N = atoi(argv[2]);
        string s;
        while (cin >> s) {
            auto q = load_q_bits(s, N);
            cout << origin_degree(q, N) << "\n";
            cout.flush();
        }
        return 0;
    }
    if (argc < 4) {
        cerr << "missing args\n";
        return 1;
    }
    int N = atoi(argv[2]);
    string qs = read_q_file(argv[3], N);
    auto q = load_q_bits(qs, N);
    if (cmd == "odeg") {
        cout << origin_degree(q, N) << "\n";
        return 0;
    }
    if (cmd == "ole") {
        if (argc < 5) return 1;
        int K = atoi(argv[4]);
        cout << (separator_exists(q, N, K) ? 1 : 0) << "\n";
        return 0;
    }
    if (cmd == "sep") {
        if (argc < 5) return 1;
        int o = origin_degree(q, N);
        string P = reconstruct_separator(q, N, o);
        ofstream out(argv[4]);
        out << P;
        cout << o << "\n";
        return 0;
    }
    if (cmd == "anatomy") {
        if (argc < 5) return 1;
        double lim = argc >= 6 ? atof(argv[5]) : 8.0;
        int Z = 0;
        for (int v : q) Z += !v;
        int o = origin_degree(q, N);
        string P = reconstruct_separator(q, N, o);
        ofstream out(argv[4]);
        out << P;
        u32 cmask = 0;
        int dc = dim_coord_exact(q, N, &cmask);
        int exact = 0;
        vector<u32> blocks;
        int dd = dim_disjoint_exact(q, N, lim, &exact, &blocks);
        int deg = anf_degree_f2_q(q, N);
        cout << "N " << N << " Z " << Z << " o " << o << " deg " << deg
             << " dim_coord " << dc << " coord_mask " << cmask
             << " dim_disjoint " << dd << " disjoint_exact " << exact << "\n";
        cout << "BLOCKS";
        for (u32 b : blocks) cout << " " << b;
        cout << "\n";
        print_sep_stats(P, N);
        // ANF support of separator
        int L = 1 << N;
        vector<int> a(L);
        for (int i = 0; i < L; ++i) a[i] = P[i] - '0';
        for (int i = 0; i < N; ++i) {
            int bit = 1 << i;
            for (int m = 0; m < L; ++m)
                if (m & bit) {
                    int t = a[m] - a[m ^ bit];
                    t %= 3;
                    if (t < 0) t += 3;
                    a[m] = t;
                }
        }
        int terms = 0;
        for (int m = 0; m < L; ++m)
            if (a[m]) ++terms;
        cout << "ANFTERMS " << terms << "\n";
        cout << "ANF";
        int shown = 0;
        for (int m = 0; m < L && shown < 40; ++m)
            if (a[m]) {
                cout << " " << m << ":" << a[m];
                ++shown;
            }
        cout << "\n";
        return 0;
    }
    cerr << "unknown command\n";
    return 1;
}
