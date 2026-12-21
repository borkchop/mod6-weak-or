// Wave 10C: origin degree, coordinate / disjoint / linear dimensions,
// and constructive F3 H-gate families.
// Build: g++ -O3 -std=c++17 -march=native -fopenmp -o /tmp/wave10c_engine engine.cpp
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <functional>
#include <iostream>
#include <numeric>
#include <random>
#include <string>
#include <unordered_set>
#include <utility>
#include <vector>
#ifdef _OPENMP
#include <omp.h>
#endif

using namespace std;
using u64 = uint64_t;
using u32 = uint32_t;
using Word = uint64_t;

static int wt(unsigned x) { return __builtin_popcount(x); }
static int md3(int x) {
    x %= 3;
    return x < 0 ? x + 3 : x;
}

static string read_line() {
    string s;
    if (!getline(cin, s)) return "";
    if (!s.empty() && s.back() == '\r') s.pop_back();
    return s;
}

static string read_q(int n) {
    string q = read_line();
    if ((int)q.size() != (1 << n) || q[0] != '0') {
        fprintf(stderr, "bad q table n=%d size=%zu\n", n, q.size());
        exit(2);
    }
    return q;
}

static double now_s(chrono::steady_clock::time_point t0) {
    return chrono::duration<double>(chrono::steady_clock::now() - t0).count();
}

// -------------------- origin interpolator (Wave 9B / origin_f3) --------------------
static int choose3[29][29];
static void init_choose() {
    for (int n = 0; n <= 28; ++n) {
        choose3[n][0] = 1;
        for (int i = 1; i <= n; ++i)
            choose3[n][i] = (choose3[n - 1][i] + choose3[n - 1][i - 1]) % 3;
    }
}

struct Block {
    Word one, two;
};
using Row = vector<Block>;

static int read_cell(const Row &a, int i) {
    const Block b = a[i >> 6];
    return (int)((b.one >> (i & 63)) & 1) + 2 * (int)((b.two >> (i & 63)) & 1);
}
static void write_cell(Row &a, int i, int v) {
    Word bit = Word(1) << (i & 63);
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
static void transform3(vector<int> &v, int sign) {
    for (int b = 1; b < (int)v.size(); b *= 2)
        for (int x = 0; x < (int)v.size(); ++x)
            if (x & b) v[x] = md3(v[x] + sign * v[x ^ b]);
}

static vector<int> solve_sep(int n, const string &q, int k) {
    const int M = 1 << n;
    vector<int> index(M, -1), col;
    for (int j = k; j > 0; --j)
        for (int u = 1; u < M; ++u)
            if (wt(u) == j && q[u] == '1') {
                index[u] = (int)col.size();
                col.push_back(u);
            }
    int last = (int)col.size(), len = 1 + (last >> 6);
    index[0] = last;
    vector<Row> pivot(last);
    vector<int> leading(last);
    for (int w = k + 1; w <= n; ++w) {
        int coeff[29] = {};
        for (int i = 0; i <= k; ++i)
            coeff[i] = choose3[w - i - 1][k - i] * (1 + ((k - i) & 1)) % 3;
        for (int x = 1; x < M; ++x) {
            if (wt(x) != w || q[x] == '1') continue;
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
    vector<int> values(M);
    values[0] = 1;
    for (int i = last - 1; i >= 0 && wt(col[i]) == 1; --i) {
        if (!leading[i]) {
            values[col[i]] = 1;
            break;
        }
    }
    for (int i = last - 1; i >= 0; --i) {
        if (!leading[i]) continue;
        int s = read_cell(pivot[i], last);
        for (int j = i + 1; j < last; ++j) s += read_cell(pivot[i], j) * values[col[j]];
        values[col[i]] = s * (3 - leading[i]) % 3;
    }
    transform3(values, 2);
    for (int x = 0; x < M; ++x)
        if (wt(x) > k) values[x] = 0;
    transform3(values, 1);
    if (values[0] != 1) return {};
    for (int x = 1; x < M; ++x)
        if (q[x] == '0' && values[x]) return {};
    return values;
}

static int f3_degree_vals(vector<int> c, int n) {
    for (int i = 0; i < n; i++) {
        int bit = 1 << i;
        for (int x = 0; x < (1 << n); x++)
            if (x & bit) c[x] = md3(c[x] - c[x ^ bit]);
    }
    int deg = -1;
    for (int m = 0; m < (1 << n); m++)
        if (c[m]) deg = max(deg, wt(m));
    return deg;
}

static int cmd_interp(int n, int kmax) {
    string q = read_q(n);
    auto t0 = chrono::steady_clock::now();
    int o = -1;
    vector<int> sep;
    int klim = n;
    int kstart = 1;
    if (kmax > 0) kstart = max(1, min(kmax, n));
    for (int k = kstart; k <= klim; k++) {
        sep = solve_sep(n, q, k);
        if (!sep.empty()) {
            o = k;
            break;
        }
    }
    // If the caller supplied a lower start that already separates, walk down.
    if (o == kstart && kstart > 1) {
        for (int k = kstart - 1; k >= 1; --k) {
            auto prev = solve_sep(n, q, k);
            if (prev.empty()) break;
            sep = std::move(prev);
            o = k;
        }
    }
    double sec = now_s(t0);
    if (o < 0) {
        printf("INTERP n=%d o=-1 kstart=%d time=%.3f\n", n, kstart, sec);
        return 0;
    }
    int deg = f3_degree_vals(sep, n);
    printf("INTERP n=%d o=%d deg=%d time=%.3f\n", n, o, deg, sec);
    for (int v : sep) putchar('0' + v);
    putchar('\n');
    return 0;
}

static int cmd_tryk(int n, int k) {
    string q = read_q(n);
    auto t0 = chrono::steady_clock::now();
    auto sep = solve_sep(n, q, k);
    printf("TRYK n=%d k=%d ok=%d time=%.3f\n", n, k, sep.empty() ? 0 : 1, now_s(t0));
    if (!sep.empty()) {
        for (int v : sep) putchar('0' + v);
        putchar('\n');
    }
    return 0;
}

// -------------------- ANF / dim_coord --------------------
static void anf_f2(vector<int> &q, int n) {
    for (int i = 0; i < n; i++) {
        int bit = 1 << i;
        for (int x = 0; x < (1 << n); x++)
            if (x & bit) q[x] ^= q[x ^ bit];
    }
}

static int g_best_coord;
static vector<int> g_edges; // hyperedge masks
static int g_n;

static bool independent_set(u32 S) {
    for (int e : g_edges)
        if ((e & S) == (u32)e) return false;
    return true;
}

static void mis_bb(int i, u32 S, int taken, int remain) {
    if (taken + remain <= g_best_coord) return;
    if (i == g_n) {
        if (taken > g_best_coord) g_best_coord = taken;
        return;
    }
    // include i if still independent
    u32 S2 = S | (1u << i);
    if (independent_set(S2))
        mis_bb(i + 1, S2, taken + 1, remain - 1);
    mis_bb(i + 1, S, taken, remain - 1);
}

static int cmd_dimcoord(int n) {
    string qs = read_q(n);
    auto t0 = chrono::steady_clock::now();
    vector<int> q(1 << n);
    for (int x = 0; x < (1 << n); x++) q[x] = qs[x] - '0';
    anf_f2(q, n);
    g_edges.clear();
    for (int m = 1; m < (1 << n); m++)
        if (q[m]) g_edges.push_back(m);
    g_n = n;
    g_best_coord = 0;
    // greedy lower bound: add variables in order of increasing degree
    vector<int> order(n);
    iota(order.begin(), order.end(), 0);
    vector<int> degv(n, 0);
    for (int e : g_edges)
        for (int i = 0; i < n; i++)
            if (e & (1 << i)) degv[i]++;
    sort(order.begin(), order.end(), [&](int a, int b) { return degv[a] < degv[b]; });
    u32 gS = 0;
    int gT = 0;
    for (int v : order) {
        u32 S2 = gS | (1u << v);
        if (independent_set(S2)) {
            gS = S2;
            gT++;
        }
    }
    g_best_coord = gT;
    u32 bestS = gS;
    // exact branch and bound on original index order, seeded with greedy
    // Re-run recording the set: custom recursion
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
    } rec{n, g_best_coord, bestS, &g_edges};
    rec.go(0, 0, 0, n);
    printf("DIMCOORD n=%d dim=%d mask=%u edges=%zu time=%.3f exact=1\n",
           n, rec.best, rec.bestS, g_edges.size(), now_s(t0));
    return 0;
}

// -------------------- dim_disjoint --------------------
static int g_best_disj;
static vector<u32> g_best_blocks;
static const string *g_q;
static int g_disj_n;
static chrono::steady_clock::time_point g_disj_t0;
static double g_disj_limit;
static int g_disj_timeout;

static bool block_compatible(const vector<u32> &blocks, u32 S) {
    int k = (int)blocks.size();
    int lim = 1 << k;
    for (int mask = 0; mask < lim; ++mask) {
        u32 x = S;
        for (int i = 0; i < k; ++i)
            if (mask & (1 << i)) x |= blocks[i];
        if ((*g_q)[x] == '1') return false;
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
    // leave u unused
    disj_rec(unused & ~(1u << u), blocks);
    // u starts a block: enumerate subsets of unused containing u
    u32 rest = unused & ~(1u << u);
    // iterate subsets of rest
    u32 sub = rest;
    while (true) {
        u32 S = sub | (1u << u);
        if ((*g_q)[S] == '0' && block_compatible(blocks, S)) {
            blocks.push_back(S);
            disj_rec(unused ^ S, blocks);
            blocks.pop_back();
            if (g_disj_timeout) return;
        }
        if (sub == 0) break;
        sub = (sub - 1) & rest;
    }
}

static int cmd_dimdisjoint(int n, double limit) {
    string q = read_q(n);
    auto t0 = chrono::steady_clock::now();
    g_q = &q;
    g_disj_n = n;
    g_best_disj = 0;
    g_best_blocks.clear();
    g_disj_t0 = t0;
    g_disj_limit = limit;
    g_disj_timeout = 0;
    // seed with coordinate independent set of zeros: size-1 blocks with q(e_i)=0
    vector<u32> seed;
    u32 used = 0;
    for (int i = 0; i < n; i++) {
        u32 S = 1u << i;
        if (q[S] == '0' && block_compatible(seed, S)) {
            seed.push_back(S);
            used |= S;
        }
    }
    g_best_disj = (int)seed.size();
    g_best_blocks = seed;
    vector<u32> blocks;
    disj_rec((1u << n) - 1u, blocks);
    printf("DIMDISJ n=%d dim=%d exact=%d nblocks=%zu time=%.3f blocks=",
           n, g_best_disj, g_disj_timeout ? 0 : 1, g_best_blocks.size(), now_s(t0));
    for (size_t i = 0; i < g_best_blocks.size(); i++) {
        if (i) putchar(',');
        printf("%u", g_best_blocks[i]);
    }
    putchar('\n');
    return 0;
}

// -------------------- dim_F2_linear --------------------
static int g_best_lin;
static vector<u32> g_best_basis;
static int g_lin_timeout;
static chrono::steady_clock::time_point g_lin_t0;
static double g_lin_limit;
static vector<u32> g_zeros;

static bool span_in_Z(const string &q, const vector<u32> &basis) {
    int k = (int)basis.size();
    int lim = 1 << k;
    for (int mask = 1; mask < lim; ++mask) {
        u32 x = 0;
        for (int i = 0; i < k; ++i)
            if (mask & (1 << i)) x ^= basis[i];
        if (q[x] == '1') return false;
    }
    return true;
}

static bool in_span(const vector<u32> &basis, u32 v) {
    // Gaussian eliminate
    u32 b[32];
    int r = 0;
    for (u32 x : basis) {
        for (int i = 0; i < r; i++) x = min(x, x ^ b[i]);
        if (x) b[r++] = x;
    }
    for (int i = 0; i < r; i++) v = min(v, v ^ b[i]);
    return v == 0;
}

static void lin_rec(const string &q, vector<u32> &basis, const vector<u32> &cand) {
    if (g_lin_timeout) return;
    if (now_s(g_lin_t0) > g_lin_limit) {
        g_lin_timeout = 1;
        return;
    }
    int k = (int)basis.size();
    if (k > g_best_lin) {
        g_best_lin = k;
        g_best_basis = basis;
    }
    if (k + (int)cand.size() <= g_best_lin) return;
    // upper bound: remaining independent directions limited by zeros
    for (size_t i = 0; i < cand.size(); i++) {
        if (k + (int)(cand.size() - i) <= g_best_lin) return;
        u32 v = cand[i];
        basis.push_back(v);
        vector<u32> next;
        next.reserve(cand.size() - i);
        int span_n = 1 << (k + 1);
        for (size_t j = i + 1; j < cand.size(); j++) {
            u32 w = cand[j];
            if (in_span(basis, w)) continue;
            bool ok = true;
            // check w xor span(basis without w) already? basis includes v and previous.
            // Need w xor every vector in span(basis) to be zero of q, and w itself.
            // span(basis) currently includes v. Points: all xor combinations of basis, plus w xor those.
            for (int mask = 0; mask < (1 << (k + 1)); ++mask) {
                u32 x = w;
                for (int t = 0; t < k + 1; ++t)
                    if (mask & (1 << t)) x ^= basis[t];
                if (q[x] == '1') {
                    ok = false;
                    break;
                }
            }
            (void)span_n;
            if (ok) next.push_back(w);
        }
        lin_rec(q, basis, next);
        basis.pop_back();
        if (g_lin_timeout) return;
    }
}

static int cmd_dimlinear(int n, double limit) {
    string q = read_q(n);
    auto t0 = chrono::steady_clock::now();
    g_zeros.clear();
    for (int x = 1; x < (1 << n); x++)
        if (q[x] == '0') g_zeros.push_back((u32)x);
    // low-weight zeros first: better greedy and earlier hits
    sort(g_zeros.begin(), g_zeros.end(), [](u32 a, u32 b) {
        int wa = wt(a), wb = wt(b);
        return wa < wb || (wa == wb && a < b);
    });
    g_best_lin = 0;
    g_best_basis.clear();
    g_lin_timeout = 0;
    g_lin_t0 = t0;
    g_lin_limit = limit;
    vector<u32> greedy;
    for (u32 v : g_zeros) {
        if (in_span(greedy, v)) continue;
        greedy.push_back(v);
        if (!span_in_Z(q, greedy)) greedy.pop_back();
    }
    // extra greedy restarts from random order samples of low weight
    mt19937 rng(91011u + n);
    for (int rst = 0; rst < 12; rst++) {
        vector<u32> cand = g_zeros;
        shuffle(cand.begin(), cand.end(), rng);
        vector<u32> b;
        for (u32 v : cand) {
            if (in_span(b, v)) continue;
            b.push_back(v);
            if (!span_in_Z(q, b)) b.pop_back();
        }
        if ((int)b.size() > (int)greedy.size()) greedy = b;
    }
    g_best_lin = (int)greedy.size();
    g_best_basis = greedy;
    vector<u32> basis;
    lin_rec(q, basis, g_zeros);
    printf("DIMLIN n=%d dim=%d exact=%d time=%.3f basis=",
           n, g_best_lin, g_lin_timeout ? 0 : 1, now_s(t0));
    for (size_t i = 0; i < g_best_basis.size(); i++) {
        if (i) putchar(',');
        printf("%u", g_best_basis[i]);
    }
    putchar('\n');
    return 0;
}

// -------------------- H-gate helpers --------------------
static int gate_degree_and_check(const string &q, const vector<int> &H, int n, int *ok) {
    int N = 1 << n;
    *ok = 1;
    if (H[0] != 1) *ok = 0;
    for (int x = 0; x < N; x++)
        if (q[x] == '1' && H[x] != 0) *ok = 0;
    return f3_degree_vals(H, n);
}

static int eval_lin_f3(u32 x, const vector<int> &a) {
    int s = 0;
    for (int i = 0; i < (int)a.size(); i++)
        if (x & (1u << i)) s += a[i];
    return md3(s);
}

// Family 1: greedy F3-linear forms
static int cmd_family1(int n, int restarts, int seed) {
    string q = read_q(n);
    auto t0 = chrono::steady_clock::now();
    int M = 1 << n;
    mt19937 rng(seed);

    // candidate forms: all support <=3 with coeffs in {1,2}, plus all weight-1, plus random dense
    vector<vector<int>> forms;
    auto add_form = [&](vector<int> a) {
        int first = 0;
        for (int v : a)
            if (v) {
                first = v;
                break;
            }
        if (!first) return;
        if (first == 2)
            for (int &v : a) v = md3(2 * v); // normalize first nonzero to 1
        forms.push_back(std::move(a));
    };
    for (int i = 0; i < n; i++) {
        vector<int> a(n, 0);
        a[i] = 1;
        add_form(a);
    }
    for (int i = 0; i < n; i++)
        for (int j = i + 1; j < n; j++)
            for (int c = 1; c <= 2; c++) {
                vector<int> a(n, 0);
                a[i] = 1;
                a[j] = c;
                add_form(a);
            }
    for (int i = 0; i < n; i++)
        for (int j = i + 1; j < n; j++)
            for (int k = j + 1; k < n; k++)
                for (int c1 = 1; c1 <= 2; c1++)
                    for (int c2 = 1; c2 <= 2; c2++) {
                        vector<int> a(n, 0);
                        a[i] = 1;
                        a[j] = c1;
                        a[k] = c2;
                        add_form(a);
                    }
    for (int t = 0; t < 400; t++) {
        vector<int> a(n);
        for (int i = 0; i < n; i++) a[i] = (int)(rng() % 3);
        add_form(a);
    }

    // unique forms
    sort(forms.begin(), forms.end());
    forms.erase(unique(forms.begin(), forms.end()), forms.end());

    int best_deg = n + 1;
    int best_m = -1;
    int best_olb = -1;
    vector<int> bestH;
    vector<vector<int>> bestForms;

    auto consider = [&](const vector<vector<int>> &chosen) {
        vector<int> H(M, 1);
        for (int x = 0; x < M; x++) {
            int v = 1;
            for (const auto &a : chosen) {
                int l = eval_lin_f3((u32)x, a);
                int f = md3(1 - l * l);
                v = md3(v * f);
                if (!v) break;
            }
            H[x] = v;
        }
        int ok = 0;
        int deg = gate_degree_and_check(q, H, n, &ok);
        if (ok && deg < best_deg) {
            best_deg = deg;
            best_m = (int)chosen.size();
            best_olb = n - deg;
            bestH = H;
            bestForms = chosen;
        }
    };

    // Coordinate baseline: weight-1 forms on a maximum zero coordinate cube.
    {
        vector<int> anf(M);
        for (int x = 0; x < M; x++) anf[x] = q[x] - '0';
        anf_f2(anf, n);
        vector<int> edges;
        for (int m = 1; m < M; m++)
            if (anf[m]) edges.push_back(m);
        int bestc = 0;
        u32 bestS = 0;
        function<void(int, u32, int)> rec = [&](int i, u32 S, int taken) {
            if (taken + (n - i) <= bestc) return;
            if (i == n) {
                if (taken > bestc) {
                    bestc = taken;
                    bestS = S;
                }
                return;
            }
            u32 S2 = S | (1u << i);
            bool ok = true;
            for (int e : edges)
                if ((e & (int)S2) == e) {
                    ok = false;
                    break;
                }
            if (ok) rec(i + 1, S2, taken + 1);
            rec(i + 1, S, taken);
        };
        rec(0, 0, 0);
        vector<vector<int>> chosen;
        for (int i = 0; i < n; i++)
            if (!(bestS & (1u << i))) {
                vector<int> a(n, 0);
                a[i] = 1;
                chosen.push_back(a);
            }
        consider(chosen);
    }

    for (int rst = 0; rst < restarts; rst++) {
        vector<char> live(M, 1);
        vector<vector<int>> chosen;
        int ones_left = 0;
        for (int x = 1; x < M; x++)
            if (q[x] == '1') ones_left++;
        int guard = 0;
        while (ones_left > 0 && guard++ < n + 4) {
            int best_kill = -1;
            int best_idx = -1;
            int sample_cap = (rst == 0) ? (int)forms.size() : min((int)forms.size(), 800);
            vector<int> idxs(forms.size());
            iota(idxs.begin(), idxs.end(), 0);
            if (rst > 0) {
                shuffle(idxs.begin(), idxs.end(), rng);
                idxs.resize(sample_cap);
            }
            for (int idx : idxs) {
                const auto &a = forms[idx];
                int kill = 0;
                int survive_ones = 0;
                for (int x = 1; x < M; x++) {
                    if (!live[x] || q[x] != '1') continue;
                    if (eval_lin_f3((u32)x, a) != 0) kill++;
                    else survive_ones++;
                }
                (void)survive_ones;
                if (kill > best_kill) {
                    best_kill = kill;
                    best_idx = idx;
                }
            }
            if (best_idx < 0 || best_kill <= 0) break;
            chosen.push_back(forms[best_idx]);
            ones_left = 0;
            for (int x = 1; x < M; x++) {
                if (!live[x]) continue;
                if (eval_lin_f3((u32)x, forms[best_idx]) != 0) live[x] = 0;
                else if (q[x] == '1') ones_left++;
            }
        }
        if (ones_left == 0) consider(chosen);
    }

    // also the pure coordinate gate from dimcoord is included if greedy finds it
    printf("FAM1 n=%d deg=%d m=%d olb=%d time=%.3f\n", n, best_deg > n ? -1 : best_deg,
           best_m, best_olb, now_s(t0));
    if (best_deg <= n) {
        for (int v : bestH) putchar('0' + v);
        putchar('\n');
        printf("FORMS %zu\n", bestForms.size());
        for (auto &a : bestForms) {
            for (int i = 0; i < n; i++) {
                if (i) putchar(',');
                printf("%d", a[i]);
            }
            putchar('\n');
        }
    }
    return 0;
}

// Family 2: disjoint-block local annihilators, including equality-block gates
static vector<int> block_eq_factor_table; // unused

static void apply_eq_block(vector<int> &H, int n, u32 S) {
    int M = 1 << n;
    if (!S) return;
    int rep = __builtin_ctz(S);
    vector<int> others;
    for (int i = 0; i < n; i++)
        if ((S & (1u << i)) && i != rep) others.push_back(i);
    for (int x = 0; x < M; x++) {
        int v = H[x];
        int xr = (x >> rep) & 1;
        for (int j : others) {
            int xj = (x >> j) & 1;
            int f = md3(1 - xr - xj); // 1 - x_rep - x_j ; at both 1 equals -1
            v = md3(v * f);
        }
        H[x] = v;
    }
}

static int cmd_family2(int n, double limit) {
    string q = read_q(n);
    auto t0 = chrono::steady_clock::now();
    int M = 1 << n;
    // First, compute dim_disjoint (or timeout lower bound) and build the equality-block gate
    g_q = &q;
    g_best_disj = 0;
    g_best_blocks.clear();
    g_disj_t0 = t0;
    g_disj_limit = limit * 0.6;
    g_disj_timeout = 0;
    vector<u32> blocks;
    disj_rec((1u << n) - 1u, blocks);

    int best_deg = n + 1;
    int best_olb = -1;
    vector<int> bestH;
    string best_kind = "none";

    auto considerH = [&](vector<int> H, const string &kind) {
        int ok = 0;
        int deg = gate_degree_and_check(q, H, n, &ok);
        if (ok && deg < best_deg) {
            best_deg = deg;
            best_olb = n - deg;
            bestH = std::move(H);
            best_kind = kind;
        }
    };

    // equality-block gate from best disjoint blocks; unused vars forced to 0
    {
        vector<int> H(M, 1);
        u32 covered = 0;
        for (u32 S : g_best_blocks) {
            covered |= S;
            apply_eq_block(H, n, S);
        }
        for (int i = 0; i < n; i++)
            if (!(covered & (1u << i))) {
                for (int x = 0; x < M; x++)
                    if (x & (1 << i)) H[x] = 0;
                    else H[x] = H[x]; // 1 - x_i
                for (int x = 0; x < M; x++)
                    if ((x & (1 << i)) == 0) {
                        // multiply by 1
                    } else
                        H[x] = 0;
            }
        // rewrite leftover cleanly
        H.assign(M, 1);
        covered = 0;
        for (u32 S : g_best_blocks) covered |= S;
        for (int x = 0; x < M; x++) {
            int v = 1;
            for (int i = 0; i < n; i++)
                if (!(covered & (1u << i)) && (x & (1 << i))) v = 0;
            H[x] = v;
        }
        for (u32 S : g_best_blocks) apply_eq_block(H, n, S);
        considerH(H, "eq_blocks");
    }

    // Pair / triple partitions: local degree < |S| annihilators via equality when possible
    // Search random partitions into blocks of size 2..4 and build per-block min interpolants
    mt19937 rng(20261221u + n);
    int trials = (n <= 16) ? 80 : 40;
    for (int t = 0; t < trials && now_s(t0) < limit; t++) {
        vector<int> perm(n);
        iota(perm.begin(), perm.end(), 0);
        shuffle(perm.begin(), perm.end(), rng);
        vector<u32> part;
        int i = 0;
        while (i < n) {
            int sz = 2 + (int)(rng() % 3); // 2,3,4
            if (i + sz > n) sz = n - i;
            if (sz <= 0) break;
            u32 S = 0;
            for (int k = 0; k < sz; k++) S |= 1u << perm[i + k];
            part.push_back(S);
            i += sz;
        }
        // For each block, local pattern a is forbidden if EVERY completion? too strong.
        // Instead: H_b vanishes on local assignments that appear in some q=1 point
        // whose other blocks are all-zero. Then product may fail; we check.
        vector<int> H(M, 1);
        bool usable = true;
        for (u32 S : part) {
            int sz = wt(S);
            int vars[8], nv = 0;
            for (int b = 0; b < n; b++)
                if (S & (1u << b)) vars[nv++] = b;
            int locN = 1 << nv;
            vector<int> forbid(locN, 0);
            forbid[0] = 0;
            for (int loc = 1; loc < locN; loc++) {
                u32 x = 0;
                for (int k = 0; k < nv; k++)
                    if (loc & (1 << k)) x |= 1u << vars[k];
                if (q[x] == '1') forbid[loc] = 1;
            }
            // Build local H_b of degree < sz: start with 1, multiply equality factors if
            // the all-equal constraints kill forbidden locals; else use product (1-x_j) for
            // bits that never appear? User requires deg < |S|. If sz==1, H=1-x.
            vector<int> Hb(locN, 1);
            if (sz == 1) {
                Hb[0] = 1;
                Hb[1] = 0;
            } else {
                // equality-style: vanish unless all bits equal. Degree sz-1.
                for (int loc = 0; loc < locN; loc++) {
                    int v = 1;
                    int xr = loc & 1;
                    for (int k = 1; k < nv; k++) {
                        int xj = (loc >> k) & 1;
                        v = md3(v * md3(1 - xr - xj));
                    }
                    Hb[loc] = v;
                }
                // If this local gate does not kill a forbidden local zero-extended point,
                // try the origin indicator of {0} which has degree sz, too big; mark unusable
                // unless forbidden locals are exactly the non-constant ones or a subset.
                for (int loc = 1; loc < locN; loc++)
                    if (forbid[loc] && Hb[loc] != 0) usable = false;
            }
            if (!usable) break;
            for (int x = 0; x < M; x++) {
                int loc = 0;
                for (int k = 0; k < nv; k++)
                    if (x & (1 << vars[k])) loc |= 1 << k;
                H[x] = md3(H[x] * Hb[loc]);
            }
        }
        if (usable) considerH(H, "rand_partition");
    }

    // Also try: for each block size-2 matching, degree-1 pair gates 1-x-y
    if (n <= 20 && now_s(t0) < limit) {
        // greedy matching of pairs with q(e_i xor e_j)=0 and pair-equality subspace in Z
        // when other selected pairs also considered later; simple sequential
        vector<int> used(n, 0);
        vector<u32> pairs;
        for (int i = 0; i < n; i++)
            if (!used[i])
                for (int j = i + 1; j < n; j++)
                    if (!used[j]) {
                        u32 S = (1u << i) | (1u << j);
                        if (q[S] == '0') {
                            pairs.push_back(S);
                            used[i] = used[j] = 1;
                            break;
                        }
                    }
        vector<int> H(M, 1);
        u32 covered = 0;
        for (u32 S : pairs) {
            covered |= S;
            apply_eq_block(H, n, S);
        }
        for (int b = 0; b < n; b++)
            if (!(covered & (1u << b)))
                for (int x = 0; x < M; x++)
                    if (x & (1 << b)) H[x] = 0;
        considerH(H, "pair_match");
    }

    printf("FAM2 n=%d deg=%d olb=%d disj=%d disj_exact=%d kind=%s time=%.3f\n",
           n, best_deg > n ? -1 : best_deg, best_olb, g_best_disj,
           g_disj_timeout ? 0 : 1, best_kind.c_str(), now_s(t0));
    if (best_deg <= n) {
        for (int v : bestH) putchar('0' + v);
        putchar('\n');
    }
    return 0;
}

// Family 3: coupled / mod-3 lifts
static int anf_int_eval_from_f2anf(const vector<int> &anf, int n, int x) {
    int s = 0;
    for (int m = 0; m < (1 << n); m++)
        if (anf[m] && ((x & m) == m)) s ^= 0, s += 1; // integer count of live monomials
    return s;
}

static int cmd_family3(int n, int samples, int seed) {
    string qs = read_q(n);
    auto t0 = chrono::steady_clock::now();
    int M = 1 << n;
    vector<int> q(M);
    for (int x = 0; x < M; x++) q[x] = qs[x] - '0';
    vector<int> anf = q;
    anf_f2(anf, n);

    int best_deg = n + 1;
    int best_olb = -1;
    vector<int> bestH;
    string best_kind = "none";
    auto considerH = [&](vector<int> H, const string &kind) {
        int ok = 0;
        int deg = gate_degree_and_check(qs, H, n, &ok);
        if (ok && deg < best_deg) {
            best_deg = deg;
            best_olb = n - deg;
            bestH = std::move(H);
            best_kind = kind;
        }
    };

    // Lift 1: integer ANF sum S(x); q=1 iff S odd. Over F3, 1-S^2 is NOT parity.
    // Use H = 1 - q_f3 where q_f3 is the F3 evaluation of the same ANF (sum of monomials mod 3).
    vector<int> qf3(M);
    for (int x = 0; x < M; x++) {
        int s = 0;
        for (int m = 1; m < M; m++)
            if (anf[m] && ((x & m) == m)) s++;
        qf3[x] = md3(s);
    }
    {
        vector<int> H(M);
        for (int x = 0; x < M; x++) H[x] = md3(1 - qf3[x] * qf3[x]);
        considerH(H, "anf_sum_mod3");
    }
    // Lift 2: same ANF but XOR-lift is q itself in {0,1}; H=1-q has F3 degree of q over F3
    {
        vector<int> H(M);
        for (int x = 0; x < M; x++) H[x] = q[x] ? 0 : 1; // 1-q, but q is F2; as F3 values 0,1
        considerH(H, "one_minus_q");
    }
    // Lift 3: Walsh/mod-3 weight of the input
    {
        vector<int> H(M);
        for (int x = 0; x < M; x++) {
            int b = wt(x) % 3;
            H[x] = md3(1 - b * b);
        }
        considerH(H, "weight_mod3");
    }
    // Lift 4: product of (1 - l^2) already family 1; here quadratic g
    mt19937 rng(seed);
    // random F3 quadratic g, H=1-g^2, keep if valid
    int nmon2 = n + n * (n - 1) / 2;
    for (int s = 0; s < samples; s++) {
        vector<int> coeff(nmon2);
        for (int &c : coeff) c = (int)(rng() % 3);
        vector<int> H(M);
        bool nonzero_on_ones = true;
        for (int x = 0; x < M; x++) {
            int g = 0, t = 0;
            for (int i = 0; i < n; i++) {
                if (x & (1 << i)) g += coeff[t];
                t++;
            }
            for (int i = 0; i < n; i++)
                for (int j = i + 1; j < n; j++) {
                    if ((x & (1 << i)) && (x & (1 << j))) g += coeff[t];
                    t++;
                }
            g = md3(g);
            H[x] = md3(1 - g * g);
            if (qs[x] == '1' && H[x] != 0) nonzero_on_ones = false;
        }
        if (nonzero_on_ones && H[0] == 1) considerH(H, "rand_quad");
        if (now_s(t0) > 20) break;
    }
    // Lift 5: greedy product of (1-g^2) for low-weight F3 quadratics / cubics
    {
        vector<vector<int>> gs;
        // weight-1 and pair XOR / equality already partly covered; add triple sums
        for (int i = 0; i < n; i++) {
            vector<int> g(M);
            for (int x = 0; x < M; x++) g[x] = (x >> i) & 1;
            gs.push_back(g);
        }
        for (int i = 0; i < n; i++)
            for (int j = i + 1; j < n; j++) {
                vector<int> gxor(M), geq(M), gand(M);
                for (int x = 0; x < M; x++) {
                    int a = (x >> i) & 1, b = (x >> j) & 1;
                    gxor[x] = md3(a + b + a * b);
                    geq[x] = md3(a + 2 * b);
                    gand[x] = a & b;
                }
                gs.push_back(gxor);
                gs.push_back(geq);
                gs.push_back(gand);
            }
        vector<char> live(M, 1);
        vector<int> H(M, 1);
        int ones_left = 0;
        for (int x = 1; x < M; x++)
            if (qs[x] == '1') ones_left++;
        int guard = 0;
        while (ones_left > 0 && guard++ < n + 2) {
            int best_kill = -1, best_i = -1;
            for (int i = 0; i < (int)gs.size(); i++) {
                int kill = 0;
                for (int x = 1; x < M; x++) {
                    if (!live[x] || qs[x] != '1') continue;
                    if (gs[i][x] != 0) kill++;
                }
                if (kill > best_kill) {
                    best_kill = kill;
                    best_i = i;
                }
            }
            if (best_i < 0 || best_kill <= 0) break;
            ones_left = 0;
            for (int x = 0; x < M; x++) {
                int f = md3(1 - gs[best_i][x] * gs[best_i][x]);
                H[x] = md3(H[x] * f);
                if (x && live[x] && f == 0) live[x] = 0;
                if (x && live[x] && qs[x] == '1') ones_left++;
            }
        }
        if (ones_left == 0) considerH(H, "greedy_coupled");
    }
    // Lift 6: g = q itself over F3 values; already one_minus_q
    // Lift 7: coupled pair lifts g_{ij} = x_i + x_j + x_i x_j (OR) and XOR lift x+y+xy
    {
        // Try H = prod over a matching of (1 - xor_ij^2) = 1 when both bits 0 or both 1? 
        // xor=0 when equal. 1-xor^2 vanishes when bits differ.
        vector<int> H(M, 1);
        for (int i = 0; i + 1 < n; i += 2) {
            for (int x = 0; x < M; x++) {
                int a = (x >> i) & 1, b = (x >> (i + 1)) & 1;
                int xr = md3(a + b + a * b); // XOR over F3
                H[x] = md3(H[x] * md3(1 - xr * xr));
            }
        }
        considerH(H, "pair_xor");
        H.assign(M, 1);
        for (int i = 0; i + 1 < n; i += 2) {
            for (int x = 0; x < M; x++) {
                int a = (x >> i) & 1, b = (x >> (i + 1)) & 1;
                int eqdiff = md3(a + 2 * b); // a - b
                H[x] = md3(H[x] * md3(1 - eqdiff * eqdiff));
            }
        }
        considerH(H, "pair_eq");
    }

    printf("FAM3 n=%d deg=%d olb=%d kind=%s time=%.3f\n",
           n, best_deg > n ? -1 : best_deg, best_olb, best_kind.c_str(), now_s(t0));
    if (best_deg <= n) {
        for (int v : bestH) putchar('0' + v);
        putchar('\n');
    }
    return 0;
}

static u32 IRRED_POLY(int n) {
    switch (n) {
    case 10: return 0x409;
    case 12: return 0x1053;
    case 14: return 0x402B;
    case 16: return 0x1002D;
    case 18: return 0x40081;
    case 20: return 0x100009;
    case 24: return 0x100001B;
    case 28: return 0x10000009;
    default: return 0;
    }
}
static u32 gf_mul_n(u32 a, u32 b, int m, u32 poly) {
    u32 r = 0;
    while (b) {
        if (b & 1) r ^= a;
        b >>= 1;
        a <<= 1;
        if (a & (1u << m)) a ^= poly;
    }
    return r;
}
static u32 gf_pow_n(u32 a, int e, int m, u32 poly) {
    u32 r = 1;
    while (e) {
        if (e & 1) r = gf_mul_n(r, a, m, poly);
        a = gf_mul_n(a, a, m, poly);
        e >>= 1;
    }
    return r;
}
static int gf_trace_n(u32 a, int m, u32 poly) {
    u32 t = 0, x = a;
    for (int i = 0; i < m; i++) {
        t ^= x;
        x = gf_mul_n(x, x, m, poly);
    }
    return (int)(t & 1);
}
static int cmd_gentrace(int n, int which) {
    u32 poly = IRRED_POLY(n);
    if (!poly) {
        fprintf(stderr, "no irred\n");
        return 2;
    }
    int M = 1 << n;
    string q(M, '0');
    for (int x = 0; x < M; x++) {
        int s = gf_trace_n(gf_pow_n((u32)x, 7, n, poly), n, poly);
        if (which == 37) s ^= gf_trace_n(gf_pow_n((u32)x, 3, n, poly), n, poly);
        q[x] = s ? '1' : '0';
    }
    q[0] = '0';
    fwrite(q.data(), 1, M, stdout);
    putchar('\n');
    return 0;
}

static int cmd_evalH(int n) {
    string q = read_q(n);
    string Hs = read_line();
    if ((int)Hs.size() != (1 << n)) {
        fprintf(stderr, "bad H\n");
        return 2;
    }
    vector<int> H(1 << n);
    for (int i = 0; i < (1 << n); i++) H[i] = Hs[i] - '0';
    int ok = 0;
    int deg = gate_degree_and_check(q, H, n, &ok);
    printf("EVALH n=%d ok=%d deg=%d H0=%d\n", n, ok, deg, H[0]);
    return 0;
}

int main(int argc, char **argv) {
    init_choose();
    if (argc < 2) {
        fprintf(stderr, "usage: engine cmd ...\n");
        return 2;
    }
    string cmd = argv[1];
    if (cmd == "interp") {
        int n = atoi(argv[2]);
        int kmax = argc > 3 ? atoi(argv[3]) : 0;
        return cmd_interp(n, kmax);
    }
    if (cmd == "tryk") return cmd_tryk(atoi(argv[2]), atoi(argv[3]));
    if (cmd == "dimcoord") return cmd_dimcoord(atoi(argv[2]));
    if (cmd == "dimdisjoint") {
        double lim = argc > 3 ? atof(argv[3]) : 20.0;
        return cmd_dimdisjoint(atoi(argv[2]), lim);
    }
    if (cmd == "dimlinear") {
        double lim = argc > 3 ? atof(argv[3]) : 20.0;
        return cmd_dimlinear(atoi(argv[2]), lim);
    }
    if (cmd == "family1") {
        int rst = argc > 3 ? atoi(argv[3]) : 4;
        int seed = argc > 4 ? atoi(argv[4]) : 1;
        return cmd_family1(atoi(argv[2]), rst, seed);
    }
    if (cmd == "family2") {
        double lim = argc > 3 ? atof(argv[3]) : 15.0;
        return cmd_family2(atoi(argv[2]), lim);
    }
    if (cmd == "family3") {
        int samples = argc > 3 ? atoi(argv[3]) : 200;
        int seed = argc > 4 ? atoi(argv[4]) : 1;
        return cmd_family3(atoi(argv[2]), samples, seed);
    }
    if (cmd == "evalh") return cmd_evalH(atoi(argv[2]));
    if (cmd == "gentrace") return cmd_gentrace(atoi(argv[2]), atoi(argv[3]));
    fprintf(stderr, "unknown cmd\n");
    return 2;
}
