// Wave 11C: exact origin degree of F2 zero-sets, coordinate dimension,
// dual H-gates, and adversarial quadratic-system hill climb.
// Build: g++ -O3 -std=c++17 -march=native -fopenmp -o /tmp/wave11c_engine engine.cpp
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <iostream>
#include <numeric>
#include <random>
#include <string>
#include <vector>
#ifdef _OPENMP
#include <omp.h>
#endif

using namespace std;
using Word = uint64_t;
using u32 = uint32_t;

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

static string read_table(int n) {
    string q = read_line();
    if ((int)q.size() != (1 << n) || q[0] != '0') {
        fprintf(stderr, "bad table n=%d size=%zu\n", n, q.size());
        exit(2);
    }
    for (char c : q) {
        if (c != '0' && c != '1') {
            fprintf(stderr, "bad table alphabet\n");
            exit(2);
        }
    }
    return q;
}

static double now_s(chrono::steady_clock::time_point t0) {
    return chrono::duration<double>(chrono::steady_clock::now() - t0).count();
}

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

// Least-degree separator of the zero-set marked by table '0'.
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

static string vals_to_str(const vector<int> &v) {
    string s(v.size(), '0');
    for (size_t i = 0; i < v.size(); ++i) s[i] = char('0' + v[i]);
    return s;
}

static int zeros_only_origin(const string &q) {
    for (size_t i = 1; i < q.size(); ++i)
        if (q[i] == '0') return 0;
    return 1;
}

static pair<int, vector<int>> origin_degree(int n, const string &q, int kstart) {
    if (zeros_only_origin(q)) {
        vector<int> sep(1 << n, 1);
        return {0, sep};
    }
    int klim = n;
    int start = 1;
    if (kstart > 0) start = max(1, min(kstart, n));
    int o = -1;
    vector<int> sep;
    for (int k = start; k <= klim; ++k) {
        sep = solve_sep(n, q, k);
        if (!sep.empty()) {
            o = k;
            break;
        }
    }
    if (o == start && start > 1) {
        for (int k = start - 1; k >= 1; --k) {
            auto prev = solve_sep(n, q, k);
            if (prev.empty()) break;
            sep = std::move(prev);
            o = k;
        }
        if (o == 1) {
            // degree 0 only if the zero-set is {0}, already handled
        }
    }
    if (o < 0) {
        sep = solve_sep(n, q, n);
        if (!sep.empty()) o = f3_degree_vals(sep, n);
    }
    return {o, sep};
}

static string complement_table(const string &z) {
    string t = z;
    for (size_t x = 0; x < z.size(); ++x) t[x] = (z[x] == '0') ? '1' : '0';
    t[0] = '0';
    return t;
}

static bool cube_in_zeros(const string &z, u32 mask) {
    u32 sub = mask;
    while (true) {
        if (z[sub] != '0') return false;
        if (sub == 0) break;
        sub = (sub - 1) & mask;
    }
    return true;
}

static pair<int, u32> dim_coord_table(int n, const string &z) {
    int best = 0;
    u32 bestS = 0;
    vector<int> order(n);
    iota(order.begin(), order.end(), 0);
    vector<int> score(n, 0);
    for (int i = 0; i < n; ++i) {
        int miss = 0;
        for (int x = 0; x < (1 << n); ++x)
            if ((x & (1 << i)) && z[x] == '1') miss++;
        score[i] = miss;
    }
    sort(order.begin(), order.end(), [&](int a, int b) { return score[a] < score[b]; });
    u32 gS = 0;
    for (int v : order) {
        u32 S2 = gS | (1u << v);
        if (cube_in_zeros(z, S2)) gS = S2;
    }
    best = wt(gS);
    bestS = gS;

    struct Rec {
        int n, best;
        u32 bestS;
        const string *z;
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
            if (cube_in_zeros(*z, S2)) go(i + 1, S2, taken + 1, remain - 1);
            go(i + 1, S, taken, remain - 1);
        }
    } rec{n, best, bestS, &z};
    rec.go(0, 0, 0, n);
    return {rec.best, rec.bestS};
}

static void print_sep_line(const vector<int> &v) {
    for (int x : v) putchar('0' + x);
    putchar('\n');
}

static int cmd_exact(int n, int kstart) {
    string z = read_table(n);
    auto t0 = chrono::steady_clock::now();
    auto dc = dim_coord_table(n, z);
    int start = kstart > 0 ? kstart : max(1, dc.first);
    auto [o, sep] = origin_degree(n, z, start);
    string ht = complement_table(z);
    auto [dH, gate] = origin_degree(n, ht, max(1, n - max(o, 0)));
    int odeg = sep.empty() ? -1 : f3_degree_vals(sep, n);
    int hdeg = gate.empty() ? -1 : f3_degree_vals(gate, n);
    int zcount = 0;
    for (char c : z) zcount += (c == '0');
    printf("EXACT n=%d o=%d dH=%d odeg=%d hdeg=%d dim_coord=%d mask=%u zeros=%d dual=%d time=%.3f\n",
           n, o, dH, odeg, hdeg, dc.first, dc.second, zcount,
           (o >= 0 && dH >= 0 && o + dH == n) ? 1 : 0, now_s(t0));
    print_sep_line(sep);
    print_sep_line(gate);
    return 0;
}

static int cmd_dimcoord(int n) {
    string z = read_table(n);
    auto t0 = chrono::steady_clock::now();
    auto dc = dim_coord_table(n, z);
    printf("DIMCOORD n=%d dim=%d mask=%u time=%.3f exact=1\n", n, dc.first, dc.second, now_s(t0));
    return 0;
}

static int cmd_o(int n, int kstart) {
    string z = read_table(n);
    auto t0 = chrono::steady_clock::now();
    auto [o, sep] = origin_degree(n, z, kstart);
    int odeg = sep.empty() ? -1 : f3_degree_vals(sep, n);
    printf("O n=%d o=%d deg=%d time=%.3f\n", n, o, odeg, now_s(t0));
    return 0;
}

// -------------------- quadratic systems --------------------
static void anf_eval_f2(vector<int> &a, int n) {
    for (int i = 0; i < n; ++i) {
        int bit = 1 << i;
        for (int x = 0; x < (1 << n); ++x)
            if (x & bit) a[x] ^= a[x ^ bit];
    }
}

static vector<int> quad_masks(int n) {
    vector<int> m;
    for (int mask = 1; mask < (1 << n); ++mask)
        if (wt(mask) <= 2) m.push_back(mask);
    return m;
}

static string system_table(int n, const vector<vector<int>> &Qs) {
    int M = 1 << n;
    string z(M, '0');
    for (const auto &Q : Qs) {
        vector<int> t = Q;
        anf_eval_f2(t, n);
        t[0] = 0;
        for (int x = 0; x < M; ++x)
            if (t[x]) z[x] = '1';
    }
    z[0] = '0';
    return z;
}

static vector<int> random_quad_anf(int n, mt19937 &rng, const vector<int> &masks) {
    vector<int> anf(1 << n, 0);
    int tops = 0;
    for (int m : masks) {
        anf[m] = (int)(rng() & 1u);
        if (wt(m) == 2) tops += anf[m];
    }
    if (tops == 0) {
        vector<int> deg2;
        for (int m : masks)
            if (wt(m) == 2) deg2.push_back(m);
        anf[deg2[rng() % deg2.size()]] = 1;
    }
    return anf;
}

static int hill_score_o(int n, const string &z, int hint) {
    auto [o, sep] = origin_degree(n, z, max(1, hint));
    (void)sep;
    return o;
}

static int cmd_hill(int n, int r, int steps, int restarts, int seed) {
    auto t0 = chrono::steady_clock::now();
    mt19937 rng(seed);
    auto masks = quad_masks(n);
    int best_o = n + 1;
    int best_zeros = 0;
    int best_dim = 0;
    u32 best_mask = 0;
    vector<vector<int>> bestQ;
    string bestZ;
    int evals = 0;

    auto consider = [&](const vector<vector<int>> &Qs, int hint) {
        string z = system_table(n, Qs);
        int zc = 0;
        for (char c : z) zc += (c == '0');
        auto dc = dim_coord_table(n, z);
        int o = hill_score_o(n, z, max(hint, dc.first));
        evals++;
        if (o < best_o || (o == best_o && zc < best_zeros)) {
            best_o = o;
            best_zeros = zc;
            best_dim = dc.first;
            best_mask = dc.second;
            bestQ = Qs;
            bestZ = z;
        }
        return o;
    };

    for (int rst = 0; rst < restarts; ++rst) {
        vector<vector<int>> Qs(r);
        for (int i = 0; i < r; ++i) Qs[i] = random_quad_anf(n, rng, masks);
        int cur = consider(Qs, 1);
        for (int s = 0; s < steps; ++s) {
            auto nxt = Qs;
            int flips = 1 + (int)(rng() % 3u);
            for (int f = 0; f < flips; ++f) {
                int qi = (int)(rng() % (unsigned)r);
                int m = masks[rng() % masks.size()];
                nxt[qi][m] ^= 1;
            }
            int any = 0;
            for (int i = 0; i < r; ++i)
                for (int m : masks) any |= nxt[i][m];
            if (!any) continue;
            int o = consider(nxt, max(1, cur - 1));
            if (o < cur || (o == cur && (rng() & 3u) == 0)) {
                Qs.swap(nxt);
                cur = o;
            }
        }
    }

    // Structured crush attempts: products that vanish off small sets.
    // Qi = AND-like quadratics on disjoint pairs, plus linear pins.
    if (n >= 4) {
        vector<vector<int>> Qs(r, vector<int>(1 << n, 0));
        for (int i = 0; i < r; ++i) {
            int a = (2 * i) % n;
            int b = (2 * i + 1) % n;
            Qs[i][1 << a] = 1;
            Qs[i][1 << b] = 1;
            Qs[i][(1 << a) | (1 << b)] = 1; // vanishes iff xa=xb=0
        }
        consider(Qs, 1);
    }

    printf("HILL n=%d r=%d o=%d dim_coord=%d mask=%u zeros=%d evals=%d time=%.3f\n",
           n, r, best_o, best_dim, best_mask, best_zeros, evals, now_s(t0));
    // emit ANF masks for each quadratic, then membership
    for (int i = 0; i < r; ++i) {
        bool first = true;
        for (int m : masks) {
            if (bestQ[i][m]) {
                if (!first) putchar(',');
                printf("%d", m);
                first = false;
            }
        }
        if (first) printf("0");
        putchar('\n');
    }
    printf("%s\n", bestZ.c_str());
    return 0;
}

int main(int argc, char **argv) {
    init_choose();
    if (argc < 3) {
        fprintf(stderr, "usage: engine exact|o|dimcoord|hill n ...\n");
        return 2;
    }
    string cmd = argv[1];
    int n = atoi(argv[2]);
    if (cmd == "exact") {
        int kstart = argc > 3 ? atoi(argv[3]) : 0;
        return cmd_exact(n, kstart);
    }
    if (cmd == "o") {
        int kstart = argc > 3 ? atoi(argv[3]) : 1;
        return cmd_o(n, kstart);
    }
    if (cmd == "dimcoord") return cmd_dimcoord(n);
    if (cmd == "hill") {
        int r = atoi(argv[3]);
        int steps = argc > 4 ? atoi(argv[4]) : 20;
        int restarts = argc > 5 ? atoi(argv[5]) : 3;
        int seed = argc > 6 ? atoi(argv[6]) : 1;
        return cmd_hill(n, r, steps, restarts, seed);
    }
    fprintf(stderr, "unknown cmd\n");
    return 2;
}
