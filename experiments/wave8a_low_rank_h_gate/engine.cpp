// Wave 8A: symmetric Lucas H-gates, exact F3 gates, and block/linear-form ansatz.
// Build: g++ -O3 -march=native -std=c++17 -o /tmp/wave8a_engine engine.cpp
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <iostream>
#include <random>
#include <string>
#include <utility>
#include <vector>

using namespace std;
using u64 = uint64_t;
using u32 = uint32_t;

static int wt(u32 x) { return __builtin_popcount(x); }
static int md(int x) {
    x %= 3;
    return x < 0 ? x + 3 : x;
}

static int choose3[256][256];
static void init_choose3() {
    for (int n = 0; n < 256; ++n) {
        choose3[n][0] = 1;
        for (int i = 1; i <= n; ++i)
            choose3[n][i] = (choose3[n - 1][i] + choose3[n - 1][i - 1]) % 3;
    }
}

static int binom_mod2(int w, int k) { return ((k & w) == k) ? 1 : 0; }

static int q_sym_sum(int w, int d) {
    int s = 0;
    for (int k = 1; k <= d; ++k) s ^= binom_mod2(w, k);
    return s;
}
static int q_e2_weight(int w) { return (w & 2) ? 1 : 0; }
static int q_e123_weight(int w) { return (w % 4 == 0) ? 0 : 1; }

// -------------------- families --------------------
static string fam_e123(int n) {
    string q(1 << n, '0');
    for (int x = 0; x < (1 << n); ++x) q[x] = q_e123_weight(wt(x)) ? '1' : '0';
    return q;
}
static string fam_e2(int n) {
    string q(1 << n, '0');
    for (int x = 0; x < (1 << n); ++x) q[x] = q_e2_weight(wt(x)) ? '1' : '0';
    return q;
}
static string fam_sym(int n, int d) {
    string q(1 << n, '0');
    for (int x = 0; x < (1 << n); ++x) q[x] = q_sym_sum(wt(x), d) ? '1' : '0';
    return q;
}
static string fam_dickson(int n) {
    string q(1 << n, '0');
    int r = n / 2;
    for (int x = 0; x < (1 << n); ++x) {
        int s = 0;
        for (int i = 0; i < r; ++i) s ^= ((x >> (2 * i)) & 1) & ((x >> (2 * i + 1)) & 1);
        q[x] = s ? '1' : '0';
    }
    return q;
}
static string fam_bent_quad(int n) {
    int m = n / 2;
    string q(1 << n, '0');
    for (int x = 0; x < (1 << n); ++x) {
        int y = x & ((1 << m) - 1);
        int z = x >> m;
        int s = wt((u32)(y & z)) & 1;
        if (n % 2) s ^= (x >> (n - 1)) & 1;
        q[x] = s ? '1' : '0';
    }
    return q;
}
static string fam_bent_cubic(int n) {
    string q = fam_bent_quad(n);
    for (int x = 0; x < (1 << n); ++x) {
        int cubic = (x & 1) & ((x >> 1) & 1) & ((x >> 2) & 1);
        q[x] = char('0' + ((q[x] - '0') ^ cubic));
    }
    return q;
}
static string fam_bsum(int n) {
    // Zero set of b = sum x_i in F3: q(x)=0 iff wt(x) ≡ 0 (mod 3).
    string q(1 << n, '0');
    for (int x = 0; x < (1 << n); ++x) q[x] = (wt(x) % 3 == 0) ? '0' : '1';
    return q;
}
static string fam_block_bbr(int n) {
    string q(1 << n, '0');
    for (int x = 0; x < (1 << n); ++x) {
        int s = 0, i = 0;
        while (i + 2 < n) {
            s ^= ((x >> i) & 1) & ((x >> (i + 1)) & 1) & ((x >> (i + 2)) & 1);
            i += 3;
        }
        while (i < n) {
            s ^= (x >> i) & 1;
            i++;
        }
        q[x] = s ? '1' : '0';
    }
    return q;
}
static string fam_lowrank(int n, int r) {
    mt19937 rng(7 + 17 * r + n);
    vector<pair<int, vector<pair<int, int>>>> terms;
    for (int t = 0; t < r; ++t) {
        int lin = t % n;
        vector<int> bits;
        for (int j = 0; j < min(6, n); ++j) bits.push_back((t + 1 + j) % n);
        vector<pair<int, int>> pairs;
        for (int a = 0; a < (int)bits.size(); ++a)
            for (int b = a + 1; b < (int)bits.size(); ++b)
                if (rng() & 1) pairs.push_back({bits[a], bits[b]});
        if (pairs.empty()) pairs.push_back({bits[0], bits[1 % (int)bits.size()]});
        terms.push_back({lin, pairs});
    }
    string q(1 << n, '0');
    for (int x = 0; x < (1 << n); ++x) {
        int s = 0;
        for (auto &tm : terms) {
            if ((x >> tm.first) & 1) {
                int qv = 0;
                for (auto &p : tm.second) qv ^= ((x >> p.first) & 1) & ((x >> p.second) & 1);
                s ^= qv;
            }
        }
        q[x] = s ? '1' : '0';
    }
    return q;
}
static string fam_xor_half(int n, const string &left, const string &right) {
    int n1 = n / 2, n2 = n - n1;
    string q(1 << n, '0');
    for (int x = 0; x < (1 << n); ++x) {
        int a = left[x & ((1 << n1) - 1)] - '0';
        int b = right[x >> n1] - '0';
        (void)n2;
        q[x] = (a ^ b) ? '1' : '0';
    }
    return q;
}

static string make_family(const string &name, int n, int r) {
    if (name == "e123") return fam_e123(n);
    if (name == "e2") return fam_e2(n);
    if (name == "d4") return fam_sym(n, 4);
    if (name == "d5") return fam_sym(n, 5);
    if (name == "dickson") return fam_dickson(n);
    if (name == "bent_cubic") return fam_bent_cubic(n);
    if (name == "bsum") return fam_bsum(n);
    if (name == "block_bbr") return fam_block_bbr(n);
    if (name == "lowrank") return fam_lowrank(n, r);
    if (name == "e123xor") return fam_xor_half(n, fam_e123(n / 2), fam_e123(n - n / 2));
    if (name == "e2xor") return fam_xor_half(n, fam_e2(n / 2), fam_e2(n - n / 2));
    fprintf(stderr, "unknown family %s\n", name.c_str());
    exit(1);
}

static vector<int> q_ints(const string &q) {
    vector<int> v(q.size());
    for (size_t i = 0; i < q.size(); ++i) v[i] = q[i] - '0';
    return v;
}

// -------------------- packed F3 rows (wave7c layout) --------------------
struct Block {
    u64 one, two;
};
using Row = vector<Block>;
static int nblocks_of(int m) { return (m + 63) >> 6; }
static int read_cell(const Row &a, int i) {
    const Block b = a[i >> 6];
    return (int)((b.one >> (i & 63)) & 1) + 2 * (int)((b.two >> (i & 63)) & 1);
}
static void write_cell(Row &a, int i, int v) {
    u64 bit = 1ULL << (i & 63);
    a[i >> 6].one &= ~bit;
    a[i >> 6].two &= ~bit;
    if (v == 1) a[i >> 6].one |= bit;
    if (v == 2) a[i >> 6].two |= bit;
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

static void transform_pm(vector<int> &v, int sign) {
    int L = (int)v.size();
    for (int b = 1; b < L; b *= 2)
        for (int x = 0; x < L; ++x)
            if (x & b) v[x] = md(v[x] + sign * v[x ^ b]);
}

// allowed=1 separator, allowed=0 gate. Port of the wave7c interpolator.
static vector<int> solve_sep(int n, const vector<int> &q, int k, int allowed) {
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
        int coeff[64] = {};
        for (int i = 0; i <= k; ++i)
            coeff[i] = choose3[w - i - 1][k - i] * (1 + ((k - i) & 1)) % 3;
        for (int x = 1; x < L; ++x) {
            if (wt((u32)x) != w || q[x] == allowed) continue;
            Row row(len);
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
    transform_pm(values, 2);
    for (int x = 0; x < L; ++x)
        if (wt((u32)x) > k) values[x] = 0;
    transform_pm(values, 1);
    if (values[0] != 1) return {};
    for (int x = 1; x < L; ++x)
        if (q[x] != allowed && values[x]) return {};
    return values;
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

static int sparsity_f3(vector<int> a) {
    int L = (int)a.size();
    int n = 0;
    while ((1 << n) < L) ++n;
    for (int i = 0; i < n; ++i) {
        int bit = 1 << i;
        for (int m = 0; m < L; ++m)
            if (m & bit) a[m] = md(a[m] - a[m ^ bit]);
    }
    int s = 0;
    for (int v : a) s += v != 0;
    return s;
}

static int support_size(const vector<int> &h) {
    int s = 0;
    for (int v : h) s += v != 0;
    return s;
}

static int min_degree_color(int n, const vector<int> &q, int allowed, vector<int> *out) {
    int lo = 0, hi = n;
    vector<int> best;
    while (lo < hi) {
        int mid = (lo + hi) / 2;
        auto p = solve_sep(n, q, mid, allowed);
        if (!p.empty()) {
            hi = mid;
            best = std::move(p);
        } else {
            lo = mid + 1;
        }
    }
    if (best.empty() || anf_degree_f3(best) > lo) {
        best = solve_sep(n, q, lo, allowed);
    }
    if (out) *out = best;
    return lo;
}

// -------------------- symmetric Lucas system --------------------
static bool sym_feasible(int N, const vector<int> &ones, int D, vector<int> *coeff) {
    int nvar = D + 1;
    int m = 1 + (int)ones.size();
    vector<vector<int>> A(m, vector<int>(nvar + 1, 0));
    A[0][0] = 1;
    A[0][nvar] = 1;
    for (int i = 0; i < (int)ones.size(); ++i) {
        int w = ones[i];
        for (int j = 0; j <= D && j <= w; ++j) A[i + 1][j] = choose3[w][j];
    }
    vector<int> pivrow(nvar, -1);
    int r = 0;
    for (int c = 0; c < nvar; ++c) {
        int piv = -1;
        for (int i = r; i < m; ++i)
            if (A[i][c]) {
                piv = i;
                break;
            }
        if (piv < 0) continue;
        swap(A[r], A[piv]);
        if (A[r][c] == 2)
            for (int j = c; j <= nvar; ++j) A[r][j] = (A[r][j] * 2) % 3;
        for (int i = 0; i < m; ++i)
            if (i != r && A[i][c]) {
                int f = A[i][c];
                for (int j = c; j <= nvar; ++j) A[i][j] = md(A[i][j] - f * A[r][j]);
            }
        pivrow[c] = r++;
    }
    for (int i = 0; i < m; ++i) {
        bool z = true;
        for (int j = 0; j < nvar; ++j)
            if (A[i][j]) z = false;
        if (z && A[i][nvar]) return false;
    }
    if (coeff) {
        coeff->assign(nvar, 0);
        for (int c = 0; c < nvar; ++c)
            if (pivrow[c] >= 0) (*coeff)[c] = A[pivrow[c]][nvar];
    }
    return true;
}

static int sym_min_degree(int N, int (*qweight)(int), vector<int> *coeff) {
    vector<int> ones;
    for (int w = 1; w <= N; ++w)
        if (qweight(w)) ones.push_back(w);
    int lo = 0, hi = N;
    while (lo < hi) {
        int mid = (lo + hi) / 2;
        if (sym_feasible(N, ones, mid, nullptr)) hi = mid;
        else lo = mid + 1;
    }
    if (coeff) sym_feasible(N, ones, lo, coeff);
    return lo;
}

// Symmetric separator: f(0)=1 and f(w)=0 on zero weights w>0.
static int sym_sep_degree(int N, int (*qweight)(int)) {
    vector<int> zeros;
    for (int w = 1; w <= N; ++w)
        if (!qweight(w)) zeros.push_back(w);
    int lo = 0, hi = N;
    while (lo < hi) {
        int mid = (lo + hi) / 2;
        if (sym_feasible(N, zeros, mid, nullptr)) hi = mid;
        else lo = mid + 1;
    }
    return lo;
}

static int q_d4(int w) { return q_sym_sum(w, 4); }
static int q_d5(int w) { return q_sym_sum(w, 5); }

static int (*weight_fn(const string &fam))(int) {
    if (fam == "e123") return q_e123_weight;
    if (fam == "e2") return q_e2_weight;
    if (fam == "d4") return q_d4;
    if (fam == "d5") return q_d5;
    return nullptr;
}

// Lucas downset rigidity: d_H_sym = N iff q(N)=1 and every nonzero
// base-3 digitwise submask of N is a ones-weight.
static bool lucas_rigid(int N, int (*qweight)(int)) {
    if (N <= 0 || !qweight(N)) return false;
    int digits[16], nd = 0, t = N;
    if (t == 0) return false;
    while (t) {
        digits[nd++] = t % 3;
        t /= 3;
    }
    // enumerate submasks
    vector<int> cur = {0};
    for (int i = 0; i < nd; ++i) {
        vector<int> nxt;
        int place = 1;
        for (int k = 0; k < i; ++k) place *= 3;
        for (int v : cur)
            for (int d = 0; d <= digits[i]; ++d) nxt.push_back(v + d * place);
        cur.swap(nxt);
    }
    for (int w : cur)
        if (w > 0 && !qweight(w)) return false;
    return true;
}

static void cmd_sym(const string &fam, int Nmax) {
    auto qf = weight_fn(fam);
    if (!qf) {
        fprintf(stderr, "sym family must be e123,e2,d4,d5\n");
        exit(1);
    }
    cout << "family N dH_sym o_sym gap rigid coeff\n";
    for (int N = 1; N <= Nmax; ++N) {
        vector<int> coeff;
        int D = sym_min_degree(N, qf, &coeff);
        int os = sym_sep_degree(N, qf);
        int rigid = lucas_rigid(N, qf) ? 1 : 0;
        cout << fam << " " << N << " " << D << " " << os << " " << (N - D) << " " << rigid << " ";
        for (int j = 0; j <= D; ++j) {
            if (j) cout << ",";
            cout << coeff[j];
        }
        cout << "\n";
    }
}

static void print_poly(const vector<int> &h) {
    for (int v : h) cout << v;
    cout << "\n";
}

static void cmd_exact(const string &fam, int n, int r) {
    string qs = make_family(fam, n, r);
    auto q = q_ints(qs);
    vector<int> sep, gate;
    int o = min_degree_color(n, q, 1, &sep);
    int dH = min_degree_color(n, q, 0, &gate);
    int ones = 0, zeros = 0;
    for (int x = 0; x < (1 << n); ++x) {
        if (q[x]) ones++;
        else zeros++;
    }
    cout << "EXACT family=" << fam << " N=" << n << " r=" << r
         << " o=" << o << " dH=" << dH << " sum=" << (o + dH)
         << " ones=" << ones << " zeros=" << zeros
         << " gate_sparsity=" << sparsity_f3(gate)
         << " gate_support=" << support_size(gate)
         << " gate_deg=" << anf_degree_f3(gate) << "\n";
    cout << "Q " << qs << "\n";
    cout << "SEP ";
    print_poly(sep);
    cout << "GATE ";
    print_poly(gate);
}

// Evaluate a linear form sum a_i x_i mod 3.
static int lin_eval(const vector<int> &a, int x) {
    int s = 0;
    for (int i = 0; i < (int)a.size(); ++i)
        if ((x >> i) & 1) s += a[i];
    return s % 3;
}

struct CoverResult {
    int factors = -1;
    int degree = -1;
    int candidates = 0;
    string kind;
    vector<vector<int>> forms;
};

static vector<int> product_of_forms(int n, const vector<vector<int>> &forms) {
    int L = 1 << n;
    vector<int> h(L, 1);
    for (int x = 0; x < L; ++x) {
        int v = 1;
        for (auto &f : forms) {
            int z = lin_eval(f, x);
            v = (v * md(1 - z)) % 3;
        }
        h[x] = v;
    }
    return h;
}

static bool covers_ones(int n, const vector<int> &q, const vector<vector<int>> &forms) {
    for (int x = 1; x < (1 << n); ++x) {
        if (!q[x]) continue;
        bool hit = false;
        for (auto &f : forms)
            if (lin_eval(f, x) == 1) {
                hit = true;
                break;
            }
        if (!hit) return false;
    }
    return true;
}

// Greedy set cover of ones by level sets {L=1}.
static CoverResult greedy_cover(int n, const vector<int> &q, const vector<vector<int>> &cands, const string &kind) {
    CoverResult res;
    res.kind = kind;
    res.candidates = (int)cands.size();
    vector<int> uncovered;
    for (int x = 1; x < (1 << n); ++x)
        if (q[x]) uncovered.push_back(x);
    vector<char> live(uncovered.size(), 1);
    int left = (int)uncovered.size();
    vector<vector<int>> chosen;
    while (left > 0) {
        int best = -1, best_hit = -1;
        for (int c = 0; c < (int)cands.size(); ++c) {
            int hit = 0;
            for (int i = 0; i < (int)uncovered.size(); ++i)
                if (live[i] && lin_eval(cands[c], uncovered[i]) == 1) hit++;
            if (hit > best_hit) {
                best_hit = hit;
                best = c;
            }
        }
        if (best < 0 || best_hit <= 0) {
            res.factors = -1;
            return res;
        }
        chosen.push_back(cands[best]);
        for (int i = 0; i < (int)uncovered.size(); ++i)
            if (live[i] && lin_eval(cands[best], uncovered[i]) == 1) {
                live[i] = 0;
                left--;
            }
        if ((int)chosen.size() > n + 2) break;
    }
    if (!covers_ones(n, q, chosen)) {
        res.factors = -1;
        return res;
    }
    auto h = product_of_forms(n, chosen);
    res.factors = (int)chosen.size();
    res.degree = anf_degree_f3(h);
    res.forms = chosen;
    return res;
}

static void add_support_forms(int n, int max_supp, vector<vector<int>> &out) {
    // All nonzero F3 linear forms supported on at most max_supp coordinates.
    vector<int> idx(n);
    for (int s = 1; s <= max_supp && s <= n; ++s) {
        vector<int> comb(s);
        for (int i = 0; i < s; ++i) comb[i] = i;
        while (true) {
            int total = 1;
            for (int i = 0; i < s; ++i) total *= 3;
            for (int mask = 1; mask < total; ++mask) {
                vector<int> a(n, 0);
                int m = mask;
                bool nz = false;
                for (int i = 0; i < s; ++i) {
                    a[comb[i]] = m % 3;
                    if (a[comb[i]]) nz = true;
                    m /= 3;
                }
                if (nz) out.push_back(a);
            }
            int p = s - 1;
            while (p >= 0 && comb[p] == n - s + p) --p;
            if (p < 0) break;
            ++comb[p];
            for (int i = p + 1; i < s; ++i) comb[i] = comb[i - 1] + 1;
        }
    }
}

static void add_all_linear(int n, vector<vector<int>> &out) {
    int total = 1;
    for (int i = 0; i < n; ++i) total *= 3;
    for (int mask = 1; mask < total; ++mask) {
        vector<int> a(n);
        int m = mask;
        for (int i = 0; i < n; ++i) {
            a[i] = m % 3;
            m /= 3;
        }
        out.push_back(a);
    }
}

static void add_block_weight_forms(int n, const vector<vector<int>> &blocks, vector<vector<int>> &out) {
    for (auto &blk : blocks) {
        for (int coeff = 1; coeff <= 2; ++coeff) {
            vector<int> a(n, 0);
            for (int i : blk) a[i] = coeff;
            out.push_back(a);
        }
        // also single coordinates inside the block are already in support forms
    }
    // global weight
    for (int coeff = 1; coeff <= 2; ++coeff) {
        vector<int> a(n, coeff);
        out.push_back(a);
    }
}

static vector<vector<int>> blocks_for(const string &fam, int n) {
    vector<vector<int>> blocks;
    if (fam == "dickson") {
        for (int i = 0; i + 1 < n; i += 2) blocks.push_back({i, i + 1});
        if (n % 2) blocks.push_back({n - 1});
    } else if (fam == "block_bbr") {
        int i = 0;
        while (i + 2 < n) {
            blocks.push_back({i, i + 1, i + 2});
            i += 3;
        }
        while (i < n) blocks.push_back({i++});
    } else if (fam == "e123xor" || fam == "e2xor") {
        int n1 = n / 2;
        vector<int> L, R;
        for (int i = 0; i < n1; ++i) L.push_back(i);
        for (int i = n1; i < n; ++i) R.push_back(i);
        blocks.push_back(L);
        blocks.push_back(R);
    } else if (fam == "lowrank") {
        // two overlapping windows of 6, matching the constructor supports
        vector<int> a, b;
        for (int j = 0; j < min(6, n); ++j) a.push_back((1 + j) % n);
        for (int j = 0; j < min(6, n); ++j) b.push_back((2 + j) % n);
        blocks.push_back(a);
        blocks.push_back(b);
    } else {
        vector<int> all;
        for (int i = 0; i < n; ++i) all.push_back(i);
        blocks.push_back(all);
    }
    return blocks;
}

// Block-factored ansatz: product of per-block gates of the restricted q,
// plus the XOR product of half-gates when the family is an XOR sum.
static void cmd_ansatz(const string &fam, int n, int r, int exact_dH) {
    string qs = make_family(fam, n, r);
    auto q = q_ints(qs);
    auto blocks = blocks_for(fam, n);

    vector<vector<int>> cands;
    int max_supp = (n <= 11) ? n : 3;
    if (n <= 11) add_all_linear(n, cands);
    else add_support_forms(n, max_supp, cands);
    add_block_weight_forms(n, blocks, cands);
    // unique
    sort(cands.begin(), cands.end());
    cands.erase(unique(cands.begin(), cands.end()), cands.end());

    CoverResult cov = greedy_cover(n, q, cands, n <= 11 ? "all_linear" : "supp3_plus_block_weights");

    // b = sum x_i : H = (1-b)(1-2b) = 1-b^2, two linear factors, degree 2.
    if (fam == "bsum") {
        vector<int> bform(n, 1), b2(n, 2);
        vector<vector<int>> pair = {bform, b2};
        if (covers_ones(n, q, pair)) {
            auto h = product_of_forms(n, pair);
            int deg = anf_degree_f3(h);
            if (cov.degree < 0 || deg < cov.degree) {
                cov.factors = 2;
                cov.degree = deg;
                cov.kind = "bsum_pair";
                cov.forms = pair;
            }
        }
    }

    // Block product of local restricted gates.
    // Restrict q to a block by setting outside bits to 0, build the local gate,
    // and lift it. Then multiply. This is valid only when the product vanishes
    // on every global one; we record the product degree and whether it is a gate.
    vector<int> prod(1 << n, 1);
    int block_deg_sum = 0;
    bool local_ok = true;
    for (auto &blk : blocks) {
        int b = (int)blk.size();
        if (b <= 0 || b > 12) {
            local_ok = false;
            break;
        }
        vector<int> ql(1 << b, 0);
        for (int y = 0; y < (1 << b); ++y) {
            int x = 0;
            for (int i = 0; i < b; ++i)
                if ((y >> i) & 1) x |= 1 << blk[i];
            ql[y] = q[x];
        }
        // If the restriction is identically 0, the local gate can be 1.
        bool any = false;
        for (int y = 1; y < (1 << b); ++y) any |= ql[y];
        vector<int> hg;
        int dg = 0;
        if (!any) {
            hg.assign(1 << b, 1);
            dg = 0;
        } else {
            if (ql[0] != 0) {
                local_ok = false;
                break;
            }
            dg = min_degree_color(b, ql, 0, &hg);
        }
        block_deg_sum += dg;
        for (int x = 0; x < (1 << n); ++x) {
            int y = 0;
            for (int i = 0; i < b; ++i)
                if ((x >> blk[i]) & 1) y |= 1 << i;
            prod[x] = (prod[x] * hg[y]) % 3;
        }
    }
    int block_prod_deg = local_ok ? anf_degree_f3(prod) : -1;
    int block_is_gate = 0;
    if (local_ok && prod[0] == 1) {
        block_is_gate = 1;
        for (int x = 1; x < (1 << n); ++x)
            if (q[x] && prod[x]) block_is_gate = 0;
    }

    // XOR half-gate product, when applicable.
    int xor_deg = -1, xor_ok = 0;
    if (fam == "e123xor" || fam == "e2xor") {
        int n1 = n / 2, n2 = n - n1;
        string L = (fam == "e123xor") ? fam_e123(n1) : fam_e2(n1);
        string R = (fam == "e123xor") ? fam_e123(n2) : fam_e2(n2);
        vector<int> h1, h2;
        int d1 = min_degree_color(n1, q_ints(L), 0, &h1);
        int d2 = min_degree_color(n2, q_ints(R), 0, &h2);
        vector<int> hx(1 << n);
        for (int x = 0; x < (1 << n); ++x) {
            int a = x & ((1 << n1) - 1);
            int b = x >> n1;
            hx[x] = (h1[a] * h2[b]) % 3;
        }
        xor_deg = anf_degree_f3(hx);
        xor_ok = (hx[0] == 1);
        for (int x = 1; x < (1 << n); ++x)
            if (q[x] && hx[x]) xor_ok = 0;
        (void)d1;
        (void)d2;
    }

    int best = -1;
    string best_kind = "none";
    if (cov.degree >= 0) {
        best = cov.degree;
        best_kind = cov.kind;
    }
    if (block_is_gate && (best < 0 || block_prod_deg < best)) {
        best = block_prod_deg;
        best_kind = "block_product";
    }
    if (xor_ok && (best < 0 || xor_deg < best)) {
        best = xor_deg;
        best_kind = "xor_half_product";
    }

    cout << "ANSATZ family=" << fam << " N=" << n << " r=" << r
         << " exact_dH=" << exact_dH
         << " cover_factors=" << cov.factors
         << " cover_degree=" << cov.degree
         << " cover_cands=" << cov.candidates
         << " block_deg_sum=" << block_deg_sum
         << " block_prod_deg=" << block_prod_deg
         << " block_is_gate=" << block_is_gate
         << " xor_deg=" << xor_deg
         << " xor_ok=" << xor_ok
         << " best_ansatz=" << best
         << " best_kind=" << best_kind
         << " gap=" << ((best >= 0 && exact_dH >= 0) ? best - exact_dH : -1)
         << "\n";
}

static void cmd_bsum_gate(int n) {
    string qs = fam_bsum(n);
    auto q = q_ints(qs);
    vector<int> h(1 << n);
    for (int x = 0; x < (1 << n); ++x) {
        int b = wt(x) % 3;
        h[x] = md(1 - b * b);
    }
    int deg = anf_degree_f3(h);
    int ok = (h[0] == 1 && deg == 2);
    for (int x = 0; x < (1 << n); ++x)
        if (q[x] && h[x]) ok = 0;
    vector<int> gate;
    int dH = min_degree_color(n, q, 0, &gate);
    cout << "BSUM N=" << n << " explicit_deg=" << deg << " explicit_ok=" << ok
         << " exact_dH=" << dH << "\n";
}

int main(int argc, char **argv) {
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    init_choose3();
    if (argc < 2) {
        fprintf(stderr, "usage: engine sym|exact|ansatz|bsum|family ...\n");
        return 1;
    }
    string cmd = argv[1];
    if (cmd == "sym") {
        cmd_sym(argv[2], atoi(argv[3]));
    } else if (cmd == "exact") {
        int r = argc > 4 ? atoi(argv[4]) : 1;
        cmd_exact(argv[2], atoi(argv[3]), r);
    } else if (cmd == "ansatz") {
        int r = argc > 5 ? atoi(argv[5]) : 1;
        int exact = argc > 4 ? atoi(argv[4]) : -1;
        cmd_ansatz(argv[2], atoi(argv[3]), r, exact);
    } else if (cmd == "bsum") {
        cmd_bsum_gate(atoi(argv[2]));
    } else if (cmd == "family") {
        int r = argc > 4 ? atoi(argv[4]) : 1;
        cout << make_family(argv[2], atoi(argv[3]), r) << "\n";
    } else if (cmd == "osym") {
        auto qf = weight_fn(argv[2]);
        int N = atoi(argv[3]);
        cout << sym_sep_degree(N, qf) << "\n";
    } else {
        fprintf(stderr, "unknown command\n");
        return 1;
    }
    return 0;
}
