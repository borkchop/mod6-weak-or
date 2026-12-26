// Wave 12C: exact F3 origin degree, restrictions, splits, and subspaces.
// Build: g++ -O3 -std=c++17 -march=native -fopenmp -o /tmp/wave12c_engine engine.cpp
#include <algorithm>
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

struct Block { Word one, two; };
using Row = vector<Block>;

static int choose3[17][17];

static int read_cell(const Row &a, int i) {
    const Block b = a[i >> 6];
    return (int)((b.one >> (i & 63)) & 1) + 2 * (int)((b.two >> (i & 63)) & 1);
}

static void write_cell(Row &a, int i, int v) {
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

static void transform(Vec &v, int sign) {
    for (int b = 1; b < (int)v.size(); b *= 2)
        for (int x = 0; x < (int)v.size(); ++x)
            if (x & b) {
                int y = v[x] + sign * v[x ^ b];
                y %= 3;
                if (y < 0) y += 3;
                v[x] = y;
            }
}

// Same interpolator as experiments/trace_cubic_gate/origin_f3.cpp.
static Vec solve(int n, const string &q, int k, char allowed) {
    const int M = 1 << n;
    Vec index(M, -1), col;
    for (int j = k; j > 0; --j)
        for (int u = 1; u < M; ++u)
            if (wt(u) == j && q[u] == allowed) {
                index[u] = (int)col.size();
                col.push_back(u);
            }
    int last = (int)col.size(), len = 1 + (last >> 6);
    index[0] = last;
    vector<Row> pivot(last);
    Vec leading(last);
    for (int w = k + 1; w <= n; ++w) {
        int coeff[17] = {};
        for (int i = 0; i <= k; ++i)
            coeff[i] = choose3[w - i - 1][k - i] * (1 + ((k - i) & 1)) % 3;
        for (int x = 1; x < M; ++x) {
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
    Vec values(M);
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
    transform(values, 2);
    for (int x = 0; x < M; ++x)
        if (wt(x) > k) values[x] = 0;
    transform(values, 1);
    return values;
}

static int origin_degree_sep(int n, const string &q, string *sep_out) {
    if (n == 0) return 0;
    int k = n / 2;
    Vec p = solve(n, q, k, '1'), g;
    if (p.empty()) {
        do {
            ++k;
            p = solve(n, q, k, '1');
        } while (p.empty());
        g = solve(n, q, n - k, '0');
    } else {
        while ((g = solve(n, q, n - k, '0')).empty()) {
            --k;
            p = solve(n, q, k, '1');
        }
    }
    if (sep_out) {
        sep_out->assign(1 << n, '0');
        for (int x = 0; x < (1 << n); ++x) (*sep_out)[x] = char('0' + p[x]);
    }
    return k;
}

static int origin_degree(int n, const string &q) {
    return origin_degree_sep(n, q, nullptr);
}

static string restrict_coords(const string &q, int n, uint32_t mask) {
    vector<int> free;
    for (int i = 0; i < n; ++i)
        if (((mask >> i) & 1) == 0) free.push_back(i);
    int m = (int)free.size();
    string out(1 << m, '0');
    for (int y = 0; y < (1 << m); ++y) {
        int x = 0;
        for (int j = 0; j < m; ++j)
            if ((y >> j) & 1) x |= 1 << free[j];
        out[y] = q[x];
    }
    return out;
}

static string restrict_half(const string &q, int n, uint32_t aside, int side) {
    // side 0: A bits (aside), B=0. side 1: B bits, A=0.
    uint32_t keep = side == 0 ? aside : (((1u << n) - 1u) ^ aside);
    return restrict_coords(q, n, ((1u << n) - 1u) ^ keep);
}

static string face_union_table(const string &q, int n, uint32_t aside) {
    uint32_t bside = ((1u << n) - 1u) ^ aside;
    string u(1 << n, '1');
    u[0] = '0';
    for (int x = 0; x < (1 << n); ++x) {
        uint32_t xx = (uint32_t)x;
        if ((xx & bside) == 0 && q[x] == '0') u[x] = '0';
        if ((xx & aside) == 0 && q[x] == '0') u[x] = '0';
    }
    return u;
}

static int anf_degree_f2(const string &q, int n) {
    vector<int> a(1 << n);
    for (int i = 0; i < (1 << n); ++i) a[i] = q[i] - '0';
    for (int i = 0; i < n; ++i) {
        int bit = 1 << i;
        for (int x = 0; x < (1 << n); ++x)
            if (x & bit) a[x] ^= a[x ^ bit];
    }
    int deg = 0;
    for (int m = 0; m < (1 << n); ++m)
        if (a[m]) deg = max(deg, wt(m));
    return deg;
}

static int zeros_of(const string &q) {
    int z = 0;
    for (char c : q) z += (c == '0');
    return z;
}

static int cross_weight(const string &q, int n, uint32_t aside) {
    uint32_t bside = ((1u << n) - 1u) ^ aside;
    int w = 0;
    for (int x = 0; x < (1 << n); ++x) {
        int xa = x & (int)aside;
        int xb = x & (int)bside;
        int c = (q[x] - '0') ^ (q[xa] - '0') ^ (q[xb] - '0');
        w += c;
    }
    return w;
}

static int cross_degree(const string &q, int n, uint32_t aside) {
    uint32_t bside = ((1u << n) - 1u) ^ aside;
    string c(1 << n, '0');
    for (int x = 0; x < (1 << n); ++x) {
        int xa = x & (int)aside;
        int xb = x & (int)bside;
        c[x] = char('0' + ((q[x] - '0') ^ (q[xa] - '0') ^ (q[xb] - '0')));
    }
    return anf_degree_f2(c, n);
}

static uint32_t parse_u32(const string &s) {
    return (uint32_t)strtoul(s.c_str(), nullptr, 10);
}

static void die(const string &msg) {
    fprintf(stderr, "%s\n", msg.c_str());
    exit(2);
}

int main(int argc, char **argv) {
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    for (int n = 0; n <= 16; ++n) {
        choose3[n][0] = 1;
        for (int i = 1; i <= n; ++i)
            choose3[n][i] = (choose3[n - 1][i] + choose3[n - 1][i - 1]) % 3;
    }
    if (argc < 2) die("usage: engine origin|sep|restrict|split|subspace|batch");
    string cmd = argv[1];
    if (cmd == "origin" || cmd == "sep") {
        int n;
        string q;
        if (!(cin >> n >> q)) die("bad origin input");
        if ((int)q.size() != (1 << n) || q[0] != '0') die("bad q");
        string sep;
        int o = origin_degree_sep(n, q, cmd == "sep" ? &sep : nullptr);
        if (cmd == "sep")
            cout << o << " " << sep << "\n";
        else
            cout << o << "\n";
        return 0;
    }
    if (cmd == "stats") {
        int n;
        string q;
        cin >> n >> q;
        cout << origin_degree(n, q) << " " << zeros_of(q) << " " << anf_degree_f2(q, n) << "\n";
        return 0;
    }
    if (cmd == "restrict") {
        int n;
        string q;
        uint32_t mask;
        cin >> n >> q >> mask;
        string r = restrict_coords(q, n, mask);
        int m = n - wt((int)mask);
        cout << origin_degree(m, r) << " " << zeros_of(r) << " " << anf_degree_f2(r, m) << "\n";
        return 0;
    }
    if (cmd == "split") {
        int n;
        string q;
        uint32_t aside;
        int want_u = 0;
        cin >> n >> q >> aside >> want_u;
        int h = n / 2;
        if (wt((int)aside) != h) die("aside not balanced");
        string qa = restrict_half(q, n, aside, 0);
        string qb = restrict_half(q, n, aside, 1);
        int oa = origin_degree(h, qa);
        int ob = origin_degree(h, qb);
        int ou = -1;
        if (want_u) {
            string u = face_union_table(q, n, aside);
            ou = origin_degree(n, u);
        }
        cout << oa << " " << ob << " " << ou << " " << zeros_of(qa) << " " << zeros_of(qb) << " "
             << anf_degree_f2(qa, h) << " " << anf_degree_f2(qb, h) << " " << cross_weight(q, n, aside)
             << " " << cross_degree(q, n, aside) << "\n";
        return 0;
    }
    if (cmd == "subspace") {
        int n, k;
        string q;
        int want_emb = 1;
        cin >> n >> q >> k;
        vector<uint32_t> basis(k);
        for (int i = 0; i < k; ++i) cin >> basis[i];
        if (cin.peek() == ' ' || cin.peek() == '\n' || cin.peek() == EOF) {
            // optional trailing flag is handled only in batch mode
        }
        (void)want_emb;
        string r(1 << k, '0');
        vector<int> pts(1 << k);
        pts[0] = 0;
        for (int y = 1; y < (1 << k); ++y) {
            int b = __builtin_ctz((unsigned)y);
            pts[y] = pts[y ^ (1 << b)] ^ (int)basis[b];
        }
        // pts built with lowest-bit recurrence; verify span by recomputing from bits
        for (int y = 0; y < (1 << k); ++y) {
            int x = 0;
            for (int i = 0; i < k; ++i)
                if ((y >> i) & 1) x ^= (int)basis[i];
            r[y] = q[x];
        }
        int o_intr = origin_degree(k, r);
        // Embedded origin degree of Z(q) cap V inside F2^n.
        string emb(1 << n, '1');
        for (int y = 0; y < (1 << k); ++y) {
            int x = 0;
            for (int i = 0; i < k; ++i)
                if ((y >> i) & 1) x ^= (int)basis[i];
            if (q[x] == '0') emb[x] = '0';
        }
        int o_emb = origin_degree(n, emb);
        cout << o_intr << " " << o_emb << " " << zeros_of(r) << " " << anf_degree_f2(r, k) << "\n";
        return 0;
    }
    if (cmd == "batch_origin") {
        int T;
        cin >> T;
        vector<int> ns(T);
        vector<string> qs(T);
        vector<int> os(T);
        for (int t = 0; t < T; ++t) cin >> ns[t] >> qs[t];
#ifdef _OPENMP
#pragma omp parallel for schedule(dynamic)
#endif
        for (int t = 0; t < T; ++t) os[t] = origin_degree(ns[t], qs[t]);
        for (int t = 0; t < T; ++t) cout << os[t] << "\n";
        return 0;
    }
    if (cmd == "batch") {
        int T;
        cin >> T;
        vector<string> lines(T), outs(T);
        string dummy;
        getline(cin, dummy);
        for (int t = 0; t < T; ++t) getline(cin, lines[t]);
#ifdef _OPENMP
#pragma omp parallel for schedule(dynamic)
#endif
        for (int t = 0; t < T; ++t) {
            const string &ln = lines[t];
            if (ln.empty()) {
                outs[t] = "ERR empty";
                continue;
            }
            // Manual parse to stay thread-safe.
            vector<string> tok;
            string cur;
            for (char c : ln) {
                if (c == ' ') {
                    if (!cur.empty()) {
                        tok.push_back(cur);
                        cur.clear();
                    }
                } else
                    cur.push_back(c);
            }
            if (!cur.empty()) tok.push_back(cur);
            if (tok.empty()) {
                outs[t] = "ERR empty";
                continue;
            }
            const string &op = tok[0];
            if (op == "origin") {
                int n = stoi(tok[1]);
                const string &q = tok[2];
                outs[t] = to_string(origin_degree(n, q));
            } else if (op == "stats") {
                int n = stoi(tok[1]);
                const string &q = tok[2];
                outs[t] = to_string(origin_degree(n, q)) + " " + to_string(zeros_of(q)) + " " +
                          to_string(anf_degree_f2(q, n));
            } else if (op == "restrict") {
                int n = stoi(tok[1]);
                const string &q = tok[2];
                uint32_t mask = parse_u32(tok[3]);
                string r = restrict_coords(q, n, mask);
                int m = n - wt((int)mask);
                outs[t] = to_string(origin_degree(m, r)) + " " + to_string(zeros_of(r)) + " " +
                          to_string(anf_degree_f2(r, m));
            } else if (op == "split") {
                int n = stoi(tok[1]);
                const string &q = tok[2];
                uint32_t aside = parse_u32(tok[3]);
                int want_u = stoi(tok[4]);
                int h = n / 2;
                string qa = restrict_half(q, n, aside, 0);
                string qb = restrict_half(q, n, aside, 1);
                int oa = origin_degree(h, qa);
                int ob = origin_degree(h, qb);
                int ou = -1;
                if (want_u) ou = origin_degree(n, face_union_table(q, n, aside));
                outs[t] = to_string(oa) + " " + to_string(ob) + " " + to_string(ou) + " " +
                          to_string(zeros_of(qa)) + " " + to_string(zeros_of(qb)) + " " +
                          to_string(anf_degree_f2(qa, h)) + " " + to_string(anf_degree_f2(qb, h)) +
                          " " + to_string(cross_weight(q, n, aside)) + " " +
                          to_string(cross_degree(q, n, aside));
            } else if (op == "subspace") {
                int n = stoi(tok[1]);
                const string &q = tok[2];
                int k = stoi(tok[3]);
                int want_emb = stoi(tok[4]);
                vector<uint32_t> basis(k);
                for (int i = 0; i < k; ++i) basis[i] = parse_u32(tok[5 + i]);
                string r(1 << k, '0');
                string emb(1 << n, '1');
                for (int y = 0; y < (1 << k); ++y) {
                    int x = 0;
                    for (int i = 0; i < k; ++i)
                        if ((y >> i) & 1) x ^= (int)basis[i];
                    r[y] = q[x];
                    if (q[x] == '0') emb[x] = '0';
                }
                int o_intr = origin_degree(k, r);
                int o_emb = want_emb ? origin_degree(n, emb) : -1;
                outs[t] = to_string(o_intr) + " " + to_string(o_emb) + " " + to_string(zeros_of(r)) +
                          " " + to_string(anf_degree_f2(r, k));
            } else if (op == "sep") {
                int n = stoi(tok[1]);
                const string &q = tok[2];
                string sep;
                int o = origin_degree_sep(n, q, &sep);
                outs[t] = to_string(o) + " " + sep;
            } else {
                outs[t] = "ERR op";
            }
        }
        for (int t = 0; t < T; ++t) cout << outs[t] << "\n";
        return 0;
    }
    die("unknown command");
    return 0;
}
