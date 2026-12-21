// Wave 11B: exact shift-repair transport for F3 origin gates.
// Build: g++ -O3 -march=native -std=c++17 -fopenmp -o /tmp/wave11b_engine engine.cpp
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <numeric>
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

struct Block {
    u64 one, two;
};
using Row = vector<Block>;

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

static vector<int> load_q(const string &path, int n) {
    ifstream in(path);
    string s;
    in >> s;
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

static void write_table(const string &path, const vector<int> &v) {
    ofstream out(path);
    for (int x : v) out << x;
    out << "\n";
}

static void transform_pm(vector<int> &v, int sign) {
    int L = (int)v.size();
    for (int b = 1; b < L; b *= 2)
        for (int x = 0; x < L; ++x)
            if (x & b) v[x] = md(v[x] + sign * v[x ^ b]);
}

static void mobius_f3(vector<int> &a) {
    int L = (int)a.size();
    int n = 0;
    while ((1 << n) < L) ++n;
    for (int i = 0; i < n; ++i) {
        int bit = 1 << i;
        for (int m = 0; m < L; ++m)
            if (m & bit) a[m] = md(a[m] - a[m ^ bit]);
    }
}

static int anf_degree_f3(vector<int> a) {
    mobius_f3(a);
    int deg = 0;
    for (int m = 0; m < (int)a.size(); ++m)
        if (a[m]) deg = max(deg, wt((u32)m));
    return deg;
}

static int anf_degree_f2(vector<int> a) {
    int L = (int)a.size();
    int n = 0;
    while ((1 << n) < L) ++n;
    for (int i = 0; i < n; ++i) {
        int bit = 1 << i;
        for (int m = 0; m < L; ++m)
            if (m & bit) a[m] ^= a[m ^ bit];
    }
    int deg = 0;
    for (int m = 0; m < L; ++m)
        if (a[m]) deg = max(deg, wt((u32)m));
    return deg;
}

struct GateSpace {
    int n = 0, k = -1, allowed = 0;
    int last = 0, nfree = 0, rank = 0;
    bool feasible = false;
    vector<int> q;
    vector<int> index;
    vector<int> col;
    vector<Row> pivot;
    vector<int> leading;
    vector<int> free_cols;
};

static GateSpace build_space(int n, const vector<int> &q, int k, int allowed) {
    GateSpace S;
    S.n = n;
    S.k = k;
    S.allowed = allowed;
    S.q = q;
    const int L = 1 << n;
    if (k < 0) return S;
    if (k >= n) {
        S.feasible = true;
        S.nfree = 0;
        for (int x = 1; x < L; ++x)
            if (q[x] == allowed) ++S.nfree;
        return S;
    }
    S.index.assign(L, -1);
    for (int j = k; j > 0; --j)
        for (int u = 1; u < L; ++u)
            if (wt((u32)u) == j && q[u] == allowed) {
                S.index[u] = (int)S.col.size();
                S.col.push_back(u);
            }
    S.last = (int)S.col.size();
    int len = 1 + (S.last >> 6);
    S.index[0] = S.last;
    S.pivot.assign(S.last, Row());
    S.leading.assign(S.last, 0);
    for (int w = k + 1; w <= n; ++w) {
        int coeff[64] = {};
        for (int i = 0; i <= k; ++i)
            coeff[i] = choose3[w - i - 1][k - i] * (1 + ((k - i) & 1)) % 3;
        for (int x = 1; x < L; ++x) {
            if (wt((u32)x) != w || q[x] == allowed) continue;
            Row row(len);
            for (int u = x; u; u = (u - 1) & x)
                if (S.index[u] >= 0) write_cell(row, S.index[u], coeff[wt((u32)u)]);
            write_cell(row, S.last, coeff[0]);
            int b = 0;
            bool inconsistent = false;
            while (true) {
                while (b < len && !(row[b].one | row[b].two)) ++b;
                if (b == len) break;
                int i = b * 64 + __builtin_ctzll(row[b].one | row[b].two);
                if (i == S.last) {
                    inconsistent = true;
                    break;
                }
                int v = read_cell(row, i);
                if (!S.leading[i]) {
                    S.leading[i] = v;
                    S.pivot[i] = std::move(row);
                    break;
                }
                row_submul_from(row, S.pivot[i], v == S.leading[i] ? 1 : 2, b);
            }
            if (inconsistent) return S;
        }
    }
    S.feasible = true;
    for (int i = 0; i < S.last; ++i) {
        if (S.leading[i]) ++S.rank;
        else S.free_cols.push_back(i);
    }
    S.nfree = (int)S.free_cols.size();
    return S;
}

static vector<int> realize(const GateSpace &S, const vector<int> &free_vals) {
    const int L = 1 << S.n;
    vector<int> values(L, 0);
    values[0] = 1;
    if (S.k >= S.n) return values;
    vector<int> assign(S.last, 0);
    for (int t = 0; t < S.nfree; ++t) assign[S.free_cols[t]] = free_vals[t] % 3;
    for (int i = S.last - 1; i >= 0; --i) {
        if (!S.leading[i]) {
            values[S.col[i]] = assign[i];
            continue;
        }
        int s = read_cell(S.pivot[i], S.last);
        for (int j = i + 1; j < S.last; ++j) s += read_cell(S.pivot[i], j) * values[S.col[j]];
        values[S.col[i]] = md(s * (3 - S.leading[i]));
    }
    transform_pm(values, 2);
    for (int x = 0; x < L; ++x)
        if (wt((u32)x) > S.k) values[x] = 0;
    transform_pm(values, 1);
    return values;
}

static vector<int> particular_gate(const GateSpace &S) {
    vector<int> z(S.nfree, 0);
    auto h = realize(S, z);
    if (h[0] != 1) return {};
    for (int x = 1; x < (1 << S.n); ++x)
        if (S.q[x] != S.allowed && h[x]) return {};
    return h;
}

static bool try_degree(int n, const vector<int> &q, int k, int allowed, vector<int> *out, GateSpace *space) {
    GateSpace S = build_space(n, q, k, allowed);
    if (!S.feasible) return false;
    auto p = particular_gate(S);
    if (p.empty() && k < n) return false;
    if (k >= n) {
        p.assign(1 << n, 0);
        p[0] = 1;
    }
    if (out) *out = std::move(p);
    if (space) *space = std::move(S);
    return true;
}

static int min_degree_color(int n, const vector<int> &q, int allowed, vector<int> *out, GateSpace *space) {
    int lo = 0, hi = n, best = n;
    vector<int> bestp, tmp;
    GateSpace bestS, tmpS;
    try_degree(n, q, n, allowed, &bestp, &bestS);
    while (lo <= hi) {
        int mid = (lo + hi) >> 1;
        if (try_degree(n, q, mid, allowed, &tmp, &tmpS)) {
            best = mid;
            bestp = tmp;
            bestS = std::move(tmpS);
            hi = mid - 1;
        } else {
            lo = mid + 1;
        }
    }
    if (out) *out = bestp;
    if (space) *space = std::move(bestS);
    return best;
}

static vector<int> shift_table(const vector<int> &q, int x0) {
    int L = (int)q.size();
    vector<int> s(L);
    for (int x = 0; x < L; ++x) s[x] = q[x ^ x0];
    return s;
}

static vector<int> derivative_table(const vector<int> &q, int x0) {
    int L = (int)q.size();
    vector<int> d(L);
    for (int x = 0; x < L; ++x) d[x] = q[x] ^ q[x ^ x0];
    return d;
}

static vector<int> leak_table(const vector<int> &q, int x0) {
    int L = (int)q.size();
    vector<int> Ltab(L);
    for (int x = 0; x < L; ++x) Ltab[x] = (q[x] == 1 && q[x ^ x0] == 0) ? 1 : 0;
    return Ltab;
}

static int leak_size(const vector<int> &q, int x0) {
    int L = (int)q.size(), s = 0;
    for (int x = 0; x < L; ++x)
        if (q[x] == 1 && q[x ^ x0] == 0) ++s;
    return s;
}

// Polar rank of a Boolean function from its weight <= 2 values. Q(0) must be 0.
static int polar_rank(const vector<int> &Q, int n) {
    vector<vector<int>> B(n, vector<int>(n, 0));
    for (int i = 0; i < n; ++i) {
        for (int j = i + 1; j < n; ++j) {
            int v = Q[(1 << i) ^ (1 << j)] ^ Q[1 << i] ^ Q[1 << j];
            B[i][j] = B[j][i] = v;
        }
    }
    int rank = 0;
    vector<int> row = B.empty() ? vector<int>() : vector<int>(n);
    vector<char> used(n, 0);
    for (int col = 0; col < n; ++col) {
        int piv = -1;
        for (int i = 0; i < n; ++i)
            if (!used[i] && B[i][col]) {
                piv = i;
                break;
            }
        if (piv < 0) continue;
        used[piv] = 1;
        ++rank;
        for (int i = 0; i < n; ++i)
            if (i != piv && B[i][col])
                for (int j = 0; j < n; ++j) B[i][j] ^= B[piv][j];
    }
    (void)row;
    return rank;
}

static int polar_bit(const vector<int> &Q, int x, int y) {
    return Q[x ^ y] ^ Q[x] ^ Q[y] ^ Q[0];
}

static vector<int> span_from_basis(const vector<int> &basis) {
    int d = (int)basis.size();
    if (d < 0 || d > 20) {
        cerr << "basis too large\n";
        exit(1);
    }
    int S = 1 << d;
    vector<int> pts(S, 0);
    for (int m = 1; m < S; ++m) {
        int bit = __builtin_ctz((u32)m);
        pts[m] = pts[m ^ (1 << bit)] ^ basis[bit];
    }
    return pts;
}

// Greedy extension of a totally singular subspace through 0 inside {Q = 0}.
// Over F2 every unextendable totally singular subspace of a quadratic form has
// the same dimension, so one full-space greedy pass is maximum.
static vector<int> greedy_singular(const vector<int> &Q, int n, bool reverse) {
    const int L = 1 << n;
    vector<int> basis;
    vector<int> pts(1, 0);
    bool grew = true;
    while (grew && (int)basis.size() < n) {
        grew = false;
        int begin = reverse ? L - 1 : 1;
        int end = reverse ? 0 : L;
        int step = reverse ? -1 : 1;
        for (int u = begin; u != end; u += step) {
            if (Q[u]) continue;
            bool inside = false;
            for (int p : pts)
                if (p == u) {
                    inside = true;
                    break;
                }
            if (inside) continue;
            bool ok = true;
            for (int p : pts)
                if (Q[u ^ p]) {
                    ok = false;
                    break;
                }
            if (!ok) continue;
            basis.push_back(u);
            int old = (int)pts.size();
            pts.resize(old * 2);
            for (int i = 0; i < old; ++i) pts[old + i] = pts[i] ^ u;
            grew = true;
            break;
        }
    }
    return basis;
}

static vector<int> max_singular_basis(const vector<int> &Q, int n) {
    auto a = greedy_singular(Q, n, false);
    auto b = greedy_singular(Q, n, true);
    auto &basis = (b.size() > a.size()) ? b : a;
    auto pts = span_from_basis(basis);
    for (int p : pts) {
        if (Q[p]) {
            cerr << "singular subspace check failed\n";
            exit(1);
        }
    }
    return basis;
}

static vector<int> span_points(const vector<int> &basis) {
    int d = (int)basis.size();
    int S = 1 << d;
    vector<int> pts(S, 0);
    for (int m = 1; m < S; ++m) {
        int bit = __builtin_ctz((u32)m);
        pts[m] = pts[m ^ (1 << bit)] ^ basis[bit];
    }
    return pts;
}

static vector<int> mul_tables(const vector<int> &a, const vector<int> &b) {
    vector<int> c(a.size());
    for (size_t i = 0; i < a.size(); ++i) c[i] = md(a[i] * b[i]);
    return c;
}

static bool is_origin_gate(const vector<int> &q, const vector<int> &h) {
    if (h.empty() || h[0] != 1) return false;
    for (size_t x = 1; x < q.size(); ++x)
        if (q[x] && h[x]) return false;
    return true;
}

static int search_product_degree(const GateSpace &HS, const GateSpace &RS, const vector<int> &H0, const vector<int> &R0,
                                 uint64_t seed, int samples) {
    int best = anf_degree_f3(mul_tables(H0, R0));
    mt19937_64 rng(seed);
    auto draw = [&](const GateSpace &S) {
        vector<int> fv(S.nfree);
        for (int i = 0; i < S.nfree; ++i) fv[i] = (int)(rng() % 3);
        return realize(S, fv);
    };
    int tries = samples;
    if (HS.nfree == 0 && RS.nfree == 0) tries = 0;
    for (int t = 0; t < tries; ++t) {
        auto H = HS.nfree ? draw(HS) : H0;
        auto R = RS.nfree ? draw(RS) : R0;
        if (H[0] != 1 || R[0] != 1) continue;
        int deg = anf_degree_f3(mul_tables(H, R));
        if (deg < best) best = deg;
    }
    return best;
}

struct ShiftMeas {
    int x0 = 0;
    int rank = 0;
    int leak = 0;
    int drepL = -1;
    int drepD = -1;
    int D1 = -1;
    int sumL = -1;
    int prod_part = -1;
    int prod_best = -1;
    int prodD_part = -1;
    int deg_delta_repair = -1; // deg(1 - Delta^2) after F3 reduction, diagnostic
    int sing_dim = -1;
    int r_eff = -1;
    int degR_sub = -1;
    int D1_rest = -1;
    int rest_sum = -1;
    int rest_prod = -1;
    int delta_f2 = -1;
    string kind;
};

static ShiftMeas measure_shift(int n, const vector<int> &q, int x0, const string &kind, bool heavy, const string &outdir,
                               const string &tag) {
    ShiftMeas M;
    M.x0 = x0;
    M.kind = kind;
    auto qs = shift_table(q, x0);
    auto D = derivative_table(q, x0);
    auto Lk = leak_table(q, x0);
    M.rank = polar_rank(D, n);
    M.leak = leak_size(q, x0);
    M.delta_f2 = anf_degree_f2(D);
    if (D[0] != 0 || qs[0] != 0 || Lk[0] != 0) {
        cerr << "shift invariants failed x0=" << x0 << "\n";
        exit(1);
    }

    vector<int> H, R, RD;
    GateSpace HS, RS, RDS;
    M.D1 = min_degree_color(n, qs, 0, &H, &HS);
    M.drepL = min_degree_color(n, Lk, 0, &R, &RS);
    M.drepD = min_degree_color(n, D, 0, &RD, &RDS);
    M.sumL = M.D1 + M.drepL;

    auto H0 = mul_tables(H, R);
    M.prod_part = anf_degree_f3(H0);
    M.prod_best = heavy ? search_product_degree(HS, RS, H, R, 0x9e3779b97f4a7c15ULL ^ (uint64_t)x0, n <= 10 ? 48 : 24)
                        : M.prod_part;
    auto HD = mul_tables(H, RD);
    M.prodD_part = anf_degree_f3(HD);

    // Diagnostic quadratic lift of the derivative, reduced on the cube.
    vector<int> lift(1 << n);
    for (int x = 0; x < (1 << n); ++x) lift[x] = D[x] ? 0 : 1; // 1 - Delta^2 on {0,1}
    M.deg_delta_repair = anf_degree_f3(lift);

    if (!is_origin_gate(q, H0)) {
        cerr << "product is not an origin gate x0=" << x0 << "\n";
        exit(1);
    }

    // Restricted transport on a maximum singular subspace of Delta.
    auto basis = max_singular_basis(D, n);
    M.sing_dim = (int)basis.size();
    M.r_eff = n - M.sing_dim;
    auto pts = span_points(basis);
    vector<int> outside(1 << n, 1);
    vector<char> inV(1 << n, 0);
    for (int p : pts) {
        inV[p] = 1;
        outside[p] = 0;
    }
    outside[0] = 0; // origin must stay a zero of the "ones" color for d_H
    // outside is 1 off V; d_H(outside) is min deg R with R(0)=1 and R=0 off V.
    vector<int> Rsub, Hrest;
    M.degR_sub = min_degree_color(n, outside, 0, &Rsub, nullptr);

    vector<int> qrest(1 << n, 0);
    for (int p : pts) qrest[p] = qs[p];
    qrest[0] = 0;
    M.D1_rest = min_degree_color(n, qrest, 0, &Hrest, nullptr);
    M.rest_sum = M.D1_rest + M.degR_sub;
    auto Prest = mul_tables(Hrest, Rsub);
    M.rest_prod = anf_degree_f3(Prest);
    // Restricted product is a gate for original q only when V lies in {Delta=0}.
    bool sing_ok = true;
    for (int p : pts)
        if (D[p]) sing_ok = false;
    if (sing_ok && !is_origin_gate(q, Prest)) {
        cerr << "restricted product failed x0=" << x0 << "\n";
        exit(1);
    }
    if (!sing_ok) M.rest_prod = -1;

    if (!outdir.empty()) {
        write_table(outdir + "/" + tag + ".Htilde", H);
        write_table(outdir + "/" + tag + ".Rleak", R);
        write_table(outdir + "/" + tag + ".H0", H0);
        write_table(outdir + "/" + tag + ".Rsub", Rsub);
        write_table(outdir + "/" + tag + ".Hrest", Hrest);
        write_table(outdir + "/" + tag + ".Prest", Prest);
    }
    return M;
}

static void print_shift(const string &name, const ShiftMeas &M) {
    cout << "SHIFT\t" << name << "\tkind=" << M.kind << "\tx0=" << M.x0 << "\twt=" << wt((u32)M.x0)
         << "\trank=" << M.rank << "\trhalf=" << (M.rank / 2) << "\tleak=" << M.leak << "\tdelta_f2=" << M.delta_f2
         << "\tD1=" << M.D1 << "\tdrepL=" << M.drepL << "\tdrepD=" << M.drepD << "\tsumL=" << M.sumL
         << "\tprod_part=" << M.prod_part << "\tprod_best=" << M.prod_best << "\tprodD=" << M.prodD_part
         << "\tdeg_1mdelta=" << M.deg_delta_repair << "\tsing_dim=" << M.sing_dim << "\tr_eff=" << M.r_eff
         << "\tdegR_sub=" << M.degR_sub << "\tD1_rest=" << M.D1_rest << "\trest_sum=" << M.rest_sum
         << "\trest_prod=" << M.rest_prod << "\n";
}

struct RankRow {
    int x0, rank, leak, wt;
};

static vector<RankRow> scan_zeros(const vector<int> &q, int n) {
    int L = 1 << n;
    vector<RankRow> rows;
    rows.reserve(L / 2);
    for (int x0 = 1; x0 < L; ++x0) {
        if (q[x0]) continue;
        auto D = derivative_table(q, x0);
        RankRow r;
        r.x0 = x0;
        r.rank = polar_rank(D, n);
        r.leak = leak_size(q, x0);
        r.wt = wt((u32)x0);
        rows.push_back(r);
    }
    return rows;
}

static void cmd_deg(int n, const string &qpath) {
    auto q = load_q(qpath, n);
    int o = min_degree_color(n, q, 1, nullptr, nullptr);
    int dH = min_degree_color(n, q, 0, nullptr, nullptr);
    cout << o << " " << dH << " " << (o + dH) << "\n";
}

static void cmd_base(int n, const string &qpath, const string &outdir, const string &name) {
    auto q = load_q(qpath, n);
    vector<int> sep, gate;
    int o = min_degree_color(n, q, 1, &sep, nullptr);
    int dH = min_degree_color(n, q, 0, &gate, nullptr);
    write_table(outdir + "/" + name + ".sep", sep);
    write_table(outdir + "/" + name + ".gate", gate);
    int z = 0;
    for (int v : q)
        if (!v) ++z;
    cout << "BASE\t" << name << "\tN=" << n << "\to=" << o << "\tdH=" << dH << "\tsum=" << (o + dH) << "\t|Z|=" << z
         << "\tf2deg=" << anf_degree_f2(q) << "\n";
}

static void cmd_rank(int n, const string &qpath, const string &name) {
    auto q = load_q(qpath, n);
    auto rows = scan_zeros(q, n);
    if (rows.empty()) {
        cout << "RANK\t" << name << "\tempty\n";
        return;
    }
    int min_rank = n + 1, max_rank = -1, min_leak = 1 << 30, max_leak = -1;
    int min_rank_x = 0, min_leak_x = 0, max_rank_x = 0;
    long long sum_rank = 0, sum_leak = 0;
    int wt1 = 0;
    for (auto &r : rows) {
        sum_rank += r.rank;
        sum_leak += r.leak;
        if (r.wt == 1) ++wt1;
        if (r.rank < min_rank || (r.rank == min_rank && r.leak < leak_size(q, min_rank_x))) {
            min_rank = r.rank;
            min_rank_x = r.x0;
        }
        if (r.rank > max_rank) {
            max_rank = r.rank;
            max_rank_x = r.x0;
        }
        if (r.leak < min_leak || (r.leak == min_leak && r.rank < polar_rank(derivative_table(q, min_leak_x), n))) {
            min_leak = r.leak;
            min_leak_x = r.x0;
        }
        if (r.leak > max_leak) max_leak = r.leak;
    }
    // fix min_rank_x leak properly
    int min_rank_leak = leak_size(q, min_rank_x);
    for (auto &r : rows)
        if (r.rank == min_rank && r.leak < min_rank_leak) {
            min_rank_leak = r.leak;
            min_rank_x = r.x0;
        }
    int min_leak_rank = polar_rank(derivative_table(q, min_leak_x), n);
    cout << "RANK\t" << name << "\tN=" << n << "\tzeros=" << rows.size() << "\tmin_rank=" << min_rank
         << "\tmin_r=" << (min_rank / 2) << "\tmin_rank_x0=" << min_rank_x << "\tmin_rank_leak=" << min_rank_leak
         << "\tmax_rank=" << max_rank << "\tmax_rank_x0=" << max_rank_x << "\tmin_leak=" << min_leak
         << "\tmin_leak_x0=" << min_leak_x << "\tmin_leak_rank=" << min_leak_rank << "\tmax_leak=" << max_leak
         << "\tmean_rank=" << (double)sum_rank / rows.size() << "\tmean_leak=" << (double)sum_leak / rows.size()
         << "\twt1_zeros=" << wt1 << "\n";
}

static vector<pair<string, int>> choose_shifts(const vector<int> &q, int n, int nsamples) {
    auto rows = scan_zeros(q, n);
    vector<pair<string, int>> out;
    auto add = [&](const string &k, int x) {
        if (x <= 0) return;
        for (auto &p : out)
            if (p.second == x) return;
        out.push_back({k, x});
    };
    if (rows.empty()) return out;
    int min_rank = n + 1, min_rank_x = rows[0].x0, min_rank_leak = 1 << 30;
    int min_leak = 1 << 30, min_leak_x = rows[0].x0;
    int max_rank = -1, max_rank_x = rows[0].x0;
    int wt1_x = 0;
    for (auto &r : rows) {
        if (r.rank < min_rank || (r.rank == min_rank && r.leak < min_rank_leak)) {
            min_rank = r.rank;
            min_rank_leak = r.leak;
            min_rank_x = r.x0;
        }
        if (r.leak < min_leak) {
            min_leak = r.leak;
            min_leak_x = r.x0;
        }
        if (r.rank > max_rank) {
            max_rank = r.rank;
            max_rank_x = r.x0;
        }
        if (r.wt == 1 && wt1_x == 0) wt1_x = r.x0;
    }
    add("min_rank", min_rank_x);
    add("min_leak", min_leak_x);
    add("max_rank", max_rank_x);
    add("wt1", wt1_x);
    mt19937 rng(20261221u + 17u * n + (u32)q.size());
    vector<int> zeros;
    for (auto &r : rows) zeros.push_back(r.x0);
    shuffle(zeros.begin(), zeros.end(), rng);
    int got = 0;
    for (int x : zeros) {
        if (got >= nsamples) break;
        size_t before = out.size();
        add("sample", x);
        if (out.size() > before) ++got;
    }
    return out;
}

static void cmd_shifts(int n, const string &qpath, const string &outdir, const string &name, int nsamples, int heavy) {
    auto q = load_q(qpath, n);
    auto chosen = choose_shifts(q, n, nsamples);
    // Measure every chosen shift. Witnesses are stored for the shift with the
    // smallest sampled product degree, decided after the loop.
    vector<ShiftMeas> ms;
    for (auto &c : chosen) {
        auto M = measure_shift(n, q, c.second, c.first, heavy, "", "");
        print_shift(name, M);
        ms.push_back(M);
    }
    if (ms.empty()) return;
    int best = 0;
    for (int i = 1; i < (int)ms.size(); ++i) {
        if (ms[i].prod_best < ms[best].prod_best ||
            (ms[i].prod_best == ms[best].prod_best && ms[i].rest_prod >= 0 &&
             (ms[best].rest_prod < 0 || ms[i].rest_prod < ms[best].rest_prod)))
            best = i;
    }
    // Remeasure the winner with witnesses written.
    auto W = measure_shift(n, q, ms[best].x0, ms[best].kind, heavy, outdir, name);
    cout << "BEST\t" << name << "\tkind=" << W.kind << "\tx0=" << W.x0 << "\tD1=" << W.D1 << "\tdrepL=" << W.drepL
         << "\tsumL=" << W.sumL << "\tprod_best=" << W.prod_best << "\trest_prod=" << W.rest_prod
         << "\tsavings_prod=" << (n - W.prod_best) << "\tsavings_rest=" << (W.rest_prod < 0 ? -1 : n - W.rest_prod)
         << "\n";
}

static void cmd_exhaust(int n, const string &qpath, const string &name) {
    auto q = load_q(qpath, n);
    auto rows = scan_zeros(q, n);
    int min_sum = n + 5, max_sum = -1, min_prod = n + 5;
    int n_sum_lt = 0, n_prod_lt = 0;
    int best_x = 0, best_prod_x = 0;
    int min_D1 = n + 1, max_D1 = -1, min_rep = n + 1, max_rep = -1;
    // Parallel over shifts. Each thread writes its own slot.
    vector<int> D1s(rows.size()), REPs(rows.size()), SUMs(rows.size()), PRODs(rows.size());
#ifdef _OPENMP
#pragma omp parallel for schedule(dynamic)
#endif
    for (int i = 0; i < (int)rows.size(); ++i) {
        int x0 = rows[i].x0;
        auto qs = shift_table(q, x0);
        auto Lk = leak_table(q, x0);
        vector<int> H, R;
        int D1 = min_degree_color(n, qs, 0, &H, nullptr);
        int rp = min_degree_color(n, Lk, 0, &R, nullptr);
        auto H0 = mul_tables(H, R);
        int pd = anf_degree_f3(H0);
        D1s[i] = D1;
        REPs[i] = rp;
        SUMs[i] = D1 + rp;
        PRODs[i] = pd;
    }
    for (int i = 0; i < (int)rows.size(); ++i) {
        min_D1 = min(min_D1, D1s[i]);
        max_D1 = max(max_D1, D1s[i]);
        min_rep = min(min_rep, REPs[i]);
        max_rep = max(max_rep, REPs[i]);
        if (SUMs[i] < min_sum) {
            min_sum = SUMs[i];
            best_x = rows[i].x0;
        }
        max_sum = max(max_sum, SUMs[i]);
        if (PRODs[i] < min_prod) {
            min_prod = PRODs[i];
            best_prod_x = rows[i].x0;
        }
        if (SUMs[i] < n) ++n_sum_lt;
        if (PRODs[i] < n) ++n_prod_lt;
    }
    cout << "EXH\t" << name << "\tN=" << n << "\tshifts=" << rows.size() << "\tmin_D1=" << min_D1 << "\tmax_D1=" << max_D1
         << "\tmin_drepL=" << min_rep << "\tmax_drepL=" << max_rep << "\tmin_sumL=" << min_sum << "\tmax_sumL=" << max_sum
         << "\tmin_sum_x0=" << best_x << "\tn_sum_lt_N=" << n_sum_lt << "\tmin_prod=" << min_prod
         << "\tmin_prod_x0=" << best_prod_x << "\tn_prod_lt_N=" << n_prod_lt << "\tbest_savings=" << (n - min_prod)
         << "\n";
}

static void cmd_one(int n, const string &qpath, int x0, const string &name) {
    auto q = load_q(qpath, n);
    if (x0 <= 0 || x0 >= (1 << n) || q[x0]) {
        cerr << "x0 not in Z\\{0}\n";
        exit(1);
    }
    auto M = measure_shift(n, q, x0, "given", 1, "", "");
    print_shift(name, M);
}

int main(int argc, char **argv) {
    init_choose3();
    if (argc < 2) {
        cerr << "usage: engine deg|base|rank|shifts|exhaust|one ...\n";
        return 1;
    }
    string cmd = argv[1];
    if (cmd == "deg" && argc == 4) {
        cmd_deg(atoi(argv[2]), argv[3]);
        return 0;
    }
    if (cmd == "base" && argc == 6) {
        cmd_base(atoi(argv[2]), argv[3], argv[4], argv[5]);
        return 0;
    }
    if (cmd == "rank" && argc == 5) {
        cmd_rank(atoi(argv[2]), argv[3], argv[4]);
        return 0;
    }
    if (cmd == "shifts" && argc == 8) {
        cmd_shifts(atoi(argv[2]), argv[3], argv[4], argv[5], atoi(argv[6]), atoi(argv[7]));
        return 0;
    }
    if (cmd == "exhaust" && argc == 5) {
        cmd_exhaust(atoi(argv[2]), argv[3], argv[4]);
        return 0;
    }
    if (cmd == "one" && argc == 6) {
        cmd_one(atoi(argv[2]), argv[3], atoi(argv[4]), argv[5]);
        return 0;
    }
    cerr << "bad args\n";
    return 1;
}
