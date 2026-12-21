// Wave 7C: direct F3 ideal, minimal dual degree, H-duality.
// No Gram matrix is formed. Ranks are ranks of evaluation maps.
// Build: g++ -O3 -march=native -std=c++17 -fopenmp -o /tmp/wave7c_engine engine.cpp
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iostream>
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

// -------------------- packed F3 rows --------------------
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
static void row_zero(Row &a, int m) {
    a.assign(nblocks_of(m), Block{0, 0});
}

// a := a - factor * b over F3, from block `from` onward.
// factor 1 subtracts b, factor 2 adds b. Matches the repository interpolator.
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
static void row_submul(Row &a, const Row &b, int factor) {
    row_submul_from(a, b, factor, 0);
}

static int first_nonzero(const Row &a, int m) {
    for (int j = 0; j < (int)a.size(); ++j) {
        u64 bits = a[j].one | a[j].two;
        if (!bits) continue;
        int i = j * 64 + __builtin_ctzll(bits);
        if (i < m) return i;
    }
    return -1;
}

// -------------------- monomial order: degree, then colex --------------------
static bool colex_less(u32 a, u32 b) {
    int da = wt(a), db = wt(b);
    if (da != db) return da < db;
    u32 x = a ^ b;
    if (!x) return false;
    int bit = 31 - __builtin_clz(x);
    return ((a >> bit) & 1) == 0;
}

static vector<u32> monomials_upto(int n, int k) {
    vector<u32> cols;
    cols.reserve(binom_sum(n, k));
    u32 L = 1u << n;
    for (u32 m = 0; m < L; ++m)
        if (wt(m) <= k) cols.push_back(m);
    sort(cols.begin(), cols.end(), colex_less);
    return cols;
}

// -------------------- zeta moments of an indicator --------------------
// mom[U] = |{x in support : U subset x}|  (mod 3), support given as 0/1.
static vector<int> zeta_moments(const vector<char> &supp, int n) {
    int L = 1 << n;
    vector<int> mom(L);
    for (int x = 0; x < L; ++x) mom[x] = supp[x] ? 1 : 0;
    for (int i = 0; i < n; ++i) {
        int bit = 1 << i;
        for (int mask = 0; mask < L; ++mask)
            if ((mask & bit) == 0) {
                int t = mom[mask] + mom[mask | bit];
                if (t >= 3) t -= 3;
                mom[mask] = t;
            }
    }
    return mom;
}

// -------------------- F3 Mobius degree --------------------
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

static void mobius_f3(vector<int> &a, int n) {
    int L = 1 << n;
    for (int i = 0; i < n; ++i) {
        int bit = 1 << i;
        for (int m = 0; m < L; ++m)
            if (m & bit) a[m] = md(a[m] - a[m ^ bit]);
    }
}

// -------------------- origin interpolator (degree <= k) --------------------
// allowed=1: separator, may be nonzero on q=1, must vanish on q=0 except origin.
// allowed=0: gate H, may be nonzero on q=0, must vanish on q=1, H(0)=1.
static void transform_pm(vector<int> &v, int sign) {
    int L = (int)v.size();
    for (int b = 1; b < L; b *= 2)
        for (int x = 0; x < L; ++x)
            if (x & b) v[x] = md(v[x] + sign * v[x ^ b]);
}

static vector<int> solve_sep(int n, const vector<int> &q, int k, int allowed) {
    const int L = 1 << n;
    if (k < 0) return {};
    if (k >= n) {
        // degree n: the unique interpolant with value 1 at 0 and 0 off the allowed set
        // is not automatically degree <= n-1, but degree <= n always works for a
        // separator only if every forbidden point can be killed, which degree n can.
        vector<int> f(L, 0);
        f[0] = 1;
        // Build by interpolation: start from delta_0 and it already vanishes off origin.
        // delta_0 has degree n and vanishes on every nonzero point, hence on Z' and on ones.
        // It is a valid separator AND a valid gate. Degree n is always feasible.
        // Caller only asks k>=n as a last resort.
        (void)q;
        (void)allowed;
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
                // leading == v: subtract the pivot row. Otherwise add it.
                // Only blocks from b onward are still live in this echelon scan.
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

static int min_degree_color(int n, const vector<int> &q, int allowed, vector<int> *out) {
    for (int k = 0; k <= n; ++k) {
        auto p = solve_sep(n, q, k, allowed);
        if (!p.empty()) {
            if (out) *out = std::move(p);
            return k;
        }
    }
    return -1;
}

// -------------------- evaluation rank / first dependence --------------------
struct DepInfo {
    int K_dep = -1;       // first degree with ker != 0, or -1 if none through n
    int K_van_or_o = -1;
    u32 lead = 0;         // dependent monomial mask
    int p0 = -1;          // value at origin of one kernel polynomial
    vector<int> poly;     // truth table of one kernel polynomial
    int rank_at_stop = 0;
    int M_at_stop = 0;
};

// Column insertion of monomial evaluations on `pts`.
// Forward elimination only: enough to detect the first dependence and recover
// one kernel polynomial. Combinations are stored packed and grown as needed.
static void scale_row(Row &a, int factor) {
    if (factor != 2) return;
    for (int j = 0; j < (int)a.size(); ++j) swap(a[j].one, a[j].two);
}

static void grow_rows(vector<Row> &rows, int &cap, int need) {
    if (need <= cap) return;
    int ncap = cap ? cap : 64;
    while (ncap < need) ncap *= 2;
    for (Row &r : rows) {
        Row nr;
        row_zero(nr, ncap);
        for (int j = 0; j < cap; ++j) {
            int v = read_cell(r, j);
            if (v) write_cell(nr, j, v);
        }
        r.swap(nr);
    }
    cap = ncap;
}

static DepInfo first_dependence(int n, const vector<int> &pts, int kmax, bool /*unused*/) {
    DepInfo D;
    int R = (int)pts.size();
    int L = 1 << n;
    if (R == 0) {
        D.K_dep = 0;
        D.lead = 0;
        D.p0 = 1;
        D.poly.assign(L, 0);
        D.poly[0] = 1;
        return D;
    }
    vector<Row> basis, comb;
    vector<int> piv;
    vector<u32> cols;
    int cap = 64;
    Row col, cvec;
    int found_deg = -1;
    u32 found_lead = 0;
    vector<int> coeff;

    for (int deg = 0; deg <= kmax && found_deg < 0; ++deg) {
        vector<u32> layer;
        for (u32 m = 0; m < (u32)L; ++m)
            if (wt(m) == deg) layer.push_back(m);
        sort(layer.begin(), layer.end(), colex_less);
        for (u32 m : layer) {
            int j = (int)cols.size();
            cols.push_back(m);
            grow_rows(comb, cap, (int)cols.size());
            row_zero(col, R);
            for (int i = 0; i < R; ++i)
                if ((((u32)pts[i]) & m) == m) write_cell(col, i, 1);
            row_zero(cvec, cap);
            write_cell(cvec, j, 1);
            for (int b = 0; b < (int)basis.size(); ++b) {
                int pc = piv[b];
                int v = read_cell(col, pc);
                if (!v) continue;
                row_submul(col, basis[b], v);
                row_submul(cvec, comb[b], v);
            }
            int pc = first_nonzero(col, R);
            if (pc < 0) {
                found_deg = deg;
                found_lead = m;
                coeff.assign(cols.size(), 0);
                for (int t = 0; t < (int)cols.size(); ++t) coeff[t] = read_cell(cvec, t);
                break;
            }
            int v = read_cell(col, pc);
            if (v == 2) {
                scale_row(col, 2);
                scale_row(cvec, 2);
            }
            piv.push_back(pc);
            basis.push_back(col);
            comb.push_back(cvec);
        }
    }
    D.rank_at_stop = (int)basis.size();
    D.M_at_stop = (int)cols.size();
    if (found_deg < 0) return D;
    D.K_dep = found_deg;
    D.lead = found_lead;
    vector<int> poly(L, 0);
    for (int x = 0; x < L; ++x) {
        int s = 0;
        for (int j = 0; j < (int)cols.size(); ++j)
            if (coeff[j] && ((((u32)x) & cols[j]) == cols[j])) s += coeff[j];
        poly[x] = md(s);
    }
    D.poly = std::move(poly);
    D.p0 = D.poly[0];
    return D;
}

// -------------------- minimal dual degree --------------------
struct DualInfo {
    int d_R = -1;
    int mass = 0;
    int deg_mu = -1;
    int deg_R = -1;
    vector<int> R;
    vector<int> mu;
};

static bool span_contains_e0(const vector<Row> &basis, const vector<int> &piv, int MK) {
    Row target;
    row_zero(target, MK);
    write_cell(target, 0, 1);
    for (int b = 0; b < (int)basis.size(); ++b) {
        int v = read_cell(target, piv[b]);
        if (v) row_submul(target, basis[b], v);
    }
    return first_nonzero(target, MK) < 0;
}

static DualInfo min_dual(int n, const vector<int> &q, int K) {
    DualInfo out;
    int L = 1 << n;
    vector<char> zp(L, 0);
    for (int x = 1; x < L; ++x)
        if (q[x] == 0) zp[x] = 1;
    vector<int> mom = zeta_moments(zp, n);
    vector<u32> rows = monomials_upto(n, K);
    int MK = (int)rows.size();

    auto moment_vec = [&](u32 T, Row &row) {
        row_zero(row, MK);
        for (int s = 0; s < MK; ++s) {
            int v = mom[rows[s] | T];
            if (v) write_cell(row, s, v);
        }
    };

    // Phase 1: least degree whose moment columns span e_0. No combination tracking.
    vector<Row> basis;
    vector<int> piv;
    int found = -1;
    Row col;
    for (int deg = 0; deg <= n && found < 0; ++deg) {
        vector<u32> layer;
        for (u32 m = 0; m < (u32)L; ++m)
            if (wt(m) == deg) layer.push_back(m);
        sort(layer.begin(), layer.end(), colex_less);
        for (u32 T : layer) {
            moment_vec(T, col);
            for (int b = 0; b < (int)basis.size(); ++b) {
                int v = read_cell(col, piv[b]);
                if (v) row_submul(col, basis[b], v);
            }
            int pc = first_nonzero(col, MK);
            if (pc < 0) continue;
            if (read_cell(col, pc) == 2) scale_row(col, 2);
            piv.push_back(pc);
            basis.push_back(col);
        }
        if (span_contains_e0(basis, piv, MK)) found = deg;
        cerr << "    dual-scan deg=" << deg << " rank=" << basis.size()
             << " found=" << found << "\n";
    }
    out.d_R = found;
    if (found < 0) return out;

    // Phase 2: recover one degree-found polynomial whose moments equal e_0.
    vector<u32> colsT = monomials_upto(n, found);
    basis.clear();
    piv.clear();
    vector<Row> comb;
    int cap = 64;
    Row cvec;
    for (int j = 0; j < (int)colsT.size(); ++j) {
        grow_rows(comb, cap, j + 1);
        moment_vec(colsT[j], col);
        row_zero(cvec, cap);
        write_cell(cvec, j, 1);
        for (int b = 0; b < (int)basis.size(); ++b) {
            int v = read_cell(col, piv[b]);
            if (!v) continue;
            row_submul(col, basis[b], v);
            row_submul(cvec, comb[b], v);
        }
        int pc = first_nonzero(col, MK);
        if (pc < 0) continue;
        if (read_cell(col, pc) == 2) {
            scale_row(col, 2);
            scale_row(cvec, 2);
        }
        piv.push_back(pc);
        basis.push_back(col);
        comb.push_back(cvec);
    }
    Row target, acc;
    row_zero(target, MK);
    row_zero(acc, cap);
    write_cell(target, 0, 1);
    vector<int> coeff(colsT.size(), 0);
    for (int b = 0; b < (int)basis.size(); ++b) {
        int v = read_cell(target, piv[b]);
        if (!v) continue;
        row_submul(target, basis[b], v);
        row_submul(acc, comb[b], v == 1 ? 2 : 1);
    }
    if (first_nonzero(target, MK) >= 0) {
        out.d_R = -2;
        return out;
    }
    for (int t = 0; t < (int)colsT.size(); ++t) coeff[t] = read_cell(acc, t);

    vector<int> R(L, 0), mu(L, 0);
    for (int x = 0; x < L; ++x) {
        int s = 0;
        for (int j = 0; j < (int)colsT.size(); ++j)
            if (coeff[j] && ((((u32)x) & colsT[j]) == colsT[j])) s += coeff[j];
        R[x] = md(s);
    }
    int mass = 0;
    for (int x = 1; x < L; ++x)
        if (q[x] == 0) {
            mu[x] = R[x];
            mass += R[x];
        }
    out.R = std::move(R);
    out.mu = std::move(mu);
    out.mass = md(mass);
    out.deg_R = anf_degree_f3(out.R);
    out.deg_mu = anf_degree_f3(out.mu);
    return out;
}

// -------------------- IO --------------------
static vector<int> load_q(const string &path, int n) {
    ifstream in(path);
    string s;
    in >> s;
    if ((int)s.size() != (1 << n)) {
        cerr << "bad q length " << s.size() << " for n=" << n << "\n";
        exit(1);
    }
    vector<int> q(1 << n);
    for (int i = 0; i < (1 << n); ++i) q[i] = s[i] == '1';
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

static string table_of(const vector<int> &q) {
    string s;
    s.resize(q.size());
    for (size_t i = 0; i < q.size(); ++i) s[i] = q[i] ? '1' : '0';
    return s;
}

int main(int argc, char **argv) {
    init_choose3();
    if (argc < 2) {
        cerr << "usage: engine analyze N qbits outdir name\n";
        return 1;
    }
    string cmd = argv[1];
    if (cmd == "dual" && argc >= 5) {
        int n1 = atoi(argv[2]);
        int K1 = atoi(argv[3]);
        auto q1 = load_q(argv[4], n1);
        auto tA = chrono::steady_clock::now();
        DualInfo d = min_dual(n1, q1, K1);
        double sec = chrono::duration<double>(chrono::steady_clock::now() - tA).count();
        cout << d.d_R << " " << d.deg_R << " " << d.mass << " " << sec << "\n";
        return d.d_R >= 0 ? 0 : 1;
    }
    if (cmd == "orig" && argc >= 4) {
        int n0 = atoi(argv[2]);
        auto q0 = load_q(argv[3], n0);
        vector<int> sep0, gate0;
        for (int k = 0; k <= n0; ++k) {
            auto tA = chrono::steady_clock::now();
            auto p = solve_sep(n0, q0, k, 1);
            double sec = chrono::duration<double>(chrono::steady_clock::now() - tA).count();
            cerr << "sep k=" << k << " " << (p.empty() ? "no" : "yes") << " " << sec << "s\n";
            if (!p.empty()) { sep0 = std::move(p); break; }
        }
        int o0 = sep0.empty() ? -1 : anf_degree_f3(sep0);
        // degree field printed below is the minimum k, recovered from the scan
        int h0 = -1;
        for (int k = 0; k <= n0; ++k) {
            auto tA = chrono::steady_clock::now();
            auto g = solve_sep(n0, q0, k, 0);
            double sec = chrono::duration<double>(chrono::steady_clock::now() - tA).count();
            cerr << "gate k=" << k << " " << (g.empty() ? "no" : "yes") << " " << sec << "s\n";
            if (!g.empty()) { gate0 = std::move(g); h0 = k; break; }
        }
        int omin = -1;
        for (int k = 0; k <= n0; ++k) {
            // recompute min k from stored separator degree is not the scan index;
            // print the scan result via gate/sep degrees after a fresh min call is skipped.
            (void)k;
        }
        (void)omin;
        cout << o0 << " " << h0 << "\n";
        return 0;
    }
    if (cmd != "analyze" || argc < 6) {
        cerr << "usage: engine analyze N qbits outdir name\n";
        return 1;
    }
    int n = atoi(argv[2]);
    string qpath = argv[3];
    string outdir = argv[4];
    string name = argv[5];
    auto q = load_q(qpath, n);
    int L = 1 << n;

    auto t0 = chrono::steady_clock::now();
    auto mark = [&](const char *lab) {
        auto t1 = chrono::steady_clock::now();
        double sec = chrono::duration<double>(t1 - t0).count();
        cerr << "  " << lab << " " << sec << "s\n";
        t0 = t1;
    };
    vector<int> sep, gate;
    int o = min_degree_color(n, q, 1, &sep);
    mark("sep");
    int dH = min_degree_color(n, q, 0, &gate);
    mark("gate");
    int deg_sep = anf_degree_f3(sep);
    int deg_gate = anf_degree_f3(gate);

    vector<int> ind(L);
    for (int x = 0; x < L; ++x) ind[x] = q[x] ? 0 : 1;
    int deg_ind = anf_degree_f3(ind);

    // product f*H should be delta_0
    int prod_ok = 1;
    int prod_deg_mismatch = 0;
    vector<int> prod(L);
    for (int x = 0; x < L; ++x) prod[x] = md(sep[x] * gate[x]);
    if (prod[0] != 1) prod_ok = 0;
    for (int x = 1; x < L; ++x)
        if (prod[x]) prod_ok = 0;
    int deg_prod = anf_degree_f3(prod);
    if (deg_prod != n) prod_deg_mismatch = 1;

    vector<int> Z, Zp;
    for (int x = 0; x < L; ++x)
        if (q[x] == 0) {
            Z.push_back(x);
            if (x) Zp.push_back(x);
        }

    DepInfo van = first_dependence(n, Z, n, false);
    mark("kvan");
    DepInfo dep = first_dependence(n, Zp, n, true);
    mark("kdep");
    int K_van = van.K_dep;
    int K_dep = dep.K_dep;

    int K = o - 1;
    DualInfo dual;
    if (K >= 0) dual = min_dual(n, q, K);
    else {
        dual.d_R = -1;
    }
    mark("dual");

    // degree-K dual existence is exactly d_R <= K, already known.
    int dR_le_K = (dual.d_R >= 0 && K >= 0 && dual.d_R <= K) ? 1 : 0;

    write_table(outdir + "/" + name + ".sep", sep);
    write_table(outdir + "/" + name + ".gate", gate);
    if (!dual.R.empty()) write_table(outdir + "/" + name + ".R", dual.R);
    if (!van.poly.empty()) write_table(outdir + "/" + name + ".kvan", van.poly);
    if (!dep.poly.empty()) write_table(outdir + "/" + name + ".kdep", dep.poly);

    // TSV row on stdout
    cout << name << '\t' << n << '\t' << o << '\t' << dH << '\t' << (o + dH) << '\t'
         << deg_ind << '\t' << K_van << '\t' << K_dep << '\t' << (o - K_van) << '\t'
         << K << '\t' << dual.d_R << '\t' << dual.deg_R << '\t' << dual.deg_mu << '\t'
         << dual.mass << '\t' << dR_le_K << '\t' << deg_sep << '\t' << deg_gate << '\t'
         << prod_ok << '\t' << van.p0 << '\t' << dep.p0 << '\t' << van.lead << '\t'
         << dep.lead << '\t' << (int)Z.size() << '\n';
    cerr << "done " << name << " o=" << o << " dH=" << dH << " Kvan=" << K_van
         << " dR=" << dual.d_R << " deg1Z=" << deg_ind << "\n";
    (void)prod_deg_mismatch;
    (void)table_of;
    return 0;
}
