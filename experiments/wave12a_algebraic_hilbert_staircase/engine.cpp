// Wave 12A: exact F_3 Hilbert functions, origin degree, and
// Gröbner footprints of I(Z(q)) on the boolean cube.
// Build: g++ -O3 -march=native -std=c++17 -fopenmp -o /tmp/wave12a_engine engine.cpp
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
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

static int popc(u32 x) { return __builtin_popcount(x); }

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

// a := a - factor * b, factor in {1,2}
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

struct Span {
    int m = 0, nblk = 0;
    vector<Vec> rows;
    vector<int> pivot_row;
    vector<int> row_pivot;
};

static void span_init(Span &S, int m) {
    S.m = m;
    S.nblk = nblocks_of(m);
    S.rows.clear();
    S.pivot_row.assign(m, -1);
    S.row_pivot.clear();
}

static void reduce_against(const Span &S, Vec &v) {
    for (int r = 0; r < (int)S.rows.size(); ++r) {
        int p = S.row_pivot[r];
        int val = read_cell(v, p);
        if (val) submul(v, S.rows[r], val);
    }
}

// Returns true if the column increased the rank.
static bool add_column(Span &S, Vec v) {
    mask_tail(v, S.m);
    reduce_against(S, v);
    int p = first_nonzero(v, S.m);
    if (p < 0) return false;
    int lead = read_cell(v, p);
    if (lead == 2) scale2(v);
    int new_r = (int)S.rows.size();
#ifdef _OPENMP
#pragma omp parallel for schedule(static) if (S.rows.size() > 48)
#endif
    for (int r = 0; r < new_r; ++r) {
        int val = read_cell(S.rows[r], p);
        if (val) submul(S.rows[r], v, val);
    }
    S.pivot_row[p] = new_r;
    S.row_pivot.push_back(p);
    S.rows.push_back(std::move(v));
    return true;
}

static bool indicator_in_span(const Span &S, int i) {
    int r = S.pivot_row[i];
    if (r < 0) return false;
    const Vec &row = S.rows[r];
    if (read_cell(row, i) != 1) return false;
    for (int b = 0; b < S.nblk; ++b) {
        u64 one = row.one[b], two = row.two[b];
        if (b == (i >> 6)) {
            u64 bit = 1ULL << (i & 63);
            one &= ~bit;
        }
        if (one | two) return false;
    }
    return true;
}

static Vec monomial_column(const vector<int> &pts, int mask, int nblk) {
    Vec v = zero_vec(nblk);
    int m = (int)pts.size();
    for (int j = 0; j < m; ++j) {
        if ((pts[j] & mask) == mask) write_cell(v, j, 1);
    }
    return v;
}

// Variables: x_0 > x_1 > ... > x_{N-1}, bit i is x_i.
// grevlex: higher degree is larger; equal degree, the monomial missing the
// highest set bit of the symmetric difference is larger.
static bool grevlex_less(u32 a, u32 b) {
    int da = popc(a), db = popc(b);
    if (da != db) return da < db;
    u32 x = a ^ b;
    if (!x) return false;
    int bit = 31 - __builtin_clz(x);
    return ((a >> bit) & 1) != 0;  // a has the smallest variable, so a is smaller
}

// lex: the monomial containing the largest variable (lowest bit) of the
// symmetric difference is larger.
static bool lex_less(u32 a, u32 b) {
    u32 x = a ^ b;
    if (!x) return false;
    int bit = __builtin_ctz(x);
    return ((a >> bit) & 1) == 0;
}

static vector<int> monomials_sorted(int n, bool grevlex) {
    int L = 1 << n;
    vector<int> mons(L);
    for (int i = 0; i < L; ++i) mons[i] = i;
    if (grevlex) {
        sort(mons.begin(), mons.end(), [](int a, int b) {
            return grevlex_less((u32)a, (u32)b);
        });
    } else {
        sort(mons.begin(), mons.end(), [](int a, int b) {
            return lex_less((u32)a, (u32)b);
        });
    }
    return mons;
}

static int binom_sum(int n, int k) {
    if (k < 0) return 0;
    if (k > n) k = n;
    int c = 1, s = 1;
    for (int j = 1; j <= k; ++j) {
        c = c * (n - j + 1) / j;
        s += c;
    }
    return s;
}

static int f3_degree(vector<int> a, int n) {
    int L = 1 << n;
    for (int i = 0; i < n; ++i) {
        int bit = 1 << i;
        for (int m = 0; m < L; ++m) {
            if (m & bit) {
                int v = a[m] - a[m ^ bit];
                v %= 3;
                if (v < 0) v += 3;
                a[m] = v;
            }
        }
    }
    int deg = 0;
    for (int m = 0; m < L; ++m) if (a[m]) deg = max(deg, popc((u32)m));
    return deg;
}

static int alon_furedi_lower(int n_ones, int n) {
    int allow = n_ones + 1;
    if (allow <= 1) return n;
    int t = 0;
    while ((1 << (t + 1)) <= allow && t < 30) ++t;
    int o = n - t;
    return o < 0 ? 0 : o;
}

struct Hilb {
    int card = 0;
    int alpha = -1;
    int ksat = -1;
    int o = -1;          // only meaningful if want_o and 0 is in the set
    vector<int> h;       // h[k] for k = 0..n
    vector<int> std_by_deg;
    int foot_max = -1;
    int min_gen = -1;
    int max_gen = -1;
    int n_min_gen = 0;
    vector<uint8_t> standard;  // per monomial mask, if footprint requested
};

// Degree-ordered sweep. Records Hilbert function. If want_o, pts must contain 0
// at some index, and o is the origin interpolation degree on pts.
static Hilb hilbert_degree_order(int n, const vector<int> &pts, bool want_o) {
    Hilb H;
    H.card = (int)pts.size();
    H.h.assign(n + 1, 0);
    int origin = -1;
    if (want_o) {
        for (int j = 0; j < H.card; ++j) if (pts[j] == 0) origin = j;
        if (origin < 0) {
            cerr << "origin missing from point set\n";
            exit(1);
        }
    }
    Span S;
    span_init(S, H.card);
    int nblk = nblocks_of(max(H.card, 1));
    int L = 1 << n;
    int alpha = -1;
    int ksat = -1;
    int odeg = -1;
    int seen = 0;
    for (int k = 0; k <= n; ++k) {
        for (int mask = 0; mask < L; ++mask) {
            if (popc((u32)mask) != k) continue;
            ++seen;
            if (H.card == 0) continue;
            add_column(S, monomial_column(pts, mask, nblk));
        }
        int rank = (int)S.rows.size();
        H.h[k] = rank;
        if (alpha < 0 && rank < seen) alpha = k;
        if (ksat < 0 && rank == H.card) ksat = k;
        if (want_o && odeg < 0 && indicator_in_span(S, origin)) odeg = k;
        if (ksat >= 0 && (!want_o || odeg >= 0) && alpha >= 0) {
            for (int t = k + 1; t <= n; ++t) H.h[t] = H.card;
            break;
        }
    }
    if (H.card == 0) {
        for (int k = 0; k <= n; ++k) H.h[k] = 0;
        alpha = 0;
        ksat = 0;
    }
    if (alpha < 0) alpha = n + 1;  // no annihilator; impossible on a proper subset, kept for the full cube
    if (ksat < 0) ksat = n;
    if (want_o && odeg < 0) odeg = n;
    H.alpha = alpha;
    H.ksat = ksat;
    H.o = odeg;
    return H;
}

static Hilb footprint(int n, const vector<int> &pts, bool grevlex) {
    Hilb H;
    H.card = (int)pts.size();
    H.standard.assign(1 << n, 0);
    H.std_by_deg.assign(n + 1, 0);
    Span S;
    span_init(S, max(H.card, 1));
    int nblk = nblocks_of(max(H.card, 1));
    auto mons = monomials_sorted(n, grevlex);
    int rank = 0;
    for (int mask : mons) {
        if (rank == H.card) break;
        bool grew = add_column(S, monomial_column(pts, mask, nblk));
        if (grew) {
            H.standard[mask] = 1;
            H.std_by_deg[popc((u32)mask)]++;
            H.foot_max = max(H.foot_max, popc((u32)mask));
            ++rank;
        }
    }
    if (H.foot_max < 0) H.foot_max = 0;
    // Minimal generators of the leading-term ideal: nonstandard monomials
    // whose proper submasks are all standard.
    int L = 1 << n;
    H.min_gen = n + 1;
    H.max_gen = -1;
    H.n_min_gen = 0;
    for (int mask = 0; mask < L; ++mask) {
        if (H.standard[mask]) continue;
        bool minimal = true;
        int sub = mask;
        while (sub) {
            int b = sub & -sub;
            if (!H.standard[mask ^ b]) {
                // a proper submask that is itself nonstandard means a proper
                // divisor is already a leading term only if that submask is
                // nonstandard. Check all proper submasks via bits.
            }
            sub ^= b;
        }
        // Check every proper submask.
        for (int sm = mask; sm; ) {
            sm = (sm - 1) & mask;
            if (!H.standard[sm]) { minimal = false; break; }
        }
        if (!minimal) continue;
        int d = popc((u32)mask);
        H.min_gen = min(H.min_gen, d);
        H.max_gen = max(H.max_gen, d);
        ++H.n_min_gen;
    }
    if (H.n_min_gen == 0) {
        H.min_gen = -1;
        H.max_gen = -1;
    }
    // Graded order: alpha is the least nonstandard degree, ksat = foot_max.
    if (grevlex) {
        H.alpha = n + 1;
        for (int mask = 1; mask < L; ++mask) {
            if (!H.standard[mask]) H.alpha = min(H.alpha, popc((u32)mask));
        }
        if (!H.standard[0]) H.alpha = 0;
        H.ksat = H.foot_max;
        H.h.assign(n + 1, 0);
        int run = 0;
        for (int k = 0; k <= n; ++k) {
            run += H.std_by_deg[k];
            H.h[k] = run;
        }
    }
    return H;
}

static void submul_coeff(Vec &a, const Vec &b, int factor) { submul(a, b, factor); }

// Packed coefficient-tracking span. Each basis row stores the evaluation on pts
// together with the combination of original monomial columns that produced it.
struct TrackSpan {
    Span ev;
    vector<Vec> coeff;  // parallel to ev.rows, length M
    int M = 0;
    int cnblk = 0;
};

static void track_init(TrackSpan &T, int m, int M) {
    span_init(T.ev, m);
    T.coeff.clear();
    T.M = M;
    T.cnblk = nblocks_of(M);
}

// Reduce (evaluation, coeff) against the tracked basis. Returns false if the
// evaluation vanishes, in which case coeff is the dependence combination.
static bool track_add(TrackSpan &T, Vec eval, Vec coeff) {
    mask_tail(eval, T.ev.m);
    mask_tail(coeff, T.M);
    for (int r = 0; r < (int)T.ev.rows.size(); ++r) {
        int p = T.ev.row_pivot[r];
        int val = read_cell(eval, p);
        if (!val) continue;
        submul(eval, T.ev.rows[r], val);
        submul_coeff(coeff, T.coeff[r], val);
    }
    int p = first_nonzero(eval, T.ev.m);
    if (p < 0) return false;
    int lead = read_cell(eval, p);
    if (lead == 2) {
        scale2(eval);
        scale2(coeff);
    }
    int new_r = (int)T.ev.rows.size();
    for (int r = 0; r < new_r; ++r) {
        int val = read_cell(T.ev.rows[r], p);
        if (!val) continue;
        submul(T.ev.rows[r], eval, val);
        submul_coeff(T.coeff[r], coeff, val);
    }
    T.ev.pivot_row[p] = new_r;
    T.ev.row_pivot.push_back(p);
    T.ev.rows.push_back(std::move(eval));
    T.coeff.push_back(std::move(coeff));
    return true;
}

static vector<int> monomials_upto(int n, int deg) {
    int L = 1 << n;
    vector<int> mons;
    for (int k = 0; k <= deg; ++k)
        for (int mask = 0; mask < L; ++mask)
            if (popc((u32)mask) == k) mons.push_back(mask);
    return mons;
}

static vector<int> truth_from_coeff(int n, const vector<int> &mons, const Vec &coeff) {
    int L = 1 << n;
    vector<int> truth(L, 0);
    for (int x = 0; x < L; ++x) {
        int v = 0;
        for (int c = 0; c < (int)mons.size(); ++c) {
            int a = read_cell(coeff, c);
            if (a && (x & mons[c]) == mons[c]) v += a;
        }
        truth[x] = v % 3;
    }
    return truth;
}

static vector<int> min_annihilator_truth(int n, const vector<int> &pts, int alpha) {
    int L = 1 << n;
    auto mons = monomials_upto(n, alpha);
    int M = (int)mons.size();
    int m = (int)pts.size();
    TrackSpan T;
    track_init(T, m, M);
    int nblk = nblocks_of(max(m, 1));
    Vec kernel;
    bool found = false;
    for (int c = 0; c < M; ++c) {
        Vec eval = monomial_column(pts, mons[c], nblk);
        Vec coeff = zero_vec(T.cnblk);
        write_cell(coeff, c, 1);
        if (!track_add(T, std::move(eval), coeff)) {
            // track_add consumed coeff only on success; rebuild the dependence.
            // Recompute the reduced coefficient by replaying the failed insertion.
            eval = monomial_column(pts, mons[c], nblk);
            kernel = zero_vec(T.cnblk);
            write_cell(kernel, c, 1);
            for (int r = 0; r < (int)T.ev.rows.size(); ++r) {
                int p = T.ev.row_pivot[r];
                int val = read_cell(eval, p);
                if (!val) continue;
                submul(eval, T.ev.rows[r], val);
                submul(kernel, T.coeff[r], val);
            }
            found = true;
            break;
        }
    }
    if (!found) {
        cerr << "no annihilator at claimed alpha " << alpha << "\n";
        exit(1);
    }
    vector<int> truth = truth_from_coeff(n, mons, kernel);
    for (int z : pts) if (truth[z] != 0) {
        cerr << "annihilator fails on Z\n";
        exit(1);
    }
    bool nonzero = false;
    for (int v : truth) if (v) nonzero = true;
    if (!nonzero) {
        cerr << "annihilator identically zero\n";
        exit(1);
    }
    if (f3_degree(truth, n) != alpha) {
        cerr << "annihilator degree mismatch got " << f3_degree(truth, n)
             << " want " << alpha << "\n";
        exit(1);
    }
    return truth;
}

static vector<int> min_separator_truth(int n, const vector<int> &Z, int odeg) {
    int L = 1 << n;
    auto mons = monomials_upto(n, odeg);
    int M = (int)mons.size();
    int m = (int)Z.size();
    int origin = -1;
    for (int j = 0; j < m; ++j) if (Z[j] == 0) origin = j;
    if (origin < 0) {
        cerr << "separator: origin missing\n";
        exit(1);
    }
    TrackSpan T;
    track_init(T, m, M);
    int nblk = nblocks_of(m);
    for (int c = 0; c < M; ++c) {
        Vec eval = monomial_column(Z, mons[c], nblk);
        Vec coeff = zero_vec(T.cnblk);
        write_cell(coeff, c, 1);
        track_add(T, std::move(eval), std::move(coeff));
        if (indicator_in_span(T.ev, origin)) break;
    }
    if (!indicator_in_span(T.ev, origin)) {
        cerr << "separator system inconsistent at degree " << odeg << "\n";
        exit(1);
    }
    // Express e_origin in the tracked basis, then expand into monomial coefficients.
    Vec target = zero_vec(nblk);
    write_cell(target, origin, 1);
    Vec comb = zero_vec(nblocks_of(max((int)T.ev.rows.size(), 1)));
    // Reduce target and record which basis rows were used. Basis is RREF, so the
    // coefficient of row r is the current value at that row's pivot.
    for (int r = 0; r < (int)T.ev.rows.size(); ++r) {
        int p = T.ev.row_pivot[r];
        int val = read_cell(target, p);
        if (!val) continue;
        submul(target, T.ev.rows[r], val);
        write_cell(comb, r, val);
    }
    if (first_nonzero(target, m) >= 0) {
        cerr << "origin indicator failed to reduce\n";
        exit(1);
    }
    Vec coeff = zero_vec(T.cnblk);
    for (int r = 0; r < (int)T.ev.rows.size(); ++r) {
        int val = read_cell(comb, r);
        if (!val) continue;
        // coeff += val * T.coeff[r]
        // submul does coeff := coeff - factor * row, so add by subtracting (3-val) or
        // using factor 2 for +1 and factor 1 for +2.
        int factor = (val == 1) ? 2 : 1;  // -2 = +1, -1 = +2
        submul(coeff, T.coeff[r], factor);
    }
    vector<int> truth = truth_from_coeff(n, mons, coeff);
    if (truth[0] != 1) {
        cerr << "separator origin value " << truth[0] << "\n";
        exit(1);
    }
    for (int z : Z) if (z && truth[z] != 0) {
        cerr << "separator misses Z at " << z << " value " << truth[z] << "\n";
        exit(1);
    }
    int deg = f3_degree(truth, n);
    if (deg > odeg) {
        cerr << "separator degree too high " << deg << "\n";
        exit(1);
    }
    return truth;
}

// Rank over F_3 of a list of function truth tables, stopping at full I-dimension.
static int rank_functions(const vector<vector<int>> &funcs, int L) {
    if (funcs.empty()) return 0;
    Span S;
    span_init(S, L);
    int nblk = nblocks_of(L);
    for (const auto &f : funcs) {
        Vec v = zero_vec(nblk);
        for (int x = 0; x < L; ++x) if (f[x]) write_cell(v, x, f[x]);
        add_column(S, std::move(v));
    }
    return (int)S.rows.size();
}

struct Syzygy {
    int ideal_dim = 0;
    int principal_fill = -1;
    int principal_rank_final = 0;
    int product_deg = -1;       // deg(separator * annihilator)
    int sep_support = 0;
    int sep_on_ones_nonzero = 0;
    int g_zeros = 0;
    int g_extra_zeros = 0;      // zeros of g outside Z
    int g_support = 0;
};

static Syzygy syzygy_probe(int n, const vector<int> &q, const vector<int> &Z,
                           int alpha, int odeg) {
    Syzygy Y;
    int L = 1 << n;
    Y.ideal_dim = L - (int)Z.size();
    auto g = min_annihilator_truth(n, Z, alpha);
    auto f = min_separator_truth(n, Z, odeg);
    vector<int> prod(L);
    for (int x = 0; x < L; ++x) prod[x] = (f[x] * g[x]) % 3;
    Y.product_deg = f3_degree(prod, n);
    for (int x = 0; x < L; ++x) if (f[x]) ++Y.sep_support;
    for (int x = 0; x < L; ++x) if (q[x] && f[x]) ++Y.sep_on_ones_nonzero;
    for (int x = 0; x < L; ++x) {
        if (g[x] == 0) {
            ++Y.g_zeros;
            if (q[x]) ++Y.g_extra_zeros;
        } else {
            ++Y.g_support;
        }
    }

    // Incremental principal multiples: columns are pointwise products x^mask * g.
    Span S;
    span_init(S, L);
    int nblk = nblocks_of(L);
    Y.principal_fill = -1;
    for (int t = 0; t <= n; ++t) {
        for (int mask = 0; mask < L; ++mask) {
            if (popc((u32)mask) != t) continue;
            Vec v = zero_vec(nblk);
            for (int x = 0; x < L; ++x) {
                if ((x & mask) == mask && g[x]) write_cell(v, x, g[x]);
            }
            add_column(S, std::move(v));
            if ((int)S.rows.size() == Y.ideal_dim) break;
        }
        if ((int)S.rows.size() == Y.ideal_dim) {
            Y.principal_fill = t;
            break;
        }
    }
    Y.principal_rank_final = (int)S.rows.size();
    return Y;
}

static void print_vec(const vector<int> &h) {
    for (size_t i = 0; i < h.size(); ++i) {
        if (i) cout << ",";
        cout << h[i];
    }
}

static int origin_degree_of_set(int n, vector<int> pts) {
    // Ensure 0 is present; interpolation degree of the indicator of 0 on pts.
    bool has0 = false;
    for (int z : pts) if (z == 0) has0 = true;
    if (!has0) pts.insert(pts.begin(), 0);
    Hilb H = hilbert_degree_order(n, pts, true);
    return H.o;
}

int main(int argc, char **argv) {
    if (argc < 2) {
        cerr << "usage: engine hilbert N qpath\n"
                "       engine selftest\n";
        return 1;
    }
    string cmd = argv[1];
    if (cmd == "selftest") {
        // Full cube: Hilbert stays full rank, o = N, alpha = N+1.
        int n = 4;
        vector<int> full(1 << n);
        for (int i = 0; i < (1 << n); ++i) full[i] = i;
        Hilb H = hilbert_degree_order(n, full, true);
        if (H.o != n || H.ksat != n) {
            cerr << "full cube failed o=" << H.o << " ksat=" << H.ksat << "\n";
            return 2;
        }
        for (int k = 0; k <= n; ++k) if (H.h[k] != binom_sum(n, k)) {
            cerr << "full cube hilbert failed at " << k << "\n";
            return 3;
        }
        // Single point {0}: o = 0, alpha = 1, ksat = 0.
        vector<int> one = {0};
        Hilb Z = hilbert_degree_order(n, one, true);
        if (Z.o != 0 || Z.alpha != 1 || Z.ksat != 0 || Z.h[0] != 1) {
            cerr << "origin singleton failed\n";
            return 4;
        }
        // Even weight N=4: known small case, just consistency.
        vector<int> even;
        for (int x = 0; x < (1 << n); ++x) if ((popc((u32)x) & 1) == 0) even.push_back(x);
        Hilb E = hilbert_degree_order(n, even, true);
        Hilb G = footprint(n, even, true);
        if (G.foot_max != E.ksat || G.h != E.h) {
            cerr << "grevlex footprint disagrees with Hilbert\n";
            return 5;
        }
        cout << "SELFTEST_OK even_o " << E.o << " even_alpha " << E.alpha
             << " even_ksat " << E.ksat << "\n";
        return 0;
    }
    if (cmd != "hilbert" || argc < 4) {
        cerr << "usage: engine hilbert N qpath\n";
        return 1;
    }
    int n = atoi(argv[2]);
    auto q = load_q(argv[3], n);
    int L = 1 << n;
    vector<int> Z, Ones;
    for (int x = 0; x < L; ++x) {
        if (q[x]) Ones.push_back(x);
        else Z.push_back(x);
    }
    Hilb HZ = hilbert_degree_order(n, Z, true);
    Hilb H1 = hilbert_degree_order(n, Ones, false);
    vector<int> Zpunct;
    for (int z : Z) if (z) Zpunct.push_back(z);
    Hilb HP = hilbert_degree_order(n, Zpunct, false);
    Hilb GZ = footprint(n, Z, true);
    Hilb LZ = footprint(n, Z, false);
    if (GZ.h != HZ.h || GZ.ksat != HZ.ksat) {
        cerr << "grevlex footprint Hilbert mismatch\n";
        return 6;
    }
    // Dual gate degree: least deg H with H(0)=1 and H=0 on {q=1}.
    vector<int> gate_pts = Ones;
    gate_pts.insert(gate_pts.begin(), 0);
    int dH = origin_degree_of_set(n, gate_pts);

    vector<int> qf3(L), zind(L), oind(L);
    for (int x = 0; x < L; ++x) {
        qf3[x] = q[x];
        zind[x] = q[x] ? 0 : 1;
        oind[x] = q[x] ? 1 : 0;
    }
    int deg_q_f3 = f3_degree(qf3, n);
    int deg_ind_Z = f3_degree(zind, n);
    int deg_ind_1 = f3_degree(oind, n);
    int af = alon_furedi_lower((int)Ones.size(), n);

    Syzygy Y;
    bool do_syz = true;
    if (argc >= 5 && string(argv[4]) == "nosyz") do_syz = false;
    if (do_syz) Y = syzygy_probe(n, q, Z, HZ.alpha, HZ.o);

    cout << "N " << n
         << " Z " << Z.size()
         << " ONES " << Ones.size()
         << " o " << HZ.o
         << " dH " << dH
         << " alphaZ " << HZ.alpha
         << " alphaPunct " << HP.alpha
         << " alpha1 " << H1.alpha
         << " ksatZ " << HZ.ksat
         << " ksat1 " << H1.ksat
         << " degqF3 " << deg_q_f3
         << " degIndZ " << deg_ind_Z
         << " degInd1 " << deg_ind_1
         << " af " << af
         << " gMax " << GZ.foot_max
         << " gMinGen " << GZ.min_gen
         << " gMaxGen " << GZ.max_gen
         << " gNGen " << GZ.n_min_gen
         << " lMax " << LZ.foot_max
         << " lMinGen " << LZ.min_gen
         << " lMaxGen " << LZ.max_gen
         << " lNGen " << LZ.n_min_gen
         << "\n";
    cout << "HZ ";
    print_vec(HZ.h);
    cout << "\nH1 ";
    print_vec(H1.h);
    cout << "\nGSTD ";
    print_vec(GZ.std_by_deg);
    cout << "\nLSTD ";
    print_vec(LZ.std_by_deg);
    cout << "\n";
    if (do_syz) {
        cout << "SYZ ideal " << Y.ideal_dim
             << " pfill " << Y.principal_fill
             << " prank " << Y.principal_rank_final
             << " proddeg " << Y.product_deg
             << " sepsupp " << Y.sep_support
             << " sepones " << Y.sep_on_ones_nonzero
             << " gzeros " << Y.g_zeros
             << " gextra " << Y.g_extra_zeros
             << " gsupp " << Y.g_support
             << "\n";
    }
    return 0;
}
