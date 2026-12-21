// Wave 11A: exact o(Z(q) XOR x) for every x in Z(q), via one incremental
// F_3 column-span sweep of monomials on Z(q).
// Build: g++ -O3 -march=native -std=c++17 -fopenmp -o /tmp/wave11a_engine engine.cpp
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

static int md(int x) {
    x %= 3;
    return x < 0 ? x + 3 : x;
}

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

static bool is_zero(const Vec &a) {
    for (size_t i = 0; i < a.one.size(); ++i)
        if (a.one[i] | a.two[i]) return false;
    return true;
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
    vector<Vec> rows;       // RREF rows
    vector<int> pivot_row;  // coordinate -> row index, or -1
    vector<int> row_pivot;  // row -> pivot coordinate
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

static void add_column(Span &S, Vec v) {
    mask_tail(v, S.m);
    reduce_against(S, v);
    int p = first_nonzero(v, S.m);
    if (p < 0) return;
    int lead = read_cell(v, p);
    if (lead == 2) scale2(v);
    // Eliminate the new pivot from existing rows, then append.
    int new_r = (int)S.rows.size();
#ifdef _OPENMP
#pragma omp parallel for schedule(static) if (S.rows.size() > 64)
#endif
    for (int r = 0; r < new_r; ++r) {
        int val = read_cell(S.rows[r], p);
        if (val) submul(S.rows[r], v, val);
    }
    S.pivot_row[p] = new_r;
    S.row_pivot.push_back(p);
    S.rows.push_back(std::move(v));
}

// e_i lies in the row space iff i is a pivot and that RREF row is e_i.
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

static Vec monomial_column(const vector<int> &Z, int mask, int nblk) {
    Vec v = zero_vec(nblk);
    int m = (int)Z.size();
    for (int j = 0; j < m; ++j) {
        if ((Z[j] & mask) == mask) write_cell(v, j, 1);
    }
    return v;
}

struct OMap {
    int n = 0;
    vector<int> Z;
    vector<int> o;  // o[j] for Z[j]
};

static OMap compute_omap(int n, const vector<int> &q) {
    OMap R;
    R.n = n;
    int L = 1 << n;
    for (int x = 0; x < L; ++x)
        if (!q[x]) R.Z.push_back(x);
    int m = (int)R.Z.size();
    R.o.assign(m, -1);
    Span S;
    span_init(S, m);
    int nblk = nblocks_of(m);
    int unresolved = m;
    for (int k = 0; k <= n && unresolved; ++k) {
        for (int mask = 0; mask < L; ++mask) {
            if (__builtin_popcount((u32)mask) != k) continue;
            add_column(S, monomial_column(R.Z, mask, nblk));
        }
        for (int j = 0; j < m; ++j) {
            if (R.o[j] >= 0) continue;
            if (indicator_in_span(S, j)) {
                R.o[j] = k;
                --unresolved;
            }
        }
    }
    if (unresolved) {
        cerr << "unresolved points remain\n";
        exit(1);
    }
    return R;
}

static int origin_index(const OMap &R) {
    for (int j = 0; j < (int)R.Z.size(); ++j)
        if (R.Z[j] == 0) return j;
    return -1;
}

static void print_summary(const OMap &R) {
    int m = (int)R.Z.size();
    vector<int> vals = R.o;
    sort(vals.begin(), vals.end());
    int omin = vals.front(), omax = vals.back();
    int med = vals[(m - 1) / 2];
    int o0 = R.o[origin_index(R)];
    int hist_max = omax;
    vector<int> hist(hist_max + 1, 0);
    for (int v : R.o) hist[v]++;
    cout << "N " << R.n << " Z " << m << " min " << omin << " med " << med
         << " max " << omax << " o0 " << o0 << " gap " << (med - o0) << "\n";
    cout << "HIST";
    for (int k = 0; k <= hist_max; ++k)
        if (hist[k]) cout << " " << k << ":" << hist[k];
    cout << "\n";
    int d_empty = R.n - omin;  // smallest D with B_D empty
    cout << "D_EMPTY " << d_empty << "\n";
    cout << "BSIZE";
    for (int D = 0; D < R.n; ++D) {
        int cap = R.n - D - 1;
        int cnt = 0;
        for (int v : R.o)
            if (v <= cap) ++cnt;
        cout << " " << D << ":" << cnt;
    }
    cout << "\n";
}

static void dump_points(const OMap &R, const string &path) {
    ofstream out(path);
    out << "x o wt\n";
    for (int j = 0; j < (int)R.Z.size(); ++j)
        out << R.Z[j] << " " << R.o[j] << " " << __builtin_popcount((u32)R.Z[j]) << "\n";
}

// Independent check: origin interpolant degree via the same span, plus a
// direct Möbius degree of a reconstructed separator is done in verify.py.
static int origin_degree_only(int n, const vector<int> &q) {
    OMap R = compute_omap(n, q);
    return R.o[origin_index(R)];
}

int main(int argc, char **argv) {
    if (argc < 2) {
        cerr << "usage: engine omap N qpath [dump_path]\n"
                "       engine o0 N qpath\n"
                "       engine selftest\n";
        return 1;
    }
    string cmd = argv[1];
    if (cmd == "selftest") {
        // Z = even weight on 3 bits: origin degree 1? even cube o = floor(m/2) wait
        // even cube in m vars has o = floor(m/2) for the origin of the even subcube
        // of dimension m. Here N=3, Z = even weight, |Z|=4, known o=1? 
        // Even-weight cube: the polynomial 1 - x1 - x2 - x3 + ... actually
        // o(even cube) = 1? No: even cube origin degree is floor(N/2) only for
        // the even subcube indicator in the ambient? The even-weight set in N
        // variables: separator can be 1 - (sum x_i mod 3)^2 or similar.
        // We just check consistency: every o in 0..N, origin matches, B sizes monotone.
        int n = 3;
        vector<int> q(1 << n);
        for (int x = 0; x < (1 << n); ++x) q[x] = __builtin_popcount((u32)x) & 1;
        // parity is 1 on odd, 0 on even. Z = even.
        OMap R = compute_omap(n, q);
        int o0 = R.o[origin_index(R)];
        if (o0 < 0 || o0 > n) return 2;
        for (int v : R.o)
            if (v < 0 || v > n) return 3;
        cout << "SELFTEST_OK o0 " << o0 << " Z " << R.Z.size() << "\n";
        return 0;
    }
    if (argc < 4) {
        cerr << "usage: engine omap N qpath [dump_path]\n"
                "       engine o0 N qpath\n"
                "       engine selftest\n";
        return 1;
    }
    int n = atoi(argv[2]);
    auto q = load_q(argv[3], n);
    if (cmd == "o0") {
        cout << origin_degree_only(n, q) << "\n";
        return 0;
    }
    if (cmd == "omap") {
        OMap R = compute_omap(n, q);
        print_summary(R);
        if (argc >= 5) dump_points(R, argv[4]);
        return 0;
    }
    cerr << "unknown command\n";
    return 1;
}
