// Wave 30E: Pfaffian / matchgate / determinant search for mod-6 weak-OR pairs.
// Build: g++ -O3 -march=native -fopenmp -std=c++17 search.cpp -o search
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <numeric>
#include <string>
#include <utility>
#include <vector>
#ifdef _OPENMP
#include <omp.h>
#endif

using u32 = uint32_t;
using u64 = uint64_t;
using std::vector;

static int popcnt(u64 x) { return __builtin_popcountll(x); }
static int parity(u64 x) { return __builtin_parityll(x); }

// ---------- perfect matchings ----------
struct Matching {
    int n = 0;
    int m = 0;
    // pairs[k][t] = (i,j) with i<j
    vector<int> a, b, sgn; // sign +1/-1 for F3
};

static Matching make_matchings(int n) {
    Matching M;
    M.n = n;
    vector<int> verts(n);
    std::iota(verts.begin(), verts.end(), 0);
    vector<std::pair<int, int>> cur;
    auto rec = [&](auto &&self, vector<int> rem) -> void {
        if (rem.empty()) {
            // sign of permutation (a1 b1 a2 b2 ...)
            vector<int> perm;
            perm.reserve(n);
            auto pairs = cur;
            std::sort(pairs.begin(), pairs.end());
            for (auto [i, j] : pairs) {
                perm.push_back(i);
                perm.push_back(j);
            }
            int inv = 0;
            for (int i = 0; i < n; ++i)
                for (int j = i + 1; j < n; ++j)
                    if (perm[i] > perm[j]) ++inv;
            for (auto [i, j] : pairs) {
                M.a.push_back(i);
                M.b.push_back(j);
            }
            M.sgn.push_back((inv & 1) ? -1 : 1);
            M.m++;
            return;
        }
        int i = rem[0];
        for (int t = 1; t < (int)rem.size(); ++t) {
            int j = rem[t];
            vector<int> nxt;
            nxt.reserve(rem.size() - 2);
            for (int k = 1; k < (int)rem.size(); ++k)
                if (k != t) nxt.push_back(rem[k]);
            cur.push_back({i, j});
            self(self, nxt);
            cur.pop_back();
        }
    };
    rec(rec, verts);
    return M;
}

static Matching MM[12];
static vector<int> PAIRU[12]; // upper indices, m * (n/2)
static void init_upidx();
static void init_matchings() {
    for (int n = 0; n <= 10; n += 2) {
        MM[n] = make_matchings(n);
        int half = n / 2;
        PAIRU[n].assign(MM[n].m * std::max(half, 1), 0);
        for (int k = 0; k < MM[n].m; ++k)
            for (int t = 0; t < half; ++t) {
                int i = MM[n].a[k * half + t];
                int j = MM[n].b[k * half + t];
                int ii = i < j ? i : j, jj = i < j ? j : i;
                PAIRU[n][k * half + t] = ii * (2 * n - ii - 1) / 2 + (jj - ii - 1);
            }
    }
    init_upidx();
}

// A is row-major n*n, alternating / skew, diag 0. F2: values 0/1.
static void init_upidx() {}

static inline int upper_index(int n, int i, int j) {
    if (i > j) {
        int t = i;
        i = j;
        j = t;
    }
    return i * (2 * n - i - 1) / 2 + (j - i - 1);
}

static inline int pf6_u(const uint8_t *e);

static int pf_f2_upper(const uint8_t *U, int n) {
    if (n & 1) return 0;
    if (n == 0) return 1;
    if (n == 2) return U[0];
    if (n == 4) return (U[0] & U[5]) ^ (U[1] & U[4]) ^ (U[2] & U[3]);
    if (n == 6) return pf6_u(U);
    if (n == 8) {
        // 8x8 upper layout: row0 entries U[0..6] pair 0 with 1..7.
        int res = 0;
        for (int j = 1; j < 8; ++j) {
            if (!U[j - 1]) continue;
            uint8_t V[15];
            int map[6], m = 0;
            for (int v = 1; v < 8; ++v)
                if (v != j) map[m++] = v;
            int e = 0;
            for (int a = 0; a < 6; ++a)
                for (int b = a + 1; b < 6; ++b) V[e++] = U[upper_index(8, map[a], map[b])];
            res ^= pf6_u(V);
        }
        return res;
    }
    // Expand along vertex 0: pair 0 with j, recurse on the remaining minor.
    int res = 0;
    for (int j = 1; j < n; ++j) {
        int e0 = U[upper_index(n, 0, j)];
        if (!e0) continue;
        uint8_t V[64];
        int map[16];
        int m = 0;
        for (int v = 1; v < n; ++v)
            if (v != j) map[m++] = v;
        int e = 0;
        for (int a = 0; a < m; ++a)
            for (int b = a + 1; b < m; ++b) V[e++] = U[upper_index(n, map[a], map[b])];
        res ^= pf_f2_upper(V, n - 2);
    }
    return res;
}

static int pf_f2(const uint8_t *A, int n) {
    uint8_t U[64];
    int e = 0;
    for (int i = 0; i < n; ++i)
        for (int j = i + 1; j < n; ++j) U[e++] = A[i * n + j];
    return pf_f2_upper(U, n);
}

static int mod3(int x) {
    x %= 3;
    if (x < 0) x += 3;
    return x;
}

static int pf_f3(const int *A, int n) {
    if (n & 1) return 0;
    if (n == 0) return 1;
    const Matching &M = MM[n];
    int res = 0;
    int half = n / 2;
    for (int k = 0; k < M.m; ++k) {
        int prod = M.sgn[k];
        for (int t = 0; t < half; ++t) {
            int i = M.a[k * half + t];
            int j = M.b[k * half + t];
            prod *= A[i * n + j];
        }
        res += prod;
    }
    return mod3(res);
}

static int det_f2(uint8_t *A, int n) {
    // Gaussian elimination, A destroyed
    int rank_sign = 1; // unused, F2 det is 0/1
    (void)rank_sign;
    int row = 0;
    for (int col = 0; col < n && row < n; ++col) {
        int piv = -1;
        for (int i = row; i < n; ++i)
            if (A[i * n + col]) {
                piv = i;
                break;
            }
        if (piv < 0) return 0;
        if (piv != row) {
            for (int j = 0; j < n; ++j) std::swap(A[piv * n + j], A[row * n + j]);
        }
        for (int i = 0; i < n; ++i)
            if (i != row && A[i * n + col]) {
                for (int j = col; j < n; ++j) A[i * n + j] ^= A[row * n + j];
            }
        ++row;
    }
    return row == n ? 1 : 0;
}

static int det_f3(int *A, int n) {
    int det = 1;
    for (int col = 0; col < n; ++col) {
        int piv = -1;
        for (int i = col; i < n; ++i)
            if (A[i * n + col]) {
                piv = i;
                break;
            }
        if (piv < 0) return 0;
        if (piv != col) {
            for (int j = 0; j < n; ++j) std::swap(A[piv * n + j], A[col * n + j]);
            det = mod3(-det);
        }
        int pv = A[col * n + col];
        det = mod3(det * pv);
        int inv = (pv == 1) ? 1 : 2; // 2*2=4=1 mod 3
        for (int j = col; j < n; ++j) A[col * n + j] = mod3(A[col * n + j] * inv);
        for (int i = col + 1; i < n; ++i) {
            int f = A[i * n + col];
            if (!f) continue;
            for (int j = col; j < n; ++j)
                A[i * n + j] = mod3(A[i * n + j] - f * A[col * n + j]);
        }
    }
    return det;
}

static int perm_f3(const int *A, int n) {
    // Ryser
    int res = 0;
    int sign = (n & 1) ? -1 : 1; // (-1)^n
    u32 lim = 1u << n;
    for (u32 S = 0; S < lim; ++S) {
        int prod = 1;
        for (int i = 0; i < n; ++i) {
            int s = 0;
            for (int j = 0; j < n; ++j)
                if (S & (1u << j)) s += A[i * n + j];
            prod = mod3(prod * s);
            if (!prod) break;
        }
        int term = prod;
        int bits = popcnt(S);
        // (-1)^{n-|S|}
        if ((n - bits) & 1) term = mod3(-term);
        res += term;
    }
    (void)sign;
    return mod3(res);
}

// ---------- RNG ----------
struct Rng {
    u64 s;
    explicit Rng(u64 seed) : s(seed ? seed : 0x9e3779b97f4a7c15ULL) {}
    u64 next() {
        s ^= s >> 12;
        s ^= s << 25;
        s ^= s >> 27;
        return s * 0x2545F4914F6CDD1DULL;
    }
    u32 below(u32 m) { return m ? (u32)(next() % m) : 0; }
    int bit() { return (int)(next() & 1); }
    int f3() { return (int)(next() % 3); }
};

// ---------- F2 linear algebra: kernel of entry forms ----------
static int f2_rank_and_kernel(const vector<u64> &rows, int N, vector<u64> &kernel) {
    vector<u64> a = rows;
    int m = (int)a.size();
    vector<int> where(N, -1);
    int r = 0;
    for (int col = 0; col < N; ++col) {
        int piv = -1;
        for (int i = r; i < m; ++i)
            if ((a[i] >> col) & 1ULL) {
                piv = i;
                break;
            }
        if (piv < 0) continue;
        std::swap(a[piv], a[r]);
        for (int i = 0; i < m; ++i)
            if (i != r && ((a[i] >> col) & 1ULL)) a[i] ^= a[r];
        where[col] = r;
        ++r;
    }
    kernel.clear();
    for (int col = 0; col < N; ++col)
        if (where[col] < 0) {
            u64 v = 1ULL << col;
            for (int c = 0; c < N; ++c)
                if (where[c] >= 0 && ((a[where[c]] >> col) & 1ULL)) v |= 1ULL << c;
            kernel.push_back(v);
        }
    return r;
}

// ---------- polynomial evaluation / degree ----------
static int choose_mod(int n, int k, int p) {
    if (k < 0 || k > n) return 0;
    int res = 1;
    while (n || k) {
        int ni = n % p, ki = k % p;
        if (ki > ni) return 0;
        int c = 1;
        for (int i = 0; i < ki; ++i) c = c * (ni - i) / (i + 1);
        res = (res * c) % p;
        n /= p;
        k /= p;
    }
    return res;
}

static int eval_sym_f2(int w, const vector<int> &a2) {
    int q = 0;
    for (int k = 1; k <= (int)a2.size(); ++k)
        q ^= (a2[k - 1] & 1) & choose_mod(w, k, 2);
    return q;
}
static int eval_sym_f3(int w, const vector<int> &a3) {
    int f = 0;
    for (int k = 1; k <= (int)a3.size(); ++k)
        f = (f + a3[k - 1] * choose_mod(w, k, 3)) % 3;
    return f;
}

static bool sym_pair_ok(int N, int d, const vector<int> &a2, const vector<int> &a3, int *fail_w) {
    for (int w = 1; w <= N; ++w) {
        if (eval_sym_f2(w, a2) == 0 && eval_sym_f3(w, a3) == 0) {
            if (fail_w) *fail_w = w;
            return false;
        }
    }
    if (fail_w) *fail_w = -1;
    return true;
}

// Möbius F2 degree of a Boolean function given by table of size 2^N, N<=22 stored.
static int anf_degree_f2(vector<uint8_t> tab, int N) {
    u64 M = 1ULL << N;
    for (int i = 0; i < N; ++i) {
        u64 bit = 1ULL << i;
        for (u64 x = 0; x < M; ++x)
            if (x & bit) tab[x] ^= tab[x ^ bit];
    }
    int deg = 0;
    for (u64 x = 0; x < M; ++x)
        if (tab[x]) deg = std::max(deg, popcnt(x));
    return deg;
}

static int anf_degree_f3(vector<uint8_t> tab, int N) {
    // multilinear coefficients over F3 via successive finite differences
    // c_S = sum_{T subset S} (-1)^{|S|-|T|} f(T), with -1 ≡ 2 mod 3
    u64 M = 1ULL << N;
    // Use in-place: for each bit, f[x] := f[x] - f[x without bit] for x containing bit,
    // processing bits downward so we convert evaluations to coefficients? 
    // Standard: Möbius inversion.
    vector<int> c(M);
    for (u64 x = 0; x < M; ++x) c[x] = tab[x] % 3;
    for (int i = 0; i < N; ++i) {
        u64 bit = 1ULL << i;
        for (u64 x = 0; x < M; ++x)
            if (x & bit) c[x] = mod3(c[x] - c[x ^ bit]);
    }
    int deg = 0;
    for (u64 x = 0; x < M; ++x)
        if (c[x]) deg = std::max(deg, popcnt(x));
    return deg;
}

// ---------- linear Pfaffian family over F2 ----------
struct LinPfF2 {
    int N = 0, n = 0; // n = matrix size even
    vector<u64> entry; // upper triangle masks, size n(n-1)/2
    uint8_t cst[16][16]{};
    int pf0 = 0;
};

static inline int pf6_u(const uint8_t *e) {
    return (e[0] & e[9] & e[14]) ^ (e[0] & e[10] & e[13]) ^ (e[0] & e[11] & e[12]) ^
           (e[1] & e[6] & e[14]) ^ (e[1] & e[7] & e[13]) ^ (e[1] & e[8] & e[12]) ^
           (e[2] & e[5] & e[14]) ^ (e[2] & e[7] & e[11]) ^ (e[2] & e[8] & e[10]) ^
           (e[3] & e[5] & e[13]) ^ (e[3] & e[6] & e[11]) ^ (e[3] & e[8] & e[9]) ^
           (e[4] & e[5] & e[12]) ^ (e[4] & e[6] & e[10]) ^ (e[4] & e[7] & e[9]);
}

static int eval_linpf_f2(const LinPfF2 &P, u64 x) {
    if (P.n == 8) {
        uint8_t e[28];
        const u64 *m = P.entry.data();
        for (int i = 0; i < 28; ++i) e[i] = (uint8_t)parity(m[i] & x);
        return pf_f2_upper(e, 8);
    }
    if (P.n == 6) {
        uint8_t e[15];
        const u64 *m = P.entry.data();
        e[0] = (uint8_t)parity(m[0] & x);
        e[1] = (uint8_t)parity(m[1] & x);
        e[2] = (uint8_t)parity(m[2] & x);
        e[3] = (uint8_t)parity(m[3] & x);
        e[4] = (uint8_t)parity(m[4] & x);
        e[5] = (uint8_t)parity(m[5] & x);
        e[6] = (uint8_t)parity(m[6] & x);
        e[7] = (uint8_t)parity(m[7] & x);
        e[8] = (uint8_t)parity(m[8] & x);
        e[9] = (uint8_t)parity(m[9] & x);
        e[10] = (uint8_t)parity(m[10] & x);
        e[11] = (uint8_t)parity(m[11] & x);
        e[12] = (uint8_t)parity(m[12] & x);
        e[13] = (uint8_t)parity(m[13] & x);
        e[14] = (uint8_t)parity(m[14] & x);
        return pf6_u(e);
    }
    uint8_t U[64];
    const u64 *masks = P.entry.data();
    int nent = (int)P.entry.size();
    for (int e = 0; e < nent; ++e) U[e] = (uint8_t)parity(masks[e] & x);
    return pf_f2_upper(U, P.n);
}

static vector<u64> forms_of(const LinPfF2 &P) { return P.entry; }

// ---------- linear det family over F2 ----------
struct LinDetF2 {
    int N = 0, n = 0;
    vector<u64> entry; // all n*n masks
    uint8_t cst[8][8]{};
};

static int eval_lindet_f2(const LinDetF2 &D, u64 x) {
    uint8_t A[64];
    for (int i = 0; i < D.n; ++i)
        for (int j = 0; j < D.n; ++j) {
            int idx = i * D.n + j;
            A[idx] = D.cst[i][j] ^ (uint8_t)parity(D.entry[idx] & x);
        }
    return det_f2(A, D.n);
}

// ---------- F3 linear Pfaffian ----------
struct LinPfF3 {
    int N = 0, n = 0;
    // coeff[e][v] in 0,1,2
    vector<vector<uint8_t>> coeff;
    int cst_upper_i[64], cst_upper_j[64], cst_val[64];
    int nent = 0;
    int pf0 = 0;
};

static int eval_linpf_f3(const LinPfF3 &P, u64 x) {
    int A[12 * 12]{};
    for (int e = 0; e < P.nent; ++e) {
        int s = P.cst_val[e];
        for (int v = 0; v < P.N; ++v)
            if ((x >> v) & 1ULL) s += P.coeff[e][v];
        s = mod3(s);
        int i = P.cst_upper_i[e], j = P.cst_upper_j[e];
        A[i * P.n + j] = s;
        A[j * P.n + i] = mod3(-s);
    }
    return pf_f3(A, P.n);
}

// ---------- cube scans ----------
struct ScanResult {
    u64 zeros = 0;
    u64 bad = 0;
    u64 first_bad = 0;
    int q0 = 0, f0 = 0;
};

// Evaluate q via callback, F via callback. N<=37 streamed.
template <class QF, class FF>
static ScanResult scan_pair(int N, QF qf, FF ff) {
    ScanResult R;
    u64 M = 1ULL << N;
    R.q0 = qf(0);
    R.f0 = ff(0);
    u64 zeros = 0, bad = 0, first = 0;
#pragma omp parallel
    {
        u64 zloc = 0, bloc = 0, floc = 0;
#pragma omp for schedule(static)
        for (u64 x = 0; x < M; ++x) {
            int q = qf(x);
            int f = ff(x);
            if (!q) ++zloc;
            if (x && !q && !f) {
                ++bloc;
                if (!floc || x < floc) floc = x;
            }
        }
#pragma omp atomic
        zeros += zloc;
#pragma omp atomic
        bad += bloc;
#pragma omp critical
        {
            if (floc && (!first || floc < first)) first = floc;
        }
    }
    R.zeros = zeros;
    R.bad = bad;
    R.first_bad = first;
    return R;
}

static bool subspace_in_zero_f2(int dim, const vector<u64> &basis, auto qf) {
    u64 lim = 1ULL << dim;
    for (u64 s = 0; s < lim; ++s) {
        u64 x = 0;
        for (int i = 0; i < dim; ++i)
            if (s & (1ULL << i)) x ^= basis[i];
        if (qf(x) != 0) return false;
    }
    return true;
}

// ---------- F2 interpolation CEGAR for q covering Z(F) ----------
struct F2Solver {
    int N, d;
    vector<u32> mons; // monomials of size 1..d, N<=32
    vector<vector<u64>> rows; // bit packed coefficients, last bit? use separate rhs
    vector<uint8_t> rhs;
    vector<int> pivcol;
    int cols;
    int words;

    void init(int N_, int d_) {
        N = N_;
        d = d_;
        mons.clear();
        u32 M = 1u << N;
        for (u32 m = 1; m < M; ++m)
            if (popcnt(m) <= d) mons.push_back(m);
        cols = (int)mons.size();
        words = (cols + 63) / 64;
        rows.clear();
        rhs.clear();
        pivcol.clear();
    }

    vector<u64> make_row(u32 x) const {
        vector<u64> r(words, 0);
        for (int c = 0; c < cols; ++c)
            if ((x & mons[c]) == mons[c]) r[c >> 6] |= 1ULL << (c & 63);
        return r;
    }

    // returns false if contradiction
    bool add_eq(u32 x, uint8_t b) {
        auto r = make_row(x);
        uint8_t bb = b & 1;
        for (int i = 0; i < (int)rows.size(); ++i) {
            int pc = pivcol[i];
            if ((r[pc >> 6] >> (pc & 63)) & 1ULL) {
                for (int w = 0; w < words; ++w) r[w] ^= rows[i][w];
                bb ^= rhs[i];
            }
        }
        int pc = -1;
        for (int c = 0; c < cols; ++c)
            if ((r[c >> 6] >> (c & 63)) & 1ULL) {
                pc = c;
                break;
            }
        if (pc < 0) return bb == 0;
        // eliminate upwards
        for (int i = 0; i < (int)rows.size(); ++i) {
            if ((rows[i][pc >> 6] >> (pc & 63)) & 1ULL) {
                for (int w = 0; w < words; ++w) rows[i][w] ^= r[w];
                rhs[i] ^= bb;
            }
        }
        rows.push_back(std::move(r));
        rhs.push_back(bb);
        pivcol.push_back(pc);
        return true;
    }

    bool extract(vector<uint8_t> &coeff_by_mon) const {
        coeff_by_mon.assign(cols, 0);
        for (int i = 0; i < (int)rows.size(); ++i) {
            int pc = pivcol[i];
            uint8_t v = rhs[i];
            for (int c = pc + 1; c < cols; ++c)
                if ((rows[i][c >> 6] >> (c & 63)) & 1ULL) v ^= coeff_by_mon[c];
            coeff_by_mon[pc] = v;
        }
        return true;
    }

    int eval_q(u32 x, const vector<uint8_t> &coeff) const {
        int s = 0;
        for (int c = 0; c < cols; ++c)
            if (coeff[c] && (x & mons[c]) == mons[c]) s ^= 1;
        return s;
    }
};

// ---------- F3 interpolation sufficient: F == 1 on Z(q) ----------
struct F3Solver {
    int N, d, cols, stride;
    vector<u32> mons;
    vector<vector<uint8_t>> rows;
    vector<uint8_t> rhs;
    vector<int> pivcol;

    void init(int N_, int d_) {
        N = N_;
        d = d_;
        mons.clear();
        u32 M = 1u << N;
        for (u32 m = 1; m < M; ++m)
            if (popcnt(m) <= d) mons.push_back(m);
        cols = (int)mons.size();
        rows.clear();
        rhs.clear();
        pivcol.clear();
    }
    vector<uint8_t> make_row(u32 x) const {
        vector<uint8_t> r(cols);
        for (int c = 0; c < cols; ++c) r[c] = ((x & mons[c]) == mons[c]) ? 1 : 0;
        return r;
    }
    bool add_eq(u32 x, uint8_t b) {
        auto r = make_row(x);
        uint8_t bb = mod3(b);
        for (int i = 0; i < (int)rows.size(); ++i) {
            int pc = pivcol[i];
            if (r[pc]) {
                int f = r[pc]; // pivot rows have pivot 1
                for (int c = 0; c < cols; ++c) r[c] = mod3(r[c] - f * rows[i][c]);
                bb = mod3(bb - f * rhs[i]);
            }
        }
        int pc = -1;
        for (int c = 0; c < cols; ++c)
            if (r[c]) {
                pc = c;
                break;
            }
        if (pc < 0) return bb == 0;
        int inv = (r[pc] == 1) ? 1 : 2;
        for (int c = 0; c < cols; ++c) r[c] = mod3(r[c] * inv);
        bb = mod3(bb * inv);
        for (int i = 0; i < (int)rows.size(); ++i) {
            if (rows[i][pc]) {
                int f = rows[i][pc];
                for (int c = 0; c < cols; ++c) rows[i][c] = mod3(rows[i][c] - f * r[c]);
                rhs[i] = mod3(rhs[i] - f * bb);
            }
        }
        rows.push_back(std::move(r));
        rhs.push_back(bb);
        pivcol.push_back(pc);
        return true;
    }
    void extract(vector<uint8_t> &coeff) const {
        coeff.assign(cols, 0);
        for (int i = 0; i < (int)rows.size(); ++i) {
            int pc = pivcol[i];
            int v = rhs[i];
            for (int c = pc + 1; c < cols; ++c) v = mod3(v - rows[i][c] * coeff[c]);
            coeff[pc] = (uint8_t)v;
        }
    }
    int eval_f(u32 x, const vector<uint8_t> &coeff) const {
        int s = 0;
        for (int c = 0; c < cols; ++c)
            if (coeff[c] && (x & mons[c]) == mons[c]) s += coeff[c];
        return mod3(s);
    }
};

// ---------- reporting ----------
static FILE *g_tsv = nullptr;
static int g_captures = 0;

static void report(const char *family, int d, int N, const char *status, u64 bad,
                   const char *note) {
    std::printf("%s d=%d N=%d status=%s bad=%llu %s\n", family, d, N, status,
                (unsigned long long)bad, note);
    if (g_tsv)
        std::fprintf(g_tsv, "%s\t%d\t%d\t%s\t%llu\t%s\n", family, d, N, status,
                     (unsigned long long)bad, note);
}

static void write_witness(const char *path, int d, int N, const char *kind,
                          const vector<int> &a2, const vector<int> &a3) {
    FILE *f = std::fopen(path, "w");
    if (!f) return;
    std::fprintf(f, "kind %s\nd %d\nN %d\nq_sym", kind, d, N);
    for (int v : a2) std::fprintf(f, " %d", v);
    std::fprintf(f, "\nF_sym");
    for (int v : a3) std::fprintf(f, " %d", v);
    std::fprintf(f, "\n");
    std::fclose(f);
}

// ---------- commands ----------
static int cmd_selftest() {
    init_matchings();
    // matching counts
    if (MM[2].m != 1 || MM[4].m != 3 || MM[6].m != 15 || MM[8].m != 105 || MM[10].m != 945) {
        std::printf("SELFTEST_FAIL matching counts %d %d %d %d %d\n", MM[2].m, MM[4].m,
                    MM[6].m, MM[8].m, MM[10].m);
        return 1;
    }
    Rng rng(1);
    for (int n : {2, 4, 6, 8}) {
        for (int trial = 0; trial < 40; ++trial) {
            uint8_t A[16 * 16]{};
            int Af3[12 * 12]{};
            for (int i = 0; i < n; ++i)
                for (int j = i + 1; j < n; ++j) {
                    uint8_t v = (uint8_t)rng.bit();
                    A[i * n + j] = A[j * n + i] = v;
                    int w = rng.f3();
                    Af3[i * n + j] = w;
                    Af3[j * n + i] = mod3(-w);
                }
            int pf = pf_f2(A, n);
            uint8_t B[16 * 16];
            std::memcpy(B, A, sizeof(A));
            int dt = det_f2(B, n);
            if (pf != dt) {
                std::printf("SELFTEST_FAIL F2 pf!=det n=%d pf=%d det=%d\n", n, pf, dt);
                return 1;
            }
            int pf3 = pf_f3(Af3, n);
            int Af3c[12 * 12];
            std::memcpy(Af3c, Af3, sizeof(int) * n * n);
            int dt3 = det_f3(Af3c, n);
            if (mod3(pf3 * pf3) != dt3) {
                std::printf("SELFTEST_FAIL F3 pf^2!=det n=%d pf=%d det=%d\n", n, pf3, dt3);
                return 1;
            }
        }
    }
    // permanent vs explicit 3x3
    int P[9] = {1, 2, 0, 2, 1, 1, 0, 1, 2};
    int per = perm_f3(P, 3);
    // 1*1*2 + 1*1*1 + 2*2*2 + 2*1*0 + 0*2*1 + 0*1*0
    // = 2 + 1 + 8+0+0+0 = 11 ≡ 2
    // wait compute carefully:
    // perms:
    // 012: 1*1*2=2
    // 021: 1*1*1=1
    // 102: 2*2*2=8≡2
    // 120: 2*1*0=0
    // 201: 0*2*1=0
    // 210: 0*1*0=0
    // sum=2+1+2=5≡2
    if (per != 2) {
        std::printf("SELFTEST_FAIL perm %d\n", per);
        return 1;
    }
    // seeds
    int fw;
    if (!sym_pair_ok(27, 3, {1, 1, 1}, {0, 2, 1}, &fw)) {
        std::printf("SELFTEST_FAIL d3 N27\n");
        return 1;
    }
    if (sym_pair_ok(28, 3, {1, 1, 1}, {0, 2, 1}, &fw)) {
        std::printf("SELFTEST_FAIL d3 N28 unexpectedly ok\n");
        return 1;
    }
    if (!sym_pair_ok(36, 4, {1, 1, 1, 1}, {0, 1, 1, 1}, &fw)) {
        std::printf("SELFTEST_FAIL d4 N36\n");
        return 1;
    }
    if (sym_pair_ok(37, 4, {1, 1, 1, 1}, {0, 1, 1, 1}, &fw)) {
        std::printf("SELFTEST_FAIL d4 N37 unexpectedly ok\n");
        return 1;
    }
    if (!sym_pair_ok(53, 5, {1, 1, 1, 1, 1}, {1, 0, 1, 2, 1}, &fw)) {
        std::printf("SELFTEST_FAIL d5 N53\n");
        return 1;
    }
    if (sym_pair_ok(54, 5, {1, 1, 1, 1, 1}, {1, 0, 1, 2, 1}, &fw)) {
        std::printf("SELFTEST_FAIL d5 N54 unexpectedly ok\n");
        return 1;
    }
    std::printf("SELFTEST_OK\n");
    return 0;
}

static int cmd_seeds() {
    int fw = -1;
    bool a = sym_pair_ok(27, 3, {1, 1, 1}, {0, 2, 1}, &fw);
    report("seed_sym", 3, 27, a ? "WITNESS" : "FAIL", a ? 0 : 1, "e1+e2+e3 / 2e2+e3");
    bool b = !sym_pair_ok(28, 3, {1, 1, 1}, {0, 2, 1}, &fw);
    report("seed_sym", 3, 28, b ? "SEED_FAILS" : "UNEXPECTED", 1, "symmetric d=3 dies at weight 28");
    bool c = sym_pair_ok(36, 4, {1, 1, 1, 1}, {0, 1, 1, 1}, &fw);
    report("seed_sym", 4, 36, c ? "WITNESS" : "FAIL", c ? 0 : 1, "e1+e2+e3+e4 / e2+e3+e4");
    bool d = !sym_pair_ok(37, 4, {1, 1, 1, 1}, {0, 1, 1, 1}, &fw);
    report("seed_sym", 4, 37, d ? "SEED_FAILS" : "UNEXPECTED", 1, "symmetric d=4 dies at weight 37");
    bool e = sym_pair_ok(53, 5, {1, 1, 1, 1, 1}, {1, 0, 1, 2, 1}, &fw);
    report("seed_sym", 5, 53, e ? "WITNESS" : "FAIL", e ? 0 : 1, "sum e_i / e1+e3+2e4+e5");
    bool f = !sym_pair_ok(54, 5, {1, 1, 1, 1, 1}, {1, 0, 1, 2, 1}, &fw);
    report("seed_sym", 5, 54, f ? "SEED_FAILS" : "UNEXPECTED", 1, "symmetric d=5 dies at weight 54");
    write_witness("artifacts/seed_d3_n27.txt", 3, 27, "symmetric", {1, 1, 1}, {0, 2, 1});
    write_witness("artifacts/seed_d4_n36.txt", 4, 36, "symmetric", {1, 1, 1, 1}, {0, 1, 1, 1});
    write_witness("artifacts/seed_d5_n53.txt", 5, 53, "symmetric", {1, 1, 1, 1, 1}, {1, 0, 1, 2, 1});
    if (a && b && c && d && e && f) {
        std::printf("BBR_SANITY_OK\n");
        return 0;
    }
    std::printf("BBR_SANITY_FAIL\n");
    return 1;
}

static LinPfF2 random_linpf_f2(int N, int n, Rng &rng, bool force_q0) {
    LinPfF2 P;
    P.N = N;
    P.n = n;
    int nent = n * (n - 1) / 2;
    P.entry.assign(nent, 0);
    for (int i = 0; i < n; ++i)
        for (int j = i + 1; j < n; ++j) P.cst[i][j] = P.cst[j][i] = 0;
    for (int e = 0; e < nent; ++e) {
        u64 mask = 0;
        // each variable appears in a few entries
        for (int v = 0; v < N; ++v)
            if (rng.below(100) < 35) mask |= 1ULL << v;
        if (!mask) mask = 1ULL << rng.below(N);
        P.entry[e] = mask;
    }
    // constant skew with Pf 0 if requested: set cst from a random singular alternating matrix
    if (force_q0) {
        // leave constants 0 so Pf(0)=0
        P.pf0 = 0;
    } else {
        P.pf0 = eval_linpf_f2(P, 0);
    }
    return P;
}

static int cmd_rankcap() {
    init_matchings();
    // Single linear-entry Pfaffian / determinant at the target sizes.
    struct Case {
        int d, N, n;
        const char *kind;
    } cases[] = {{3, 28, 6, "pf"}, {4, 37, 8, "pf"}, {5, 54, 10, "pf"},
                 {3, 28, 3, "det"}, {4, 37, 4, "det"}, {5, 54, 5, "det"}};
    int killed = 0, total = 0;
    Rng rng(20261221);
    for (auto C : cases) {
        ++total;
        int nent = (C.kind[0] == 'p') ? C.n * (C.n - 1) / 2 : C.n * C.n;
        vector<u64> forms;
        if (C.kind[0] == 'p') {
            auto P = random_linpf_f2(C.N, C.n, rng, true);
            // denser: assign each variable to at least one entry when N > nent
            for (int v = 0; v < C.N; ++v) P.entry[v % nent] |= 1ULL << v;
            forms = P.entry;
            vector<u64> ker;
            int rank = f2_rank_and_kernel(forms, C.N, ker);
            int kdim = (int)ker.size();
            bool zero_ok = true;
            if (kdim >= C.d + 1) {
                vector<u64> basis(ker.begin(), ker.begin() + (C.d + 1));
                zero_ok = subspace_in_zero_f2(C.d + 1, basis, [&](u64 x) { return eval_linpf_f2(P, x); });
            }
            char note[256];
            std::snprintf(note, sizeof(note),
                          "rank=%d kernel_dim=%d need_kernel<=%d subspace_zero=%d", rank, kdim,
                          C.d, (int)zero_ok);
            bool kill = (kdim >= C.d + 1) && zero_ok;
            report(C.kind[0] == 'p' ? "lin_pf_f2" : "lin_det_f2", C.d, C.N,
                   kill ? "OBSTRUCTION" : "OPEN", kill ? 0 : 1, note);
            if (kill) ++killed;
            // write kernel certificate
            char path[128];
            std::snprintf(path, sizeof(path), "artifacts/kernel_%s_d%d_n%d.txt", C.kind, C.d, C.N);
            FILE *f = std::fopen(path, "w");
            if (f) {
                std::fprintf(f, "kind %s\nd %d\nN %d\nmat %d\nrank %d\nkernel_dim %d\n", C.kind,
                             C.d, C.N, C.n, rank, kdim);
                std::fprintf(f, "forms");
                for (u64 m : forms) std::fprintf(f, " %llu", (unsigned long long)m);
                std::fprintf(f, "\nkernel");
                for (u64 m : ker) std::fprintf(f, " %llu", (unsigned long long)m);
                std::fprintf(f, "\n");
                std::fclose(f);
            }
        } else {
            LinDetF2 D;
            D.N = C.N;
            D.n = C.n;
            D.entry.assign(nent, 0);
            for (int e = 0; e < nent; ++e) {
                u64 mask = 0;
                for (int v = 0; v < C.N; ++v)
                    if (rng.below(100) < 40) mask |= 1ULL << v;
                if (!mask) mask = 1ULL << rng.below(C.N);
                D.entry[e] = mask;
            }
            for (int v = 0; v < C.N; ++v) D.entry[v % nent] |= 1ULL << v;
            // det(0)=0
            forms = D.entry;
            vector<u64> ker;
            int rank = f2_rank_and_kernel(forms, C.N, ker);
            int kdim = (int)ker.size();
            bool zero_ok = true;
            if (kdim >= C.d + 1) {
                vector<u64> basis(ker.begin(), ker.begin() + (C.d + 1));
                zero_ok = subspace_in_zero_f2(C.d + 1, basis, [&](u64 x) { return eval_lindet_f2(D, x); });
            }
            char note[256];
            std::snprintf(note, sizeof(note),
                          "rank=%d kernel_dim=%d need_kernel<=%d subspace_zero=%d", rank, kdim,
                          C.d, (int)zero_ok);
            bool kill = (kdim >= C.d + 1) && zero_ok;
            report("lin_det_f2", C.d, C.N, kill ? "OBSTRUCTION" : "OPEN", kill ? 0 : 1, note);
            if (kill) ++killed;
            char path[128];
            std::snprintf(path, sizeof(path), "artifacts/kernel_det_d%d_n%d.txt", C.d, C.N);
            FILE *f = std::fopen(path, "w");
            if (f) {
                std::fprintf(f, "kind det\nd %d\nN %d\nmat %d\nrank %d\nkernel_dim %d\n", C.d, C.N,
                             C.n, rank, kdim);
                std::fprintf(f, "forms");
                for (u64 m : forms) std::fprintf(f, " %llu", (unsigned long long)m);
                std::fprintf(f, "\nkernel");
                for (u64 m : ker) std::fprintf(f, " %llu", (unsigned long long)m);
                std::fprintf(f, "\n");
                std::fclose(f);
            }
        }
    }
    std::printf("RANKCAP_KILLED %d/%d\n", killed, total);
    return killed == total ? 0 : 1;
}

// Try structured F partners against a q evaluator for N<=28.
template <class QF>
static bool try_partners(int N, int d, QF qf, const char *family, u64 &best_bad) {
    best_bad = ~0ULL;
    if (qf(0) != 0) return false;
    // One cube pass: for each weight, count zeros of q. Symmetric F depends only on weight.
    vector<u64> zweight(N + 1, 0);
    u64 M = 1ULL << N;
#pragma omp parallel
    {
        vector<u64> loc(N + 1, 0);
#pragma omp for schedule(static)
        for (u64 x = 1; x < M; ++x) {
            if (qf(x) == 0) loc[popcnt(x)]++;
        }
#pragma omp critical
        {
            for (int w = 1; w <= N; ++w) zweight[w] += loc[w];
        }
    }
    int lim = 1;
    for (int i = 0; i < d; ++i) lim *= 3;
    for (int code = 1; code < lim; ++code) {
        vector<int> a3(d);
        int c = code;
        for (int i = 0; i < d; ++i) {
            a3[i] = c % 3;
            c /= 3;
        }
        u64 bad = 0;
        for (int w = 1; w <= N; ++w)
            if (zweight[w] && eval_sym_f3(w, a3) == 0) bad += zweight[w];
        if (bad < best_bad) best_bad = bad;
        if (bad == 0) {
            bool target = (d == 3 && N >= 28) || (d == 4 && N >= 37) || (d == 5 && N >= 54);
            report(family, d, N, target ? "CAPTURE" : "SMALL_WITNESS", 0, "symmetric F partner");
            if (target) ++g_captures;
            return true;
        }
    }
    return false;
}

static int cmd_coupled() {
    init_matchings();
    Rng rng(3003);
    // d=3, N up to 28: sums of two 6x6 Pfaffians, overlapping and disjoint;
    // Pfaffian plus symmetric cubic; two-block Pfaffian + symmetric.
    struct Trial {
        const char *name;
        int d, N;
    };
    // Small-N exact partner interpolation for coupled families, then scale.
    int found_small = 0;
    for (int N = 8; N <= 16; ++N) {
        int d = 3;
        // two overlapping 4x4? 4x4 pf is degree 2. Use 6x6 if N>=6.
        if (N < 6) continue;
        LinPfF2 A = random_linpf_f2(N, 6, rng, true);
        LinPfF2 B = random_linpf_f2(N, 6, rng, true);
        auto qf = [&](u64 x) { return eval_linpf_f2(A, x) ^ eval_linpf_f2(B, x); };
        if (qf(0) != 0) continue;
        // degree check on table if N<=16
        vector<uint8_t> tab(1u << N);
        for (u32 x = 0; x < (1u << N); ++x) tab[x] = (uint8_t)qf(x);
        int deg = anf_degree_f2(tab, N);
        if (deg > d) {
            report("sum2_pf", d, N, "DEG_HIGH", 0, "degree exceeded");
            continue;
        }
        u64 best = 0;
        bool hit = try_partners(N, d, qf, "sum2_pf", best);
        if (hit) {
            ++found_small;
        } else if (N <= 12) {
            F3Solver S;
            S.init(N, d);
            bool ok = true;
            for (u32 x = 1; x < (1u << N); ++x)
                if (tab[x] == 0) {
                    if (!S.add_eq(x, 1)) {
                        ok = false;
                        break;
                    }
                }
            if (ok) {
                vector<uint8_t> coeff;
                S.extract(coeff);
                auto ff = [&](u64 x) { return S.eval_f((u32)x, coeff); };
                auto R = scan_pair(N, qf, ff);
                best = R.bad;
                if (R.bad == 0 && R.f0 == 0) {
                    ++found_small;
                    report("sum2_pf", d, N, "SMALL_WITNESS", 0, "F interpolated to 1 on Z(q)");
                    hit = true;
                }
            }
            if (!hit) report("sum2_pf", d, N, "NO_CAPTURE", best, "no symmetric or F=1 partner");
        } else {
            report("sum2_pf", d, N, "NO_CAPTURE", best, "no symmetric partner");
        }
    }

    // Target: d=3 N=28 coupled families, partner search by symmetric F and F=1 interpolation
    // on a sample then full check. Interpolation of all zeros may be inconsistent; still try.
    {
        int d = 3, N = 28;
        int trials = 4;
        u64 global_best = ~0ULL;
        for (int t = 0; t < trials; ++t) {
            LinPfF2 A = random_linpf_f2(N, 6, rng, true);
            LinPfF2 B = random_linpf_f2(N, 6, rng, true);
            // force dependence on all variables
            int nent = 15;
            for (int v = 0; v < N; ++v) {
                A.entry[v % nent] |= 1ULL << v;
                B.entry[(v * 3) % nent] |= 1ULL << v;
            }
            auto qf = [&](u64 x) { return eval_linpf_f2(A, x) ^ eval_linpf_f2(B, x); };
            // kernel of combined forms
            vector<u64> forms = A.entry;
            forms.insert(forms.end(), B.entry.begin(), B.entry.end());
            vector<u64> ker;
            int rank = f2_rank_and_kernel(forms, N, ker);
            if ((int)ker.size() >= d + 1) {
                vector<u64> basis(ker.begin(), ker.begin() + d + 1);
                bool z = subspace_in_zero_f2(d + 1, basis, qf);
                if (z) {
                    report("sum2_pf", d, N, "OBSTRUCTION", 0, "combined kernel subspace");
                    continue;
                }
            }
            u64 best = 0;
            bool hit = try_partners(N, d, qf, "sum2_pf_n28", best);
            if (best < global_best) global_best = best;
            if (hit) return 0;
            char note[128];
            std::snprintf(note, sizeof(note), "trial=%d rank=%d best_sym_bad=%llu", t, rank,
                          (unsigned long long)best);
            report("sum2_pf_n28", d, N, "NO_CAPTURE_TRIAL", best, note);
        }
        char note[128];
        std::snprintf(note, sizeof(note), "best_bad=%llu trials=%d", (unsigned long long)global_best,
                      trials);
        report("sum2_pf_n28", 3, 28, "NO_CAPTURE", global_best, note);
    }

    // Pfaffian XOR symmetric cubic at N=28: q = Pf + (e1+e2+e3)
    {
        int d = 3, N = 28;
        u64 best_bad = ~0ULL;
        for (int t = 0; t < 3; ++t) {
            LinPfF2 A = random_linpf_f2(N, 6, rng, true);
            for (int v = 0; v < N; ++v) A.entry[v % 15] |= 1ULL << v;
            auto qf = [&](u64 x) {
                int w = popcnt(x);
                int sym = eval_sym_f2(w, {1, 1, 1});
                return eval_linpf_f2(A, x) ^ sym;
            };
            u64 best = 0;
            if (try_partners(N, d, qf, "pf_xor_sym", best)) return 0;
            if (best < best_bad) best_bad = best;
        }
        char note[128];
        std::snprintf(note, sizeof(note), "best_bad=%llu", (unsigned long long)best_bad);
        report("pf_xor_sym", 3, 28, "NO_CAPTURE", best_bad, note);
    }

    // two-block: 15-var Pfaffian block + symmetric cubic on the rest, N=28
    {
        int d = 3, N = 28, blk = 15;
        LinPfF2 A = random_linpf_f2(blk, 6, rng, true);
        for (int v = 0; v < blk; ++v) A.entry[v % 15] |= 1ULL << v;
        auto qf = [&](u64 x) {
            u64 xa = x & ((1ULL << blk) - 1);
            int wb = popcnt(x >> blk);
            int qb = eval_sym_f2(wb, {1, 1, 1});
            // OR-like combination over F2: 1 - (1-Pf)(1-qb) = Pf + qb + Pf*qb, degree may rise
            int pf = eval_linpf_f2(A, xa);
            return pf ^ qb; // degree <=3
        };
        u64 best = 0;
        bool hit = try_partners(N, d, qf, "twoblock_pf_sym", best);
        if (!hit) {
            char note[128];
            std::snprintf(note, sizeof(note), "best_bad=%llu", (unsigned long long)best);
            report("twoblock_pf_sym", 3, 28, "NO_CAPTURE", best, note);
        }
    }

    (void)found_small;
    return 0;
}

static int cmd_d4d5() {
    init_matchings();
    Rng rng(4004);
    // d=4: sum of two 8x8 Pfaffians at N=32 (full scan feasible) and N=37 (sample + obstruction)
    auto run_sum = [&](int d, int N, int mat, int trials, bool full) {
        u64 best_bad = ~0ULL;
        int obstructions = 0;
        for (int t = 0; t < trials; ++t) {
            LinPfF2 A = random_linpf_f2(N, mat, rng, true);
            LinPfF2 B = random_linpf_f2(N, mat, rng, true);
            int nent = mat * (mat - 1) / 2;
            for (int v = 0; v < N; ++v) {
                A.entry[v % nent] |= 1ULL << v;
                B.entry[(v * 5 + 1) % nent] |= 1ULL << v;
            }
            auto qf = [&](u64 x) { return eval_linpf_f2(A, x) ^ eval_linpf_f2(B, x); };
            vector<u64> forms = A.entry;
            forms.insert(forms.end(), B.entry.begin(), B.entry.end());
            vector<u64> ker;
            f2_rank_and_kernel(forms, N, ker);
            if ((int)ker.size() >= d + 1) {
                vector<u64> basis(ker.begin(), ker.begin() + d + 1);
                if (subspace_in_zero_f2(d + 1, basis, qf)) {
                    ++obstructions;
                    continue;
                }
            }
            if (!full) {
                // sample 2^22 random points for bad under symmetric partners; record min bad fraction later
                continue;
            }
            u64 best = 0;
            char fam[64];
            std::snprintf(fam, sizeof(fam), "sum2_pf_d%d", d);
            if (try_partners(N, d, qf, fam, best)) return true;
            if (best < best_bad) best_bad = best;
        }
        char note[160];
        std::snprintf(note, sizeof(note), "obstructions=%d best_bad=%llu full=%d", obstructions,
                      (unsigned long long)(best_bad == ~0ULL ? 0 : best_bad), (int)full);
        char fam[64];
        std::snprintf(fam, sizeof(fam), "sum2_pf_d%d", d);
        report(fam, d, N, "NO_CAPTURE", best_bad == ~0ULL ? 0 : best_bad, note);
        return false;
    };

    if (run_sum(4, 24, 8, 4, true)) return 0;
    if (run_sum(4, 28, 8, 2, true)) return 0;
    // N=37: obstruction / kernel only, plus symmetric partner sample via random points
    {
        int d = 4, N = 37, mat = 8, trials = 10;
        int obstructions = 0, sampled_fail = 0;
        u64 min_sample_bad = ~0ULL;
        for (int t = 0; t < trials; ++t) {
            LinPfF2 A = random_linpf_f2(N, mat, rng, true);
            LinPfF2 B = random_linpf_f2(N, mat, rng, true);
            int nent = mat * (mat - 1) / 2;
            for (int v = 0; v < N; ++v) {
                A.entry[v % nent] |= 1ULL << v;
                B.entry[(v * 5 + 1) % nent] |= 1ULL << v;
            }
            auto qf = [&](u64 x) { return eval_linpf_f2(A, x) ^ eval_linpf_f2(B, x); };
            vector<u64> forms = A.entry;
            forms.insert(forms.end(), B.entry.begin(), B.entry.end());
            vector<u64> ker;
            f2_rank_and_kernel(forms, N, ker);
            if ((int)ker.size() >= d + 1) {
                vector<u64> basis(ker.begin(), ker.begin() + d + 1);
                if (subspace_in_zero_f2(d + 1, basis, qf)) {
                    ++obstructions;
                    continue;
                }
            }
            // sample symmetric partners on 1<<20 random points
            const int SAMP = 1 << 20;
            u64 best = ~0ULL;
            int lim = 1;
            for (int i = 0; i < d; ++i) lim *= 3;
            // Sample points once, then score every symmetric partner.
            vector<u64> samp(SAMP);
            Rng rs(9000 + t);
            for (int s = 0; s < SAMP; ++s) samp[s] = rs.next() & ((1ULL << N) - 1);
            vector<u64> zweight(N + 1, 0);
            for (int s = 0; s < SAMP; ++s) {
                u64 x = samp[s];
                if (x && qf(x) == 0) zweight[popcnt(x)]++;
            }
            for (int code = 1; code < lim; ++code) {
                vector<int> a3(d);
                int c = code;
                for (int i = 0; i < d; ++i) {
                    a3[i] = c % 3;
                    c /= 3;
                }
                u64 bad = 0;
                for (int w = 1; w <= N; ++w)
                    if (zweight[w] && eval_sym_f3(w, a3) == 0) bad += zweight[w];
                if (bad < best) best = bad;
                if (bad == 0) {
                    report("sum2_pf_d4", d, N, "SAMPLE_CLEAN", 0,
                           "sample found no bad point; full cube not claimed");
                }
            }
            if (best > 0) ++sampled_fail;
            if (best < min_sample_bad) min_sample_bad = best;
        }
        char note[192];
        std::snprintf(note, sizeof(note),
                      "obstructions=%d sampled_fail=%d min_sample_bad=%llu (sample is not a full-cube certificate)",
                      obstructions, sampled_fail,
                      (unsigned long long)(min_sample_bad == ~0ULL ? 0 : min_sample_bad));
        report("sum2_pf_d4", 4, 37, "NO_CAPTURE", min_sample_bad == ~0ULL ? 0 : min_sample_bad, note);
    }

    // d=5 N=32 full small, N=54 obstruction for single block already done; coupled sample
    if (run_sum(5, 20, 10, 4, true)) return 0;
    {
        int d = 5, N = 54, mat = 10, trials = 6;
        int obstructions = 0;
        for (int t = 0; t < trials; ++t) {
            LinPfF2 A = random_linpf_f2(std::min(N, 63), mat, rng, true);
            LinPfF2 B = random_linpf_f2(std::min(N, 63), mat, rng, true);
            int nent = mat * (mat - 1) / 2;
            for (int v = 0; v < N; ++v) {
                A.entry[v % nent] |= 1ULL << v;
                B.entry[(v * 7 + 3) % nent] |= 1ULL << v;
            }
            auto qf = [&](u64 x) { return eval_linpf_f2(A, x) ^ eval_linpf_f2(B, x); };
            vector<u64> forms = A.entry;
            forms.insert(forms.end(), B.entry.begin(), B.entry.end());
            vector<u64> ker;
            f2_rank_and_kernel(forms, N, ker);
            if ((int)ker.size() >= d + 1) {
                vector<u64> basis(ker.begin(), ker.begin() + d + 1);
                if (subspace_in_zero_f2(d + 1, basis, qf)) ++obstructions;
            }
        }
        char note[128];
        std::snprintf(note, sizeof(note), "coupled_trials=%d kernel_obstructions=%d", trials,
                      obstructions);
        report("sum2_pf_d5", 5, 54, "NO_CAPTURE", 1, note);
    }
    return 0;
}

static LinPfF3 random_linpf_f3(int N, int n, Rng &rng) {
    LinPfF3 P;
    P.N = N;
    P.n = n;
    P.nent = 0;
    for (int i = 0; i < n; ++i)
        for (int j = i + 1; j < n; ++j) {
            P.cst_upper_i[P.nent] = i;
            P.cst_upper_j[P.nent] = j;
            P.cst_val[P.nent] = 0;
            vector<uint8_t> c(N, 0);
            for (int v = 0; v < N; ++v)
                if (rng.below(100) < 40) c[v] = (uint8_t)(1 + rng.below(2));
            if (std::all_of(c.begin(), c.end(), [](uint8_t z) { return z == 0; }))
                c[rng.below(N)] = 1;
            P.coeff.push_back(std::move(c));
            ++P.nent;
        }
    P.pf0 = eval_linpf_f3(P, 0);
    return P;
}

static int cmd_reverse() {
    init_matchings();
    Rng rng(5005);
    // F = Pfaffian over F3, search degree-d q over F2 that equals 1 on Z(F)\{0}.
    auto attempt = [&](int d, int N, int mat, int trials, bool full_cube) {
        int hits = 0, inconsistent = 0, scanned = 0;
        for (int t = 0; t < trials; ++t) {
            LinPfF3 F = random_linpf_f3(N, mat, rng);
            if (F.pf0 != 0) {
                // force constants 0 already; pf0 should be 0
            }
            if (eval_linpf_f3(F, 0) != 0) continue;
            if (!full_cube) continue;
            F2Solver S;
            S.init(N, d);
            bool cons = true;
            u64 M = 1ULL << N;
            // CEGAR: add zeros of F
            vector<uint8_t> qcoeff;
            for (int iter = 0; iter < 12 && cons; ++iter) {
                int added = 0;
                for (u64 x = 1; x < M; ++x) {
                    if (eval_linpf_f3(F, x) == 0) {
                        // will verify later; add a batch of equations
                        if (!S.add_eq((u32)x, 1)) {
                            cons = false;
                            break;
                        }
                        ++added;
                        if (added >= 64 && iter == 0) {
                            // continue adding all on first pass if N small
                        }
                    }
                    if (N >= 20 && added >= 400 && iter == 0) break;
                }
                if (!cons) break;
                S.extract(qcoeff);
                // verify
                bool good = true;
                u64 miss = 0;
                for (u64 x = 1; x < M; ++x) {
                    if (eval_linpf_f3(F, x) == 0 && S.eval_q((u32)x, qcoeff) == 0) {
                        good = false;
                        miss = x;
                        break;
                    }
                }
                if (good) {
                    // degree is <=d by construction; confirm q(0)=0
                    auto qf = [&](u64 x) { return S.eval_q((u32)x, qcoeff); };
                    auto ff = [&](u64 x) { return eval_linpf_f3(F, x); };
                    auto R = scan_pair(N, qf, ff);
                    if (R.bad == 0 && !R.q0 && !R.f0) {
                        char note[128];
                        std::snprintf(note, sizeof(note), "trial=%d reverse F3-Pf / F2 interpolant", t);
                        report("rev_pf_f3", d, N, N >= 28 && d == 3 ? "CAPTURE" : "SMALL_WITNESS", 0,
                               note);
                        if (N >= 28 && d == 3) ++g_captures;
                        ++hits;
                    }
                    break;
                } else {
                    if (!S.add_eq((u32)miss, 1)) {
                        cons = false;
                        break;
                    }
                }
            }
            ++scanned;
            if (!cons) ++inconsistent;
        }
        char note[160];
        std::snprintf(note, sizeof(note), "trials=%d scanned=%d hits=%d inconsistent=%d", trials,
                      scanned, hits, inconsistent);
        report("rev_pf_f3", d, N, hits && N >= ((d == 3) ? 28 : (d == 4) ? 37 : 54) ? "CAPTURE"
                                                                               : "NO_CAPTURE",
               0, note);
        return hits;
    };

    attempt(3, 12, 6, 8, true);
    attempt(3, 16, 6, 6, true);
    attempt(3, 20, 6, 4, true);
    // N=28 reverse: F3 pfaffian scan is slower; fewer trials
    attempt(3, 28, 6, 2, true);
    attempt(4, 16, 8, 4, true);
    attempt(2, 10, 4, 6, true);
    return 0;
}

static int cmd_scale() {
    init_matchings();
    // For growing N, single Pfaffian of size 2d has origin-separating partner only if
    // N <= rank + d <= d(2d-1)+d = 2d^2. Record the ratio N/d^2 along the largest N
    // where a symmetric partner exists for a coordinate Pfaffian (one variable per entry).
    Rng rng(6006);
    for (int d = 2; d <= 5; ++d) {
        int n = 2 * d;
        int nent = n * (n - 1) / 2;
        int bestN = 0;
        for (int N = nent; N >= d + 1; --N) {
            // coordinate placement: first nent variables each control one entry; extra none
            if (N > nent) continue;
            LinPfF2 P;
            P.N = N;
            P.n = n;
            P.entry.assign(nent, 0);
            for (int e = 0; e < N; ++e) P.entry[e] = 1ULL << e;
            auto qf = [&](u64 x) { return eval_linpf_f2(P, x); };
            if (N <= 20) {
                u64 best = 0;
                // only symmetric partners, cheap on weights? q is NOT symmetric in general
                bool hit = false;
                if (N <= 16) {
                    hit = try_partners(N, d, qf, "coord_pf_scale", best);
                }
                if (hit) {
                    bestN = N;
                    break;
                }
            }
        }
        char note[160];
        std::snprintf(note, sizeof(note),
                      "best_symmetric_partner_N=%d cap_rank_plus_d=%d ratio_N_over_d2=%.3f", bestN,
                      nent + d, bestN ? (double)bestN / (d * d) : 0.0);
        int cap = d * (2 * d - 1) + d;
        std::snprintf(note, sizeof(note),
                      "linear_pfaffian_rank_cap_N<=%d standing_ceiling_gap recorded; symmetric_probe_N=%d",
                      cap, bestN);
        report("coord_pf_scale", d, cap, "RANK_CAP", 0, note);
    }
    (void)rng;
    return 0;
}

template <class QF>
static bool cegar_partner(int N, int d, QF qf, int mode, Rng &rng, u64 &bad_out) {
    // mode 1: F=1 on zeros; mode 2: F=2; mode 3: random nonzero targets
    F3Solver S;
    S.init(N, d);
    vector<uint8_t> target(1u << std::min(N, 28), 0);
    auto tgt = [&](u32 x) -> uint8_t {
        if (mode == 1) return 1;
        if (mode == 2) return 2;
        if (!target[x]) target[x] = (uint8_t)(1 + rng.below(2));
        return target[x];
    };
    // seed with low-weight zeros
    u32 M = 1u << N;
    int seeded = 0;
    for (u32 x = 1; x < M && seeded < 32; ++x) {
        if (qf(x) == 0) {
            if (!S.add_eq(x, tgt(x))) return false;
            ++seeded;
        }
    }
    int max_iter = (N >= 28) ? 8 : 16;
    for (int iter = 0; iter < max_iter; ++iter) {
        vector<uint8_t> coeff;
        S.extract(coeff);
        vector<uint8_t> ftab(M, 0);
        for (int c = 0; c < S.cols; ++c) ftab[S.mons[c]] = coeff[c];
        for (int i = 0; i < N; ++i) {
            u32 bit = 1u << i;
            for (u32 x = 0; x < M; ++x)
                if (x & bit) ftab[x] = (uint8_t)mod3(ftab[x] + ftab[x ^ bit]);
        }
        auto ff = [&](u64 x) { return (int)ftab[(u32)x]; };
        u64 bad = 0, first = 0;
#pragma omp parallel
        {
            u64 bloc = 0, floc = 0;
#pragma omp for schedule(static)
            for (u32 x = 1; x < M; ++x) {
                if (qf(x) == 0 && ff(x) == 0) {
                    ++bloc;
                    if (!floc || x < floc) floc = x;
                }
            }
#pragma omp atomic
            bad += bloc;
#pragma omp critical
            {
                if (floc && (!first || floc < first)) first = floc;
            }
        }
        bad_out = bad;
        if (bad == 0) return ff(0) == 0 && qf(0) == 0;
        // add a batch of current bad points
        int added = 0;
        for (u32 x = (u32)first; x < M && added < 64; ++x) {
            if (qf(x) == 0 && ff(x) == 0) {
                if (!S.add_eq(x, tgt(x))) return false;
                ++added;
            }
        }
    }
    return false;
}

static int cmd_cegar() {
    init_matchings();
    Rng rng(8008);
    // Exact non-symmetric partner search on modest cubes, then N=28 CEGAR.
    for (int N = 10; N <= 18; ++N) {
        int d = 3;
        LinPfF2 A = random_linpf_f2(N, 6, rng, true);
        LinPfF2 B = random_linpf_f2(N, 6, rng, true);
        for (int v = 0; v < N; ++v) {
            A.entry[v % 15] |= 1ULL << v;
            B.entry[(3 * v) % 15] |= 1ULL << v;
        }
        auto qf = [&](u64 x) { return eval_linpf_f2(A, x) ^ eval_linpf_f2(B, x); };
        bool hit = false;
        u64 bad = 0;
        for (int mode = 1; mode <= 3 && !hit; ++mode) {
            Rng rr(100 + N * 10 + mode);
            hit = cegar_partner(N, d, qf, mode, rr, bad);
        }
        char note[128];
        std::snprintf(note, sizeof(note), "cegar_hit=%d last_bad=%llu", (int)hit,
                      (unsigned long long)bad);
        report("cegar_sum2_pf", d, N, hit ? "SMALL_WITNESS" : "NO_CAPTURE", bad, note);
    }
    {
        int N = 28, d = 3;
        u64 best = ~0ULL;
        for (int t = 0; t < 1; ++t) {
            LinPfF2 A = random_linpf_f2(N, 6, rng, true);
            LinPfF2 B = random_linpf_f2(N, 6, rng, true);
            for (int v = 0; v < N; ++v) {
                A.entry[v % 15] |= 1ULL << v;
                B.entry[(3 * v) % 15] |= 1ULL << v;
            }
            auto qf = [&](u64 x) { return eval_linpf_f2(A, x) ^ eval_linpf_f2(B, x); };
            u64 bad = 0;
            bool hit = false;
            for (int mode = 1; mode <= 2 && !hit; ++mode) {
                Rng rr(200 + t * 10 + mode);
                hit = cegar_partner(N, d, qf, mode, rr, bad);
            }
            if (bad < best) best = bad;
            if (hit) {
                report("cegar_sum2_pf", d, N, "CAPTURE", 0, "CEGAR partner");
                ++g_captures;
                return 0;
            }
        }
        char note[128];
        std::snprintf(note, sizeof(note), "best_bad=%llu trials=1", (unsigned long long)best);
        report("cegar_sum2_pf", 3, 28, "NO_CAPTURE", best, note);
    }
    // F3 permanent / determinant partners for a Pfaffian q at N=28
    {
        int N = 28, d = 3;
        LinPfF2 A = random_linpf_f2(N, 6, rng, true);
        for (int v = 0; v < N; ++v) A.entry[v % 15] |= 1ULL << v;
        auto qf = [&](u64 x) { return eval_linpf_f2(A, x); };
        u64 best = ~0ULL;
        for (int t = 0; t < 4; ++t) {
            // 3x3 matrix with F3-linear entries, F = perm or det
            vector<vector<uint8_t>> coeff(9, vector<uint8_t>(N));
            for (int e = 0; e < 9; ++e)
                for (int v = 0; v < N; ++v) coeff[e][v] = (uint8_t)rng.f3();
            auto evalF = [&](u64 x, bool use_perm) {
                int Mtx[9];
                for (int e = 0; e < 9; ++e) {
                    int s = 0;
                    for (int v = 0; v < N; ++v)
                        if ((x >> v) & 1ULL) s += coeff[e][v];
                    Mtx[e] = mod3(s);
                }
                return use_perm ? perm_f3(Mtx, 3) : det_f3(Mtx, 3);
            };
            for (int use_perm = 0; use_perm <= 1; ++use_perm) {
                if (evalF(0, use_perm) != 0) continue;
                u64 bad = 0;
                const u64 M = 1ULL << N;
#pragma omp parallel for reduction(+ : bad) schedule(static)
                for (u64 x = 1; x < M; ++x) {
                    if (qf(x) == 0 && evalF(x, use_perm) == 0) ++bad;
                }
                if (bad < best) best = bad;
                if (bad == 0 && qf(0) == 0) {
                    report("pf_q_perm_det_F", d, N, "CAPTURE", 0, use_perm ? "permanent" : "det");
                    ++g_captures;
                    return 0;
                }
            }
        }
        char note[128];
        std::snprintf(note, sizeof(note), "best_bad=%llu", (unsigned long long)best);
        report("pf_q_perm_det_F", 3, 28, "NO_CAPTURE", best == ~0ULL ? 1 : best, note);
    }
    return 0;
}

static int cmd_nonlinear() {
    init_matchings();
    Rng rng(7007);
    // d=3: q = L * Pf_4x4, L linear, Pf quadratic. Degree <=3.
    // Also q = Pf_6 with some entries quadratic is skipped if degree rises.
    for (int N = 10; N <= 18; ++N) {
        int d = 3;
        // 4x4 pf on variables 0..min(N,6)- wait 4x4 has 6 entries. Use vars 1.. 
        LinPfF2 P = random_linpf_f2(N, 4, rng, true);
        u64 Lmask = 0;
        for (int v = 0; v < N; ++v)
            if (rng.bit()) Lmask |= 1ULL << v;
        if (!Lmask) Lmask = 1;
        auto qf = [&](u64 x) {
            int lin = parity(Lmask & x);
            return lin & eval_linpf_f2(P, x);
        };
        if (N <= 16) {
            vector<uint8_t> tab(1u << N);
            for (u32 x = 0; x < (1u << N); ++x) tab[x] = (uint8_t)qf(x);
            int deg = anf_degree_f2(tab, N);
            u64 bad = 1;
            bool hit = try_partners(N, d, qf, "lin_times_pf4", bad);
            if (!hit && N <= 12 && deg <= d) {
                F3Solver S;
                S.init(N, d);
                bool ok = true;
                for (u32 x = 1; x < (1u << N); ++x)
                    if (tab[x] == 0 && !S.add_eq(x, 1)) {
                        ok = false;
                        break;
                    }
                if (ok) {
                    vector<uint8_t> coeff;
                    S.extract(coeff);
                    auto ff = [&](u64 x) { return S.eval_f((u32)x, coeff); };
                    bad = scan_pair(N, qf, ff).bad;
                }
            }
            (void)deg;
            char note[128];
            std::snprintf(note, sizeof(note), "deg=%d bad=%llu", deg, (unsigned long long)bad);
            report("lin_times_pf4", d, N, bad == 0 ? "SMALL_WITNESS" : "NO_CAPTURE", bad, note);
        }
    }
    // target N=28
    {
        int N = 28, d = 3;
        u64 best_bad = ~0ULL;
        for (int t = 0; t < 6; ++t) {
            LinPfF2 P = random_linpf_f2(N, 4, rng, true);
            // make Pf depend on many vars
            for (int v = 0; v < N; ++v) P.entry[v % 6] |= 1ULL << v;
            u64 Lmask = ((1ULL << N) - 1); // total parity, or random
            if (t & 1) {
                Lmask = 0;
                for (int v = 0; v < N; ++v)
                    if (rng.bit()) Lmask |= 1ULL << v;
                if (!Lmask) Lmask = 1;
            }
            auto qf = [&](u64 x) { return parity(Lmask & x) & eval_linpf_f2(P, x); };
            u64 best = 0;
            if (try_partners(N, d, qf, "lin_times_pf4_n28", best)) return 0;
            if (best < best_bad) best_bad = best;
        }
        char note[128];
        std::snprintf(note, sizeof(note), "best_bad=%llu", (unsigned long long)best_bad);
        report("lin_times_pf4_n28", 3, 28, "NO_CAPTURE", best_bad, note);
    }
    return 0;
}

int main(int argc, char **argv) {
    if (argc < 2) {
        std::fprintf(stderr, "usage: search <selftest|seeds|rankcap|coupled|d4d5|reverse|scale|nonlinear>\n");
        return 2;
    }
    init_matchings();
    std::string cmd = argv[1];
    if (cmd != "selftest") {
        g_tsv = std::fopen("artifacts/results.tsv", "a");
        if (g_tsv && std::ftell(g_tsv) == 0)
            std::fprintf(g_tsv, "family\td\tN\tstatus\tbad\tnote\n");
    }
    int rc = 2;
    if (cmd == "bench") {
        Rng rng(1);
        LinPfF2 A = random_linpf_f2(28, 6, rng, true);
        LinPfF2 B = random_linpf_f2(28, 6, rng, true);
        u64 z = 0;
        u64 M = 1ULL << 28;
#ifdef _OPENMP
        omp_set_num_threads(1);
#endif
        auto tb0 = std::chrono::steady_clock::now();
        for (u64 x = 0; x < M; ++x) z += (eval_linpf_f2(A, x) ^ eval_linpf_f2(B, x)) == 0;
        auto tb1 = std::chrono::steady_clock::now();
        std::printf("BENCH eval1_sec=%.3f zeros=%llu\n", std::chrono::duration<double>(tb1 - tb0).count(),
                    (unsigned long long)z);
#ifdef _OPENMP
        omp_set_num_threads(4);
#endif
        z = 0;
        tb0 = std::chrono::steady_clock::now();
#pragma omp parallel for reduction(+ : z)
        for (u64 x = 0; x < M; ++x) z += (eval_linpf_f2(A, x) ^ eval_linpf_f2(B, x)) == 0;
        tb1 = std::chrono::steady_clock::now();
        std::printf("BENCH eval4_sec=%.3f\n", std::chrono::duration<double>(tb1 - tb0).count());
        std::printf("BENCH zeros=%llu threads=%d\n", (unsigned long long)z,
#ifdef _OPENMP
                    omp_get_max_threads()
#else
                    1
#endif
        );
        uint8_t U[15];
        for (int i = 0; i < 15; ++i) U[i] = (uint8_t)(i & 1);
        u64 s = 0;
        for (u64 x = 0; x < M; ++x) s += pf_f2_upper(U, 6);
        std::printf("BENCH pfonly=%llu\n", (unsigned long long)s);
        rc = 0;
    } else if (cmd == "selftest") rc = cmd_selftest();
    else if (cmd == "seeds") rc = cmd_seeds();
    else if (cmd == "rankcap") rc = cmd_rankcap();
    else if (cmd == "coupled") rc = cmd_coupled();
    else if (cmd == "d4d5") rc = cmd_d4d5();
    else if (cmd == "reverse") rc = cmd_reverse();
    else if (cmd == "scale") rc = cmd_scale();
    else if (cmd == "nonlinear") rc = cmd_nonlinear();
    else if (cmd == "cegar") rc = cmd_cegar();
    if (g_tsv) std::fclose(g_tsv);
    if (g_captures) std::printf("CAPTURES %d\n", g_captures);
    else if (cmd != "selftest") std::printf("CAPTURES 0\n");
    return rc;
}
