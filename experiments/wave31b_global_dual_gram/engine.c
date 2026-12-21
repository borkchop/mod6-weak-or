/* Wave 31B: global F3 dual measures and origin degree on Z(q).
 * Exact arithmetic over F2/F3. No floating point in the dual certificates.
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define MAXN 16
#define MAXM (1 << MAXN)
#define MAXW 20

static int N, M;
static int pc[MAXM];
static int binom[MAXW + 1][MAXW + 1];

static int mod3(int x) {
    x %= 3;
    return x < 0 ? x + 3 : x;
}

static void init_binom(void) {
    for (int n = 0; n <= MAXW; n++) {
        binom[n][0] = 1;
        for (int k = 1; k <= n; k++)
            binom[n][k] = binom[n - 1][k - 1] + binom[n - 1][k];
    }
}

static int C(int n, int k) {
    if (k < 0 || k > n || n < 0 || n > MAXW) return 0;
    return binom[n][k];
}

static int dim_upto(int n, int k) {
    int s = 0;
    if (k > n) k = n;
    for (int j = 0; j <= k; j++) s += C(n, j);
    return s;
}

static void set_n(int n) {
    N = n;
    M = 1 << n;
    for (int x = 0; x < M; x++) pc[x] = __builtin_popcount((unsigned)x);
}

static int anf_degree(const uint8_t *c) {
    int d = 0;
    for (int m = 1; m < M; m++)
        if (c[m] && pc[m] > d) d = pc[m];
    return d;
}

static int eval2(const uint8_t *c, int x) {
    int v = 0;
    for (int m = 1; m < M; m++)
        if (c[m] && ((x & m) == m)) v ^= 1;
    return v;
}

/* Incremental span test: returns origin degree, or -2 if |Z| exceeds row_cap
 * and we refuse the exact computation. Also fills rank_at[K] if non-NULL.
 */
typedef struct {
    int od;
    int zc;
    int refused;
    int rank_2d; /* rank of monomials deg<=2d on Z, if computed */
} OdResult;

static int origin_degree_cap(const uint8_t *is_zero, int maxk, int row_cap,
                             int *rank_upto, int rank_upto_len) {
    int zcount = 0;
    for (int x = 0; x < M; x++) zcount += is_zero[x] ? 1 : 0;
    if (!is_zero[0] || zcount <= 0) return -1;
    if (zcount > row_cap) return -2;

    int *pts = (int *)malloc(sizeof(int) * (size_t)zcount);
    int np = 0;
    pts[np++] = 0;
    for (int x = 1; x < M; x++) if (is_zero[x]) pts[np++] = x;
    int rows = np;

    uint8_t *basis = (uint8_t *)calloc((size_t)rows * (size_t)rows, 1);
    int *pivrow = (int *)malloc(sizeof(int) * (size_t)rows);
    uint8_t *resid = (uint8_t *)calloc((size_t)rows, 1);
    resid[0] = 1;
    int rank = 0;
    uint8_t *col = (uint8_t *)malloc((size_t)rows);
    if (!basis || !pivrow || !resid || !col || !pts) {
        fprintf(stderr, "oom rows=%d\n", rows);
        exit(1);
    }

    int origin_deg = -1;
    if (rank_upto) {
        for (int i = 0; i < rank_upto_len; i++) rank_upto[i] = -1;
    }
    for (int K = 0; K <= maxk; K++) {
        for (int m = 0; m < M; m++) {
            if (K == 0) {
                if (m != 0) continue;
            } else if (pc[m] != K) {
                continue;
            }
            for (int i = 0; i < rows; i++) {
                int x = pts[i];
                col[i] = (m == 0 || ((x & m) == m)) ? 1 : 0;
            }
            for (int p = 0; p < rank; p++) {
                int pr = pivrow[p];
                uint8_t f = col[pr];
                if (!f) continue;
                for (int i = 0; i < rows; i++)
                    col[i] = (uint8_t)mod3(col[i] - f * basis[p * rows + i]);
            }
            int piv = -1;
            for (int i = 0; i < rows; i++) if (col[i]) { piv = i; break; }
            if (piv < 0) continue;
            uint8_t inv = col[piv] == 1 ? 1 : 2;
            for (int i = 0; i < rows; i++)
                col[i] = (uint8_t)mod3(col[i] * inv);
            for (int p = 0; p < rank; p++) {
                uint8_t f = basis[p * rows + piv];
                if (!f) continue;
                for (int i = 0; i < rows; i++)
                    basis[p * rows + i] = (uint8_t)mod3(basis[p * rows + i] - f * col[i]);
            }
            uint8_t fr = resid[piv];
            if (fr) {
                for (int i = 0; i < rows; i++)
                    resid[i] = (uint8_t)mod3(resid[i] - fr * col[i]);
            }
            memcpy(basis + (size_t)rank * (size_t)rows, col, (size_t)rows);
            pivrow[rank] = piv;
            rank++;
            if (rank == rows) break;
        }
        if (rank_upto && K < rank_upto_len) rank_upto[K] = rank;
        int in_span = 1;
        for (int i = 0; i < rows; i++) if (resid[i]) { in_span = 0; break; }
        if (in_span && origin_deg < 0) origin_deg = K;
        /* Keep adding monomials after the separator appears so rank_upto
         * records the degree-2d rank. Stop only when the rows are saturated
         * or the requested degree is exhausted. */
        if (origin_deg >= 0 && (rank_upto == NULL || K + 1 >= rank_upto_len)) break;
        if (origin_deg >= 0 && rank_upto && K >= rank_upto_len - 1) break;
        if (rank == rows) {
            /* full row rank: remaining degrees cannot add constraints that
             * the ambient function space already realizes; origin degree is
             * the first K where delta entered the span, else at most the
             * degree that saturated the rows. If delta never entered, od
             * equals the saturation degree only if later monomials are
             * dependent — which they are once rank==rows. So if not in span
             * yet, it will never enter? NO: once rank==rows the column space
             * is ALL functions on Z, so delta IS in the span. */
            if (origin_deg < 0) {
                /* delta must be in the full function space */
                origin_deg = K;
            }
            break;
        }
    }
    if (origin_deg < 0) origin_deg = maxk + 1; /* exceeded maxk */
    if (rank_upto) {
        for (int K = 0; K < rank_upto_len; K++)
            if (rank_upto[K] < 0) rank_upto[K] = rank;
    }

    free(pts); free(basis); free(pivrow); free(resid); free(col);
    return origin_deg;
}

/* Extract a dual measure supported on Z, orthogonal to monomials of deg<=K,
 * with nonzero origin mass. Returns support size, or -1 on failure.
 * Writes pairs (x,w) into out_x/out_w.
 */
static int extract_dual(const uint8_t *is_zero, int K, int row_cap,
                        int *out_x, int *out_w, int out_cap) {
    int zcount = 0;
    for (int x = 0; x < M; x++) zcount += is_zero[x] ? 1 : 0;
    if (!is_zero[0] || zcount <= 0 || zcount > row_cap) return -1;

    int *pts = (int *)malloc(sizeof(int) * (size_t)zcount);
    int np = 0;
    pts[np++] = 0;
    for (int x = 1; x < M; x++) if (is_zero[x]) pts[np++] = x;
    int rows = np;
    int cols = dim_upto(N, K);
    if (cols > rows) {
        /* still possible that delta is outside the span */
    }

    /* Build evaluation matrix row-major: E[i*cols + j] */
    int *mons = (int *)malloc(sizeof(int) * (size_t)cols);
    int mc = 0;
    for (int m = 0; m < M; m++) if (pc[m] <= K) mons[mc++] = m;
    if (mc != cols) { free(pts); free(mons); return -1; }

    uint8_t *E = (uint8_t *)malloc((size_t)rows * (size_t)cols);
    if (!E) { fprintf(stderr, "oom dual\n"); exit(1); }
    for (int i = 0; i < rows; i++) {
        int x = pts[i];
        for (int j = 0; j < cols; j++) {
            int m = mons[j];
            E[i * cols + j] = (m == 0 || ((x & m) == m)) ? 1 : 0;
        }
    }

    /* Row-reduce E, tracking combinations of original rows.
     * R[i*cols + j], T[i*rows + t] so that row i of R equals T[i] * E.
     */
    uint8_t *R = (uint8_t *)malloc((size_t)rows * (size_t)cols);
    uint8_t *T = (uint8_t *)calloc((size_t)rows * (size_t)rows, 1);
    memcpy(R, E, (size_t)rows * (size_t)cols);
    for (int i = 0; i < rows; i++) T[i * rows + i] = 1;

    int rank = 0;
    int *where = (int *)malloc(sizeof(int) * (size_t)cols);
    for (int j = 0; j < cols; j++) where[j] = -1;
    for (int j = 0; j < cols && rank < rows; j++) {
        int piv = -1;
        for (int i = rank; i < rows; i++) if (R[i * cols + j]) { piv = i; break; }
        if (piv < 0) continue;
        if (piv != rank) {
            for (int t = 0; t < cols; t++) {
                uint8_t tmp = R[piv * cols + t];
                R[piv * cols + t] = R[rank * cols + t];
                R[rank * cols + t] = tmp;
            }
            for (int t = 0; t < rows; t++) {
                uint8_t tmp = T[piv * rows + t];
                T[piv * rows + t] = T[rank * rows + t];
                T[rank * rows + t] = tmp;
            }
        }
        uint8_t inv = R[rank * cols + j] == 1 ? 1 : 2;
        for (int t = 0; t < cols; t++)
            R[rank * cols + t] = (uint8_t)mod3(R[rank * cols + t] * inv);
        for (int t = 0; t < rows; t++)
            T[rank * rows + t] = (uint8_t)mod3(T[rank * rows + t] * inv);
        for (int i = 0; i < rows; i++) {
            if (i == rank) continue;
            uint8_t f = R[i * cols + j];
            if (!f) continue;
            for (int t = 0; t < cols; t++)
                R[i * cols + t] = (uint8_t)mod3(R[i * cols + t] - f * R[rank * cols + t]);
            for (int t = 0; t < rows; t++)
                T[i * rows + t] = (uint8_t)mod3(T[i * rows + t] - f * T[rank * rows + t]);
        }
        where[j] = rank;
        rank++;
    }

    /* Left-null vectors are combinations of T-rows from `rank` onward,
     * plus we need a combination with nonzero origin coordinate.
     * Search the reduced null rows first; if none hits origin, take a
     * linear combination. The origin coordinate of T-row i is T[i*rows+0]
     * because pts[0]=0 and T starts as identity.
     */
    int found = -1;
    uint8_t *mu = (uint8_t *)calloc((size_t)rows, 1);
    for (int i = rank; i < rows; i++) {
        if (T[i * rows + 0]) { found = i; break; }
    }
    if (found >= 0) {
        for (int t = 0; t < rows; t++) mu[t] = T[found * rows + t];
    } else {
        /* No single null row hits the origin. Try combinations of null rows
         * with the first `rank` rows? If delta is outside the column span,
         * some left-null vector pairs nontrivially with delta, i.e. has
         * nonzero origin mass. The nullspace is spanned by T-rows rank..rows-1.
         * If all of those have origin coordinate 0, then every null vector
         * vanishes at the origin, which means delta IS in the column span
         * (Fredholm over a field). So this branch means od <= K.
         */
        free(pts); free(mons); free(E); free(R); free(T); free(where); free(mu);
        return -1;
    }

    /* Normalize origin mass to 1. */
    uint8_t inv = mu[0] == 1 ? 1 : 2;
    int supp = 0;
    for (int i = 0; i < rows; i++) {
        mu[i] = (uint8_t)mod3(mu[i] * inv);
        if (mu[i]) {
            if (supp < out_cap) {
                out_x[supp] = pts[i];
                out_w[supp] = mu[i];
            }
            supp++;
        }
    }

    free(pts); free(mons); free(E); free(R); free(T); free(where); free(mu);
    return supp;
}

static void zeros_of(const uint8_t *c, uint8_t *z) {
    for (int x = 0; x < M; x++) z[x] = (uint8_t)(eval2(c, x) == 0);
}

static int zero_count(const uint8_t *z) {
    int s = 0;
    for (int x = 0; x < M; x++) s += z[x];
    return s;
}

/* Largest m such that some coordinate m-cube through the origin lies in Z.
 * Search is exact for m small via combinations; for larger m we sample
 * random coordinate sets and also test the leading coordinates.
 */
static int cube_in_zeros(const uint8_t *z, int maxm) {
    int best = 0;
    if (!z[0]) return 0;
    /* incremental: try to grow a coordinate set */
    /* exact enumeration of coordinate subsets up to a budget */
    int idx[MAXN];
    for (int m = 1; m <= maxm && m <= N; m++) {
        int found = 0;
        /* colex enumeration */
        for (int i = 0; i < m; i++) idx[i] = i;
        while (1) {
            int mask = 0;
            for (int i = 0; i < m; i++) mask |= 1 << idx[i];
            int ok = 1;
            for (int sub = mask; ; sub = (sub - 1) & mask) {
                if (!z[sub]) { ok = 0; break; }
                if (sub == 0) break;
            }
            if (ok) { found = 1; break; }
            /* next combination */
            int p = m - 1;
            while (p >= 0 && idx[p] == N - m + p) p--;
            if (p < 0) break;
            idx[p]++;
            for (int i = p + 1; i < m; i++) idx[i] = idx[i - 1] + 1;
        }
        if (!found) break;
        best = m;
        /* combination count guard */
        if (C(N, m + 1) > 200000) break;
    }
    return best;
}

/* Even-weight coordinate cube: bits in a coordinate set have even weight,
 * and every such point is a zero. Returns largest such dimension found
 * under the same combination budget. Origin degree lower bound floor(m/2)
 * is recorded by the caller; here we return m.
 */
static int even_cube_in_zeros(const uint8_t *z, int maxm) {
    int best = 0;
    int idx[MAXN];
    for (int m = 2; m <= maxm && m <= N; m++) {
        int found = 0;
        for (int i = 0; i < m; i++) idx[i] = i;
        while (1) {
            int mask = 0;
            for (int i = 0; i < m; i++) mask |= 1 << idx[i];
            int ok = 1;
            for (int sub = mask; ; sub = (sub - 1) & mask) {
                if ((__builtin_popcount((unsigned)sub) & 1) == 0 && !z[sub]) { ok = 0; break; }
                if (sub == 0) break;
            }
            if (ok) { found = 1; break; }
            int p = m - 1;
            while (p >= 0 && idx[p] == N - m + p) p--;
            if (p < 0) break;
            idx[p]++;
            for (int i = p + 1; i < m; i++) idx[i] = idx[i - 1] + 1;
        }
        if (!found) break;
        best = m;
        if (C(N, m + 1) > 80000) break;
    }
    return best;
}

/* Uniform measure on Z: check whether it annihilates every monomial of
 * degree 1..K over F3 and has total mass nonzero. Returns 1 if it is a dual.
 */
static int uniform_is_dual(const uint8_t *z, int K, int *mass_out) {
    int mass = 0;
    for (int x = 0; x < M; x++) if (z[x]) mass = mod3(mass + 1);
    if (mass_out) *mass_out = mass;
    if (mass == 0) return 0;
    for (int m = 1; m < M; m++) {
        if (pc[m] > K) continue;
        int s = 0;
        for (int x = 0; x < M; x++)
            if (z[x] && ((x & m) == m)) s++;
        if (mod3(s) != 0) return 0;
    }
    return 1;
}

/* Character-twisted uniform measure mu(x)=A(x)*(-1)^{a·x} lifted to F3
 * (even -> 1, odd -> 2). Returns 1 if some character of weight <= maxw
 * yields a dual through degree K. Records the witness character in *wit.
 */
static int twisted_uniform_dual(const uint8_t *z, int K, int maxw, int *wit) {
    for (int a = 0; a < M; a++) {
        if (pc[a] > maxw) continue;
        int mass = 0;
        for (int x = 0; x < M; x++) if (z[x]) {
            int sgn = (__builtin_parity((unsigned)(a & x))) ? 2 : 1;
            mass = mod3(mass + sgn);
        }
        if (mass == 0) continue;
        int ok = 1;
        for (int m = 1; m < M && ok; m++) {
            if (pc[m] > K) continue;
            int s = 0;
            for (int x = 0; x < M; x++) if (z[x] && ((x & m) == m)) {
                int sgn = __builtin_parity((unsigned)(a & x)) ? 2 : 1;
                s = mod3(s + sgn);
            }
            if (s != 0) ok = 0;
        }
        if (ok) { if (wit) *wit = a; return 1; }
    }
    return 0;
}

static uint64_t rng_state = 0x9e3779b97f4a7c15ULL;
static uint32_t rnd(void) {
    rng_state ^= rng_state << 7;
    rng_state ^= rng_state >> 9;
    return (uint32_t)rng_state;
}

static void fill_random(uint8_t *c, int d, uint32_t seed) {
    rng_state = 0x9e3779b97f4a7c15ULL ^ ((uint64_t)seed * 0xbf58476d1ce4e5b9ULL) ^ (uint64_t)N;
    memset(c, 0, (size_t)M);
    for (int m = 1; m < M; m++)
        if (pc[m] <= d) c[m] = (uint8_t)(rnd() & 1u);
    /* q(0)=0 automatically */
}

static void fill_sym(uint8_t *c, int d, const int *use) {
    memset(c, 0, (size_t)M);
    for (int m = 1; m < M; m++) {
        int k = pc[m];
        if (k >= 1 && k <= d && use[k]) c[m] = 1;
    }
}

/* q = 1 + prod_{i<d} (1+x_i), but q(0)=1+1=0. Zero set is the coordinate
 * flat x_0=...=x_{d-1}=0, a cube of dimension N-d.
 */
static void fill_flat(uint8_t *c, int d) {
    memset(c, 0, (size_t)M);
    /* expand prod (1+x_i) = sum of all submasks of the first d bits, then add 1,
     * and drop the constant so q(0)=0. The non-constant part equals
     * 1 + prod, whose ANF is all nonempty submasks of [d]. */
    int lim = 1 << d;
    if (d > N) lim = 1 << N;
    for (int m = 1; m < lim; m++) c[m] = 1;
}

/* AND of d bits: huge zero set. */
static void fill_and(uint8_t *c, int d) {
    memset(c, 0, (size_t)M);
    int m = (1 << d) - 1;
    if (d <= N) c[m] = 1;
}

/* Two-block d=2 witness polynomial: OR of two parities is NOT degree 2.
 * The quadratic two-block witness from the repo is
 * q = parity on block A XOR? The verifier uses q = par_a | par_b, degree?
 * par_a | par_b = par_a + par_b + par_a*par_b over F2, and par_a*par_b has
 * degree 2 only if... parity is degree 1, product of two parities is degree 2.
 * Yes deg 2. Coefficients: linear on all bits, plus cross terms between blocks.
 */
static void fill_two_block_or(uint8_t *c, int a, int b) {
    memset(c, 0, (size_t)M);
    for (int i = 0; i < a; i++) c[1 << i] = 1;
    for (int j = 0; j < b; j++) c[1 << (a + j)] = 1;
    for (int i = 0; i < a; i++)
        for (int j = 0; j < b; j++)
            c[(1 << i) | (1 << (a + j))] = 1;
}

/* Disjoint monomial sum: x0 x1 ... plus next blocks. Degree d. */
static void fill_disjoint(uint8_t *c, int d) {
    memset(c, 0, (size_t)M);
    for (int base = 0; base + d <= N; base += d) {
        int m = 0;
        for (int i = 0; i < d; i++) m |= 1 << (base + i);
        c[m] = 1;
    }
}

static void fill_rm_min(uint8_t *c, int d) {
    /* minimum-weight style: product of d independent linear forms.
     * Use coordinate product, same as AND. Separate name for the scan. */
    fill_and(c, d);
}

static int weight_of_block(int x, int start, int len) {
    int w = 0;
    for (int i = 0; i < len; i++) w += (x >> (start + i)) & 1;
    return w;
}

/* Symmetric separator upper bound: least K such that a symmetric F3
 * polynomial of degree <=K (span of elementary symmetric e_0..e_K, evaluated
 * via binomials mod 3) separates 0 from the nonzero weights present in Z.
 * Returns -1 if even degree N fails, else the degree. This is an UPPER
 * bound on unrestricted origin degree only when a symmetric separator
 * exists; unrestricted od may be smaller. So this number is >= od, hence
 * an upper bound on od. If it is <= 2d, then od <= 2d.
 */
static int symmetric_sep_upper(const uint8_t *z, int maxk) {
    /* weights present among zeros, excluding 0 */
    uint8_t present[MAXN + 1];
    memset(present, 0, sizeof present);
    for (int x = 1; x < M; x++) if (z[x]) present[pc[x]] = 1;

    for (int K = 0; K <= maxk && K <= N; K++) {
        /* unknowns c_0..c_K. Equation at weight w: sum_{j=0}^K c_j * C(w,j) ≡ target
         * target(0)=1, target(w)=0 if present[w].
         * Solve over F3 by incremental elimination, K+1 small.
         */
        int dim = K + 1;
        uint8_t A[24][25];
        int rows = 0;
        /* weight 0 */
        for (int j = 0; j < dim; j++) A[rows][j] = (uint8_t)(C(0, j) % 3);
        A[rows][dim] = 1;
        rows++;
        for (int w = 1; w <= N; w++) if (present[w]) {
            for (int j = 0; j < dim; j++) A[rows][j] = (uint8_t)(C(w, j) % 3);
            A[rows][dim] = 0;
            rows++;
            if (rows >= 24) break;
        }
        /* Gaussian */
        int rank = 0;
        int colp[24];
        uint8_t Mtx[24][25];
        memcpy(Mtx, A, sizeof Mtx);
        int used_rows = rows;
        for (int col = 0; col < dim && rank < used_rows; col++) {
            int piv = -1;
            for (int i = rank; i < used_rows; i++) if (Mtx[i][col]) { piv = i; break; }
            if (piv < 0) continue;
            if (piv != rank) {
                for (int t = col; t <= dim; t++) {
                    uint8_t tmp = Mtx[piv][t];
                    Mtx[piv][t] = Mtx[rank][t];
                    Mtx[rank][t] = tmp;
                }
            }
            uint8_t inv = Mtx[rank][col] == 1 ? 1 : 2;
            for (int t = col; t <= dim; t++)
                Mtx[rank][t] = (uint8_t)mod3(Mtx[rank][t] * inv);
            for (int i = 0; i < used_rows; i++) {
                if (i == rank) continue;
                uint8_t f = Mtx[i][col];
                if (!f) continue;
                for (int t = col; t <= dim; t++)
                    Mtx[i][t] = (uint8_t)mod3(Mtx[i][t] - f * Mtx[rank][t]);
            }
            colp[rank++] = col;
        }
        int consistent = 1;
        for (int i = rank; i < used_rows; i++) if (Mtx[i][dim]) consistent = 0;
        if (consistent) return K;
    }
    return maxk + 1;
}

static void emit_family(const char *name, int d, const uint8_t *c, int row_cap, int do_local) {
    uint8_t *z = (uint8_t *)malloc((size_t)M);
    zeros_of(c, z);
    int zc = zero_count(z);
    int deg = anf_degree(c);
    int ranks[12];
    int want = 2 * d;
    if (want > 10) want = 10;
    int maxk = N;
    if (maxk < want) maxk = want;
    if (maxk > 11) maxk = 11;
    int od = origin_degree_cap(z, maxk, row_cap, ranks, want + 1);
    int cube = 0, even = 0;
    if (do_local && N <= 14) {
        cube = cube_in_zeros(z, N < 8 ? N : 8);
        even = even_cube_in_zeros(z, N < 10 ? N : 10);
    }
    int mass = 0;
    int uni = 0;
    int tw = 0, wit = -1;
    int Kdual = (od > 0 && od < 100) ? od - 1 : 2 * d;
    if (od >= 0 && zc <= row_cap && N <= 12) {
        uni = uniform_is_dual(z, Kdual > 6 ? 6 : Kdual, &mass);
        if (N <= 8) tw = twisted_uniform_dual(z, Kdual > 4 ? 4 : Kdual, 2, &wit);
    } else {
        uniform_is_dual(z, 0, &mass);
    }
    int symu = -1;
    if (deg >= 0) {
        /* symmetric upper bound is meaningful for every q: a symmetric
         * separator of the weight-projection of Z is not necessarily a
         * separator of Z unless Z is a union of full weight layers.
         * Record it only as a diagnostic for symmetric families.
         */
        symu = symmetric_sep_upper(z, N);
    }
    int r2d = -1;
    if (od >= 0 && 2 * d < 12) r2d = ranks[2 * d];
    printf("FAM\t%s\tN=%d\td=%d\tdeg=%d\tzc=%d\tod=%d\tcube=%d\teven=%d\t"
           "rank2d=%d\tuni_mass=%d\tuni_dual=%d\ttwist=%d\twit=%d\tsymu=%d\n",
           name, N, d, deg, zc, od, cube, even, r2d, mass, uni, tw, wit, symu);
    free(z);
}

static int g_row_cap = 9000;

static void scan_one_n(int n, int d) {
    set_n(n);
    uint8_t *c = (uint8_t *)calloc((size_t)M, 1);
    int use[MAXN + 1];

    memset(use, 0, sizeof use);
    use[d] = 1;
    fill_sym(c, d, use);
    emit_family("sym_ed", d, c, g_row_cap, 1);

    memset(use, 0, sizeof use);
    for (int k = 1; k <= d; k++) use[k] = 1;
    fill_sym(c, d, use);
    emit_family("sym_sum_e", d, c, g_row_cap, 1);

    memset(use, 0, sizeof use);
    use[1] = 1; use[d] = 1;
    fill_sym(c, d, use);
    emit_family("sym_e1_ed", d, c, g_row_cap, 1);

    fill_flat(c, d);
    emit_family("rm_flat", d, c, g_row_cap, 1);

    fill_and(c, d);
    emit_family("rm_and", d, c, g_row_cap, 1);

    fill_disjoint(c, d);
    emit_family("disjoint", d, c, g_row_cap, 1);

    if (d == 2 && n >= 4 && (n % 2 == 0)) {
        fill_two_block_or(c, n / 2, n / 2);
        emit_family("two_block_or", d, c, g_row_cap, 1);
    }
    if (d == 2 && n == 10) {
        fill_two_block_or(c, 5, 5);
        emit_family("two_block_or_5_5", d, c, g_row_cap, 1);
    }

    int samples = (n <= 10) ? 6 : (n <= 12 ? 3 : 1);
    for (int s = 0; s < samples; s++) {
        fill_random(c, d, 1000u * (uint32_t)d + 17u * (uint32_t)s + (uint32_t)n);
        char name[32];
        snprintf(name, sizeof name, "rand_%d", s);
        emit_family(name, d, c, g_row_cap, n <= 12);
    }
    free(c);
}

/* Local search minimizing origin degree. Prints the best polynomial ANF
 * support masks. Caps evaluations.
 */
static void minimize_od(int n, int d, int iters, int row_cap) {
    set_n(n);
    uint8_t *c = (uint8_t *)calloc((size_t)M, 1);
    uint8_t *bestc = (uint8_t *)calloc((size_t)M, 1);
    uint8_t *z = (uint8_t *)malloc((size_t)M);
    int use[MAXN + 1];
    memset(use, 0, sizeof use);
    for (int k = 1; k <= d; k++) use[k] = 1;
    fill_sym(c, d, use);
    memcpy(bestc, c, (size_t)M);
    zeros_of(c, z);
    int best = origin_degree_cap(z, n < 9 ? n : 9, row_cap, NULL, 0);
    if (best < 0) best = 99;
    int best_zc = zero_count(z);

    /* also seed with two-block and disjoint */
    uint8_t *seeds_done_placeholder = NULL;
    (void)seeds_done_placeholder;
    if (d == 2) {
        fill_two_block_or(c, n / 2, n - n / 2);
        zeros_of(c, z);
        int od = origin_degree_cap(z, n < 9 ? n : 9, row_cap, NULL, 0);
        if (od >= 0 && od < best) {
            best = od; best_zc = zero_count(z); memcpy(bestc, c, (size_t)M);
        }
    }
    fill_disjoint(c, d);
    zeros_of(c, z);
    {
        int od = origin_degree_cap(z, n < 9 ? n : 9, row_cap, NULL, 0);
        if (od >= 0 && od < best) {
            best = od; best_zc = zero_count(z); memcpy(bestc, c, (size_t)M);
        }
    }

    rng_state = 1234567u + (uint32_t)n * 91u + (uint32_t)d;
    memcpy(c, bestc, (size_t)M);
    int evals = 0;
    for (int it = 0; it < iters; it++) {
        /* flip a random degree<=d monomial */
        int m;
        do { m = 1 + (int)(rnd() % (uint32_t)(M - 1)); } while (pc[m] > d);
        c[m] ^= 1;
        zeros_of(c, z);
        int od = origin_degree_cap(z, n < 9 ? n : 9, row_cap, NULL, 0);
        evals++;
        if (od >= 0 && (od < best || (od == best && zero_count(z) < best_zc))) {
            best = od;
            best_zc = zero_count(z);
            memcpy(bestc, c, (size_t)M);
        } else {
            c[m] ^= 1; /* reject */
            /* occasional random restart from best with a kick */
            if ((it % 17) == 16) {
                memcpy(c, bestc, (size_t)M);
                int kicks = 1 + (int)(rnd() % 3u);
                for (int k = 0; k < kicks; k++) {
                    int mm;
                    do { mm = 1 + (int)(rnd() % (uint32_t)(M - 1)); } while (pc[mm] > d);
                    c[mm] ^= 1;
                }
            }
        }
    }
    printf("MINOD\tN=%d\td=%d\tbest_od=%d\tzc=%d\tevals=%d\t2d=%d\tle_2d=%d\n",
           n, d, best, best_zc, evals, 2 * d, best <= 2 * d);
    /* print ANF */
    printf("MINANF\tN=%d\td=%d", n, d);
    for (int m = 1; m < M; m++) if (bestc[m]) printf("\t%x", m);
    printf("\n");
    free(c); free(bestc); free(z);
}

static void dump_dual(int n, int d, const char *family, int K) {
    set_n(n);
    uint8_t *c = (uint8_t *)calloc((size_t)M, 1);
    int use[MAXN + 1];
    memset(use, 0, sizeof use);
    if (!strcmp(family, "sym_sum_e")) {
        for (int k = 1; k <= d; k++) use[k] = 1;
        fill_sym(c, d, use);
    } else if (!strcmp(family, "rm_flat")) {
        fill_flat(c, d);
    } else if (!strcmp(family, "rand0")) {
        fill_random(c, d, 1000u * (uint32_t)d + (uint32_t)n);
    } else if (!strcmp(family, "two_block")) {
        fill_two_block_or(c, n / 2, n - n / 2);
    } else {
        fprintf(stderr, "unknown family\n");
        exit(2);
    }
    uint8_t *z = (uint8_t *)malloc((size_t)M);
    zeros_of(c, z);
    int zc = zero_count(z);
    int od = origin_degree_cap(z, N, g_row_cap, NULL, 0);
    int out_x[20000], out_w[20000];
    int supp = extract_dual(z, K, g_row_cap, out_x, out_w, 20000);
    printf("DUALMETA\tN=%d\td=%d\tfamily=%s\tK=%d\tod=%d\tzc=%d\tsupp=%d\n",
           n, d, family, K, od, zc, supp);
    if (supp > 0) {
        int limit = supp < 20000 ? supp : 20000;
        for (int i = 0; i < limit; i++)
            printf("DUAL\t%d\t%d\n", out_x[i], out_w[i]);
    }
    /* also print Z membership checksum */
    int chk = 0;
    for (int x = 0; x < M; x++) if (z[x]) chk = mod3(chk + (x + 1));
    printf("ZCHK\t%d\n", chk);
    free(c); free(z);
}

static int self_test(void) {
    int fails = 0;
    /* even cube origin degree floor(N/2) */
    for (int n = 2; n <= 8; n++) {
        set_n(n);
        uint8_t *z = (uint8_t *)calloc((size_t)M, 1);
        for (int x = 0; x < M; x++) if ((pc[x] & 1) == 0) z[x] = 1;
        int od = origin_degree_cap(z, n, 9000, NULL, 0);
        if (od != n / 2) {
            printf("SELFTEST_FAIL even N=%d got=%d expect=%d\n", n, od, n / 2);
            fails++;
        }
        free(z);
    }
    /* full cube origin degree N */
    for (int n = 1; n <= 6; n++) {
        set_n(n);
        uint8_t *z = (uint8_t *)malloc((size_t)M);
        memset(z, 1, (size_t)M);
        int od = origin_degree_cap(z, n, 9000, NULL, 0);
        if (od != n) {
            printf("SELFTEST_FAIL full N=%d got=%d\n", n, od);
            fails++;
        }
        free(z);
    }
    /* dual exists iff od > K, for even cube N=6, od=3 */
    {
        set_n(6);
        uint8_t *z = (uint8_t *)calloc((size_t)M, 1);
        for (int x = 0; x < M; x++) if ((pc[x] & 1) == 0) z[x] = 1;
        int xs[256], ws[256];
        int s2 = extract_dual(z, 2, 9000, xs, ws, 256);
        int s3 = extract_dual(z, 3, 9000, xs, ws, 256);
        if (s2 <= 0) { printf("SELFTEST_FAIL dual K=2 missing\n"); fails++; }
        if (s3 > 0) { printf("SELFTEST_FAIL dual K=3 should not exist\n"); fails++; }
        /* verify moments of the K=2 dual */
        if (s2 > 0) {
            int origin = 0;
            for (int i = 0; i < s2; i++) if (xs[i] == 0) origin = ws[i];
            if (!origin) { printf("SELFTEST_FAIL dual origin\n"); fails++; }
            for (int m = 0; m < M; m++) if (pc[m] <= 2) {
                int mom = 0;
                for (int i = 0; i < s2; i++)
                    if (m == 0 || ((xs[i] & m) == m)) mom = mod3(mom + ws[i]);
                if (mom != 0) { printf("SELFTEST_FAIL moment m=%d\n", m); fails++; break; }
            }
        }
        free(z);
    }
    /* flat codim d=2 on N=6: Z is a 4-cube, od=4 */
    {
        set_n(6);
        uint8_t *c = (uint8_t *)calloc((size_t)M, 1);
        fill_flat(c, 2);
        uint8_t *z = (uint8_t *)malloc((size_t)M);
        zeros_of(c, z);
        int zc = zero_count(z);
        int od = origin_degree_cap(z, 6, 9000, NULL, 0);
        if (zc != 16 || od != 4) {
            printf("SELFTEST_FAIL flat zc=%d od=%d\n", zc, od);
            fails++;
        }
        free(c); free(z);
    }
    if (!fails) printf("SELFTEST_OK\n");
    else printf("SELFTEST_FAILS %d\n", fails);
    return fails ? 1 : 0;
}

int main(int argc, char **argv) {
    init_binom();
    if (argc < 2) {
        fprintf(stderr, "usage: engine self-test|scan|minod|dual\n");
        return 2;
    }
    if (!strcmp(argv[1], "self-test")) return self_test();
    if (!strcmp(argv[1], "scan")) {
        int n0 = atoi(argv[2]), n1 = atoi(argv[3]), d = atoi(argv[4]);
        if (argc >= 6) g_row_cap = atoi(argv[5]);
        for (int n = n0; n <= n1; n++) {
            if (n > MAXN) break;
            scan_one_n(n, d);
            fflush(stdout);
        }
        return 0;
    }
    if (!strcmp(argv[1], "minod")) {
        int n = atoi(argv[2]), d = atoi(argv[3]), iters = atoi(argv[4]);
        int cap = argc >= 6 ? atoi(argv[5]) : 5000;
        minimize_od(n, d, iters, cap);
        return 0;
    }
    if (!strcmp(argv[1], "dual")) {
        int n = atoi(argv[2]), d = atoi(argv[3]), K = atoi(argv[5]);
        dump_dual(n, d, argv[4], K);
        return 0;
    }
    if (!strcmp(argv[1], "family")) {
        /* family N d name [row_cap] */
        int n = atoi(argv[2]), d = atoi(argv[3]);
        const char *name = argv[4];
        if (argc >= 6) g_row_cap = atoi(argv[5]);
        if (n > MAXN) return 2;
        set_n(n);
        uint8_t *c = (uint8_t *)calloc((size_t)M, 1);
        int use[MAXN + 1];
        memset(use, 0, sizeof use);
        if (!strcmp(name, "sym_ed")) { use[d] = 1; fill_sym(c, d, use); }
        else if (!strcmp(name, "sym_sum_e")) {
            for (int k = 1; k <= d; k++) use[k] = 1;
            fill_sym(c, d, use);
        } else if (!strcmp(name, "sym_e1_ed")) {
            use[1] = 1; use[d] = 1; fill_sym(c, d, use);
        } else if (!strcmp(name, "rm_flat")) fill_flat(c, d);
        else if (!strcmp(name, "rm_and")) fill_and(c, d);
        else if (!strcmp(name, "disjoint")) fill_disjoint(c, d);
        else if (!strcmp(name, "two_block")) fill_two_block_or(c, n / 2, n - n / 2);
        else if (!strncmp(name, "rand", 4)) fill_random(c, d, (uint32_t)atoi(name + 4) + 17u * (uint32_t)n);
        else { fprintf(stderr, "bad family\n"); return 2; }
        emit_family(name, d, c, g_row_cap, n <= 12);
        free(c);
        return 0;
    }
    if (!strcmp(argv[1], "od-anf")) {
        /* od-anf N hexmask... : rebuild q from masks, print od */
        int n = atoi(argv[2]);
        set_n(n);
        uint8_t *c = (uint8_t *)calloc((size_t)M, 1);
        for (int i = 3; i < argc; i++) {
            unsigned m = (unsigned)strtoul(argv[i], NULL, 16);
            if (m < (unsigned)M) c[m] = 1;
        }
        uint8_t *z = (uint8_t *)malloc((size_t)M);
        zeros_of(c, z);
        int od = origin_degree_cap(z, n, 12000, NULL, 0);
        printf("OD\t%d\tzc=%d\tdeg=%d\n", od, zero_count(z), anf_degree(c));
        free(c); free(z);
        return 0;
    }
    fprintf(stderr, "unknown command\n");
    return 2;
}
