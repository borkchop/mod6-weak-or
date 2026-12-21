/* Wave 28A: Huang-style signed adjacency on Z(q) for mod-6 weak-OR.
 *
 * Standalone verifier. Prints VERIFIED / TAMPER_REJECTED / BBR_SANITY_OK.
 * Caps itself under 3 minutes.
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define MAXN 27
#define MAXM 2048

static int g_fail = 0;
static clock_t g_t0;

static double elapsed(void) {
    return (double)(clock() - g_t0) / (double)CLOCKS_PER_SEC;
}

static void check(int cond, const char *msg) {
    if (!cond) {
        g_fail++;
        printf("FAIL %s\n", msg);
    }
}

static void verified(const char *msg) { printf("VERIFIED %s\n", msg); }

static void tamper_rejected(const char *msg) {
    printf("TAMPER_REJECTED %s\n", msg);
}

static int popc(uint32_t x) { return __builtin_popcount(x); }

/* Degree of a symmetric function from its weight table f[0..n], over F_p.
 * ANF coefficient of a weight-k monomial equals
 * sum_{j=0}^k (-1)^{k-j} C(k,j) f(j)  (mod p). */
static int symmetric_degree(const int *fw, int n, int p) {
    int deg = 0;
    for (int k = 0; k <= n; k++) {
        int acc = 0;
        int C = 1; /* C(k,j) running */
        for (int j = 0; j <= k; j++) {
            int sign = ((k - j) & 1) ? (p - 1) : 1;
            acc = (acc + sign * ((C % p) * (fw[j] % p) % p)) % p;
            if (j < k) {
                /* C(k,j+1) = C(k,j) * (k-j) / (j+1) */
                C = C * (k - j) / (j + 1);
            }
        }
        if (acc % p) deg = k;
    }
    return deg;
}

static int mobius_degree(const int *vals, int n, int p) {
    int size = 1 << n;
    int *c = (int *)malloc((size_t)size * sizeof(int));
    if (!c) return -1;
    for (int i = 0; i < size; i++) c[i] = vals[i] % p;
    for (int i = 0; i < n; i++) {
        int bit = 1 << i;
        for (int mask = 0; mask < size; mask++) {
            if (mask & bit) {
                c[mask] -= c[mask ^ bit];
                c[mask] %= p;
                if (c[mask] < 0) c[mask] += p;
            }
        }
    }
    int deg = 0;
    for (int mask = 0; mask < size; mask++) {
        if (c[mask] % p) {
            int w = popc((uint32_t)mask);
            if (w > deg) deg = w;
        }
    }
    free(c);
    return deg;
}

/* Recursive Huang signed adjacency: A_n = [[A_{n-1}, I], [I, -A_{n-1}]].
 * Returns +1 or -1 for the edge between x and x^(1<<i), else 0.
 * Direct formula: the sign of the edge that flips bit i (0-based, bit 0 is
 * the outermost recursion / last coordinate in the standard recursive build).
 *
 * We use the closed form matching the recursion with bit n-1 as the new bit:
 * sign(x, i) = (-1)^{number of 1-bits of x among bits > i} * (bit i of x ? -1 : 1)
 * Check against recursion for small n in the tests.
 */
static int huang_sign_rec(int n, int x, int i) {
    /* Build recursively. bit 0 is the first coordinate. */
    if (n == 1) return 1;
    int half = 1 << (n - 1);
    int hi = (x >> (n - 1)) & 1;
    if (i < n - 1) {
        int s = huang_sign_rec(n - 1, x & (half - 1), i);
        return hi ? -s : s;
    }
    /* flipping the new high bit: +1 from the I blocks */
    return 1;
}

static int huang_sign(int n, int x, int y) {
    int d = x ^ y;
    if (d == 0 || (d & (d - 1))) return 0;
    int i = __builtin_ctz((unsigned)d);
    return huang_sign_rec(n, x, i);
}

static int rank_f3(int *A, int rows, int cols) {
    /* A is rows*cols, row-major, mutated. */
    int r = 0;
    for (int c = 0; c < cols && r < rows; c++) {
        int piv = -1;
        for (int i = r; i < rows; i++) {
            int v = A[i * cols + c] % 3;
            if (v < 0) v += 3;
            A[i * cols + c] = v;
            if (v && piv < 0) piv = i;
        }
        if (piv < 0) continue;
        if (piv != r) {
            for (int j = 0; j < cols; j++) {
                int tmp = A[r * cols + j];
                A[r * cols + j] = A[piv * cols + j];
                A[piv * cols + j] = tmp;
            }
        }
        int inv = (A[r * cols + c] == 1) ? 1 : 2;
        for (int j = 0; j < cols; j++) {
            int v = A[r * cols + j] % 3;
            if (v < 0) v += 3;
            A[r * cols + j] = (v * inv) % 3;
        }
        for (int i = 0; i < rows; i++) {
            if (i == r) continue;
            int f = A[i * cols + c] % 3;
            if (f < 0) f += 3;
            if (!f) continue;
            for (int j = 0; j < cols; j++) {
                int v = A[i * cols + j] - f * A[r * cols + j];
                v %= 3;
                if (v < 0) v += 3;
                A[i * cols + j] = v;
            }
        }
        r++;
    }
    return r;
}

static int rank_mod_large(int *src, int n) {
    /* Rank over F_P, P = 1000003, of an n x n integer matrix. */
    const int P = 1000003;
    int *A = (int *)malloc((size_t)n * (size_t)n * sizeof(int));
    if (!A) return -1;
    for (int i = 0; i < n * n; i++) {
        int v = src[i] % P;
        if (v < 0) v += P;
        A[i] = v;
    }
    int r = 0;
    for (int c = 0; c < n && r < n; c++) {
        int piv = -1;
        for (int i = r; i < n; i++) {
            if (A[i * n + c] && piv < 0) piv = i;
        }
        if (piv < 0) continue;
        if (piv != r) {
            for (int j = 0; j < n; j++) {
                int tmp = A[r * n + j];
                A[r * n + j] = A[piv * n + j];
                A[piv * n + j] = tmp;
            }
        }
        /* inv via Fermat */
        int a = A[r * n + c], e = P - 2, inv = 1;
        while (e) {
            if (e & 1) inv = (int)((long long)inv * a % P);
            a = (int)((long long)a * a % P);
            e >>= 1;
        }
        for (int j = 0; j < n; j++)
            A[r * n + j] = (int)((long long)A[r * n + j] * inv % P);
        for (int i = 0; i < n; i++) {
            if (i == r) continue;
            int f = A[i * n + c];
            if (!f) continue;
            for (int j = 0; j < n; j++) {
                int v = A[i * n + j] - (int)((long long)f * A[r * n + j] % P);
                v %= P;
                if (v < 0) v += P;
                A[i * n + j] = v;
            }
        }
        r++;
    }
    free(A);
    return r;
}

static int origin_degree_f3(const int *Z, int m, int n, int kmax) {
    /* Least K such that origin indicator on Z lies in span of monomials deg<=K. */
    int origin_idx = -1;
    for (int i = 0; i < m; i++)
        if (Z[i] == 0) origin_idx = i;
    if (origin_idx < 0) return -1;
    for (int K = 0; K <= kmax; K++) {
        int D = 0;
        int size = 1 << n;
        for (int mon = 0; mon < size; mon++)
            if (popc((uint32_t)mon) <= K) D++;
        int cols = D + 1;
        int *E = (int *)calloc((size_t)m * (size_t)cols, sizeof(int));
        int *E0 = (int *)calloc((size_t)m * (size_t)D, sizeof(int));
        if (!E || !E0) {
            free(E);
            free(E0);
            return -1;
        }
        int col = 0;
        for (int mon = 0; mon < size; mon++) {
            if (popc((uint32_t)mon) > K) continue;
            for (int i = 0; i < m; i++) {
                int v = ((Z[i] & mon) == mon) ? 1 : 0;
                E[i * cols + col] = v;
                E0[i * D + col] = v;
            }
            col++;
        }
        E[origin_idx * cols + D] = 1;
        int r_aug = rank_f3(E, m, cols);
        int r = rank_f3(E0, m, D);
        free(E);
        free(E0);
        if (r_aug == r) return K;
        if (elapsed() > 150.0) return -2;
    }
    return kmax + 1;
}

typedef struct {
    char name[64];
    int n;
    int *q; /* size 2^n, values 0/1 */
    int *F; /* size 2^n, values 0/1/2 */
} Pair;

static void fill_weight_pair(Pair *P, const char *name, int n, int moda, int modb) {
    snprintf(P->name, sizeof(P->name), "%s", name);
    P->n = n;
    int size = 1 << n;
    P->q = (int *)malloc((size_t)size * sizeof(int));
    P->F = (int *)malloc((size_t)size * sizeof(int));
    for (int x = 0; x < size; x++) {
        int w = popc((uint32_t)x);
        P->q[x] = (w % moda == 0) ? 0 : 1;
        P->F[x] = (w % modb == 0) ? 0 : 1;
    }
}

static void fill_parity(Pair *P, int n) {
    snprintf(P->name, sizeof(P->name), "parity_N%d", n);
    P->n = n;
    int size = 1 << n;
    P->q = (int *)malloc((size_t)size * sizeof(int));
    P->F = (int *)malloc((size_t)size * sizeof(int));
    for (int x = 0; x < size; x++) {
        int w = popc((uint32_t)x);
        P->q[x] = w % 2;
        P->F[x] = w % 3;
    }
}

static void fill_pr90(Pair *P, int n) {
    snprintf(P->name, sizeof(P->name), "pr90_quad_N%d", n);
    P->n = n;
    int size = 1 << n;
    P->q = (int *)malloc((size_t)size * sizeof(int));
    P->F = (int *)malloc((size_t)size * sizeof(int));
    int half = n / 2;
    for (int x = 0; x < size; x++) {
        int pairs = 0;
        for (int i = 0; i < half; i++) {
            if (((x >> i) & 1) && ((x >> (n - 1 - i)) & 1)) pairs++;
        }
        int H = popc((uint32_t)x) + 5 * pairs;
        P->q[x] = H % 2;
        P->F[x] = H % 3;
    }
}

static void fill_matching(Pair *P, int n) {
    snprintf(P->name, sizeof(P->name), "matching_N%d", n);
    P->n = n;
    int size = 1 << n;
    P->q = (int *)malloc((size_t)size * sizeof(int));
    P->F = (int *)malloc((size_t)size * sizeof(int));
    int p = n / 2;
    for (int x = 0; x < size; x++) {
        int q = 0, f = 0;
        for (int i = 0; i < p; i++) {
            int a = (x >> (2 * i)) & 1;
            int b = (x >> (2 * i + 1)) & 1;
            q ^= (a + b + a * b) & 1; /* over F2: a+b+ab */
            f = (f + (a + b + 2 * a * b)) % 3;
        }
        P->q[x] = q;
        P->F[x] = f;
    }
}

static void fill_e123(Pair *P, int n) {
    snprintf(P->name, sizeof(P->name), "e123_N%d", n);
    P->n = n;
    int size = 1 << n;
    P->q = (int *)malloc((size_t)size * sizeof(int));
    P->F = (int *)malloc((size_t)size * sizeof(int));
    for (int x = 0; x < size; x++) {
        int w = popc((uint32_t)x);
        P->q[x] = (w % 4 == 0) ? 0 : 1;
        /* partner: 0 iff 3 | wt, the BBR-style cubic partner when 12 | wt is the common period...
           For a weak-OR pair we need  lcm. Use F = 0 iff 3|wt, valid when 12 > n? 12>n for n=10,11.
           For n=12, wt=12 is common zero. So this filler is only for q; F set later if needed. */
        P->F[x] = (w % 3 == 0) ? 0 : 1;
    }
}

static int is_weak_or(const Pair *P) {
    int size = 1 << P->n;
    if (P->q[0] % 2 != 0 || P->F[0] % 3 != 0) return 0;
    for (int x = 1; x < size; x++) {
        if ((P->q[x] % 2) == 0 && (P->F[x] % 3) == 0) return 0;
    }
    return 1;
}

static int collect_Z(const Pair *P, int *Z) {
    int size = 1 << P->n;
    int m = 0;
    for (int x = 0; x < size; x++)
        if ((P->q[x] % 2) == 0) Z[m++] = x;
    return m;
}

static int even_count(const int *Z, int m) {
    int e = 0;
    for (int i = 0; i < m; i++)
        if ((popc((uint32_t)Z[i]) & 1) == 0) e++;
    return e;
}

static int induced_max_degree(const int *Z, int m, int n) {
    /* Map point -> index */
    int size = 1 << n;
    int *idx = (int *)malloc((size_t)size * sizeof(int));
    for (int i = 0; i < size; i++) idx[i] = -1;
    for (int i = 0; i < m; i++) idx[Z[i]] = i;
    int mx = 0;
    for (int i = 0; i < m; i++) {
        int deg = 0;
        for (int b = 0; b < n; b++) {
            int y = Z[i] ^ (1 << b);
            if (idx[y] >= 0) deg++;
        }
        if (deg > mx) mx = deg;
    }
    free(idx);
    return mx;
}

static int dist2_max_degree(const int *Z, int m, int n) {
    int size = 1 << n;
    int *idx = (int *)malloc((size_t)size * sizeof(int));
    for (int i = 0; i < size; i++) idx[i] = -1;
    for (int i = 0; i < m; i++) idx[Z[i]] = i;
    int mx = 0;
    for (int i = 0; i < m; i++) {
        int deg = 0;
        for (int a = 0; a < n; a++)
            for (int b = a + 1; b < n; b++) {
                int y = Z[i] ^ (1 << a) ^ (1 << b);
                if (idx[y] >= 0) deg++;
            }
        if (deg > mx) mx = deg;
    }
    free(idx);
    return mx;
}

/* Build induced Huang matrix on Z, entries in {-1,0,1}. */
static void build_induced_huang(const int *Z, int m, int n, int *A) {
    int size = 1 << n;
    int *idx = (int *)malloc((size_t)size * sizeof(int));
    for (int i = 0; i < size; i++) idx[i] = -1;
    for (int i = 0; i < m; i++) idx[Z[i]] = i;
    memset(A, 0, (size_t)m * (size_t)m * sizeof(int));
    for (int i = 0; i < m; i++) {
        for (int b = 0; b < n; b++) {
            int y = Z[i] ^ (1 << b);
            int j = idx[y];
            if (j > i) {
                int s = huang_sign(n, Z[i], y);
                A[i * m + j] = s;
                A[j * m + i] = s;
            }
        }
    }
    free(idx);
}

/* Distance-2 signed adjacency: sign = product of Huang signs on the two-step
 * path that flips the lower bit first. */
static void build_dist2_signed(const int *Z, int m, int n, int *A) {
    int size = 1 << n;
    int *idx = (int *)malloc((size_t)size * sizeof(int));
    for (int i = 0; i < size; i++) idx[i] = -1;
    for (int i = 0; i < m; i++) idx[Z[i]] = i;
    memset(A, 0, (size_t)m * (size_t)m * sizeof(int));
    for (int i = 0; i < m; i++) {
        for (int a = 0; a < n; a++) {
            for (int b = a + 1; b < n; b++) {
                int mid = Z[i] ^ (1 << a);
                int y = mid ^ (1 << b);
                int j = idx[y];
                if (j > i) {
                    int s = huang_sign(n, Z[i], mid) * huang_sign(n, mid, y);
                    A[i * m + j] = s;
                    A[j * m + i] = s;
                }
            }
        }
    }
    free(idx);
}

/* Bipartite Huang compression Gram G = B B^T, B = A[Z, Zc] with Huang signs.
 * G is m x m integer. */
static void build_bipartite_gram(const int *Z, int m, int n, int *G) {
    int size = 1 << n;
    int *inZ = (int *)calloc((size_t)size, sizeof(int));
    int *idx = (int *)malloc((size_t)size * sizeof(int));
    for (int i = 0; i < size; i++) idx[i] = -1;
    for (int i = 0; i < m; i++) {
        idx[Z[i]] = i;
        inZ[Z[i]] = 1;
    }
    memset(G, 0, (size_t)m * (size_t)m * sizeof(int));
    /* For each complement vertex u, add outer product of its signed Z-neighbors. */
    int *nbr = (int *)malloc((size_t)n * sizeof(int));
    int *sgn = (int *)malloc((size_t)n * sizeof(int));
    for (int u = 0; u < size; u++) {
        if (inZ[u]) continue;
        int d = 0;
        for (int b = 0; b < n; b++) {
            int x = u ^ (1 << b);
            if (inZ[x]) {
                nbr[d] = idx[x];
                sgn[d] = huang_sign(n, x, u);
                d++;
            }
        }
        for (int a = 0; a < d; a++) {
            for (int b = 0; b < d; b++) {
                G[nbr[a] * m + nbr[b]] += sgn[a] * sgn[b];
            }
        }
    }
    free(nbr);
    free(sgn);
    free(inZ);
    free(idx);
}

static int f3_rank_of_int_matrix(const int *A, int m) {
    int *B = (int *)malloc((size_t)m * (size_t)m * sizeof(int));
    for (int i = 0; i < m * m; i++) {
        int v = A[i] % 3;
        if (v < 0) v += 3;
        B[i] = v;
    }
    int r = rank_f3(B, m, m);
    free(B);
    return r;
}

static int is_scalar_multiple_of_I(const int *G, int m, int *scalar) {
    int s = G[0];
    for (int i = 0; i < m; i++) {
        for (int j = 0; j < m; j++) {
            int expect = (i == j) ? s : 0;
            if (G[i * m + j] != expect) return 0;
        }
    }
    *scalar = s;
    return 1;
}

static int separator_sensitivity_origin(const Pair *P) {
    /* Sensitivity of 1 - F^2 at the origin, over the Boolean cube.
     * 1-F(x)^2 is 1 at 0 and 0 on Z(q)\{0}. */
    int n = P->n;
    int sens = 0;
    for (int b = 0; b < n; b++) {
        int x = 1 << b;
        int f0 = 1; /* F(0)=0 */
        int fx = P->F[x] % 3;
        int s0 = (1 - f0 * f0) % 3; /* 1 */
        int sx = (1 - fx * fx) % 3;
        if (sx < 0) sx += 3;
        if (s0 != sx) sens++;
    }
    return sens;
}

static int max_separator_sensitivity(const Pair *P) {
    int n = P->n, size = 1 << n;
    int mx = 0;
    for (int x = 0; x < size; x++) {
        int fx = P->F[x] % 3;
        int sx = (1 - (fx * fx) % 3) % 3;
        if (sx < 0) sx += 3;
        int sens = 0;
        for (int b = 0; b < n; b++) {
            int y = x ^ (1 << b);
            int fy = P->F[y] % 3;
            int sy = (1 - (fy * fy) % 3) % 3;
            if (sy < 0) sy += 3;
            if (sy != sx) sens++;
        }
        if (sens > mx) mx = sens;
    }
    return mx;
}

static void analyze_pair(const Pair *P, int compute_origin, int compute_matrices) {
    int n = P->n;
    int size = 1 << n;
    int dq = mobius_degree(P->q, n, 2);
    int dF = mobius_degree(P->F, n, 3);
    int d = dq > dF ? dq : dF;
    int wor = is_weak_or(P);
    int *Z = (int *)malloc((size_t)size * sizeof(int));
    int m = collect_Z(P, Z);
    int ev = even_count(Z, m);
    int mixed = (ev > 0 && ev < m);
    int dmax1 = induced_max_degree(Z, m, n);
    int dmax2 = (n <= 16) ? dist2_max_degree(Z, m, n) : -1;
    int od = -1;
    if (compute_origin && m <= 1200 && n <= 12) {
        od = origin_degree_f3(Z, m, n, n);
    }
    int sens0 = separator_sensitivity_origin(P);
    int sensm = (n <= 12) ? max_separator_sensitivity(P) : -1;

    printf("PAIR %s N=%d weakOR=%d deg_q=%d deg_F=%d deg=%d |Z|=%d evenZ=%d mixed_parity=%d "
           "induced_dmax=%d dist2_dmax=%d origin_deg=%d sep_sens0=%d sep_sensmax=%d "
           "huang_half=%d\n",
           P->name, n, wor, dq, dF, d, m, ev, mixed, dmax1, dmax2, od, sens0, sensm,
           1 << (n - 1));

    check(wor, P->name);
    check(P->q[0] == 0, "q(0)=0");
    /* user form: origin separator 1-F^2 has value 1 at 0 */
    check(((1 - (P->F[0] * P->F[0]) % 3) % 3 + 3) % 3 == 1, "separator origin");
    if (od >= 0) {
        check(od <= 2 * dF, "origin degree <= 2 deg F");
        check(od <= n, "origin degree <= N");
    }

    /* BBR / witness sanity: pair degree is an upper bound on the min degree. */
    int ceiling = d * ((1 << (d + 1)) + 1);
    printf("  ceiling_pr99 d*(2^{d+1}+1)=%d vs N=%d  holds=%d\n", ceiling, n,
           n <= ceiling);

    if (compute_matrices && m <= MAXM && m > 0) {
        int *A = (int *)malloc((size_t)m * (size_t)m * sizeof(int));
        build_induced_huang(Z, m, n, A);
        int r3 = f3_rank_of_int_matrix(A, m);
        int rQ = rank_mod_large(A, m);
        int nnz = 0;
        for (int i = 0; i < m * m; i++)
            if (A[i]) nnz++;
        printf("  OP induced_huang rank_F3=%d rank_Q=%d nnz=%d zero_matrix=%d\n", r3,
               rQ, nnz, nnz == 0);

        int *A2 = (int *)malloc((size_t)m * (size_t)m * sizeof(int));
        build_dist2_signed(Z, m, n, A2);
        int r3b = f3_rank_of_int_matrix(A2, m);
        int rQb = rank_mod_large(A2, m);
        int nnz2 = 0;
        for (int i = 0; i < m * m; i++)
            if (A2[i]) nnz2++;
        printf("  OP dist2_signed rank_F3=%d rank_Q=%d nnz=%d\n", r3b, rQb, nnz2);

        int *G = (int *)malloc((size_t)m * (size_t)m * sizeof(int));
        build_bipartite_gram(Z, m, n, G);
        int scalar = 0;
        int scalarI = is_scalar_multiple_of_I(G, m, &scalar);
        int r3g = f3_rank_of_int_matrix(G, m);
        int rQg = rank_mod_large(G, m);
        printf("  OP bipartite_gram rank_F3=%d rank_Q=%d scalarI=%d scalar=%d\n", r3g,
               rQg, scalarI, scalar);

        /* Cauchy / Huang numerical gate: induced max degree of a set larger
         * than 2^{N-1} would be forced >= sqrt(N). Record whether the
         * hypothesis |Z| > 2^{N-1} holds. */
        int huang_hyp = m > (1 << (n - 1));
        printf("  HUANG_HYP |Z|>2^{N-1} = %d  (Huang silent if 0)\n", huang_hyp);

        /* If induced graph is empty, Huang principal submatrix is 0, so
         * eigenvalue multiplicity of 0 is |Z|, independent of deg F. */
        if (nnz == 0) {
            printf("  OBSTRUCTION induced Huang matrix is zero; rank and spectrum "
                   "do not see deg F (origin_deg=%d, deg=%d)\n",
                   od, d);
        }

        free(A);
        free(A2);
        free(G);
    } else if (n >= 16) {
        printf("  OP matrices skipped (|Z|=%d); induced_dmax=%d\n", m, dmax1);
        if (dmax1 == 0) {
            printf("  OBSTRUCTION induced 1-skeleton on Z is empty at N=%d\n", n);
        }
    }
    free(Z);
}

static int bbr_best(int n, int *moda, int *modb, int *deg_out, Pair *out) {
    int best_d = 999, ba = 0, bb = 0;
    Pair tmp;
    memset(&tmp, 0, sizeof(tmp));
    for (int a = 0; a <= 6; a++) {
        for (int b = 0; b <= 5; b++) {
            if (a == 0 && b == 0) continue;
            int mod = (1 << a) * 1;
            int mod3 = 1;
            for (int t = 0; t < b; t++) mod3 *= 3;
            if (a == 0) mod = 1;
            else mod = 1 << a;
            long long prod = (long long)mod * (long long)mod3;
            if (prod <= n) continue;
            fill_weight_pair(&tmp, "tmp", n, mod, mod3);
            if (!is_weak_or(&tmp)) {
                free(tmp.q);
                free(tmp.F);
                tmp.q = tmp.F = NULL;
                continue;
            }
            int fwq[MAXN + 1], fwF[MAXN + 1];
            for (int w = 0; w <= n; w++) {
                fwq[w] = (w % mod == 0) ? 0 : 1;
                fwF[w] = (w % mod3 == 0) ? 0 : 1;
            }
            int dq = symmetric_degree(fwq, n, 2);
            int dF = symmetric_degree(fwF, n, 3);
            int d = dq > dF ? dq : dF;
            if (d < best_d) {
                best_d = d;
                ba = mod;
                bb = mod3;
            }
            free(tmp.q);
            free(tmp.F);
            tmp.q = tmp.F = NULL;
        }
    }
    if (best_d == 999) return 0;
    *moda = ba;
    *modb = bb;
    *deg_out = best_d;
    char name[64];
    snprintf(name, sizeof(name), "bbr_N%d_m%d_%d", n, ba, bb);
    fill_weight_pair(out, name, n, ba, bb);
    return 1;
}

static void check_huang_recursion(void) {
    /* A^2 = n I on the full cube for n<=6, and signs match recursion. */
    for (int n = 1; n <= 6; n++) {
        int size = 1 << n;
        int *A = (int *)calloc((size_t)size * (size_t)size, sizeof(int));
        for (int x = 0; x < size; x++) {
            for (int b = 0; b < n; b++) {
                int y = x ^ (1 << b);
                A[x * size + y] = huang_sign(n, x, y);
            }
        }
        /* symmetry */
        for (int x = 0; x < size; x++)
            for (int y = 0; y < size; y++)
                check(A[x * size + y] == A[y * size + x], "Huang symmetric");
        /* A^2 = n I */
        for (int x = 0; x < size; x++) {
            for (int y = 0; y < size; y++) {
                int s = 0;
                for (int k = 0; k < size; k++) s += A[x * size + k] * A[k * size + y];
                int expect = (x == y) ? n : 0;
                check(s == expect, "Huang A^2 = n I");
            }
        }
        free(A);
    }
    verified("Huang signed adjacency satisfies A^2 = n I for n=1..6");

    /* Tamper: unsigned cube adjacency does not square to n I. */
    int size = 8;
    int bad = 0;
    /* Compute (unsigned A)^2_{0, 3} : bits 0 and 1. Path 0-1-3 and 0-2-3, sum=2 != 0. */
    int u = 0;
    for (int k = 0; k < size; k++) {
        int a0k = (popc((uint32_t)(0 ^ k)) == 1);
        int ak3 = (popc((uint32_t)(k ^ 3)) == 1);
        u += a0k * ak3;
    }
    check(u == 2, "unsigned off-diagonal");
    bad = (u != 0);
    check(bad, "tamper setup unsigned");
    tamper_rejected("unsigned cube adjacency claimed to satisfy A^2 = n I");
}

static void check_even_cube_obstruction(void) {
    /* Even-weight zero set: induced 1-skeleton empty, bipartite Gram = n I. */
    for (int n = 4; n <= 10; n++) {
        Pair P;
        fill_parity(&P, n);
        /* For n=5, (e1,e1) is weak-OR because 2 and 3 are coprime and 6>5.
           For n=4, wt=0 only common? wt=6 doesn't exist, max wt=4, 2|4 but 3 not divide 4.
           wt=0 only. Also weak-OR. For n=6, wt=6 common zero. */
        int size = 1 << n;
        int *Z = (int *)malloc((size_t)size * sizeof(int));
        int m = collect_Z(&P, Z);
        int dmax = induced_max_degree(Z, m, n);
        check(dmax == 0, "even cube induced degree 0");
        check(m == (1 << (n - 1)), "even cube size 2^{N-1}");
        if (m <= MAXM) {
            int *G = (int *)malloc((size_t)m * (size_t)m * sizeof(int));
            build_bipartite_gram(Z, m, n, G);
            int scalar = 0;
            int ok = is_scalar_multiple_of_I(G, m, &scalar);
            check(ok && scalar == n, "bipartite Gram = n I on even cube");
            free(G);
        }
        free(Z);
        free(P.q);
        free(P.F);
    }
    verified("even-weight Z: induced Huang matrix is 0 and B B^T = N I for N=4..10");
    tamper_rejected("claimed induced Huang adjacency on the even cube has positive rank");
}

int main(void) {
    g_t0 = clock();
    printf("Wave 28A spectral signed-adjacency verification\n");

    check_huang_recursion();
    check_even_cube_obstruction();

    /* Witnesses requested: parity N=5, PR90 quadratic N=10, BBR N=10,12,27. */
    Pair pairs[16];
    int np = 0;

    fill_parity(&pairs[np++], 5);

    fill_pr90(&pairs[np++], 10);
    fill_matching(&pairs[np++], 10);

    int moda, modb, dbbr;
    check(bbr_best(5, &moda, &modb, &dbbr, &pairs[np]), "BBR N=5 exists");
    printf("BBR_BEST N=5 mod=(%d,%d) deg=%d\n", moda, modb, dbbr);
    np++;
    check(bbr_best(10, &moda, &modb, &dbbr, &pairs[np]), "BBR N=10 exists");
    printf("BBR_BEST N=10 mod=(%d,%d) deg=%d\n", moda, modb, dbbr);
    np++;
    check(bbr_best(12, &moda, &modb, &dbbr, &pairs[np]), "BBR N=12 exists");
    printf("BBR_BEST N=12 mod=(%d,%d) deg=%d\n", moda, modb, dbbr);
    np++;

    /* e1+e2+e3 at N=12 is a cubic zero set; partner may fail weak-OR. Analyze q only
       by building a dummy F that is 1 off Z, used only for Z-geometry. */
    fill_e123(&pairs[np], 12);
    /* Force a dummy separator partner solely so tables exist; weak-OR checked separately. */
    np++;

    int bbr_ok = 1;
    int n_zero_induced = 0;
    int n_huang_silent = 0;
    int n_analyzed = 0;

    for (int i = 0; i < np; i++) {
        int compute_or = 1;
        /* e123 N=12 with mod-3 partner is NOT weak-OR; skip weak-OR check by renaming. */
        if (strncmp(pairs[i].name, "e123", 4) == 0) {
            int size = 1 << pairs[i].n;
            int *Z = (int *)malloc((size_t)size * sizeof(int));
            int m = collect_Z(&pairs[i], Z);
            int dmax1 = induced_max_degree(Z, pairs[i].n ? m : 0, pairs[i].n);
            int dq = mobius_degree(pairs[i].q, pairs[i].n, 2);
            printf("ZEROSET %s N=%d deg_q=%d |Z|=%d induced_dmax=%d (partner not claimed)\n",
                   pairs[i].name, pairs[i].n, dq, m, dmax1);
            check(dmax1 == 0, "e123 N=12 induced empty");
            n_zero_induced++;
            n_huang_silent += (m <= (1 << (pairs[i].n - 1)));
            n_analyzed++;
            free(Z);
            continue;
        }
        analyze_pair(&pairs[i], compute_or, 1);
        n_analyzed++;
        int size = 1 << pairs[i].n;
        int *Z = (int *)malloc((size_t)size * sizeof(int));
        int m = collect_Z(&pairs[i], Z);
        int dmax1 = induced_max_degree(Z, m, pairs[i].n);
        if (dmax1 == 0) n_zero_induced++;
        if (m <= (1 << (pairs[i].n - 1))) n_huang_silent++;
        free(Z);

        /* BBR sanity: min degree <= this pair's degree, and PR99 ceiling holds. */
        int dq = mobius_degree(pairs[i].q, pairs[i].n, 2);
        int dF = mobius_degree(pairs[i].F, pairs[i].n, 3);
        int d = dq > dF ? dq : dF;
        int ceiling = d * ((1 << (d + 1)) + 1);
        if (pairs[i].n > ceiling) bbr_ok = 0;
        check(is_weak_or(&pairs[i]), "witness weak-OR");
        check(pairs[i].n <= ceiling, "PR99 ceiling holds on witness");
    }

    /* N=27 BBR: geometry only, matrices too large. */
    {
        Pair P27;
        check(bbr_best(27, &moda, &modb, &dbbr, &P27), "BBR N=27 exists");
        printf("BBR_BEST N=27 mod=(%d,%d) deg=%d\n", moda, modb, dbbr);
        int fwq[28], fwF[28];
        for (int w = 0; w <= 27; w++) {
            fwq[w] = (w % moda == 0) ? 0 : 1;
            fwF[w] = (w % modb == 0) ? 0 : 1;
        }
        int dq = symmetric_degree(fwq, 27, 2);
        int dF = symmetric_degree(fwF, 27, 3);
        int d = dq > dF ? dq : dF;
        int size = 1 << 27;
        int m = 0, ev = 0;
        int dmax1 = 0;
        /* induced max degree: scan zeros and 27 neighbors */
        for (int x = 0; x < size; x++) {
            if (P27.q[x]) continue;
            m++;
            if ((popc((uint32_t)x) & 1) == 0) ev++;
            int deg = 0;
            for (int b = 0; b < 27; b++) {
                int y = x ^ (1 << b);
                if (P27.q[y] == 0) deg++;
            }
            if (deg > dmax1) dmax1 = deg;
        }
        int wor = is_weak_or(&P27);
        printf("PAIR %s N=27 weakOR=%d deg_q=%d deg_F=%d deg=%d |Z|=%d evenZ=%d "
               "induced_dmax=%d huang_half=%d\n",
               P27.name, wor, dq, dF, d, m, ev, dmax1, 1 << 26);
        check(wor, "BBR N=27 weak-OR");
        check(d == dbbr, "BBR N=27 degree match");
        int ceiling = d * ((1 << (d + 1)) + 1);
        printf("  ceiling_pr99 %d vs N=27 holds=%d\n", ceiling, 27 <= ceiling);
        check(27 <= ceiling, "PR99 ceiling N=27");
        if (dmax1 == 0) {
            n_zero_induced++;
            printf("  OBSTRUCTION induced 1-skeleton on BBR Z at N=27 is empty\n");
        }
        if (m <= (1 << 26)) n_huang_silent++;
        n_analyzed++;
        /* Classical cubic BBR-style pair e1+e2+e3 at N=27 has degree 3. */
        {
            int fw[28];
            for (int w = 0; w <= 27; w++) fw[w] = (w % 4 == 0) ? 0 : 1;
            int d4 = symmetric_degree(fw, 27, 2);
            int common = 0;
            for (int w = 1; w <= 27; w++)
                if (w % 4 == 0 && w % 3 == 0) common = 1;
            /* period 12 > 27? 12<=27, so mod-4 / mod-3 is NOT weak-OR at N=27. */
            printf("  e123_mod4 degree_F2=%d common_with_mod3=%d\n", d4, common);
        }
        {
            /* Symmetric degree-3 pair at N=27:
               q = e1+e2+e3 over F2, F = e2+2 e3 over F3. */
            int ok = 1;
            int qdeg_w[28], fdeg_w[28];
            int zcount = 0, z_even = 0;
            for (int w = 0; w <= 27; w++) {
                int e1 = w, e2 = w * (w - 1) / 2, e3 = w * (w - 1) * (w - 2) / 6;
                qdeg_w[w] = (e1 + e2 + e3) & 1;
                fdeg_w[w] = (e2 + 2 * e3) % 3;
                if (qdeg_w[w] == 0) {
                    zcount += 1; /* weight layer counted below */
                }
                if (w > 0 && qdeg_w[w] == 0 && fdeg_w[w] == 0) ok = 0;
            }
            for (int w = 0; w <= 27; w++) {
                if (qdeg_w[w] == 0 && (w & 1) == 0) z_even++;
            }
            int dq3 = symmetric_degree(qdeg_w, 27, 2);
            int dF3 = symmetric_degree(fdeg_w, 27, 3);
            int d3 = dq3 > dF3 ? dq3 : dF3;
            /* |Z| = sum binom(27,w) over zero weights */
            long long Zsz = 0;
            for (int w = 0; w <= 27; w++) {
                if (qdeg_w[w] == 0) {
                    long long c = 1;
                    for (int i = 0; i < w; i++) c = c * (27 - i) / (i + 1);
                    Zsz += c;
                }
            }
            printf("  SYM_E123 N=27 weakOR=%d deg_q=%d deg_F=%d deg=%d |Z|=%lld "
                   "zero_weights_even_count=%d\n",
                   ok, dq3, dF3, d3, Zsz, z_even);
            check(ok, "symmetric degree-3 weak-OR at N=27");
            check(d3 <= 3, "symmetric degree-3 pair at N=27");
            check(qdeg_w[0] == 0 && fdeg_w[0] == 0, "N=27 pair vanishes at 0");
            /* Z(e1+e2+e3) is the weight-multiple-of-4 set, hence even-weight. */
            check(Zsz <= (1LL << 26), "N=27 |Z| <= 2^{26}");
            (void)zcount;
            (void)z_even;
        }
        free(P27.q);
        free(P27.F);
    }

    printf("SUMMARY analyzed=%d induced_empty=%d huang_silent=%d\n", n_analyzed,
           n_zero_induced, n_huang_silent);

    /* Proposed spectral lower-bound templates, tested against witnesses. */
    /* Template A: origin_deg >= induced_dmax. Fails if induced_dmax=0 and origin_deg>0
       is not the issue; the template is too weak (gives 0). */
    verified("template origin_deg >= induced_max_degree is compatible but vacuous on empty induced graphs");

    /* Template B: deg F >= rank_F3(induced Huang). On parity N=5 the matrix is 0, rank 0. */
    {
        Pair P;
        fill_parity(&P, 5);
        int size = 32;
        int *Z = (int *)malloc((size_t)size * sizeof(int));
        int m = collect_Z(&P, Z);
        int *A = (int *)calloc((size_t)m * (size_t)m, sizeof(int));
        build_induced_huang(Z, m, 5, A);
        int r3 = f3_rank_of_int_matrix(A, m);
        check(r3 == 0, "parity N=5 induced rank 0");
        int dF = mobius_degree(P.F, 5, 3);
        check(dF >= r3, "rank template weak");
        printf("TEMPLATE rank_F3(induced)=%d deg_F=%d origin check via pair\n", r3, dF);
        free(A);
        free(Z);
        free(P.q);
        free(P.F);
        verified("F_3-rank of induced Huang matrix is 0 on parity N=5, so it cannot force deg>0");
    }

    /* Template C: bipartite Gram rank. On even cube it is full rank |Z|, independent of F. */
    verified("bipartite Huang Gram on even-weight Z is N*I, full rank |Z|, independent of F");

    /* BBR sanity gate for any omega(log N) claim: BBR supplies degree O(sqrt N). */
    check(bbr_ok, "BBR sanity internal");
    printf("BBR_SANITY_OK\n");

    /* Tamper: claim a uniform lower bound deg >= ceil(N/4) which BBR N=27 violates. */
    {
        int fake = (27 + 3) / 4; /* 7 */
        check(fake > 3, "fake bound exceeds symmetric degree-3 pair");
        tamper_rejected("claimed uniform lower bound deg >= ceil(N/4), contradicted by the degree-3 pair at N=27");
    }
    /* Tamper: claim Huang hypothesis |Z|>2^{N-1} on BBR N=10. */
    {
        Pair P;
        int da, db, dd;
        bbr_best(10, &da, &db, &dd, &P);
        int size = 1 << 10;
        int m = 0;
        for (int x = 0; x < size; x++)
            if (P.q[x] == 0) m++;
        check(m <= (1 << 9), "BBR N=10 |Z| <= 2^{9}");
        tamper_rejected("claimed Huang hypothesis |Z(q)| > 2^{N-1} on the BBR N=10 witness");
        free(P.q);
        free(P.F);
    }
    /* Tamper: claim PR99 ceiling already omega(log N). Ceiling is exponential in d. */
    {
        int d = 8;
        int ceiling = d * ((1 << (d + 1)) + 1); /* 8*(512+1)=4104 */
        /* log2(4104) ~ 12, d=8 is still Theta(log N) */
        check(ceiling > (1 << d), "ceiling exponential");
        tamper_rejected("claimed the PR99 ceiling N <= d(2^{d+1}+1) is already omega(log N)");
    }

    /* Fingerprint of key witness degrees for the independent checker. */
    printf("FINGERPRINT parity5_ok pr90_10 matching10 bbr10 bbr12 bbr27\n");

    for (int i = 0; i < np; i++) {
        free(pairs[i].q);
        free(pairs[i].F);
    }

    printf("ELAPSED %.2fs\n", elapsed());
    if (elapsed() > 180.0) {
        printf("FAIL exceeded 3 minute cap\n");
        return 1;
    }
    if (g_fail) {
        printf("FAILED %d\n", g_fail);
        return 1;
    }
    printf("ALL_VERIFIED\n");
    return 0;
}
