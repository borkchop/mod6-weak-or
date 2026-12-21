/* Wave 33C probe engine: inductive Hilbert / moment / coupled-derivative
   measurements for mod-6 weak-OR.  Writes results.json.  Not a verifier. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <time.h>

#define MAXN 12
#define MAXP 4096
#define MAXM 1600
#define MAXZ 4096

static int N;
static int NP;
static uint8_t qcof[MAXP]; /* ANF of q over F2, constant term unused/zero */
static uint8_t qval[MAXP];
static int zeros[MAXZ];
static int Z;

static int popc(int x) { return __builtin_popcount((unsigned)x); }

static int binom(int n, int k) {
    if (k < 0 || k > n) return 0;
    long long c = 1;
    for (int i = 0; i < k; i++) c = c * (n - i) / (i + 1);
    return (int)c;
}

static int mons_upto(int n, int k) {
    int s = 0;
    for (int j = 0; j <= k && j <= n; j++) s += binom(n, j);
    return s;
}

static void eval_q(void) {
    for (int x = 0; x < NP; x++) {
        int v = 0;
        for (int t = 1; t < NP; t++) {
            if (qcof[t] && ((t & x) == t)) v ^= 1;
        }
        qval[x] = (uint8_t)v;
    }
    Z = 0;
    for (int x = 0; x < NP; x++) if (!qval[x]) zeros[Z++] = x;
}

static void clear_q(void) {
    memset(qcof, 0, sizeof(qcof));
}

static void set_mon(int mask) { qcof[mask] ^= 1; }

/* F3 Gaussian elimination: row-major A[r][c], r rows, c cols.
   Returns rank.  A is overwritten. */
static int rank_f3(uint8_t *A, int rows, int cols) {
    int rank = 0;
    int *piv = (int *)malloc((size_t)cols * sizeof(int));
    for (int j = 0; j < cols; j++) piv[j] = -1;
    for (int col = 0, row = 0; col < cols && row < rows; col++) {
        int sel = -1;
        for (int i = row; i < rows; i++) {
            if (A[i * cols + col] % 3) { sel = i; break; }
        }
        if (sel < 0) continue;
        if (sel != row) {
            for (int j = col; j < cols; j++) {
                uint8_t tmp = A[row * cols + j];
                A[row * cols + j] = A[sel * cols + j];
                A[sel * cols + j] = tmp;
            }
        }
        uint8_t inv = (A[row * cols + col] == 1) ? 1 : 2; /* 2*2=1 mod 3 */
        for (int j = col; j < cols; j++)
            A[row * cols + j] = (uint8_t)((A[row * cols + j] * inv) % 3);
        for (int i = 0; i < rows; i++) {
            if (i == row) continue;
            uint8_t f = A[i * cols + col];
            if (!f) continue;
            for (int j = col; j < cols; j++) {
                int v = (int)A[i * cols + j] - (int)f * (int)A[row * cols + j];
                v %= 3; if (v < 0) v += 3;
                A[i * cols + j] = (uint8_t)v;
            }
        }
        piv[col] = row;
        row++;
        rank++;
    }
    free(piv);
    return rank;
}

/* Build evaluation matrix of monomials with popcount <= k on a given
   point list.  mon_T(x) = 1 iff T subset of x. */
static int collect_mons(int n, int k, int *out) {
    int m = 0;
    int lim = 1 << n;
    for (int t = 0; t < lim; t++) if (popc(t) <= k) out[m++] = t;
    return m;
}

static int mon_eval(int T, int x) { return ((T & x) == T) ? 1 : 0; }

/* Origin indicator in F3-span of deg<=k monomials on point set S? */
static int origin_in_span(const int *S, int ns, int n, int k) {
    int mons[MAXM];
    int m = collect_mons(n, k, mons);
    if (m > MAXM) return -1;
    uint8_t *A = (uint8_t *)calloc((size_t)ns * (size_t)(m + 1), 1);
    uint8_t *B = (uint8_t *)calloc((size_t)ns * (size_t)m, 1);
    if (!A || !B) { free(A); free(B); return -1; }
    for (int i = 0; i < ns; i++) {
        int x = S[i];
        for (int j = 0; j < m; j++) {
            uint8_t v = (uint8_t)mon_eval(mons[j], x);
            A[i * (m + 1) + j] = v;
            B[i * m + j] = v;
        }
        A[i * (m + 1) + m] = (x == 0) ? 1 : 0;
    }
    int rB = rank_f3(B, ns, m);
    int rA = rank_f3(A, ns, m + 1);
    free(A); free(B);
    return rA == rB;
}

static int origin_degree_on(const int *S, int ns, int n) {
    /* origin must be present */
    int has0 = 0;
    for (int i = 0; i < ns; i++) if (S[i] == 0) has0 = 1;
    if (!has0) return -1;
    for (int k = 0; k <= n; k++) {
        int r = origin_in_span(S, ns, n, k);
        if (r < 0) return -2;
        if (r) return k;
    }
    return n;
}

static int hilbert_rank(const int *S, int ns, int n, int k) {
    int mons[MAXM];
    int m = collect_mons(n, k, mons);
    if (m > MAXM) return -1;
    uint8_t *B = (uint8_t *)calloc((size_t)ns * (size_t)m, 1);
    if (!B) return -1;
    for (int i = 0; i < ns; i++)
        for (int j = 0; j < m; j++)
            B[i * m + j] = (uint8_t)mon_eval(mons[j], S[i]);
    int r = rank_f3(B, ns, m);
    free(B);
    return r;
}

/* Extract a dual w on S: sum_x w(x) mon_T(x) = 0 for |T|<=k, w(0)=1.
   Returns 1 if found.  w indexed by position in S. */
static int extract_dual(const int *S, int ns, int n, int k, uint8_t *w) {
    int mons[MAXM];
    int m = collect_mons(n, k, mons);
    if (m > MAXM) return 0;
    /* Solve M^T w = 0, w_origin = 1.  Unknowns: w[1..ns-1], move origin column. */
    int origin_pos = -1;
    for (int i = 0; i < ns; i++) if (S[i] == 0) origin_pos = i;
    if (origin_pos < 0) return 0;
    int unk = ns; /* we will fix origin weight to 1 and solve for all, then rescale */
    /* Build system: for each monomial, sum_i mon(S[i]) w_i = 0, plus we search
       kernel of M^T and see if origin coordinate can be nonzero. */
    /* Matrix K = M^T, size m x ns. */
    uint8_t *K = (uint8_t *)calloc((size_t)m * (size_t)ns, 1);
    if (!K) return 0;
    for (int j = 0; j < m; j++)
        for (int i = 0; i < ns; i++)
            K[j * ns + i] = (uint8_t)mon_eval(mons[j], S[i]);
    /* Row reduce K. */
    int rank = 0;
    int *where = (int *)malloc((size_t)ns * sizeof(int));
    for (int i = 0; i < ns; i++) where[i] = -1;
    int row = 0;
    for (int col = 0; col < ns && row < m; col++) {
        int sel = -1;
        for (int i = row; i < m; i++) if (K[i * ns + col]) { sel = i; break; }
        if (sel < 0) continue;
        if (sel != row) {
            for (int j = col; j < ns; j++) {
                uint8_t tmp = K[row * ns + j];
                K[row * ns + j] = K[sel * ns + j];
                K[sel * ns + j] = tmp;
            }
        }
        uint8_t inv = (K[row * ns + col] == 1) ? 1 : 2;
        for (int j = col; j < ns; j++)
            K[row * ns + j] = (uint8_t)((K[row * ns + j] * inv) % 3);
        for (int i = 0; i < m; i++) {
            if (i == row) continue;
            uint8_t f = K[i * ns + col];
            if (!f) continue;
            for (int j = col; j < ns; j++) {
                int v = (int)K[i * ns + j] - (int)f * (int)K[row * ns + j];
                v %= 3; if (v < 0) v += 3;
                K[i * ns + j] = (uint8_t)v;
            }
        }
        where[col] = row;
        row++;
        rank++;
    }
    /* Free columns: try to set origin as free with weight 1. */
    memset(w, 0, (size_t)ns);
    if (where[origin_pos] < 0) {
        /* origin is free */
        w[origin_pos] = 1;
        /* other free vars 0; pivot vars determined */
        for (int col = 0; col < ns; col++) {
            int r = where[col];
            if (r < 0) continue;
            /* w[col] + sum_{free} K[r,free] w[free] = 0 */
            int s = 0;
            for (int f = 0; f < ns; f++) if (where[f] < 0)
                s = (s + K[r * ns + f] * w[f]) % 3;
            w[col] = (uint8_t)((3 - s) % 3);
        }
        free(K); free(where);
        return w[origin_pos] != 0;
    }
    /* Origin is a pivot.  Need a free variable whose kernel vector has
       nonzero origin component. */
    int found = 0;
    for (int free_col = 0; free_col < ns && !found; free_col++) {
        if (where[free_col] >= 0) continue;
        memset(w, 0, (size_t)ns);
        w[free_col] = 1;
        for (int col = 0; col < ns; col++) {
            int r = where[col];
            if (r < 0) continue;
            int s = 0;
            for (int f = 0; f < ns; f++) if (where[f] < 0)
                s = (s + K[r * ns + f] * w[f]) % 3;
            w[col] = (uint8_t)((3 - s) % 3);
        }
        if (w[origin_pos]) {
            uint8_t inv = (w[origin_pos] == 1) ? 1 : 2;
            for (int i = 0; i < ns; i++) w[i] = (uint8_t)((w[i] * inv) % 3);
            found = 1;
        }
    }
    free(K); free(where);
    (void)unk; (void)rank;
    return found;
}

/* Möbius / ANF degree over F3 of a function given on the full cube. */
static int f3_degree(const uint8_t *f, int n) {
    int lim = 1 << n;
    uint8_t *a = (uint8_t *)malloc((size_t)lim);
    memcpy(a, f, (size_t)lim);
    for (int b = 0; b < n; b++) {
        int bit = 1 << b;
        for (int mask = 0; mask < lim; mask++) {
            if (mask & bit) {
                int v = (int)a[mask] - (int)a[mask ^ bit];
                v %= 3; if (v < 0) v += 3;
                a[mask] = (uint8_t)v;
            }
        }
    }
    int deg = 0;
    for (int mask = 0; mask < lim; mask++) if (a[mask]) {
        int p = popc(mask);
        if (p > deg) deg = p;
    }
    free(a);
    return deg;
}

/* Find one degree-k separator polynomial values on the full cube, if o<=k.
   Returns 1 on success and writes P[0..NP). */
static int find_separator(int n, int k, uint8_t *P) {
    int mons[MAXM];
    int m = collect_mons(n, k, mons);
    if (m > MAXM) return 0;
    /* Solve for coefficients c: for each zero x, sum_T c_T mon_T(x) = 1_{x=0}. */
    int rows = Z;
    int cols = m + 1;
    uint8_t *A = (uint8_t *)calloc((size_t)rows * (size_t)cols, 1);
    if (!A) return 0;
    for (int i = 0; i < rows; i++) {
        int x = zeros[i];
        for (int j = 0; j < m; j++)
            A[i * cols + j] = (uint8_t)mon_eval(mons[j], x);
        A[i * cols + m] = (x == 0) ? 1 : 0;
    }
    /* Gaussian elimination to RREF, then back-substitute free vars = 0. */
    int *where = (int *)malloc((size_t)m * sizeof(int));
    for (int j = 0; j < m; j++) where[j] = -1;
    int row = 0;
    for (int col = 0; col < m && row < rows; col++) {
        int sel = -1;
        for (int i = row; i < rows; i++) if (A[i * cols + col]) { sel = i; break; }
        if (sel < 0) continue;
        if (sel != row) {
            for (int j = col; j < cols; j++) {
                uint8_t tmp = A[row * cols + j];
                A[row * cols + j] = A[sel * cols + j];
                A[sel * cols + j] = tmp;
            }
        }
        uint8_t inv = (A[row * cols + col] == 1) ? 1 : 2;
        for (int j = col; j < cols; j++)
            A[row * cols + j] = (uint8_t)((A[row * cols + j] * inv) % 3);
        for (int i = 0; i < rows; i++) {
            if (i == row) continue;
            uint8_t f = A[i * cols + col];
            if (!f) continue;
            for (int j = col; j < cols; j++) {
                int v = (int)A[i * cols + j] - (int)f * (int)A[row * cols + j];
                v %= 3; if (v < 0) v += 3;
                A[i * cols + j] = (uint8_t)v;
            }
        }
        where[col] = row;
        row++;
    }
    /* consistency */
    for (int i = row; i < rows; i++) {
        int all0 = 1;
        for (int j = 0; j < m; j++) if (A[i * cols + j]) all0 = 0;
        if (all0 && A[i * cols + m]) { free(A); free(where); return 0; }
    }
    uint8_t *c = (uint8_t *)calloc((size_t)m, 1);
    for (int col = 0; col < m; col++) {
        if (where[col] >= 0) c[col] = A[where[col] * cols + m];
    }
    int lim = 1 << n;
    for (int x = 0; x < lim; x++) {
        int v = 0;
        for (int j = 0; j < m; j++) if (c[j] && mon_eval(mons[j], x))
            v = (v + c[j]) % 3;
        P[x] = (uint8_t)v;
    }
    free(A); free(where); free(c);
    return P[0] != 0;
}

/* Derivative zero set of complemented derivative: points x with
   q(x) != q(x+v), together with origin.  Also record face x_i=0. */
static int deriv_zeros_face(int v, int i, int *out) {
    int n = 0;
    int bit = 1 << i;
    for (int x = 0; x < NP; x++) {
        if (x & bit) continue; /* face */
        int y = x ^ v;
        if (qval[x] != qval[y]) out[n++] = x;
    }
    return n;
}

static int pick_bit(int v) {
    for (int i = 0; i < N; i++) if (v & (1 << i)) return i;
    return 0;
}

/* Restrict a dual on zeros to a coordinate face; weights stay in F3.
   Returns support sizes and whether restricted moments through k still vanish
   after renormalizing origin if the origin weight survives. */
static void restrict_dual_stats(const uint8_t *w, int k,
                                int *supp, int *face0_supp, int *face1_supp,
                                int *face0_orig, int *face1_orig) {
    *supp = *face0_supp = *face1_supp = 0;
    *face0_orig = *face1_orig = 0;
    /* Use coordinate 0 as the split bit. */
    for (int i = 0; i < Z; i++) {
        if (!w[i]) continue;
        (*supp)++;
        if (zeros[i] & 1) (*face1_supp)++;
        else (*face0_supp)++;
    }
    /* origin is on face 0 */
    for (int i = 0; i < Z; i++) if (zeros[i] == 0 && w[i]) *face0_orig = w[i];
}

/* Coupled intersection size |Z(q) ∩ (Z(q) xor v)| */
static int intersection_size(int v) {
    int c = 0;
    for (int i = 0; i < Z; i++) {
        int x = zeros[i];
        int y = x ^ v;
        if (!qval[y]) c++;
    }
    return c;
}

/* Check whether P(x)+P(x+v) isolates the complemented derivative on the face. */
static int sum_isolates(const uint8_t *P, int v, int i) {
    int bit = 1 << i;
    int face_pts[MAXZ];
    int nf = deriv_zeros_face(v, i, face_pts);
    uint8_t sum0 = (uint8_t)((P[0] + P[v]) % 3);
    if (sum0 == 0) return 0;
    for (int t = 0; t < nf; t++) {
        int x = face_pts[t];
        if (x == 0) continue;
        uint8_t s = (uint8_t)((P[x] + P[x ^ v]) % 3);
        if (s != 0) return 0;
    }
    return 1;
}

static int prod_isolates(const uint8_t *P, int v, int i) {
    int face_pts[MAXZ];
    int nf = deriv_zeros_face(v, i, face_pts);
    uint8_t p0 = (uint8_t)((P[0] * P[v]) % 3);
    if (p0 == 0) return 0;
    for (int t = 0; t < nf; t++) {
        int x = face_pts[t];
        if (x == 0) continue;
        uint8_t s = (uint8_t)((P[x] * P[x ^ v]) % 3);
        if (s != 0) return 0;
    }
    return 1;
}

/* Degree of the product polynomial x |-> P(x)P(x+v) on the full cube. */
static int product_degree(const uint8_t *P, int v) {
    uint8_t *R = (uint8_t *)malloc((size_t)NP);
    for (int x = 0; x < NP; x++) R[x] = (uint8_t)((P[x] * P[x ^ v]) % 3);
    int d = f3_degree(R, N);
    free(R);
    return d;
}

static int sum_degree(const uint8_t *P, int v) {
    uint8_t *R = (uint8_t *)malloc((size_t)NP);
    for (int x = 0; x < NP; x++) R[x] = (uint8_t)((P[x] + P[x ^ v]) % 3);
    int d = f3_degree(R, N);
    free(R);
    return d;
}

/* ---------- instance builders ---------- */

static void q_symmetric_elem(int n, int d) {
    N = n; NP = 1 << n; clear_q();
    for (int t = 1; t < NP; t++) {
        int p = popc(t);
        if (p >= 1 && p <= d) {
            /* elementary symmetric: every degree-p monomial, but e_p over F2
               is the sum of all degree-p monomials. */
            if (p <= d) qcof[t] = 1;
        }
    }
    /* Wait: sum_{p=1}^d e_p means every monomial of degree 1..d appears once. */
    eval_q();
}

static void q_single_elem(int n, int r) {
    N = n; NP = 1 << n; clear_q();
    for (int t = 1; t < NP; t++) if (popc(t) == r) qcof[t] = 1;
    eval_q();
}

static void q_one_monomial(int n, int d) {
    N = n; NP = 1 << n; clear_q();
    qcof[(1 << d) - 1] = 1;
    eval_q();
}

static void q_disjoint_monomials(int n, int d) {
    N = n; NP = 1 << n; clear_q();
    int i = 0;
    while (i + d <= n) {
        int mask = 0;
        for (int b = 0; b < d; b++) mask |= 1 << (i + b);
        qcof[mask] = 1;
        i += d;
    }
    eval_q();
}

static void q_two_block_or_parity(void) {
    /* N=10, two blocks of 5, q = parityA OR parityB = pA + pB + pA pB.
       Degree 2. */
    N = 10; NP = 1 << 10; clear_q();
    /* pA = sum_{i<5} x_i, pB similarly. Over F2, pA pB = sum_{i<5,j>=5} x_i x_j. */
    for (int i = 0; i < 5; i++) qcof[1 << i] = 1;
    for (int j = 5; j < 10; j++) qcof[1 << j] = 1;
    for (int i = 0; i < 5; i++) for (int j = 5; j < 10; j++)
        qcof[(1 << i) | (1 << j)] = 1;
    eval_q();
}

static uint32_t rng_state = 2463534242u;
static uint32_t rnd(void) {
    rng_state ^= rng_state << 13;
    rng_state ^= rng_state >> 17;
    rng_state ^= rng_state << 5;
    return rng_state;
}

static void q_random(int n, int d, uint32_t seed) {
    N = n; NP = 1 << n; clear_q();
    rng_state = seed ? seed : 1;
    for (int t = 1; t < NP; t++) {
        int p = popc(t);
        if (p >= 1 && p <= d) qcof[t] = (uint8_t)(rnd() & 1u);
    }
    eval_q();
}

static void q_linear_parity(int n) {
    N = n; NP = 1 << n; clear_q();
    for (int i = 0; i < n; i++) qcof[1 << i] = 1;
    eval_q();
}

/* Check weak-OR for a given F ANF over F3 (coeffs 0,1,2), F(0)=0. */
static int eval_F(const uint8_t *Fcof, int x) {
    int v = 0;
    for (int t = 1; t < NP; t++) if (Fcof[t] && ((t & x) == t))
        v = (v + Fcof[t]) % 3;
    return v;
}

static int is_weak_or_pair(const uint8_t *Fcof) {
    for (int i = 0; i < Z; i++) {
        int x = zeros[i];
        if (x == 0) continue;
        if (eval_F(Fcof, x) == 0) return 0;
    }
    return 1;
}

/* Symmetric F: coeff depends only on degree. */
static int symmetric_partner_exists(int d, uint8_t *out_coeff) {
    /* coeffs a[1..d] in {0,1,2}; F(x) = sum_{r=1}^d a[r] e_r(wt) but over F3
       the monomial sum is C(wt, r) mod 3 times a[r]. */
    int maxc = 1;
    for (int i = 0; i < d; i++) maxc *= 3;
    uint8_t Fcof[MAXP];
    for (int code = 1; code < maxc; code++) {
        memset(Fcof, 0, (size_t)NP);
        int tmp = code;
        int a[8];
        for (int r = 1; r <= d; r++) { a[r] = tmp % 3; tmp /= 3; }
        for (int t = 1; t < NP; t++) {
            int p = popc(t);
            if (p >= 1 && p <= d) Fcof[t] = (uint8_t)a[p];
        }
        if (is_weak_or_pair(Fcof)) {
            if (out_coeff) for (int r = 1; r <= d; r++) out_coeff[r] = (uint8_t)a[r];
            return 1;
        }
    }
    return 0;
}

/* ---------- JSON helpers ---------- */

static FILE *JF;
static int first_item = 1;
static void jsep(void) { if (!first_item) fprintf(JF, ",\n"); first_item = 0; }

static double now_sec(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return ts.tv_sec + ts.tv_nsec * 1e-9;
}

static double T0;
static double LIMIT = 170.0; /* keep under 3 min */

static int timed_out(void) { return (now_sec() - T0) > LIMIT; }

/* Record one structured instance analysis. */
static void analyze_instance(const char *name, int d, int do_deriv, int do_dual, int do_hilbert) {
    int od = origin_degree_on(zeros, Z, N);
    jsep();
    fprintf(JF, "    {\"name\":\"%s\",\"N\":%d,\"d\":%d,\"zeros\":%d,\"origin_degree\":%d",
            name, N, d, Z, od);

    if (do_hilbert && od >= 0) {
        fprintf(JF, ",\"hilbert\":[");
        int kmax = od + 1;
        if (kmax > 6) kmax = 6;
        if (kmax > N) kmax = N;
        for (int k = 0; k <= kmax; k++) {
            int hr = hilbert_rank(zeros, Z, N, k);
            if (k) fprintf(JF, ",");
            fprintf(JF, "%d", hr);
        }
        fprintf(JF, "]");
        int sat = -1;
        for (int k = 0; k <= N && k <= 7; k++) {
            int hr = hilbert_rank(zeros, Z, N, k);
            if (hr == Z) { sat = k; break; }
        }
        fprintf(JF, ",\"hilbert_sat\":%d", sat);
    }

    uint8_t P[MAXP];
    int haveP = 0;
    if (od >= 0 && od <= N && mons_upto(N, od) <= MAXM)
        haveP = find_separator(N, od, P);

    if (do_deriv && haveP) {
        int best_ratio_num = 100000, best_ratio_den = 1;
        int worst_od = -1, best_od = 100000;
        int prod_deg_at_best = -1, prod_deg_max = -1;
        int sum_works = 0, prod_works = 0;
        int dirs = 0;
        int max_inter = 0, min_inter = NP;
        int tight_double = 0;
        /* sample directions: all weight-1, plus a few higher if N small */
        for (int v = 1; v < NP; v++) {
            if (N > 9 && popc(v) > 1) continue;
            if (N > 7 && N <= 9 && popc(v) > 2) continue;
            if (P[v] == 0) continue;
            int i = pick_bit(v);
            int faceZ[MAXZ];
            int nf = deriv_zeros_face(v, i, faceZ);
            /* origin must be a derivative zero: q(0)=0, q(v)=1 because P(v)!=0
               implies v not a zero of q if P isolates. */
            int has0 = 0;
            for (int t = 0; t < nf; t++) if (faceZ[t] == 0) has0 = 1;
            if (!has0) continue;
            /* map face points to N-1 coordinates by deleting bit i */
            int Sred[MAXZ];
            int nred = N - 1;
            for (int t = 0; t < nf; t++) {
                int x = faceZ[t];
                int y = 0, b = 0;
                for (int k = 0; k < N; k++) if (k != i) {
                    if (x & (1 << k)) y |= 1 << b;
                    b++;
                }
                Sred[t] = y;
            }
            int dod = origin_degree_on(Sred, nf, nred);
            int pd = product_degree(P, v);
            int sd = sum_degree(P, v);
            int si = sum_isolates(P, v, i);
            int pi = prod_isolates(P, v, i);
            int inter = intersection_size(v);
            if (inter > max_inter) max_inter = inter;
            if (inter < min_inter) min_inter = inter;
            dirs++;
            if (si) sum_works++;
            if (pi) prod_works++;
            if (dod >= 0) {
                if (dod < best_od) { best_od = dod; prod_deg_at_best = pd; }
                if (dod > worst_od) worst_od = dod;
                if (od > 0 && dod * best_ratio_den > best_ratio_num * od) {
                    /* track max dod/od */
                }
                if (od > 0 && dod >= 2 * od) tight_double++;
            }
            (void)sd;
        }
        if (best_od == 100000) best_od = -1;
        fprintf(JF, ",\"deriv_dirs\":%d,\"deriv_od_min\":%d,\"deriv_od_max\":%d",
                dirs, best_od, worst_od);
        fprintf(JF, ",\"product_deg_at_min_deriv\":%d,\"sum_isolates_count\":%d,\"prod_isolates_count\":%d",
                prod_deg_at_best, sum_works, prod_works);
        fprintf(JF, ",\"tight_double_dirs\":%d,\"inter_min\":%d,\"inter_max\":%d",
                tight_double, min_inter == NP ? -1 : min_inter, max_inter);
        if (od > 0 && best_od >= 0)
            fprintf(JF, ",\"min_deriv_over_od_x100\":%d", (best_od * 100) / od);
        if (od > 0 && worst_od >= 0)
            fprintf(JF, ",\"max_deriv_over_od_x100\":%d", (worst_od * 100) / od);
        (void)best_ratio_num;
    }

    if (do_dual && od > 0) {
        uint8_t w[MAXZ];
        int k = od - 1;
        int ok = extract_dual(zeros, Z, N, k, w);
        fprintf(JF, ",\"dual_found\":%s,\"dual_k\":%d", ok ? "true" : "false", k);
        if (ok) {
            int supp, f0, f1, o0, o1;
            restrict_dual_stats(w, k, &supp, &f0, &f1, &o0, &o1);
            fprintf(JF, ",\"dual_support\":%d,\"dual_face0\":%d,\"dual_face1\":%d",
                    supp, f0, f1);
            /* branching proxy: (face0+face1)/max(face0,face1) */
            int mx = f0 > f1 ? f0 : f1;
            if (mx > 0)
                fprintf(JF, ",\"dual_branch_x100\":%d", ((f0 + f1) * 100) / mx);
            /* verify dual moments quickly */
            int bad = 0;
            int mons[MAXM];
            int m = collect_mons(N, k, mons);
            int origin_pos = -1;
            for (int i = 0; i < Z; i++) if (zeros[i] == 0) origin_pos = i;
            if (origin_pos < 0 || w[origin_pos] != 1) bad = 1;
            for (int j = 0; j < m && !bad; j++) {
                int s = 0;
                for (int i = 0; i < Z; i++) if (w[i] && mon_eval(mons[j], zeros[i]))
                    s = (s + w[i]) % 3;
                if (s) bad = 1;
            }
            fprintf(JF, ",\"dual_moments_ok\":%s", bad ? "false" : "true");
        }
    }

    fprintf(JF, "}");
}

int main(int argc, char **argv) {
    T0 = now_sec();
    const char *outpath = "results.json";
    if (argc > 1) outpath = argv[1];
    JF = fopen(outpath, "w");
    if (!JF) { perror("fopen"); return 1; }
    fprintf(JF, "{\n  \"engine\":\"wave33c\",\n  \"instances\":[\n");
    first_item = 1;

    /* Structured instances, small enough for exact origin degree. */
    q_linear_parity(5); analyze_instance("parity_N5", 1, 1, 1, 1);
    q_linear_parity(7); analyze_instance("parity_N7", 1, 1, 1, 1);
    q_one_monomial(6, 2); analyze_instance("monomial2_N6", 2, 1, 1, 1);
    q_one_monomial(8, 3); analyze_instance("monomial3_N8", 3, 1, 1, 1);
    q_disjoint_monomials(8, 2); analyze_instance("disjoint2_N8", 2, 1, 1, 1);
    q_disjoint_monomials(9, 3); analyze_instance("disjoint3_N9", 3, 1, 1, 1);
    q_single_elem(7, 2); analyze_instance("e2_N7", 2, 1, 1, 1);
    q_single_elem(8, 3); analyze_instance("e3_N8", 3, 1, 1, 1);
    q_symmetric_elem(7, 2); analyze_instance("sym_e1e2_N7", 2, 1, 1, 1);
    q_symmetric_elem(8, 3); analyze_instance("sym_e1e2e3_N8", 3, 1, 1, 1);
    q_symmetric_elem(9, 3); analyze_instance("sym_e1e2e3_N9", 3, 1, 1, 1);
    if (!timed_out()) { q_two_block_or_parity(); analyze_instance("two_block_N10_d2", 2, 1, 1, 1); }

    /* Random samples: track min origin degree. */
    fprintf(JF, "\n  ],\n  \"random_min_origin\":[\n");
    first_item = 1;
    int configs[][3] = {
        {6, 2, 40}, {7, 2, 40}, {8, 2, 30},
        {7, 3, 40}, {8, 3, 30}, {9, 3, 16},
        {8, 4, 20}, {9, 4, 12},
        {0, 0, 0}
    };
    for (int c = 0; configs[c][0]; c++) {
        if (timed_out()) break;
        int n = configs[c][0], d = configs[c][1], samples = configs[c][2];
        int min_od = 99, max_od = -1, sum_od = 0, cnt = 0;
        int min_seed = 0;
        for (int s = 1; s <= samples; s++) {
            if (timed_out()) break;
            q_random(n, d, 1000u * (uint32_t)n + 100u * (uint32_t)d + (uint32_t)s);
            int od = origin_degree_on(zeros, Z, N);
            if (od < 0) continue;
            sum_od += od; cnt++;
            if (od < min_od) { min_od = od; min_seed = s; }
            if (od > max_od) max_od = od;
        }
        jsep();
        fprintf(JF, "    {\"N\":%d,\"d\":%d,\"samples\":%d,\"min_od\":%d,\"max_od\":%d,\"avg_od_x100\":%d,\"min_seed\":%d,\"design_floor\":%d}",
                n, d, cnt, min_od, max_od, cnt ? (sum_od * 100) / cnt : -1, min_seed,
                (n - d) / (1 << d));
        /* re-analyze the min-od random instance */
        if (cnt && !timed_out()) {
            /* stash min analysis in instances? skip to save time; record name only */
        }
    }

    /* Derivative ratio scan on random cubics/quartics. */
    fprintf(JF, "\n  ],\n  \"ratio_scan\":[\n");
    first_item = 1;
    int rconf[][3] = {{7, 2, 12}, {8, 3, 10}, {8, 2, 10}, {7, 3, 12}, {0, 0, 0}};
    int global_max_ratio_x100 = 0;
    int global_tight = 0;
    int global_sum_works = 0;
    int global_dirs = 0;
    for (int c = 0; rconf[c][0]; c++) {
        if (timed_out()) break;
        int n = rconf[c][0], d = rconf[c][1], samples = rconf[c][2];
        int max_rx = 0, min_rx = 100000, tight = 0, sumw = 0, dirs_tot = 0, cnt = 0;
        int max_prod_over = 0;
        for (int s = 1; s <= samples; s++) {
            if (timed_out()) break;
            q_random(n, d, 9000u + 100u * (uint32_t)n + 10u * (uint32_t)d + (uint32_t)s);
            int od = origin_degree_on(zeros, Z, N);
            if (od <= 0) continue;
            uint8_t P[MAXP];
            if (!find_separator(N, od, P)) continue;
            int local_max = 0, local_min = 100000;
            for (int v = 1; v < NP; v++) {
                if (popc(v) > 1) continue;
                if (P[v] == 0) continue;
                int i = pick_bit(v);
                int faceZ[MAXZ];
                int nf = deriv_zeros_face(v, i, faceZ);
                int Sred[MAXZ];
                int nred = N - 1;
                int has0 = 0;
                for (int t = 0; t < nf; t++) {
                    int x = faceZ[t];
                    if (x == 0) has0 = 1;
                    int y = 0, b = 0;
                    for (int k = 0; k < N; k++) if (k != i) {
                        if (x & (1 << k)) y |= 1 << b;
                        b++;
                    }
                    Sred[t] = y;
                }
                if (!has0) continue;
                int dod = origin_degree_on(Sred, nf, nred);
                int pd = product_degree(P, v);
                int si = sum_isolates(P, v, i);
                dirs_tot++;
                if (si) sumw++;
                if (dod < 0) continue;
                int rx = (dod * 100) / od;
                if (rx > local_max) local_max = rx;
                if (rx < local_min) local_min = rx;
                if (dod >= 2 * od) tight++;
                if (od > 0 && pd > max_prod_over) max_prod_over = pd; /* raw */
                if (pd >= 2 * od) max_prod_over = pd;
            }
            if (local_min == 100000) continue;
            cnt++;
            if (local_max > max_rx) max_rx = local_max;
            if (local_min < min_rx) min_rx = local_min;
        }
        if (min_rx == 100000) min_rx = -1;
        jsep();
        fprintf(JF, "    {\"N\":%d,\"d\":%d,\"samples_ok\":%d,\"max_deriv_over_od_x100\":%d,\"min_best_deriv_over_od_x100\":%d,\"tight_double\":%d,\"sum_isolates\":%d,\"dirs\":%d}",
                n, d, cnt, max_rx, min_rx, tight, sumw, dirs_tot);
        if (max_rx > global_max_ratio_x100) global_max_ratio_x100 = max_rx;
        global_tight += tight;
        global_sum_works += sumw;
        global_dirs += dirs_tot;
    }

    /* Symmetric partner existence / N growth for small d. */
    fprintf(JF, "\n  ],\n  \"symmetric_partners\":[\n");
    first_item = 1;
    for (int d = 2; d <= 4; d++) {
        int last_ok = 0, first_fail = -1;
        int nmax = (d == 2) ? 10 : (d == 3 ? 12 : 12);
        for (int n = d; n <= nmax; n++) {
            if (timed_out()) break;
            q_symmetric_elem(n, d);
            uint8_t coeff[8];
            int ok = symmetric_partner_exists(d, coeff);
            if (ok) last_ok = n;
            else if (first_fail < 0 && last_ok) first_fail = n;
            jsep();
            fprintf(JF, "    {\"d\":%d,\"N\":%d,\"zeros\":%d,\"sym_partner\":%s}",
                    d, n, Z, ok ? "true" : "false");
        }
        (void)first_fail;
    }

    /* Explicit sum-separator counterexample search on parity. */
    fprintf(JF, "\n  ],\n  \"sum_obstruction\":");
    q_linear_parity(5);
    {
        int od = origin_degree_on(zeros, Z, N);
        uint8_t P[MAXP];
        int have = find_separator(N, od, P);
        int sum_fail = 0, prod_ok = 0, checked = 0;
        int example_v = -1;
        if (have) {
            for (int v = 1; v < NP; v++) {
                if (P[v] == 0) continue;
                int i = pick_bit(v);
                checked++;
                if (prod_isolates(P, v, i)) prod_ok++;
                if (!sum_isolates(P, v, i)) { sum_fail++; if (example_v < 0) example_v = v; }
            }
        }
        fprintf(JF, "{\"N\":5,\"origin_degree\":%d,\"checked_dirs\":%d,\"prod_ok\":%d,\"sum_fail\":%d,\"example_v\":%d}",
                od, checked, prod_ok, sum_fail, example_v);
    }

    /* Coupled F: for two-block witness, check F(x)F(x+v) degree vs d. */
    fprintf(JF, ",\n  \"elapsed_sec\":%.3f,\n", now_sec() - T0);
    fprintf(JF, "  \"global_max_ratio_x100\":%d,\n", global_max_ratio_x100);
    fprintf(JF, "  \"global_tight_double\":%d,\n", global_tight);
    fprintf(JF, "  \"global_sum_isolates\":%d,\n", global_sum_works);
    fprintf(JF, "  \"global_dirs\":%d,\n", global_dirs);
    fprintf(JF, "  \"timed_out\":%s\n}\n", timed_out() ? "true" : "false");
    fclose(JF);
    fprintf(stderr, "engine done in %.2fs timed_out=%d\n", now_sec() - T0, timed_out());
    return 0;
}
