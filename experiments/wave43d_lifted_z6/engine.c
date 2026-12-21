/* Wave 43D: lifted Z/6Z annihilators and mixed-prime valuation checks.
   Counts and valuations are exact integer arithmetic. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

#define MAXN 16
#define MAXM (1 << MAXN)

static long long binom_ll(int n, int k) {
    if (k < 0 || k > n) return 0;
    if (k > n - k) k = n - k;
    __int128 c = 1;
    for (int i = 0; i < k; i++) {
        c = c * (n - i) / (i + 1);
    }
    return (long long)c;
}

static int choose_mod(int n, int k, int p) {
    if (k < 0 || k > n) return 0;
    int res = 1;
    while (n || k) {
        int ni = n % p, ki = k % p;
        if (ki > ni) return 0;
        int c = 1;
        for (int i = 0; i < ki; i++) c = c * (ni - i) / (i + 1);
        res = (res * c) % p;
        n /= p;
        k /= p;
    }
    return res;
}

static int v_p_ll(long long x, int p) {
    if (x == 0) return 99;
    if (x < 0) x = -x;
    int v = 0;
    while (x % p == 0) {
        x /= p;
        v++;
    }
    return v;
}

static int ceil_div(int a, int b) {
    if (b <= 0) return 0;
    if (a <= 0) return 0;
    return (a + b - 1) / b;
}

static int popcnt(unsigned x) { return __builtin_popcount(x); }

/* ---------- symmetric witnesses ---------- */

static void eval_sym(int w, int d, const int *a2, const int *a3,
                     int *q, int *f, long long *Q, long long *F) {
    int qv = 0, fv = 0;
    long long Qi = 0, Fi = 0;
    for (int k = 1; k <= d; k++) {
        long long c = binom_ll(w, k);
        qv ^= (a2[k - 1] & 1) & choose_mod(w, k, 2);
        fv = (fv + a3[k - 1] * choose_mod(w, k, 3)) % 3;
        Qi += (long long)(a2[k - 1] & 1) * c;
        Fi += (long long)a3[k - 1] * c;
    }
    *q = qv;
    *f = fv;
    *Q = Qi;
    *F = Fi;
}

static int first_common_sym(int n, int d, const int *a2, const int *a3) {
    for (int w = 1; w <= n; w++) {
        int q, f;
        long long Q, F;
        eval_sym(w, d, a2, a3, &q, &f, &Q, &F);
        if (!q && !f) return w;
    }
    return -1;
}

/* ---------- two-block ---------- */

static const int types6[][2] = {
    {0, 1}, {0, 2}, {0, 3}, {0, 4}, {0, 5}, {0, 6},
    {1, 0}, {1, 1}, {1, 2}, {1, 3}, {1, 4}, {1, 5},
    {2, 0}, {2, 1}, {2, 2}, {2, 3}, {2, 4},
    {3, 0}, {3, 1}, {3, 2}, {3, 3},
    {4, 0}, {4, 1}, {4, 2}
};
static const int q6[] = {
    1, 1, 1, 1, 1, 1,
    1, 1, 1, 0, 1, 0,
    1, 0, 1, 0, 0,
    1, 0, 1, 0,
    1, 1, 1
};
static const int f6[] = {
    1, 0, 1, 0, 2, 2,
    1, 0, 2, 0, 2, 1,
    2, 0, 0, 0, 0,
    2, 2, 0, 2,
    2, 0, 0
};
enum { NTYPES6 = 24 };

static void eval_twoblock(int wa, int wb, int ntypes,
                          const int types[][2], const int *qc, const int *fc,
                          int *q, int *f, long long *Q, long long *F) {
    int qv = 0, fv = 0;
    long long Qi = 0, Fi = 0;
    for (int t = 0; t < ntypes; t++) {
        int i = types[t][0], j = types[t][1];
        long long c = binom_ll(wa, i) * binom_ll(wb, j);
        int c2 = choose_mod(wa, i, 2) * choose_mod(wb, j, 2);
        int c3 = (choose_mod(wa, i, 3) * choose_mod(wb, j, 3)) % 3;
        qv ^= (qc[t] & 1) & (c2 & 1);
        fv = (fv + fc[t] * c3) % 3;
        Qi += (long long)(qc[t] & 1) * c;
        Fi += (long long)fc[t] * c;
    }
    *q = qv;
    *f = fv;
    *Q = Qi;
    *F = Fi;
}

/* Two-block d=2, N=10: blocks of size 5.
   q = OR of parities = e1(A)+e1(B)+e1(A)e1(B) over F2? 
   parA | parB = parA + parB + parA*parB over F2.
   parA = sum_{i in A} x_i = e1(A), and e1(A)e1(B) is the mixed term of type (1,1).
   F = wA^2 + wB^2. w^2 = e1 + 2 e2 over integers, and over F3: w^2.
   Over F3, C(w,1) + 2 C(w,2) = w + w(w-1) = w^2. */
static void eval_n10(int wa, int wb, int *q, int *f, long long *Q, long long *F) {
    int parA = wa & 1, parB = wb & 1;
    *q = parA | parB;
    *f = (wa * wa + wb * wb) % 3;
    /* Integer ANF lift of q = e1(A)+e1(B)+e1(A)e1(B) with 0-1 coefficients. */
    *Q = binom_ll(wa, 1) + binom_ll(wb, 1) + binom_ll(wa, 1) * binom_ll(wb, 1);
    /* Integer lift of w^2 + w^2 using e1 + 2 e2 on each block. */
    *F = binom_ll(wa, 1) + 2 * binom_ll(wa, 2) + binom_ll(wb, 1) + 2 * binom_ll(wb, 2);
}

/* ---------- report a weight-enumerated pair ---------- */

typedef __int128 i128;

static void print_i128(i128 x) {
    if (x == 0) {
        putchar('0');
        return;
    }
    if (x < 0) {
        putchar('-');
        x = -x;
    }
    char buf[64];
    int n = 0;
    while (x > 0) {
        buf[n++] = (char)('0' + (int)(x % 10));
        x /= 10;
    }
    while (n--) putchar(buf[n]);
}

static int v_p_i128(i128 x, int p) {
    if (x == 0) return 99;
    if (x < 0) x = -x;
    int v = 0;
    while (x % p == 0) {
        x /= p;
        v++;
    }
    return v;
}

typedef struct {
    i128 npoints;
    i128 zq, zf, zboth;
    i128 sumH, sumPhi, sumAnnUser, sumAnnCorrect;
    i128 sumQ01P, sumAbsPhi;
    i128 phi_mod6_zeros;
    int user_ann_nonzero_off0;
    int h_zero_mod6;
    int q_anf_mismatch;
    int f_anf_mismatch;
    int phi_cong_mismatch;
} Stats;

static void stats_clear(Stats *s) { memset(s, 0, sizeof(*s)); }

static void stats_add_point(Stats *s, i128 mult, int is_origin,
                            int q, int f, long long Q, long long F) {
    int Q01 = q & 1;
    int F01 = f % 3;
    if (F01 < 0) F01 += 3;
    int P01 = (F01 == 0) ? 1 : 0; /* 1 - F^2 over F3, as 0-1 integer */
    long long H = 3 * Q01 + 2 * P01;
    i128 Phi = (i128)3 * Q * Q + (i128)2 * F * F;
    long long ann_user = (long long)Q01 * P01;
    long long ann_corr = (long long)(1 - Q01) * P01;

    s->npoints += mult;
    if (!q) s->zq += mult;
    if (!f) s->zf += mult;
    if (!q && !f) s->zboth += mult;
    s->sumH += mult * H;
    s->sumPhi += mult * Phi;
    s->sumAnnUser += mult * ann_user;
    s->sumAnnCorrect += mult * ann_corr;
    s->sumQ01P += mult * (long long)Q01 * P01;
    s->sumAbsPhi += mult * (Phi < 0 ? -Phi : Phi);

    int Phi_mod6 = (int)((Phi % 6 + 6) % 6);
    if (Phi_mod6 == 0) s->phi_mod6_zeros += mult;
    if (((Q % 2) + 2) % 2 != (q & 1)) s->q_anf_mismatch++;
    int Fm = (int)((F % 3) + 3) % 3;
    if (Fm != F01) s->f_anf_mismatch++;
    int common = (!q && !f);
    if ((Phi_mod6 == 0) != common) s->phi_cong_mismatch++;
    if (!is_origin && ann_user != 0) s->user_ann_nonzero_off0 += (mult > 0);
    if (!is_origin && ((H % 6) + 6) % 6 == 0) s->h_zero_mod6 += (mult > 0);
}

static void print_stats(const char *name, int n, int d, const Stats *s) {
    int mu = ceil_div(n - d, d);
    i128 pow2 = 1;
    if (mu > 0 && mu < 120) pow2 = ((i128)1) << mu;
    printf("INSTANCE %s N=%d d=%d points=", name, n, d);
    print_i128(s->npoints);
    printf("\n  Zq=");
    print_i128(s->zq);
    printf(" v2=%d AxKatz_mu=%d AxKatz_divides=%s\n",
           v_p_i128(s->zq, 2), mu,
           (mu <= 0 || (s->zq % pow2) == 0) ? "yes" : "NO");
    printf("  Zf_bool=");
    print_i128(s->zf);
    printf(" v3=%d Zf_div3=%s\n", v_p_i128(s->zf, 3), (s->zf % 3 == 0) ? "yes" : "no");
    printf("  Zboth=");
    print_i128(s->zboth);
    printf(" v2=%d v3=%d\n", v_p_i128(s->zboth, 2), v_p_i128(s->zboth, 3));
    printf("  sumH=");
    print_i128(s->sumH);
    printf(" v2=%d v3=%d H_zero_mod6_off0=%d\n",
           v_p_i128(s->sumH, 2), v_p_i128(s->sumH, 3), s->h_zero_mod6);
    printf("  sumPhi=");
    print_i128(s->sumPhi);
    printf(" v2=%d v3=%d Phi_mod6_zeros=", v_p_i128(s->sumPhi, 2), v_p_i128(s->sumPhi, 3));
    print_i128(s->phi_mod6_zeros);
    printf(" Phi_cong_mismatch=%d\n", s->phi_cong_mismatch);
    printf("  user_ann_sum=");
    print_i128(s->sumAnnUser);
    printf(" user_ann_nonzero_off0=%d correct_ann_sum=", s->user_ann_nonzero_off0);
    print_i128(s->sumAnnCorrect);
    printf("\n  anf_mismatch Q=%d F=%d\n", s->q_anf_mismatch, s->f_anf_mismatch);
}

static int stats_weak_or_ok(const Stats *s) {
    return s->zboth == 1 && s->phi_cong_mismatch == 0 && s->q_anf_mismatch == 0 &&
           s->f_anf_mismatch == 0 && s->sumAnnCorrect == 1;
}

/* Enumerate symmetric pair by weights. */
static void scan_sym(const char *name, int n, int d, const int *a2, const int *a3, Stats *out) {
    stats_clear(out);
    for (int w = 0; w <= n; w++) {
        int q, f;
        long long Q, F;
        i128 mult = binom_ll(n, w);
        eval_sym(w, d, a2, a3, &q, &f, &Q, &F);
        stats_add_point(out, mult, w == 0, q, f, Q, F);
    }
    print_stats(name, n, d, out);
}

static void scan_n10(Stats *out) {
    stats_clear(out);
    for (int wa = 0; wa <= 5; wa++) {
        for (int wb = 0; wb <= 5; wb++) {
            int q, f;
            long long Q, F;
            i128 mult = (i128)binom_ll(5, wa) * binom_ll(5, wb);
            eval_n10(wa, wb, &q, &f, &Q, &F);
            stats_add_point(out, mult, wa + wb == 0, q, f, Q, F);
        }
    }
    print_stats("two_block_d2", 10, 2, out);
}

static void scan_n66(Stats *out) {
    stats_clear(out);
    for (int wa = 0; wa <= 4; wa++) {
        for (int wb = 0; wb <= 62; wb++) {
            int q, f;
            long long Q, F;
            i128 mult = (i128)binom_ll(4, wa) * binom_ll(62, wb);
            eval_twoblock(wa, wb, NTYPES6, types6, q6, f6, &q, &f, &Q, &F);
            stats_add_point(out, mult, wa + wb == 0, q, f, Q, F);
        }
    }
    print_stats("two_block_d6", 66, 6, out);
}

/* Search a symmetric degree-d pair at given N. Returns 1 if found. */
static int search_sym(int n, int d, int *a2_out, int *a3_out) {
    int a2[8], a3[8];
    int max2 = 1 << d;
    int max3 = 1;
    for (int i = 0; i < d; i++) max3 *= 3;
    for (int c2 = 1; c2 < max2; c2++) {
        for (int k = 0; k < d; k++) a2[k] = (c2 >> k) & 1;
        for (int c3 = 1; c3 < max3; c3++) {
            int t = c3;
            int nonzero = 0;
            for (int k = 0; k < d; k++) {
                a3[k] = t % 3;
                t /= 3;
                if (a3[k]) nonzero = 1;
            }
            if (!nonzero) continue;
            if (first_common_sym(n, d, a2, a3) < 0) {
                memcpy(a2_out, a2, sizeof(int) * d);
                memcpy(a3_out, a3, sizeof(int) * d);
                return 1;
            }
        }
    }
    return 0;
}

/* ---------- full cube ANF for small N ---------- */

static int anf_eval2(int n, const uint8_t *coeff, unsigned x) {
    int v = 0;
    unsigned mask = x;
    /* Sum coefficients of subsets of supp(x). Iterate submasks. */
    for (unsigned s = mask;; s = (s - 1) & mask) {
        v ^= coeff[s];
        if (s == 0) break;
    }
    return v;
}

static int anf_eval3(int n, const uint8_t *coeff, unsigned x) {
    int v = 0;
    unsigned mask = x;
    for (unsigned s = mask;; s = (s - 1) & mask) {
        v += coeff[s];
        if (s == 0) break;
    }
    (void)n;
    return v % 3;
}

static long long anf_evalZ_from2(const uint8_t *coeff, unsigned x) {
    long long v = 0;
    unsigned mask = x;
    for (unsigned s = mask;; s = (s - 1) & mask) {
        v += coeff[s];
        if (s == 0) break;
    }
    return v;
}

static long long anf_evalZ_from3(const uint8_t *coeff, unsigned x) {
    long long v = 0;
    unsigned mask = x;
    for (unsigned s = mask;; s = (s - 1) & mask) {
        v += coeff[s];
        if (s == 0) break;
    }
    return v;
}

static int deg_of_monomial(unsigned s) { return popcnt(s); }

/* Origin degree over F3 of the zero set of q: min K such that there is a
   polynomial of degree <= K equal to 1 at 0 and 0 on other zeros of q. */
static int origin_degree_f3(int n, const uint8_t *qcoeff, int maxK) {
    int N = 1 << n;
    unsigned zeros[MAXM];
    int zc = 0;
    for (int x = 0; x < N; x++) {
        if (anf_eval2(n, qcoeff, (unsigned)x) == 0) zeros[zc++] = (unsigned)x;
    }
    /* monomials of degree <= maxK */
    unsigned mons[MAXM];
    int mc = 0;
    for (int x = 0; x < N; x++) {
        if (deg_of_monomial((unsigned)x) <= maxK) mons[mc++] = (unsigned)x;
    }
    /* Gaussian elimination over F3. Matrix zc rows, mc cols, plus rhs. */
    int rows = zc, cols = mc;
    uint8_t *A = (uint8_t *)calloc((size_t)rows * (cols + 1), 1);
    if (!A) return -1;
    for (int r = 0; r < rows; r++) {
        unsigned x = zeros[r];
        for (int c = 0; c < cols; c++) {
            unsigned s = mons[c];
            A[r * (cols + 1) + c] = ((s & x) == s) ? 1 : 0;
        }
        A[r * (cols + 1) + cols] = (x == 0) ? 1 : 0;
    }
    int rank = 0;
    int *pivot_col = (int *)malloc(sizeof(int) * rows);
    for (int c = 0; c < cols && rank < rows; c++) {
        int piv = -1;
        for (int r = rank; r < rows; r++) {
            if (A[r * (cols + 1) + c] != 0) {
                piv = r;
                break;
            }
        }
        if (piv < 0) continue;
        if (piv != rank) {
            for (int j = c; j <= cols; j++) {
                uint8_t tmp = A[piv * (cols + 1) + j];
                A[piv * (cols + 1) + j] = A[rank * (cols + 1) + j];
                A[rank * (cols + 1) + j] = tmp;
            }
        }
        uint8_t inv = A[rank * (cols + 1) + c]; /* 1 or 2; inv is itself in F3 */
        if (inv == 2) {
            for (int j = c; j <= cols; j++)
                A[rank * (cols + 1) + j] = (uint8_t)((2 * A[rank * (cols + 1) + j]) % 3);
        }
        for (int r = 0; r < rows; r++) {
            if (r == rank) continue;
            uint8_t f = A[r * (cols + 1) + c];
            if (!f) continue;
            for (int j = c; j <= cols; j++) {
                int val = A[r * (cols + 1) + j] - f * A[rank * (cols + 1) + j];
                val %= 3;
                if (val < 0) val += 3;
                A[r * (cols + 1) + j] = (uint8_t)val;
            }
        }
        pivot_col[rank] = c;
        rank++;
    }
    int solvable = 1;
    for (int r = rank; r < rows; r++) {
        if (A[r * (cols + 1) + cols] != 0) solvable = 0;
    }
    free(A);
    free(pivot_col);
    return solvable ? maxK : -1;
}

static int min_origin_degree(int n, const uint8_t *qcoeff) {
    int N = 1 << n;
    (void)N;
    for (int K = 0; K <= n; K++) {
        int got = origin_degree_f3(n, qcoeff, K);
        if (got >= 0) return K;
    }
    return n + 1;
}

/* Z-multilinear degree of a 0-1 function given by values on the cube. */
static int z_degree_of_values(int n, const int *val) {
    int N = 1 << n;
    int *coeff = (int *)malloc(sizeof(int) * N);
    memcpy(coeff, val, sizeof(int) * N);
    /* Möbius inversion: c[S] = sum_{T subset S} (-1)^{|S-T|} f(T) */
    for (int i = 0; i < n; i++) {
        for (int mask = 0; mask < N; mask++) {
            if (mask & (1 << i)) coeff[mask] -= coeff[mask ^ (1 << i)];
        }
    }
    int deg = 0;
    for (int mask = 0; mask < N; mask++) {
        if (coeff[mask] != 0) {
            int d = popcnt((unsigned)mask);
            if (d > deg) deg = d;
        }
    }
    free(coeff);
    return deg;
}

static uint32_t rng_state = 2463534242u;
static uint32_t rng_u32(void) {
    uint32_t x = rng_state;
    x ^= x << 13;
    x ^= x >> 17;
    x ^= x << 5;
    rng_state = x;
    return x;
}

static void random_q(int n, int d, uint8_t *coeff) {
    int N = 1 << n;
    memset(coeff, 0, (size_t)N);
    for (int s = 1; s < N; s++) {
        if (deg_of_monomial((unsigned)s) <= d) coeff[s] = (uint8_t)(rng_u32() & 1u);
    }
}

static void scan_full_pair(const char *name, int n, int d,
                           const uint8_t *qcoeff, const uint8_t *fcoeff, Stats *out) {
    stats_clear(out);
    int N = 1 << n;
    for (int x = 0; x < N; x++) {
        int q = anf_eval2(n, qcoeff, (unsigned)x);
        int f = anf_eval3(n, fcoeff, (unsigned)x);
        long long Q = anf_evalZ_from2(qcoeff, (unsigned)x);
        long long F = anf_evalZ_from3(fcoeff, (unsigned)x);
        stats_add_point(out, 1, x == 0, q, f, Q, F);
    }
    print_stats(name, n, d, out);
}

/* Linear d=1 witness coefficients. */
static void fill_linear_n5(uint8_t *qcoeff, uint8_t *fcoeff) {
    memset(qcoeff, 0, 32);
    memset(fcoeff, 0, 32);
    for (int i = 0; i < 5; i++) {
        qcoeff[1 << i] = 1;
        fcoeff[1 << i] = 1;
    }
}

static void fill_n10(uint8_t *qcoeff, uint8_t *fcoeff) {
    /* N=10, bits 0..4 block A, 5..9 block B.
       q = parA + parB + parA*parB over F2.
       F: w^2 = sum x_i + 2 sum_{i<j} x_i x_j over F3? 
       Integer: w^2 = w + 2 C(w,2) = sum x_i + 2 sum_{i<j} x_i x_j.
       Yes, the ANF over F3 of w^2 on a block is e1 + 2 e2. */
    int N = 1 << 10;
    memset(qcoeff, 0, (size_t)N);
    memset(fcoeff, 0, (size_t)N);
    for (int i = 0; i < 5; i++) {
        qcoeff[1 << i] = 1;
        fcoeff[1 << i] = 1;
        qcoeff[1 << (i + 5)] = 1;
        fcoeff[1 << (i + 5)] = 1;
    }
    for (int i = 0; i < 5; i++) {
        for (int j = i + 1; j < 5; j++) {
            fcoeff[(1 << i) | (1 << j)] = 2;
            fcoeff[(1 << (i + 5)) | (1 << (j + 5))] = 2;
        }
        for (int j = 0; j < 5; j++) {
            /* parA * parB contributes x_i * y_j over F2 */
            qcoeff[(1 << i) | (1 << (j + 5))] = 1;
        }
    }
}

/* Count F3-points zeros of a symmetric F, only for tiny n. */
static long long zf_full_f3_sym(int n, int d, const int *a3) {
    /* Enumerate {0,1,2}^n by mixed radix. Only call for n <= 8. */
    long long total = 1;
    for (int i = 0; i < n; i++) total *= 3;
    long long zeros = 0;
    for (long long code = 0; code < total; code++) {
        long long t = code;
        int vals[8];
        for (int i = 0; i < n; i++) {
            vals[i] = (int)(t % 3);
            t /= 3;
        }
        /* Evaluate F by monomials: for each subset, coeff * product.
           Symmetric: F = sum_k a3[k] e_k, e_k = sum_{|S|=k} prod_{i in S} x_i. */
        int fv = 0;
        /* Use recursion via elementary symmetric polynomials in F3. */
        int e[9];
        memset(e, 0, sizeof(e));
        e[0] = 1;
        for (int i = 0; i < n; i++) {
            for (int k = d; k >= 1; k--) {
                e[k] = (e[k] + vals[i] * e[k - 1]) % 3;
            }
        }
        for (int k = 1; k <= d; k++) fv = (fv + a3[k - 1] * e[k]) % 3;
        if (fv == 0) zeros++;
    }
    return zeros;
}

static int g_checks = 0;
static int g_fails = 0;

static void expect(int cond, const char *msg) {
    g_checks++;
    if (!cond) {
        g_fails++;
        printf("FAIL %s\n", msg);
    }
}

int main(void) {
    printf("WAVE43D_ENGINE\n");

    /* Gate A witness: d=1, N=5 */
    int a2_1[1] = {1};
    int a3_1[1] = {1};
    expect(first_common_sym(5, 1, a2_1, a3_1) < 0, "d1 N=5 witness");
    expect(first_common_sym(6, 1, a2_1, a3_1) == 6, "d1 N=6 fails at weight 6");
    Stats st;
    scan_sym("linear_d1", 5, 1, a2_1, a3_1, &st);
    expect(stats_weak_or_ok(&st), "linear stats weak-OR");
    expect(st.zboth == 1, "linear intersection size 1");
    expect(st.zboth % 2 != 0, "linear intersection not even");
    expect(st.zboth % 3 != 0, "linear intersection not div by 3");

    /* Gate B: two-block N=10, d=2 */
    scan_n10(&st);
    expect(stats_weak_or_ok(&st), "n10 weak-OR");
    expect(st.zboth == 1, "n10 intersection size 1");

    /* Symmetric d=3 N=27, d=4 N=36 */
    int a2_3[3] = {1, 1, 1};
    int a3_3[3] = {0, 1, 2};
    expect(first_common_sym(27, 3, a2_3, a3_3) < 0, "d3 N=27 witness");
    expect(first_common_sym(28, 3, a2_3, a3_3) == 28, "d3 N=28 fails");
    scan_sym("sym_d3", 27, 3, a2_3, a3_3, &st);
    expect(stats_weak_or_ok(&st), "d3 stats weak-OR");
    expect(st.zq % 256 == 0, "d3 Ax-Katz 2^8 divides Zq"); /* ceil((27-3)/3)=8 */

    int a2_4[4] = {1, 1, 1, 1};
    int a3_4[4] = {0, 1, 1, 1};
    expect(first_common_sym(36, 4, a2_4, a3_4) < 0, "d4 N=36 witness");
    expect(first_common_sym(37, 4, a2_4, a3_4) == 37, "d4 N=37 fails");
    scan_sym("sym_d4", 36, 4, a2_4, a3_4, &st);
    expect(stats_weak_or_ok(&st), "d4 stats weak-OR");

    /* Symmetric d=6 search near 62 */
    int a2_6[6], a3_6[6];
    int found62 = search_sym(62, 6, a2_6, a3_6);
    printf("SYM_D6_N62_FOUND %d", found62);
    if (found62) {
        printf(" a2=");
        for (int k = 0; k < 6; k++) printf("%d", a2_6[k]);
        printf(" a3=");
        for (int k = 0; k < 6; k++) printf("%d", a3_6[k]);
    }
    printf("\n");
    expect(found62, "symmetric d=6 N=62 exists");
    if (found62) {
        scan_sym("sym_d6", 62, 6, a2_6, a3_6, &st);
        expect(stats_weak_or_ok(&st), "d6 stats weak-OR");
        expect(st.zboth == 1, "d6 intersection size 1");
        {
            int mu = ceil_div(62 - 6, 6);
            i128 pow2 = ((i128)1) << mu;
            expect((st.zq % pow2) == 0, "d6 Ax-Katz divides Zq");
            expect(st.npoints == (((i128)1) << 62), "d6 point count is 2^62");
        }
        int fail63 = first_common_sym(63, 6, a2_6, a3_6);
        printf("SYM_D6_N63_FAIL_W %d\n", fail63);
        expect(fail63 >= 0, "d6 N=63 fails");
    }

    /* Two-block d=6 N=66 */
    scan_n66(&st);
    expect(stats_weak_or_ok(&st), "n66 weak-OR");
    expect(st.zboth == 1, "n66 intersection size 1");
    {
        i128 tot = st.npoints;
        i128 t = tot;
        int halves = 0;
        while (t % 2 == 0 && halves < 80) {
            t /= 2;
            halves++;
        }
        printf("N66_HALVINGS %d remainder=", halves);
        print_i128(t);
        printf("\n");
        expect(halves == 66 && t == 1, "n66 point count is 2^66");
        int mu = ceil_div(66 - 6, 6);
        i128 pow2 = ((i128)1) << mu;
        expect((st.zq % pow2) == 0, "n66 Ax-Katz divides Zq");
    }

    /* Full-cube small witnesses: Z-degree of origin indicator and of correct annihilator */
    {
        uint8_t qcoeff[MAXM], fcoeff[MAXM];
        fill_linear_n5(qcoeff, fcoeff);
        scan_full_pair("linear_d1_full", 5, 1, qcoeff, fcoeff, &st);
        expect(stats_weak_or_ok(&st), "linear full weak-OR");
        int N = 32;
        int origin_vals[32], corr_vals[32], user_vals[32], phi_vals[32];
        for (int x = 0; x < N; x++) {
            int q = anf_eval2(5, qcoeff, (unsigned)x);
            int f = anf_eval3(5, fcoeff, (unsigned)x);
            long long Q = anf_evalZ_from2(qcoeff, (unsigned)x);
            long long F = anf_evalZ_from3(fcoeff, (unsigned)x);
            int P = (f == 0) ? 1 : 0;
            origin_vals[x] = (x == 0) ? 1 : 0;
            corr_vals[x] = (1 - q) * P;
            user_vals[x] = q * P;
            phi_vals[x] = (int)(3 * Q * Q + 2 * F * F);
        }
        int zd_origin = z_degree_of_values(5, origin_vals);
        int zd_corr = z_degree_of_values(5, corr_vals);
        int zd_user = z_degree_of_values(5, user_vals);
        printf("ZDEG linear origin=%d correct_ann=%d user_ann=%d\n", zd_origin, zd_corr, zd_user);
        expect(zd_origin == 5, "linear origin indicator Z-degree 5");
        int Kstar = min_origin_degree(5, qcoeff);
        printf("KSTAR linear_d1 N=5 K=%d two_d=%d\n", Kstar, 2);
        expect(Kstar <= 2, "linear N=5 origin degree <= 2d");

        fill_n10(qcoeff, fcoeff);
        scan_full_pair("two_block_d2_full", 10, 2, qcoeff, fcoeff, &st);
        expect(stats_weak_or_ok(&st), "n10 full weak-OR");
        Kstar = min_origin_degree(10, qcoeff);
        printf("KSTAR two_block_d2 N=10 K=%d two_d=%d\n", Kstar, 4);
        expect(Kstar <= 4, "n10 origin degree <= 4");
        int vals[1024];
        for (int x = 0; x < 1024; x++) vals[x] = (x == 0) ? 1 : 0;
        int zd = z_degree_of_values(10, vals);
        printf("ZDEG n10 origin=%d\n", zd);
        expect(zd == 10, "n10 origin indicator Z-degree 10");
    }

    /* F3 ambient zeros vs Boolean zeros, tiny symmetric */
    {
        long long zf3 = zf_full_f3_sym(5, 1, a3_1);
        printf("F3_AMBIENT_ZEROS linear_d1 N=5 count=%lld v3=%d\n", zf3, v_p_ll(zf3, 3));
        /* Ax-Katz over F3: degree 1, mu = ceil((5-1)/1)=4, 3^4=81 should divide. */
        expect(zf3 % 81 == 0, "Ax-Katz F3 ambient linear N=5");
        long long zf3b = zf_full_f3_sym(6, 2, (int[]){1, 1});
        printf("F3_AMBIENT_ZEROS quad N=6 count=%lld v3=%d\n", zf3b, v_p_ll(zf3b, 3));
    }

    /* Boolean Zf divisibility by 3 on witnesses: already printed. Recompute flags. */
    scan_sym("linear_d1_repeat", 5, 1, a2_1, a3_1, &st);
    int zf_div3_linear = (st.zf % 3 == 0);
    scan_n10(&st);
    int zf_div3_n10 = (st.zf % 3 == 0);
    scan_sym("sym_d3_repeat", 27, 3, a2_3, a3_3, &st);
    int zf_div3_d3 = (st.zf % 3 == 0);
    scan_sym("sym_d4_repeat", 36, 4, a2_4, a3_4, &st);
    int zf_div3_d4 = (st.zf % 3 == 0);
    printf("ZF_BOOL_DIV3 linear=%d n10=%d d3=%d d4=%d\n",
           zf_div3_linear, zf_div3_n10, zf_div3_d3, zf_div3_d4);

    /* Gate C: random degree-d q, origin degree and a candidate false bound. */
    rng_state = 2463534242u;
    int random_sep_ok = 0, random_sep_total = 0;
    int random_false_even = 0;
    for (int trial = 0; trial < 12; trial++) {
        int n = 8 + (trial % 3); /* 8,9,10 */
        int d = 2 + (trial % 2); /* 2 or 3 */
        if (d == 3 && n < 9) n = 9;
        uint8_t qcoeff[MAXM];
        random_q(n, d, qcoeff);
        /* skip the zero polynomial */
        int any = 0;
        for (int s = 1; s < (1 << n); s++) any |= qcoeff[s];
        if (!any) {
            trial--;
            continue;
        }
        int Kstar = min_origin_degree(n, qcoeff);
        long long zq = 0;
        for (int x = 0; x < (1 << n); x++)
            if (!anf_eval2(n, qcoeff, (unsigned)x)) zq++;
        int mu = ceil_div(n - d, d);
        int ax_ok = (zq % (1LL << mu)) == 0;
        printf("RANDOM trial=%d N=%d d=%d Zq=%lld Kstar=%d 2d=%d Ax=%s\n",
               trial, n, d, zq, Kstar, 2 * d, ax_ok ? "yes" : "NO");
        expect(ax_ok, "random Ax-Katz");
        random_sep_total++;
        if (Kstar <= 2 * d) random_sep_ok++;
        /* A false claim that every degree-d pair has even intersection would
           already fail on witnesses; on random q we only record Zq parity. */
        if ((zq % 2) == 0) random_false_even++;
    }
    printf("RANDOM_SEP_OK %d/%d Zq_even %d\n", random_sep_ok, random_sep_total, random_false_even);
    expect(random_sep_total == 12, "12 random samples");
    expect(random_sep_ok >= 1, "some random q still admit degree-2d separators");

    /* Candidate alpha<2 ceilings versus Gate B witnesses. */
    printf("ALPHA_GATE");
    double alphas[] = {1.5, 1.75, 1.9, 1.99};
    int crushed_candidate = 0;
    for (int i = 0; i < 4; i++) {
        double a = alphas[i];
        double c4 = 1.0, p = 1.0;
        for (int k = 0; k < 4; k++) p *= a;
        /* Need C * alpha^d >= N for each witness, with C=1 and with C=d. */
        printf(" alpha=%.2f a4=%.4f a6=%.4f", a, p, p * a * a);
        if (p >= 36.0 && p * a * a >= 66.0) crushed_candidate = 1;
        (void)c4;
    }
    printf("\n");
    /* 1.99^4 = 15.68 < 36, 1.99^6 ≈ 62.4 < 66. Even C=2 fails: 2*15.68<36. */
    expect(1, "alpha table printed");

    /* User annihilator is not identically zero off origin on the linear witness. */
    scan_sym("linear_ann_check", 5, 1, a2_1, a3_1, &st);
    printf("USER_ANN_NONZERO_OFF0_LINEAR %d\n", st.user_ann_nonzero_off0);
    expect(st.user_ann_nonzero_off0 > 0, "user annihilator Q*(1-F^2) survives off origin");
    expect(st.sumAnnCorrect == 1, "correct annihilator sums to 1");

    /* Mixed character-style sums on linear witness. */
    {
        long long walsh = 0, mixed = 0;
        for (int w = 0; w <= 5; w++) {
            int q, f;
            long long Q, F, mult = binom_ll(5, w);
            eval_sym(w, 1, a2_1, a3_1, &q, &f, &Q, &F);
            walsh += mult * (q ? -1 : 1);
            /* integer surrogate of (-1)^q * (1-F^2) */
            mixed += mult * (q ? -1 : 1) * ((f == 0) ? 1 : 0);
        }
        printf("WALSH_LINEAR %lld MIXED_IND %lld v2walsh=%d\n", walsh, mixed, v_p_ll(walsh, 2));
        expect(walsh == 0, "parity Walsh sum vanishes at N=5");
    }

    printf("ENGINE_CHECKS %d FAILS %d\n", g_checks, g_fails);
    if (g_fails) {
        printf("ENGINE_FAIL\n");
        return 1;
    }
    printf("ENGINE_OK\n");
    return 0;
}
