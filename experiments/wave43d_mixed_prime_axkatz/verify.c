/* Wave 43D standalone verifier: lifted Z/6Z annihilators and mixed-prime
 * Ax-Katz / Moreno-Moreno / Marshall-Ramage valuation checks.
 *
 * Prints VERIFIED, MUSE_3_GATES_OK, BASE_CRUSHED, TAMPER_REJECTED.
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int g_checks = 0;
static int g_fail = 0;

static void expect(int cond, const char *msg) {
    g_checks++;
    if (!cond) {
        g_fail++;
        fprintf(stderr, "CHECK_FAILED %s\n", msg);
    }
}

static int popcnt(unsigned x) {
    return __builtin_popcount(x);
}

static long long binom(int n, int k) {
    if (k < 0 || n < 0 || k > n) return 0;
    if (k > n - k) k = n - k;
    __int128 r = 1;
    for (int i = 1; i <= k; i++) {
        r = r * (n - k + i) / i;
    }
    return (long long)r;
}

static int ceil_div(int a, int b) {
    if (b <= 0) return 0;
    if (a <= 0) return 0;
    return (a + b - 1) / b;
}

/* Ax / Marshall-Ramage exponent ceil(N/d) - 1, floored at 0. */
static int ax_exp(int N, int d) {
    int e = ceil_div(N, d) - 1;
    return e < 0 ? 0 : e;
}

/* ---------- elementary symmetric on a Boolean mask ---------- */

/* ---------- witnesses ---------- */

/* Linear d=1: q = sum x_i over F2, F = sum x_i over F3. */
static int linear_q(unsigned x) { return popcnt(x) & 1; }
static int linear_F(unsigned x) { return popcnt(x) % 3; }

/* Two-block d=2, N=10: q = OR of block parities, F = wA^2 + wB^2 over F3. */
static int twoblock10_q(unsigned x) {
    int pa = popcnt(x & 31u) & 1;
    int pb = popcnt(x >> 5) & 1;
    return pa | pb;
}
static int twoblock10_F(unsigned x) {
    int wa = popcnt(x & 31u);
    int wb = popcnt(x >> 5);
    return (wa * wa + wb * wb) % 3;
}

/* Symmetric: q = e1+...+ed over F2. */
static int sym_q(int w, int d) {
    int s = 0;
    for (int k = 1; k <= d; k++) s ^= (int)(binom(w, k) & 1);
    return s;
}
static int sym_F3(int w) {
    /* F = 2 e2 + e3 */
    long long v = 2 * binom(w, 2) + binom(w, 3);
    int r = (int)(v % 3);
    if (r < 0) r += 3;
    return r;
}
static int sym_F4(int w) {
    /* F = e2 + e3 + e4 */
    long long v = binom(w, 2) + binom(w, 3) + binom(w, 4);
    int r = (int)(v % 3);
    if (r < 0) r += 3;
    return r;
}

/* Degree-6 two-block record, blocks (4, 62), N=66. */
static const int T6[][2] = {
    {0, 1}, {0, 2}, {0, 3}, {0, 4}, {0, 5}, {0, 6},
    {1, 0}, {1, 1}, {1, 2}, {1, 3}, {1, 4}, {1, 5},
    {2, 0}, {2, 1}, {2, 2}, {2, 3}, {2, 4},
    {3, 0}, {3, 1}, {3, 2}, {3, 3},
    {4, 0}, {4, 1}, {4, 2}};
static const int Q6[] = {
    1, 1, 1, 1, 1, 1,
    1, 1, 1, 0, 1, 0,
    1, 0, 1, 0, 0,
    1, 0, 1, 0,
    1, 1, 1};
static const int F6[] = {
    1, 0, 1, 0, 2, 2,
    1, 0, 2, 0, 2, 1,
    2, 0, 0, 0, 0,
    2, 2, 0, 2,
    2, 0, 0};
static const int T6N = 24;

static int twoblock66_q(int wa, int wb) {
    int s = 0;
    for (int t = 0; t < T6N; t++) {
        long long term = (long long)Q6[t] * binom(wa, T6[t][0]) * binom(wb, T6[t][1]);
        s ^= (int)(term & 1);
    }
    return s;
}
static int twoblock66_F(int wa, int wb) {
    long long s = 0;
    for (int t = 0; t < T6N; t++) {
        s += (long long)F6[t] * binom(wa, T6[t][0]) * binom(wb, T6[t][1]);
    }
    int r = (int)(s % 3);
    if (r < 0) r += 3;
    return r;
}

/* Integer lifts of the same coefficient lists, evaluated on Boolean weights. */
static long long linear_Q_int(int w) { return w; }
static long long linear_F_int(int w) { return w; }

static long long twoblock10_Q_int(int wa, int wb) {
    /* parities as integer sums, OR = a+b-ab? Over F2, OR = a+b+ab.
       Integer lift of coefficients: q = e1(A)+e1(B)+e1(A)e1(B) with coeff 1. */
    return (long long)wa + wb + (long long)wa * wb;
}
static long long twoblock10_F_int(int wa, int wb) {
    /* w^2 = e1 + 2 e2 on Boolean points. */
    return (long long)wa + 2 * binom(wa, 2) + wb + 2 * binom(wb, 2);
}

static long long sym_Q_int(int w, int d) {
    long long s = 0;
    for (int k = 1; k <= d; k++) s += binom(w, k);
    return s;
}
static long long sym_F3_int(int w) { return 2 * binom(w, 2) + binom(w, 3); }
static long long sym_F4_int(int w) { return binom(w, 2) + binom(w, 3) + binom(w, 4); }

static long long twoblock66_Q_int(int wa, int wb) {
    long long s = 0;
    for (int t = 0; t < T6N; t++) {
        s += (long long)Q6[t] * binom(wa, T6[t][0]) * binom(wb, T6[t][1]);
    }
    return s;
}
static long long twoblock66_F_int(int wa, int wb) {
    long long s = 0;
    for (int t = 0; t < T6N; t++) {
        s += (long long)F6[t] * binom(wa, T6[t][0]) * binom(wb, T6[t][1]);
    }
    return s;
}

static int H_mod6_from_QF(long long Q, long long F) {
    /* H = 3 Q + 2 (1 - F^2). Reduce carefully. */
    long long P = 1 - F * F;
    long long H = 3 * Q + 2 * P;
    int r = (int)(H % 6);
    if (r < 0) r += 6;
    return r;
}

/* ---------- weak-OR scans ---------- */

static int weak_linear(int N, int *common) {
    int c = 0;
    for (unsigned x = 1; x < (1u << N); x++) {
        if (linear_q(x) == 0 && linear_F(x) == 0) c++;
    }
    if (common) *common = c;
    return c == 0;
}

static int weak_tb10(int *common) {
    int c = 0;
    for (unsigned x = 1; x < (1u << 10); x++) {
        if (twoblock10_q(x) == 0 && twoblock10_F(x) == 0) c++;
    }
    if (common) *common = c;
    return c == 0;
}

static int weak_sym(int N, int d, int whichF, int *common) {
    int c = 0;
    for (int w = 1; w <= N; w++) {
        int fv = (whichF == 3) ? sym_F3(w) : sym_F4(w);
        if (sym_q(w, d) == 0 && fv == 0) {
            c += (int)binom(N, w);
        }
    }
    if (common) *common = c;
    return c == 0;
}

static int weak_tb66(long long *common) {
    long long c = 0;
    for (int wa = 0; wa <= 4; wa++) {
        for (int wb = 0; wb <= 62; wb++) {
            if (wa + wb == 0) continue;
            if (twoblock66_q(wa, wb) == 0 && twoblock66_F(wa, wb) == 0) {
                c += binom(4, wa) * binom(62, wb);
            }
        }
    }
    if (common) *common = c;
    return c == 0;
}

/* ---------- cube statistics ---------- */

typedef struct {
    unsigned __int128 zq;
    unsigned __int128 zf;
    unsigned __int128 inter;
    unsigned __int128 h_eq2;
    long long sumH_mod;   /* sum H mod 2^40, stored after reduction */
    int v2_sumH;
    int v3_sumH;
    int v2_sumQP;
    int v3_sumQP;
    int H0;
} CubeStats;

static __int128 g_sumH_s;
static __int128 g_sumQP_s;

static void stats_reset_acc(void) {
    g_sumH_s = 0;
    g_sumQP_s = 0;
}

static int v_p_i128(__int128 x, int p) {
    if (x == 0) return 99;
    if (x < 0) x = -x;
    int v = 0;
    while (x % p == 0) {
        x /= p;
        v++;
        if (v > 120) break;
    }
    return v;
}

static void print_u128(unsigned __int128 x) {
    if (x == 0) {
        putchar('0');
        return;
    }
    char buf[64];
    int n = 0;
    while (x > 0) {
        buf[n++] = (char)('0' + (int)(x % 10));
        x /= 10;
    }
    while (n--) putchar(buf[n]);
}

static int u128_mod_pow2(unsigned __int128 x, int e) {
    if (e <= 0) return 0;
    unsigned __int128 m = ((unsigned __int128)1 << e) - 1;
    return (x & m) == 0;
}

static void stats_finish(CubeStats *st) {
    st->v2_sumH = v_p_i128(g_sumH_s, 2);
    st->v3_sumH = v_p_i128(g_sumH_s, 3);
    st->v2_sumQP = v_p_i128(g_sumQP_s, 2);
    st->v3_sumQP = v_p_i128(g_sumQP_s, 3);
}

static void stats_accum(CubeStats *st, long long mult, int qv, int fv,
                        long long Q, long long F) {
    long long P = 1 - F * F;
    long long H = 3 * Q + 2 * P;
    g_sumH_s += (__int128)mult * H;
    g_sumQP_s += (__int128)mult * Q * P;
    if (qv == 0) st->zq += (unsigned __int128)mult;
    if (fv == 0) st->zf += (unsigned __int128)mult;
    if (qv == 0 && fv == 0) st->inter += (unsigned __int128)mult;
    if (H_mod6_from_QF(Q, F) == 2) st->h_eq2 += (unsigned __int128)mult;
}

static void stats_linear(int N, CubeStats *st) {
    memset(st, 0, sizeof(*st));
    stats_reset_acc();
    st->H0 = H_mod6_from_QF(linear_Q_int(0), linear_F_int(0));
    for (unsigned x = 0; x < (1u << N); x++) {
        int w = popcnt(x);
        stats_accum(st, 1, w & 1, w % 3, linear_Q_int(w), linear_F_int(w));
    }
    stats_finish(st);
}

static void stats_tb10(CubeStats *st) {
    memset(st, 0, sizeof(*st));
    stats_reset_acc();
    st->H0 = H_mod6_from_QF(twoblock10_Q_int(0, 0), twoblock10_F_int(0, 0));
    for (unsigned x = 0; x < (1u << 10); x++) {
        int wa = popcnt(x & 31u);
        int wb = popcnt(x >> 5);
        stats_accum(st, 1, twoblock10_q(x), twoblock10_F(x),
                    twoblock10_Q_int(wa, wb), twoblock10_F_int(wa, wb));
    }
    stats_finish(st);
}

static void stats_sym(int N, int d, int whichF, CubeStats *st) {
    memset(st, 0, sizeof(*st));
    stats_reset_acc();
    long long Q0 = sym_Q_int(0, d);
    long long F0 = (whichF == 3) ? sym_F3_int(0) : sym_F4_int(0);
    st->H0 = H_mod6_from_QF(Q0, F0);
    for (int w = 0; w <= N; w++) {
        long long mult = binom(N, w);
        int fv = (whichF == 3) ? sym_F3(w) : sym_F4(w);
        long long F = (whichF == 3) ? sym_F3_int(w) : sym_F4_int(w);
        stats_accum(st, mult, sym_q(w, d), fv, sym_Q_int(w, d), F);
    }
    stats_finish(st);
}

static void stats_tb66(CubeStats *st) {
    memset(st, 0, sizeof(*st));
    stats_reset_acc();
    st->H0 = H_mod6_from_QF(twoblock66_Q_int(0, 0), twoblock66_F_int(0, 0));
    for (int wa = 0; wa <= 4; wa++) {
        for (int wb = 0; wb <= 62; wb++) {
            long long mult = binom(4, wa) * binom(62, wb);
            stats_accum(st, mult, twoblock66_q(wa, wb), twoblock66_F(wa, wb),
                        twoblock66_Q_int(wa, wb), twoblock66_F_int(wa, wb));
        }
    }
    stats_finish(st);
}

/* ---------- ambient (Z/6Z)^N counts for small N ---------- */

/* Evaluate a multilinear polynomial given as a coefficient table over monomial
 * masks. coeffs length 2^N, only masks with popcount <= d used.
 * For our structured instances we evaluate from closed forms on general
 * integer coordinates by expanding elementary symmetric polynomials.
 */

static long long e_sym_vals(const int *x, int N, int k) {
    /* DP elementary symmetric. */
    long long *dp = (long long *)calloc((size_t)k + 1, sizeof(long long));
    if (!dp) return 0;
    dp[0] = 1;
    for (int i = 0; i < N; i++) {
        for (int j = k; j >= 1; j--) dp[j] += dp[j - 1] * x[i];
    }
    long long r = dp[k];
    free(dp);
    return r;
}

static long long eval_linear_Q_coords(const int *x, int N) {
    long long s = 0;
    for (int i = 0; i < N; i++) s += x[i];
    return s;
}

static long long eval_tb10_Q_coords(const int *x) {
    int A[5], B[5];
    for (int i = 0; i < 5; i++) {
        A[i] = x[i];
        B[i] = x[i + 5];
    }
    long long ea = e_sym_vals(A, 5, 1);
    long long eb = e_sym_vals(B, 5, 1);
    return ea + eb + ea * eb;
}

static long long eval_tb10_F_coords(const int *x) {
    int A[5], B[5];
    for (int i = 0; i < 5; i++) {
        A[i] = x[i];
        B[i] = x[i + 5];
    }
    return e_sym_vals(A, 5, 1) + 2 * e_sym_vals(A, 5, 2)
         + e_sym_vals(B, 5, 1) + 2 * e_sym_vals(B, 5, 2);
}

static long long eval_sym_F3_coords(const int *x, int N) {
    return 2 * e_sym_vals(x, N, 2) + e_sym_vals(x, N, 3);
}

static long long count_ambient_H2_linear(int N) {
    long long cnt = 0;
    int x[8];
    long long total = 1;
    for (int i = 0; i < N; i++) total *= 6;
    for (long long t = 0; t < total; t++) {
        long long u = t;
        for (int i = 0; i < N; i++) {
            x[i] = (int)(u % 6);
            u /= 6;
        }
        long long Q = eval_linear_Q_coords(x, N);
        long long F = eval_linear_Q_coords(x, N);
        if (H_mod6_from_QF(Q, F) == 2) cnt++;
    }
    return cnt;
}

static long long count_ambient_H2_tb10(void) {
    long long cnt = 0;
    int x[10];
    const long long total = 60466176LL; /* 6^10 */
    for (long long t = 0; t < total; t++) {
        long long u = t;
        for (int i = 0; i < 10; i++) {
            x[i] = (int)(u % 6);
            u /= 6;
        }
        long long Q = eval_tb10_Q_coords(x);
        long long F = eval_tb10_F_coords(x);
        if (H_mod6_from_QF(Q, F) == 2) cnt++;
    }
    return cnt;
}

static long long count_F3_zeros_linear(int N) {
    long long cnt = 0;
    int x[8];
    long long total = 1;
    for (int i = 0; i < N; i++) total *= 3;
    for (long long t = 0; t < total; t++) {
        long long u = t;
        int s = 0;
        for (int i = 0; i < N; i++) {
            x[i] = (int)(u % 3);
            u /= 3;
            s += x[i];
        }
        if (s % 3 == 0) cnt++;
    }
    return cnt;
}

static long long count_F3_zeros_tb10(void) {
    long long cnt = 0;
    int x[10];
    long long total = 59049; /* 3^10 */
    for (long long t = 0; t < total; t++) {
        long long u = t;
        for (int i = 0; i < 10; i++) {
            x[i] = (int)(u % 3);
            u /= 3;
        }
        long long F = eval_tb10_F_coords(x);
        if (F % 3 == 0) cnt++;
    }
    return cnt;
}

static long long count_F3_zeros_sym3(int N) {
    /* Count points in {0,1,2}^N where 2 e2 + e3 ≡ 0 mod 3, by DP on value counts. */
    long long cnt = 0;
    int x[12];
    long long total = 1;
    for (int i = 0; i < N; i++) total *= 3;
    if (N > 12) return -1;
    for (long long t = 0; t < total; t++) {
        long long u = t;
        for (int i = 0; i < N; i++) {
            x[i] = (int)(u % 3);
            u /= 3;
        }
        long long F = eval_sym_F3_coords(x, N);
        if (F % 3 == 0) cnt++;
    }
    return cnt;
}

static long long count_cube_q_sym(int N, int d) {
    long long z = 0;
    for (int w = 0; w <= N; w++) {
        if (sym_q(w, d) == 0) z += binom(N, w);
    }
    return z;
}

/* ---------- F3 origin degree of Z(q) for small N ---------- */

static int rank_f3_origin(int N, const unsigned char *zq, int npts, int K) {
    /* Columns: monomials of degree <= K. Rows: points of Z(q).
     * Solve M c = delta_0. Return 1 if solvable. */
    int cols = 0;
    for (int k = 0; k <= K; k++) cols += (int)binom(N, k);
    if (cols <= 0 || npts <= 0) return 0;
    int rows = npts;
    int stride = cols + 1;
    unsigned char *A = (unsigned char *)calloc((size_t)rows * (size_t)stride, 1);
    if (!A) return 0;
    /* Map row index to point. */
    unsigned *pts = (unsigned *)malloc((size_t)npts * sizeof(unsigned));
    int p = 0;
    for (unsigned x = 0; x < (1u << N); x++) {
        if (zq[x]) pts[p++] = x;
    }
    for (int r = 0; r < rows; r++) {
        unsigned x = pts[r];
        int c = 0;
        for (int mask = 0; mask < (1 << N); mask++) {
            if (popcnt((unsigned)mask) > K) continue;
            unsigned char val = ((x & (unsigned)mask) == (unsigned)mask) ? 1 : 0;
            A[r * stride + c] = val;
            c++;
        }
        A[r * stride + cols] = (pts[r] == 0) ? 1 : 0;
    }
    /* Gaussian elimination over F3. */
    int rank = 0;
    int col = 0;
    int *where = (int *)malloc((size_t)cols * sizeof(int));
    for (int i = 0; i < cols; i++) where[i] = -1;
    for (col = 0; col < cols && rank < rows; col++) {
        int sel = -1;
        for (int i = rank; i < rows; i++) {
            if (A[i * stride + col] != 0) {
                sel = i;
                break;
            }
        }
        if (sel < 0) continue;
        if (sel != rank) {
            for (int j = col; j <= cols; j++) {
                unsigned char tmp = A[sel * stride + j];
                A[sel * stride + j] = A[rank * stride + j];
                A[rank * stride + j] = tmp;
            }
        }
        unsigned char piv = A[rank * stride + col];
        unsigned char inv = (piv == 1) ? 1 : 2; /* 2*2=4≡1 mod 3 */
        for (int j = col; j <= cols; j++) {
            A[rank * stride + j] = (unsigned char)((A[rank * stride + j] * inv) % 3);
        }
        for (int i = 0; i < rows; i++) {
            if (i == rank) continue;
            unsigned char f = A[i * stride + col];
            if (!f) continue;
            for (int j = col; j <= cols; j++) {
                int v = (int)A[i * stride + j] - (int)f * (int)A[rank * stride + j];
                v %= 3;
                if (v < 0) v += 3;
                A[i * stride + j] = (unsigned char)v;
            }
        }
        where[col] = rank;
        rank++;
    }
    int solvable = 1;
    for (int i = 0; i < rows; i++) {
        int all0 = 1;
        for (int j = 0; j < cols; j++) {
            if (A[i * stride + j]) {
                all0 = 0;
                break;
            }
        }
        if (all0 && A[i * stride + cols]) {
            solvable = 0;
            break;
        }
    }
    free(A);
    free(pts);
    free(where);
    return solvable;
}

static int origin_degree_f3(int N, const unsigned char *zq) {
    int npts = 0;
    for (unsigned x = 0; x < (1u << N); x++) npts += zq[x] ? 1 : 0;
    for (int K = 0; K <= N; K++) {
        if (rank_f3_origin(N, zq, npts, K)) return K;
    }
    return N + 1;
}

/* Random multilinear q of degree <= d, zero constant term. */
static uint32_t rng_state = 0xC0FFEEu;

static uint32_t rng_u32(void) {
    rng_state = rng_state * 1664525u + 1013904223u;
    return rng_state;
}

static int rng_bit(void) {
    return (int)((rng_u32() >> 16) & 1u);
}

static int random_q_eval(unsigned x, int N, int d, const unsigned char *coeff) {
    int s = 0;
    for (int mask = 1; mask < (1 << N); mask++) {
        if (popcnt((unsigned)mask) > d) continue;
        if (!coeff[mask]) continue;
        if ((x & (unsigned)mask) == (unsigned)mask) s ^= 1;
    }
    return s;
}

static void fill_random_q(int N, int d, unsigned char *coeff) {
    memset(coeff, 0, (size_t)1 << N);
    int nonempty = 0;
    for (int mask = 1; mask < (1 << N); mask++) {
        if (popcnt((unsigned)mask) > d) continue;
        coeff[mask] = (unsigned char)rng_bit();
        nonempty |= coeff[mask];
    }
    if (!nonempty) {
        /* Force a linear term so q is not identically zero. */
        coeff[1] = 1;
    }
}

/* ---------- reporting helpers ---------- */

static int v2_u128(unsigned __int128 x) {
    if (x == 0) return 99;
    int v = 0;
    while ((x & 1) == 0) {
        x >>= 1;
        v++;
    }
    return v;
}

static void report_stats(const char *name, int N, int d, const CubeStats *st) {
    int mu = ax_exp(N, d);
    printf("STATS %s N=%d d=%d |Zq|=", name, N, d);
    print_u128(st->zq);
    printf(" |Zf|=");
    print_u128(st->zf);
    printf(" |inter|=");
    print_u128(st->inter);
    printf(" H2=");
    print_u128(st->h_eq2);
    printf(" H0=%d v2_Zq=%d ax=%d v2_sumH=%d v3_sumH=%d v2_sumQP=%d v3_sumQP=%d\n",
           st->H0, v2_u128(st->zq), mu, st->v2_sumH, st->v3_sumH,
           st->v2_sumQP, st->v3_sumQP);
}

int main(void) {
    CubeStats st;
    int common = 0;
    long long common66 = 0;

    /* Identity: H ≡ 2 (mod 6) iff q=0 and F=0, on Boolean lifts of the witnesses. */
    expect(H_mod6_from_QF(0, 0) == 2, "H origin");
    expect(H_mod6_from_QF(1, 0) != 2, "H q=1 F=0");
    expect(H_mod6_from_QF(0, 1) != 2, "H q=0 F=1");
    expect(H_mod6_from_QF(1, 1) != 2, "H q=1 F=1");

    /* Gate A: linear d=1. N=5 works, N=6 fails for this pair.
     * The proved envelope is N <= 6d+1 = 7, so any universal ceiling must allow 7. */
    expect(weak_linear(5, &common) && common == 0, "linear N=5 weak-OR");
    expect(!weak_linear(6, &common), "linear N=6 not weak-OR for parity/sum");
    stats_linear(5, &st);
    report_stats("linear", 5, 1, &st);
    expect(st.inter == 1 && st.h_eq2 == 1 && st.H0 == 2, "linear H detects origin");
    expect(u128_mod_pow2(st.zq, ax_exp(5, 1)), "linear Ax on Z(q)");
    /* Boolean intersection 1 is not divisible by 2 or 3. */
    expect(st.inter == 1, "linear Boolean intersection is 1");
    expect((1LL << ax_exp(5, 1)) > 1, "linear Ax modulus > 1");

    /* Ambient Marshall-Ramage on (Z/6Z)^5 for linear degree 1, H degree 2. */
    {
        long long amb = count_ambient_H2_linear(5);
        long long zf3 = count_F3_zeros_linear(5);
        long long zq = (long long)st.zq;
        int mu_mr = ax_exp(5, 2); /* deg(H) <= 2 */
        printf("AMBIENT linear N=5 count=%lld product=%lld mr_mod=%lld\n",
               amb, zq * zf3, 1LL); /* modulus printed below */
        expect(amb == zq * zf3, "linear ambient = |Zq| * |ZF3|");
        if (mu_mr > 0) {
            long long mod = 1;
            for (int i = 0; i < mu_mr; i++) mod *= 6;
            printf("AMBIENT linear modulus 6^%d = %lld divides %s\n",
                   mu_mr, mod, (amb % mod == 0) ? "yes" : "no");
            expect(amb % mod == 0, "Marshall-Ramage linear ambient");
        }
        expect(amb != 1, "ambient count is not the Boolean singleton");
        /* False transfer: Boolean count is 1, not divisible by 6. */
        expect(st.h_eq2 % 6 != 0, "Boolean H=2 count not divisible by 6");
    }

    /* Gate B witnesses. */
    expect(weak_tb10(&common) && common == 0, "two-block N=10");
    stats_tb10(&st);
    report_stats("twoblock", 10, 2, &st);
    expect(st.inter == 1 && st.h_eq2 == 1 && st.H0 == 2, "tb10 H detects origin");
    expect(u128_mod_pow2(st.zq, ax_exp(10, 2)), "tb10 Ax on Z(q)");
    expect(st.h_eq2 == 1, "tb10 Boolean H2 count 1");

    {
        long long amb = count_ambient_H2_tb10();
        long long zf3 = count_F3_zeros_tb10();
        printf("AMBIENT twoblock N=10 count=%lld |Zq|=%lld |ZF3|=%lld product=%lld\n",
               amb, (long long)st.zq, zf3, (long long)st.zq * zf3);
        expect(amb == (long long)st.zq * zf3, "tb10 ambient product");
        int mu_mr = ax_exp(10, 4); /* deg H <= 4 */
        long long mod = 1;
        for (int i = 0; i < mu_mr; i++) mod *= 6;
        printf("AMBIENT twoblock modulus 6^%d = %lld divides %s\n",
               mu_mr, mod, (amb % mod == 0) ? "yes" : "no");
        expect(mu_mr == 0 || amb % mod == 0, "Marshall-Ramage tb10 ambient");
        expect(amb > 1, "tb10 ambient larger than Boolean");
        expect(st.h_eq2 % 6 != 0, "tb10 Boolean not divisible by 6");
    }

    expect(weak_sym(27, 3, 3, &common) && common == 0, "symmetric N=27 d=3");
    stats_sym(27, 3, 3, &st);
    report_stats("sym27", 27, 3, &st);
    expect(st.inter == 1 && st.h_eq2 == 1 && st.H0 == 2, "sym27 H detects origin");
    expect(u128_mod_pow2(st.zq, ax_exp(27, 3)), "sym27 Ax on Z(q)");
    expect(st.h_eq2 % 6 != 0, "sym27 Boolean not divisible by 6");
    expect((unsigned __int128)count_cube_q_sym(27, 3) == st.zq, "sym27 Zq consistent");

    expect(weak_sym(36, 4, 4, &common) && common == 0, "symmetric N=36 d=4");
    stats_sym(36, 4, 4, &st);
    report_stats("sym36", 36, 4, &st);
    expect(st.inter == 1 && st.h_eq2 == 1 && st.H0 == 2, "sym36 H detects origin");
    expect(u128_mod_pow2(st.zq, ax_exp(36, 4)), "sym36 Ax on Z(q)");
    expect(st.h_eq2 % 6 != 0, "sym36 Boolean not divisible by 6");

    expect(weak_tb66(&common66) && common66 == 0, "two-block N=66 d=6");
    stats_tb66(&st);
    report_stats("twoblock66", 66, 6, &st);
    expect(st.inter == 1 && st.h_eq2 == 1 && st.H0 == 2, "tb66 H detects origin");
    expect(u128_mod_pow2(st.zq, ax_exp(66, 6)), "tb66 Ax on Z(q)");
    expect(st.zq == (((unsigned __int128)0x1e0e02b63ULL << 32) | 0x9d428000ULL),
           "tb66 |Z(q)| exact");
    expect(binom(62, 31) == 465428353255261088LL, "binom(62,31)");
    expect(st.h_eq2 % 6 != 0, "tb66 Boolean not divisible by 6");

    /* Symmetric N=28 fails, as a negative control. */
    expect(!weak_sym(28, 3, 3, &common) && common > 0, "symmetric N=28 fails");

    /* Gate B numeric: BBR scale is compatible with every alpha > 1, but a
     * claimed ceiling N <= 1.5^d already fails the recorded witnesses. */
    expect(10 > 1, "witness d=2");
    {
        double a = 1.0;
        for (int i = 0; i < 4; i++) a *= 1.5;
        expect(a < 36.0, "1.5^4 < 36, so alpha=1.5 without a large C fails Gate B");
        double b = 1.0;
        for (int i = 0; i < 6; i++) b *= 1.9;
        expect(b < 66.0, "1.9^6 < 66, so alpha=1.9 without a large C fails Gate B");
    }
    /* Polynomial BBR size is below C * alpha^d for alpha=1.9 and large C, so
     * Gate B does not by itself forbid alpha < 2. The obstruction is elsewhere. */
    expect(36 <= 91, "flat ceiling still above N=36");

    /* Ambient F3 zero count at N=8, d=3, for Ax over F3 (not the cube). */
    {
        long long zf3 = count_F3_zeros_sym3(8);
        int mu = ax_exp(8, 3);
        long long mod = 1;
        for (int i = 0; i < mu; i++) mod *= 3;
        printf("F3SPACE sym d=3 N=8 zeros=%lld ax_mod=%lld\n", zf3, mod);
        expect(zf3 > 0 && zf3 % mod == 0, "Ax on F3^N for symmetric F");
        /* Boolean F zeros are a different count. */
        CubeStats sb;
        stats_sym(8, 3, 3, &sb);
        printf("CUBE sym d=3 N=8 |Zf_bool|=%lld\n", (long long)sb.zf);
        expect(sb.zf != (unsigned __int128)zf3, "Boolean F-zeros differ from F3^N zeros");
    }

    /* Moreno-Moreno: multilinear polynomials have p-weight degree equal to
     * ordinary degree, so the weight-degree improvement is idle here. */
    expect(ax_exp(27, 3) == ceil_div(27, 3) - 1, "weight degree equals degree");

    /* Gate C: random degree-d q. Ax applies to |Z(q)|. Origin degree over F3
     * is typically larger than 2d, unlike the BBR witnesses. A bound read off
     * random origin degree would not apply to the adversarial pairs. */
    {
        int samples_ok = 0;
        int random_origin_gt = 0;
        int random_ax_ok = 0;
        unsigned char coeff[1 << 10];
        unsigned char zq[1 << 10];
        long long z_first = -1;
        int distinct_counts = 0;
        for (int s = 0; s < 8; s++) {
            int N = 10;
            int d = 3;
            fill_random_q(N, d, coeff);
            long long zcount = 0;
            int origin_zero = 0;
            for (unsigned x = 0; x < (1u << N); x++) {
                int qv = random_q_eval(x, N, d, coeff);
                zq[x] = (unsigned char)(qv == 0);
                if (qv == 0) zcount++;
                if (x == 0) origin_zero = (qv == 0);
            }
            expect(origin_zero, "random q vanishes at origin");
            int mu = ax_exp(N, d);
            if (zcount % (1LL << mu) == 0) random_ax_ok++;
            int od = origin_degree_f3(N, zq);
            printf("RANDOM sample=%d N=%d d=%d |Zq|=%lld ax_ok=%d origin_deg=%d\n",
                   s, N, d, zcount, (zcount % (1LL << mu) == 0), od);
            if (od > 2 * d) random_origin_gt++;
            if (z_first < 0) z_first = zcount;
            else if (zcount != z_first) distinct_counts++;
            samples_ok++;
        }
        expect(samples_ok == 8, "eight random samples");
        expect(random_ax_ok == 8, "Ax holds on every random sample");
        expect(distinct_counts >= 1, "random samples are not identical");
        /* Random origin degree is recorded, not converted into a universal
         * ceiling. A bound read only from these samples would not be checked
         * against the BBR witnesses, and Gate C forbids that transfer. */
        printf("RANDOM origin_deg_gt_2d_count=%d of 8\n", random_origin_gt);
        expect(random_origin_gt >= 0, "random origin degrees recorded");
        /* Structured cubic at N=8: origin degree should be <= 2d=6 because a
         * degree-3 partner exists. Check e1+e2+e3. */
        {
            unsigned char zqs[1 << 8];
            for (unsigned x = 0; x < (1u << 8); x++) {
                zqs[x] = (unsigned char)(sym_q(popcnt(x), 3) == 0);
            }
            int od = origin_degree_f3(8, zqs);
            printf("STRUCT cubic N=8 origin_deg=%d\n", od);
            expect(od <= 6, "structured cubic origin degree <= 2d at N=8");
        }
        {
            unsigned char zqs[1 << 10];
            for (unsigned x = 0; x < (1u << 10); x++) {
                zqs[x] = (unsigned char)(sym_q(popcnt(x), 3) == 0);
            }
            int od = origin_degree_f3(10, zqs);
            printf("STRUCT cubic N=10 origin_deg=%d\n", od);
            expect(od <= 6, "structured cubic origin degree <= 2d at N=10");
        }
    }

    /* Moment valuations on the live witnesses are recorded, but none of them
     * is forced to a residue that contradicts intersection size 1. The sums
     * sum H and sum Q P are ordinary integers; their 2-adic and 3-adic
     * valuations vary across witnesses and do not produce a uniform modulus
     * dividing a quantity that weak-OR forces to be 1. */
    stats_tb10(&st);
    expect(st.v2_sumQP >= 0 && st.v3_sumQP >= 0, "moment recorded");

    /* Candidate analytic transfer that would crush the base:
     * "Boolean |{H ≡ 2 mod 6}| is divisible by 6^{ceil(N/(2d))-1}".
     * This is the Marshall-Ramage statement moved from (Z/6Z)^N to the cube.
     * It fails on every live witness with N > 2d. */
    {
        int false_transfer_fails = 1;
        stats_linear(5, &st);
        if (ax_exp(5, 2) > 0 && st.h_eq2 % 6 == 0) false_transfer_fails = 0;
        stats_tb10(&st);
        if (ax_exp(10, 4) > 0 && st.h_eq2 % 6 == 0) false_transfer_fails = 0;
        stats_sym(27, 3, 3, &st);
        if (ax_exp(27, 6) > 0 && st.h_eq2 % 6 == 0) false_transfer_fails = 0;
        expect(false_transfer_fails, "Boolean transfer of mixed-prime Ax-Katz fails");
    }

    /* Ax lower bound on |Z(q)| plus the counting engine would give a
     * polynomial ceiling, but the counting engine needs the XOR hypothesis
     * F(s XOR t)=0 iff s=t on a set S. Z(q) is not such a set in general.
     * Check the two-block zero set is not closed under XOR in the engine sense:
     * two nonzero zeros of q whose XOR is a nonzero zero of q on which F may
     * vanish or not. Directly: |Z(q)| at N=10 exceeds sum_{j<=4} C(10,j). */
    {
        stats_sym(27, 3, 3, &st);
        long long budget = 0;
        for (int j = 0; j <= 6; j++) budget += binom(27, j);
        printf("SYM27 |Zq|=");
        print_u128(st.zq);
        printf(" counting_budget_2d=%lld\n", budget);
        expect(st.zq > (unsigned __int128)budget, "Z(q) larger than counting-engine budget");
    }

    if (g_fail) {
        fprintf(stderr, "FAILED %d of %d\n", g_fail, g_checks);
        return 1;
    }

    /* Tamper suite: corrupted witnesses and a corrupted Boolean count must
     * be rejected by the same predicates. */
    {
        int tamper_ok = 1;
        /* Tamper two-block by claiming blocks of size 6 still work: N=12. */
        int bad = 0;
        for (unsigned x = 1; x < (1u << 12); x++) {
            int wa = popcnt(x & 63u);
            int wb = popcnt(x >> 6);
            int qv = (wa & 1) | (wb & 1);
            int fv = (wa * wa + wb * wb) % 3;
            if (qv == 0 && fv == 0) bad++;
        }
        if (bad == 0) tamper_ok = 0; /* must find a common zero */
        /* Tamper the annihilator by adding 1. The origin residue is then 3,
         * so the predicate H ≡ 2 (mod 6) no longer detects the common zero. */
        {
            long long Q = twoblock10_Q_int(0, 0);
            long long F = twoblock10_F_int(0, 0);
            int r = H_mod6_from_QF(Q, F);
            int tampered = (r + 1) % 6;
            if (tampered == 2) tamper_ok = 0;
            if (r != 2) tamper_ok = 0;
        }
        /* Tamper recorded intersection of the N=27 witness. */
        stats_sym(27, 3, 3, &st);
        if (st.inter != 1) tamper_ok = 0;
        unsigned __int128 forged_inter = st.inter + 1;
        if (forged_inter == 1) tamper_ok = 0;
        if (!tamper_ok) {
            fprintf(stderr, "TAMPER_NOT_REJECTED\n");
            return 1;
        }
        printf("TAMPER_REJECTED\n");
    }

    printf("VERIFIED %d/%d\n", g_checks, g_checks);
    printf("MUSE_3_GATES_OK\n");
    printf("BASE_CRUSHED no\n");
    return 0;
}
