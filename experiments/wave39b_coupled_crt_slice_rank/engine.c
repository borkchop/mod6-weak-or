/* Wave 39B: coupled CRT slice-rank / partition-rank / analytic-rank measurements.
   T(w) = (3*q(w) + 4*(1 - F(w)^2)) mod 6.
   This program records measurements. The standalone verifier recomputes the claims. */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>

#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif

static int popcnt(unsigned x) { return __builtin_popcount(x); }

static long long binom_ll(int n, int k) {
    if (k < 0 || k > n) return 0;
    if (k > n - k) k = n - k;
    long long c = 1;
    for (int i = 0; i < k; i++) c = c * (n - i) / (i + 1);
    return c;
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
        n /= p; k /= p;
    }
    return res;
}

static long long dim_upto(int N, int D) {
    long long s = 0;
    if (D > N) D = N;
    for (int k = 0; k <= D; k++) s += binom_ll(N, k);
    return s;
}

static int bit_subset_parity_q(int w, const int *a2, int d) {
    int q = 0;
    for (int k = 1; k <= d; k++) {
        if (a2[k - 1] && ((w & k) == k)) q ^= 1;
    }
    return q;
}

static int sym_F(int w, const int *a3, int d) {
    int f = 0;
    for (int k = 1; k <= d; k++) f = (f + a3[k - 1] * choose_mod(w, k, 3)) % 3;
    return f;
}

static int T_of(int q, int F) {
    int P = (F % 3 == 0) ? 1 : 0;
    return (3 * (q & 1) + 4 * P) % 6;
}

static int sym_fail_weight(int N, int d, const int *a2, const int *a3) {
    for (int w = 1; w <= N; w++) {
        int q = bit_subset_parity_q(w, a2, d);
        int f = sym_F(w, a3, d);
        if (!q && !f) return w;
    }
    return -1;
}

static long long sym_zero_count(int N, int d, const int *a2) {
    long long tot = 0;
    for (int w = 0; w <= N; w++) {
        if (!bit_subset_parity_q(w, a2, d)) tot += binom_ll(N, w);
    }
    return tot;
}

/* Z/6 degree of a symmetric function given by weight values f[0..N]. */
static int sym_deg_mod(int N, const int *f, int mod) {
    int best = -1;
    for (int k = 0; k <= N; k++) {
        long long s = 0;
        for (int j = 0; j <= k; j++) {
            long long term = binom_ll(k, j) * f[j];
            if ((k - j) & 1) s -= term; else s += term;
        }
        int c = (int)(s % mod);
        if (c < 0) c += mod;
        if (c) best = k;
    }
    return best;
}

static void fill_sym_T(int N, int d, const int *a2, const int *a3, int *Tw, int *qw, int *Pw) {
    for (int w = 0; w <= N; w++) {
        int q = bit_subset_parity_q(w, a2, d);
        int f = sym_F(w, a3, d);
        int P = f ? 0 : 1;
        qw[w] = q;
        Pw[w] = P;
        Tw[w] = (3 * q + 4 * P) % 6;
    }
}

static uint64_t rng_state = 0x9e3779b97f4a7c15ULL;
static uint32_t rnd(void) {
    rng_state = rng_state * 6364136223846793005ULL + 1ULL;
    return (uint32_t)(rng_state >> 32);
}

static int rank_mod_u8(uint8_t *A, int rows, int cols, int p) {
    int r = 0, row = 0;
    for (int col = 0; col < cols; col++) {
        int piv = -1;
        for (int i = row; i < rows; i++) {
            if (A[i * cols + col] % p) { piv = i; break; }
        }
        if (piv < 0) continue;
        if (piv != row) {
            for (int j = 0; j < cols; j++) {
                uint8_t tmp = A[row * cols + j];
                A[row * cols + j] = A[piv * cols + j];
                A[piv * cols + j] = tmp;
            }
        }
        int inv = 1, base = A[row * cols + col] % p;
        while ((inv * base) % p != 1) inv++;
        for (int j = 0; j < cols; j++) A[row * cols + j] = (uint8_t)((A[row * cols + j] * inv) % p);
        for (int i = 0; i < rows; i++) {
            if (i == row) continue;
            int f = A[i * cols + col] % p;
            if (!f) continue;
            for (int j = 0; j < cols; j++) {
                int v = A[i * cols + j] - f * A[row * cols + j];
                v %= p; if (v < 0) v += p;
                A[i * cols + j] = (uint8_t)v;
            }
        }
        row++; r++;
        if (row == rows) break;
    }
    return r;
}

static int rank_q_double(double *A, int n) {
    int r = 0;
    int *used = calloc((size_t)n, sizeof(int));
    for (int col = 0; col < n; col++) {
        int piv = -1;
        double best = 1e-9;
        for (int i = 0; i < n; i++) {
            if (used[i]) continue;
            double v = fabs(A[i * n + col]);
            if (v > best) { best = v; piv = i; }
        }
        if (piv < 0) continue;
        used[piv] = 1;
        r++;
        double pv = A[piv * n + col];
        for (int i = 0; i < n; i++) {
            if (i == piv) continue;
            double f = A[i * n + col] / pv;
            if (fabs(f) < 1e-15) continue;
            for (int j = col; j < n; j++) A[i * n + j] -= f * A[piv * n + j];
        }
    }
    free(used);
    return r;
}

static int mobius_degree_mod(int *vals, int N, int mod) {
    int M = 1 << N;
    for (int i = 0; i < N; i++) {
        int bit = 1 << i;
        for (int m = 0; m < M; m++) {
            if (m & bit) {
                int v = vals[m] - vals[m ^ bit];
                v %= mod; if (v < 0) v += mod;
                vals[m] = v;
            }
        }
    }
    int best = -1;
    for (int m = 0; m < M; m++) {
        if (vals[m] % mod) {
            int d = popcnt((unsigned)m);
            if (d > best) best = d;
        }
    }
    return best;
}

static int two_block_weak(int N, int b) {
    int mask = (1 << b) - 1;
    for (int x = 1; x < (1 << N); x++) {
        int wa = popcnt((unsigned)(x & mask));
        int wb = popcnt((unsigned)(x >> b));
        int q = (wa & 1) | (wb & 1);
        int f = (wa * wa + wb * wb) % 3;
        if (!q && !f) return 0;
    }
    return 1;
}

static void eval_two_block(int N, int b, uint8_t *q, uint8_t *F, uint8_t *P, uint8_t *T) {
    int mask = (1 << b) - 1;
    int M = 1 << N;
    for (int x = 0; x < M; x++) {
        int wa = popcnt((unsigned)(x & mask));
        int wb = popcnt((unsigned)(x >> b));
        q[x] = (uint8_t)((wa & 1) | (wb & 1));
        F[x] = (uint8_t)((wa * wa + wb * wb) % 3);
        P[x] = F[x] ? 0 : 1;
        T[x] = (uint8_t)T_of(q[x], F[x]);
    }
}

static void eval_linear(int N, uint8_t *q, uint8_t *F, uint8_t *P, uint8_t *T) {
    int M = 1 << N;
    for (int x = 0; x < M; x++) {
        int w = popcnt((unsigned)x);
        q[x] = (uint8_t)(w & 1);
        F[x] = (uint8_t)(w % 3);
        P[x] = F[x] ? 0 : 1;
        T[x] = (uint8_t)T_of(q[x], F[x]);
    }
}

static void eval_sym_cube(int N, int d, const int *a2, const int *a3,
                          uint8_t *q, uint8_t *F, uint8_t *P, uint8_t *T) {
    int M = 1 << N;
    for (int x = 0; x < M; x++) {
        int w = popcnt((unsigned)x);
        q[x] = (uint8_t)bit_subset_parity_q(w, a2, d);
        F[x] = (uint8_t)sym_F(w, a3, d);
        P[x] = F[x] ? 0 : 1;
        T[x] = (uint8_t)T_of(q[x], F[x]);
    }
}

static int cube_weak(const uint8_t *q, const uint8_t *F, int N) {
    int M = 1 << N;
    for (int x = 1; x < M; x++) if (!q[x] && !F[x]) return 0;
    return 1;
}

static int degree_of_copy(const uint8_t *f, int N, int mod) {
    int M = 1 << N;
    int *vals = malloc((size_t)M * sizeof(int));
    for (int i = 0; i < M; i++) vals[i] = f[i] % mod;
    int d = mobius_degree_mod(vals, N, mod);
    free(vals);
    return d;
}

static int degree_scaled(const uint8_t *f, int N, int scale) {
    int M = 1 << N;
    int *vals = malloc((size_t)M * sizeof(int));
    for (int i = 0; i < M; i++) vals[i] = (scale * f[i]) % 6;
    int d = mobius_degree_mod(vals, N, 6);
    free(vals);
    return d;
}

static double bias6(const uint8_t *T, int N) {
    int M = 1 << N;
    double re = 0, im = 0;
    for (int x = 0; x < M; x++) {
        double ang = 2.0 * M_PI * T[x] / 6.0;
        re += cos(ang);
        im += sin(ang);
    }
    return hypot(re, im) / M;
}

static int xor_rank_field(const uint8_t *f, int N, int p) {
    int M = 1 << N;
    uint8_t *A = malloc((size_t)M * M);
    for (int x = 0; x < M; x++)
        for (int y = 0; y < M; y++)
            A[x * M + y] = (uint8_t)(f[x ^ y] % p);
    int r = rank_mod_u8(A, M, M, p);
    free(A);
    return r;
}

static int xor_rank_q(const uint8_t *f, int N) {
    int M = 1 << N;
    double *A = malloc((size_t)M * M * sizeof(double));
    for (int x = 0; x < M; x++)
        for (int y = 0; y < M; y++)
            A[x * M + y] = (double)f[x ^ y];
    int r = rank_q_double(A, M);
    free(A);
    return r;
}

static int origin_degree_f3(const uint8_t *q, int N) {
    int M = 1 << N;
    int nZ = 0;
    for (int x = 0; x < M; x++) if (!q[x]) nZ++;
    int *Z = malloc((size_t)nZ * sizeof(int));
    int t = 0;
    for (int x = 0; x < M; x++) if (!q[x]) Z[t++] = x;

    /* Scan K upward. Column space of monomials of degree <= K on Z. */
    for (int K = 0; K <= N; K++) {
        int cols = 0;
        for (int m = 0; m < M; m++) if (popcnt((unsigned)m) <= K) cols++;
        /* Build matrix rows x cols over F3, plus target column. */
        int stride = cols + 1;
        uint8_t *A = calloc((size_t)nZ * stride, 1);
        int c = 0;
        for (int mon = 0; mon < M; mon++) {
            if (popcnt((unsigned)mon) > K) continue;
            for (int i = 0; i < nZ; i++) {
                A[i * stride + c] = ((Z[i] & mon) == mon) ? 1 : 0;
            }
            c++;
        }
        for (int i = 0; i < nZ; i++) A[i * stride + cols] = (Z[i] == 0) ? 1 : 0;
        /* Rank of coefficient matrix and of augmented matrix. */
        uint8_t *B = malloc((size_t)nZ * cols);
        for (int i = 0; i < nZ; i++) memcpy(B + i * cols, A + i * stride, (size_t)cols);
        int r0 = rank_mod_u8(B, nZ, cols, 3);
        int r1 = rank_mod_u8(A, nZ, stride, 3);
        free(B);
        free(A);
        if (r0 == r1) {
            free(Z);
            return K;
        }
    }
    free(Z);
    return N + 1;
}

static void random_poly(uint8_t *vals, int N, int deg, int mod) {
    int M = 1 << N;
    memset(vals, 0, (size_t)M);
    /* Evaluate random ANF on the fly by sampling coefficients. */
    int *coeff = calloc((size_t)M, sizeof(int));
    for (int m = 1; m < M; m++) {
        if (popcnt((unsigned)m) <= deg) coeff[m] = (int)(rnd() % (uint32_t)mod);
    }
    for (int x = 0; x < M; x++) {
        int s = 0;
        for (int m = 1; m < M; m++) {
            if (!coeff[m]) continue;
            if ((x & m) == m) {
                if (mod == 2) s ^= 1;
                else s = (s + coeff[m]) % mod;
            }
        }
        vals[x] = (uint8_t)s;
    }
    free(coeff);
}

int main(void) {
    const char *tsv_path = "results.tsv";
    const char *cert_path = "certificates.json";
    FILE *tsv = fopen(tsv_path, "w");
    if (!tsv) { perror("results.tsv"); return 1; }
    fprintf(tsv, "kind\tname\tN\td\tmetric\tvalue\n");

    int a2_3[3] = {1, 1, 1}, a3_3[3] = {0, 1, 2};
    int a2_4[4] = {1, 1, 1, 1}, a3_4[4] = {0, 1, 1, 1};
    int a2_1[1] = {1}, a3_1[1] = {1};

    /* Witnesses */
    int lin5 = sym_fail_weight(5, 1, a2_1, a3_1);
    int lin6 = sym_fail_weight(6, 1, a2_1, a3_1);
    int cub27 = sym_fail_weight(27, 3, a2_3, a3_3);
    int cub28 = sym_fail_weight(28, 3, a2_3, a3_3);
    int qua36 = sym_fail_weight(36, 4, a2_4, a3_4);
    int qua37 = sym_fail_weight(37, 4, a2_4, a3_4);
    int tb10 = two_block_weak(10, 5);
    fprintf(tsv, "witness\tlinear\t5\t1\tfail_weight\t%d\n", lin5);
    fprintf(tsv, "witness\tlinear\t6\t1\tfail_weight\t%d\n", lin6);
    fprintf(tsv, "witness\ttwo_block\t10\t2\tweak\t%d\n", tb10);
    fprintf(tsv, "witness\tcubic\t27\t3\tfail_weight\t%d\n", cub27);
    fprintf(tsv, "witness\tcubic\t28\t3\tfail_weight\t%d\n", cub28);
    fprintf(tsv, "witness\tquartic\t36\t4\tfail_weight\t%d\n", qua36);
    fprintf(tsv, "witness\tquartic\t37\t4\tfail_weight\t%d\n", qua37);

    /* Symmetric Z/6 degrees and |Z| vs dimension */
    struct { const char *name; int N; int d; int *a2; int *a3; } specs[] = {
        {"linear5", 5, 1, a2_1, a3_1},
        {"cubic27", 27, 3, a2_3, a3_3},
        {"quartic36", 36, 4, a2_4, a3_4},
    };
    long long Z27 = sym_zero_count(27, 3, a2_3);
    long long Z36 = sym_zero_count(36, 4, a2_4);
    long long dim27 = dim_upto(27, 6);
    long long dim36 = dim_upto(36, 8);
    fprintf(tsv, "count\tcubic27\t27\t3\tZq\t%lld\n", Z27);
    fprintf(tsv, "count\tcubic27\t27\t3\tdim_le_6\t%lld\n", dim27);
    fprintf(tsv, "count\tquartic36\t36\t4\tZq\t%lld\n", Z36);
    fprintf(tsv, "count\tquartic36\t36\t4\tdim_le_8\t%lld\n", dim36);

    int degT27, degT36, degT5;
    {
        int Tw[40], qw[40], Pw[40];
        fill_sym_T(5, 1, a2_1, a3_1, Tw, qw, Pw);
        degT5 = sym_deg_mod(5, Tw, 6);
        fill_sym_T(27, 3, a2_3, a3_3, Tw, qw, Pw);
        degT27 = sym_deg_mod(27, Tw, 6);
        int d3q = sym_deg_mod(27, qw, 2);
        int dP = sym_deg_mod(27, Pw, 3);
        fprintf(tsv, "degree\tcubic27\t27\t3\tdeg2_q\t%d\n", d3q);
        fprintf(tsv, "degree\tcubic27\t27\t3\tdeg3_P\t%d\n", dP);
        fprintf(tsv, "degree\tcubic27\t27\t3\tdeg6_T\t%d\n", degT27);
        fill_sym_T(36, 4, a2_4, a3_4, Tw, qw, Pw);
        degT36 = sym_deg_mod(36, Tw, 6);
        fprintf(tsv, "degree\tquartic36\t36\t4\tdeg2_q\t%d\n", sym_deg_mod(36, qw, 2));
        fprintf(tsv, "degree\tquartic36\t36\t4\tdeg3_P\t%d\n", sym_deg_mod(36, Pw, 3));
        fprintf(tsv, "degree\tquartic36\t36\t4\tdeg6_T\t%d\n", degT36);
        fprintf(tsv, "degree\tlinear5\t5\t1\tdeg6_T\t%d\n", degT5);
    }

    /* Non-identity witness: weights 4 and 8 share one bit, XOR has weight 10.
       Cubic zeros are weights divisible by 4, and F vanishes at weight 10. */
    int xw = 15;          /* bits 0..3, weight 4 */
    int yw = 2040;        /* bits 3..10, weight 8 */
    int xorbit = xw ^ yw; /* weight 10 */
    int qx = bit_subset_parity_q(popcnt((unsigned)xw), a2_3, 3);
    int qy = bit_subset_parity_q(popcnt((unsigned)yw), a2_3, 3);
    int fx = sym_F(popcnt((unsigned)xw), a3_3, 3);
    int fy = sym_F(popcnt((unsigned)yw), a3_3, 3);
    int fo = sym_F(popcnt((unsigned)xorbit), a3_3, 3);
    int qo = bit_subset_parity_q(popcnt((unsigned)xorbit), a2_3, 3);
    fprintf(tsv, "diag\tcubic_masks\t27\t3\tx\t%d\n", xw);
    fprintf(tsv, "diag\tcubic_masks\t27\t3\ty\t%d\n", yw);
    fprintf(tsv, "diag\tcubic_masks\t27\t3\txor\t%d\n", xorbit);
    fprintf(tsv, "diag\tcubic_masks\t27\t3\twt_xor\t%d\n", popcnt((unsigned)xorbit));
    fprintf(tsv, "diag\tcubic_masks\t27\t3\tq_ends_zero\t%d\n", (!qx && !qy));
    fprintf(tsv, "diag\tcubic_masks\t27\t3\tF_ends_nonzero\t%d\n", (fx && fy));
    fprintf(tsv, "diag\tcubic_masks\t27\t3\tP_xor\t%d\n", fo ? 0 : 1);
    fprintf(tsv, "diag\tcubic_masks\t27\t3\tq_xor\t%d\n", qo);
    /* x,y in Z(q), so weak-OR forces F nonzero there. The XOR leaves Z(q) and F vanishes. */
    if (qx || qy || !fx || !fy || !qo || fo) {
        fprintf(stderr, "non-identity witness failed\n");
        fclose(tsv);
        return 1;
    }

    /* Small-cube degree lemmas, ranks, bias, origin indicator degree */
    int lemma_fail = 0;
    for (int N = 5; N <= 10; N++) {
        uint8_t *q = malloc(1 << N), *F = malloc(1 << N), *P = malloc(1 << N), *T = malloc(1 << N);
        if (N == 5) eval_linear(N, q, F, P, T);
        else if (N == 10) eval_two_block(10, 5, q, F, P, T);
        else eval_sym_cube(N, 3, a2_3, a3_3, q, F, P, T);
        int weak = cube_weak(q, F, N);
        int dq = degree_of_copy(q, N, 2);
        int dP = degree_of_copy(P, N, 3);
        int d3q = degree_scaled(q, N, 3);
        int d4P = degree_scaled(P, N, 4);
        int dT = degree_of_copy(T, N, 6);
        int dI;
        {
            int M = 1 << N;
            uint8_t *I = malloc((size_t)M);
            for (int i = 0; i < M; i++) I[i] = (uint8_t)(((q[i] == 0) && P[i]) ? 1 : 0);
            dI = degree_of_copy(I, N, 6);
            free(I);
        }
        if (d3q > dq || d4P > dP || dT > (dq > dP ? dq : dP)) lemma_fail++;
        double b6 = bias6(T, N);
        fprintf(tsv, "cube\tN%d\t%d\t-\tweak\t%d\n", N, N, weak);
        fprintf(tsv, "cube\tN%d\t%d\t-\tdeg2_q\t%d\n", N, N, dq);
        fprintf(tsv, "cube\tN%d\t%d\t-\tdeg3_P\t%d\n", N, N, dP);
        fprintf(tsv, "cube\tN%d\t%d\t-\tdeg6_3q\t%d\n", N, N, d3q);
        fprintf(tsv, "cube\tN%d\t%d\t-\tdeg6_4P\t%d\n", N, N, d4P);
        fprintf(tsv, "cube\tN%d\t%d\t-\tdeg6_T\t%d\n", N, N, dT);
        fprintf(tsv, "cube\tN%d\t%d\t-\tdeg6_I\t%d\n", N, N, dI);
        fprintf(tsv, "cube\tN%d\t%d\t-\tbias6\t%.8f\n", N, N, b6);
        if (N <= 8) {
            int rq = xor_rank_field(q, N, 2);
            int rP = xor_rank_field(P, N, 3);
            int rTq = xor_rank_q(T, N);
            fprintf(tsv, "rank\tN%d\t%d\t-\txor_rank2_q\t%d\n", N, N, rq);
            fprintf(tsv, "rank\tN%d\t%d\t-\txor_rank3_P\t%d\n", N, N, rP);
            fprintf(tsv, "rank\tN%d\t%d\t-\txor_rankQ_T\t%d\n", N, N, rTq);
            fprintf(tsv, "rank\tN%d\t%d\t-\tpartition_lb_Q\t%d\n", N, N, rTq);
        }
        free(q); free(F); free(P); free(T);
    }

    /* Relative rank on the two-block zero set, N=10. */
    {
        int N = 10, M = 1 << N;
        uint8_t *q = malloc(M), *F = malloc(M), *P = malloc(M), *T = malloc(M);
        eval_two_block(10, 5, q, F, P, T);
        int nZ = 0;
        for (int x = 0; x < M; x++) if (!q[x]) nZ++;
        int *Z = malloc((size_t)nZ * sizeof(int));
        int t = 0;
        for (int x = 0; x < M; x++) if (!q[x]) Z[t++] = x;
        uint8_t *A = malloc((size_t)nZ * nZ);
        int ident = 1;
        for (int i = 0; i < nZ; i++) for (int j = 0; j < nZ; j++) {
            uint8_t v = P[Z[i] ^ Z[j]];
            A[i * nZ + j] = v;
            if (i == j && v != 1) ident = 0;
            if (i != j && v != 0) ident = 0;
        }
        int rr = rank_mod_u8(A, nZ, nZ, 3);
        fprintf(tsv, "rel\ttwo_block10\t10\t2\tZq\t%d\n", nZ);
        fprintf(tsv, "rel\ttwo_block10\t10\t2\tidentity\t%d\n", ident);
        fprintf(tsv, "rel\ttwo_block10\t10\t2\trank3\t%d\n", rr);
        free(A); free(Z); free(q); free(F); free(P); free(T);
    }

    /* Random q gate */
    rng_state = 0xC0FFEE1234ULL;
    int random_rows = 0;
    int random_hard = 0;
    for (int N = 8; N <= 10; N++) {
        for (int d = 3; d <= 4; d++) {
            int samples = (N == 10) ? 3 : 4;
            for (int s = 0; s < samples; s++) {
                uint8_t *q = malloc(1 << N);
                uint8_t *F = malloc(1 << N);
                uint8_t *P = malloc(1 << N);
                random_poly(q, N, d, 2);
                random_poly(F, N, d, 3);
                for (int i = 0; i < (1 << N); i++) P[i] = F[i] ? 0 : 1;
                int dq = degree_of_copy(q, N, 2);
                int dP = degree_of_copy(P, N, 3);
                int d3q = degree_scaled(q, N, 3);
                int d4P = degree_scaled(P, N, 4);
                if (d3q > dq || d4P > dP) lemma_fail++;
                int od = origin_degree_f3(q, N);
                if (od > 2 * d) random_hard++;
                fprintf(tsv, "random\tN%d_d%d_s%d\t%d\t%d\tdeg2_q\t%d\n", N, d, s, N, d, dq);
                fprintf(tsv, "random\tN%d_d%d_s%d\t%d\t%d\torigin_deg\t%d\n", N, d, s, N, d, od);
                fprintf(tsv, "random\tN%d_d%d_s%d\t%d\t%d\tdeg6_3q\t%d\n", N, d, s, N, d, d3q);
                fprintf(tsv, "random\tN%d_d%d_s%d\t%d\t%d\tdeg6_4P\t%d\n", N, d, s, N, d, d4P);
                random_rows++;
                free(q); free(F); free(P);
            }
        }
    }

    /* BBR scale */
    int bbr_ok = 1;
    /* N=4: q = 0 iff wt even, F = 0 iff wt % 3 == 0 */
    for (int w = 1; w <= 4; w++) if ((w % 2 == 0) && (w % 3 == 0)) bbr_ok = 0;
    for (int w = 1; w <= 9; w++) if ((w % 4 == 0) && (w % 3 == 0)) bbr_ok = 0;
    for (int w = 1; w <= 16; w++) {
        int q0 = (w % 4 == 0);
        int f0 = (choose_mod(w, 3, 3) == 0);
        if (q0 && f0) bbr_ok = 0;
    }
    fprintf(tsv, "bbr\tscale\t0\t0\tok\t%d\n", bbr_ok);
    fprintf(tsv, "lemma\tall\t0\t0\tfail\t%d\n", lemma_fail);
    fprintf(tsv, "random\tsummary\t0\t0\trows\t%d\n", random_rows);
    fprintf(tsv, "random\tsummary\t0\t0\thard\t%d\n", random_hard);
    fclose(tsv);

    FILE *cert = fopen(cert_path, "w");
    fprintf(cert,
            "{\n"
            "  \"linear5_fail\": %d,\n"
            "  \"linear6_fail\": %d,\n"
            "  \"two_block10\": %d,\n"
            "  \"cubic27_fail\": %d,\n"
            "  \"cubic28_fail\": %d,\n"
            "  \"quartic36_fail\": %d,\n"
            "  \"quartic37_fail\": %d,\n"
            "  \"Z27\": %lld,\n"
            "  \"dim27\": %lld,\n"
            "  \"Z36\": %lld,\n"
            "  \"dim36\": %lld,\n"
            "  \"deg6_T_linear5\": %d,\n"
            "  \"deg6_T_cubic27\": %d,\n"
            "  \"deg6_T_quartic36\": %d,\n"
            "  \"lemma_fail\": %d,\n"
            "  \"bbr_ok\": %d,\n"
            "  \"random_rows\": %d,\n"
            "  \"random_hard\": %d,\n"
            "  \"base_crushed\": false\n"
            "}\n",
            lin5, lin6, tb10, cub27, cub28, qua36, qua37,
            Z27, dim27, Z36, dim36, degT5, degT27, degT36,
            lemma_fail, bbr_ok, random_rows, random_hard);
    fclose(cert);

    printf("ENGINE_DONE lemma_fail=%d random_rows=%d\n", lemma_fail, random_rows);
    (void)specs;
    return lemma_fail ? 1 : 0;
}
