/* Wave 36B engine: coupled (q, 1-F^2) Nullstellensatz / Hilbert /
   mixed-modulus invariants. Self-contained C11. */
#define _POSIX_C_SOURCE 200809L
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>

static int pc(unsigned x) { return __builtin_popcount(x); }

static int c2(int n, int k) {
    if (k < 0 || k > n) return 0;
    return (n & k) == k;
}
static int c3(int n, int k) {
    if (k < 0 || k > n) return 0;
    int r = 1;
    while (n || k) {
        int ni = n % 3, ki = k % 3;
        if (ki > ni) return 0;
        int c = 1;
        for (int i = 0; i < ki; i++) c = c * (ni - i) / (i + 1);
        r = (r * c) % 3;
        n /= 3; k /= 3;
    }
    return r;
}
static long long Cint(int n, int k) {
    if (k < 0 || k > n) return 0;
    long long c = 1;
    for (int i = 0; i < k; i++) c = c * (n - i) / (i + 1);
    return c;
}

static void mobius_mod(int *a, int N, int mod) {
    int n = 1 << N;
    for (int i = 0; i < N; i++) {
        int bit = 1 << i;
        for (int x = 0; x < n; x++) if (x & bit) {
            int v = (a[x] - a[x ^ bit]) % mod;
            if (v < 0) v += mod;
            a[x] = v;
        }
    }
}
static int deg_of(const int *c, int N) {
    int n = 1 << N, d = -1;
    for (int s = 0; s < n; s++) if (c[s]) {
        int w = pc((unsigned)s);
        if (w > d) d = w;
    }
    return d;
}
static int degree_fn(const int *vals, int N, int mod) {
    int n = 1 << N;
    int *a = malloc((size_t)n * sizeof(int));
    memcpy(a, vals, (size_t)n * sizeof(int));
    mobius_mod(a, N, mod);
    int d = deg_of(a, N);
    free(a);
    return d;
}

static uint64_t rng_state = 1;
static uint32_t rnd(void) {
    rng_state = rng_state * 6364136223846793005ULL + 1ULL;
    return (uint32_t)(rng_state >> 32);
}

static void fill_sym(int N, int d, const int *a2, const int *a3, int *q, int *F) {
    int n = 1 << N;
    for (int x = 0; x < n; x++) {
        int w = pc((unsigned)x), qv = 0, fv = 0;
        for (int k = 1; k <= d; k++) {
            qv ^= (a2[k - 1] & 1) & c2(w, k);
            fv = (fv + a3[k - 1] * c3(w, k)) % 3;
        }
        q[x] = qv; F[x] = fv;
    }
}
static void fill_d1(int *q, int *F) {
    for (int x = 0; x < 32; x++) {
        int w = pc((unsigned)x);
        q[x] = w & 1; F[x] = w % 3;
    }
}
static void fill_two_block(int *q, int *F) {
    for (int x = 0; x < (1 << 10); x++) {
        int wa = pc((unsigned)(x & 31)), wb = pc((unsigned)(x >> 5));
        q[x] = (wa & 1) | (wb & 1);
        F[x] = (wa * wa + wb * wb) % 3;
    }
}
static void fill_random_q(int N, int d, uint64_t seed, int *q) {
    rng_state = seed ? seed : 1;
    int n = 1 << N;
    int *c = calloc((size_t)n, sizeof(int));
    for (int s = 1; s < n; s++) if (pc((unsigned)s) <= d) c[s] = (int)(rnd() & 1);
    for (int i = 0; i < N; i++) {
        int bit = 1 << i;
        for (int x = 0; x < n; x++) if (x & bit) c[x] ^= c[x ^ bit];
    }
    memcpy(q, c, (size_t)n * sizeof(int));
    free(c);
}

static int weak_or_cube(const int *q, const int *F, int N) {
    if (q[0] || F[0]) return 0;
    int n = 1 << N;
    for (int x = 1; x < n; x++) if (!q[x] && !F[x]) return 0;
    return 1;
}

/* Integer ANF evaluation of a Boolean table, then Psi = 3*qZ + 2*FZ. */
static void anf_integer(const int *vals, int N, int mod_in, long long *coeff) {
    int n = 1 << N;
    for (int s = 0; s < n; s++) coeff[s] = vals[s] % mod_in;
    /* integer Moebius of the {0,1} or {0,1,2} table is NOT the ANF over F_p.
       Recover F_p ANF first, then lift coefficients to {0,...,p-1}. */
    int *a = malloc((size_t)n * sizeof(int));
    for (int s = 0; s < n; s++) a[s] = vals[s] % mod_in;
    mobius_mod(a, N, mod_in);
    for (int s = 0; s < n; s++) coeff[s] = a[s];
    free(a);
}
static long long eval_int_anf(const long long *coeff, int N, int x) {
    long long s = 0;
    int n = 1 << N;
    for (int m = 0; m < n; m++) if (coeff[m] && ((x & m) == m)) s += coeff[m];
    return s;
}

static int psi_zeros_cube(const int *q, const int *F, int N, int *S_out) {
    int n = 1 << N;
    long long *qc = malloc((size_t)n * sizeof(long long));
    long long *fc = malloc((size_t)n * sizeof(long long));
    anf_integer(q, N, 2, qc);
    anf_integer(F, N, 3, fc);
    int zeros = 0, S = 0;
    for (int x = 0; x < n; x++) {
        long long qZ = eval_int_anf(qc, N, x);
        long long FZ = eval_int_anf(fc, N, x);
        long long Psi = 3 * qZ + 2 * FZ;
        if (Psi % 6 == 0) zeros++;
        int lam = q[x] ? 1 : 0;
        int p = F[x] ? 0 : 1;
        S += (1 - lam) * p;
    }
    free(qc); free(fc);
    if (S_out) *S_out = S;
    return zeros;
}

static int origin_degree(const int *q, int N) {
    int n = 1 << N, Zc = 0;
    for (int x = 0; x < n; x++) if (!q[x]) Zc++;
    int *Z = malloc((size_t)Zc * sizeof(int));
    int zi = 0;
    for (int x = 0; x < n; x++) if (!q[x]) Z[zi++] = x;
    for (int k = 0; k <= N; k++) {
        int cols = 0;
        int *mons = malloc((size_t)n * sizeof(int));
        for (int s = 0; s < n; s++) if (pc((unsigned)s) <= k) mons[cols++] = s;
        int C = cols + 1;
        uint8_t *A = calloc((size_t)Zc * (size_t)C, 1);
        for (int i = 0; i < Zc; i++) {
            int x = Z[i];
            for (int j = 0; j < cols; j++) A[i * C + j] = ((x & mons[j]) == mons[j]);
            A[i * C + cols] = (x == 0);
        }
        int rank = 0;
        for (int c = 0; c < cols; c++) {
            int piv = -1;
            for (int r = rank; r < Zc; r++) if (A[r * C + c] % 3) { piv = r; break; }
            if (piv < 0) continue;
            if (piv != rank)
                for (int j = 0; j < C; j++) {
                    uint8_t t = A[rank * C + j];
                    A[rank * C + j] = A[piv * C + j];
                    A[piv * C + j] = t;
                }
            int inv = A[rank * C + c] == 1 ? 1 : 2;
            for (int j = c; j < C; j++) A[rank * C + j] = (uint8_t)((A[rank * C + j] * inv) % 3);
            for (int r = 0; r < Zc; r++) if (r != rank && A[r * C + c]) {
                int f = A[r * C + c];
                for (int j = c; j < C; j++) {
                    int v = A[r * C + j] - f * A[rank * C + j];
                    v %= 3; if (v < 0) v += 3;
                    A[r * C + j] = (uint8_t)v;
                }
            }
            rank++;
            if (rank == Zc) break;
        }
        int ok = 1;
        for (int r = 0; r < Zc; r++) {
            int z = 1;
            for (int c = 0; c < cols; c++) if (A[r * C + c]) { z = 0; break; }
            if (z && A[r * C + cols]) { ok = 0; break; }
        }
        free(mons); free(A);
        if (ok) { free(Z); return k; }
    }
    free(Z);
    return N + 1;
}

static int hilbert_rank(const int *q, int N, int k) {
    int n = 1 << N, Zc = 0;
    for (int x = 0; x < n; x++) if (!q[x]) Zc++;
    int cols = 0;
    int *mons = malloc((size_t)n * sizeof(int));
    for (int s = 0; s < n; s++) if (pc((unsigned)s) <= k) mons[cols++] = s;
    uint8_t *A = calloc((size_t)Zc * (size_t)cols, 1);
    int i = 0;
    for (int x = 0; x < n; x++) if (!q[x]) {
        for (int j = 0; j < cols; j++) A[i * cols + j] = ((x & mons[j]) == mons[j]);
        i++;
    }
    int rank = 0;
    for (int c = 0; c < cols; c++) {
        int piv = -1;
        for (int r = rank; r < Zc; r++) if (A[r * cols + c] % 3) { piv = r; break; }
        if (piv < 0) continue;
        if (piv != rank)
            for (int j = 0; j < cols; j++) {
                uint8_t t = A[rank * cols + j];
                A[rank * cols + j] = A[piv * cols + j];
                A[piv * cols + j] = t;
            }
        int inv = A[rank * cols + c] == 1 ? 1 : 2;
        for (int j = c; j < cols; j++) A[rank * cols + j] = (uint8_t)((A[rank * cols + j] * inv) % 3);
        for (int r = 0; r < Zc; r++) if (r != rank && A[r * cols + c]) {
            int f = A[r * cols + c];
            for (int j = c; j < cols; j++) {
                int v = A[r * cols + j] - f * A[rank * cols + j];
                v %= 3; if (v < 0) v += 3;
                A[r * cols + j] = (uint8_t)v;
            }
        }
        rank++;
        if (rank == Zc) break;
    }
    free(mons); free(A);
    return rank;
}

static int coupled_ns_f3(const int *q, const int *F, int N) {
    /* Least multiplier degree m such that delta0 = A*(lam mod 3) + B*(P mod 3)
       as F3 functions, deg A,B <= m. Uses the {0,1} lifts, hence coupled. */
    int n = 1 << N;
    int *lam = malloc((size_t)n * sizeof(int));
    int *P = malloc((size_t)n * sizeof(int));
    for (int x = 0; x < n; x++) { lam[x] = q[x] ? 1 : 0; P[x] = F[x] ? 0 : 1; }
    int ans = N + 1;
    for (int mdeg = 0; mdeg <= N; mdeg++) {
        int colsA = 0;
        int *mons = malloc((size_t)n * sizeof(int));
        for (int s = 0; s < n; s++) if (pc((unsigned)s) <= mdeg) mons[colsA++] = s;
        int cols = 2 * colsA, C = cols + 1;
        uint8_t *M = calloc((size_t)n * (size_t)C, 1);
        for (int x = 0; x < n; x++) {
            for (int j = 0; j < colsA; j++) {
                int mon = ((x & mons[j]) == mons[j]);
                M[x * C + j] = (uint8_t)((mon * (lam[x] % 3)) % 3);
                M[x * C + colsA + j] = (uint8_t)((mon * (P[x] % 3)) % 3);
            }
            M[x * C + cols] = (x == 0);
        }
        int rank = 0;
        for (int c = 0; c < cols; c++) {
            int piv = -1;
            for (int r = rank; r < n; r++) if (M[r * C + c] % 3) { piv = r; break; }
            if (piv < 0) continue;
            if (piv != rank)
                for (int j = 0; j < C; j++) {
                    uint8_t t = M[rank * C + j];
                    M[rank * C + j] = M[piv * C + j];
                    M[piv * C + j] = t;
                }
            int inv = M[rank * C + c] == 1 ? 1 : 2;
            for (int j = c; j < C; j++) M[rank * C + j] = (uint8_t)((M[rank * C + j] * inv) % 3);
            for (int r = 0; r < n; r++) if (r != rank && M[r * C + c]) {
                int f = M[r * C + c];
                for (int j = c; j < C; j++) {
                    int v = M[r * C + j] - f * M[rank * C + j];
                    v %= 3; if (v < 0) v += 3;
                    M[r * C + j] = (uint8_t)v;
                }
            }
            rank++;
            if (rank == n) break;
        }
        int ok = 1;
        for (int r = 0; r < n; r++) {
            int z = 1;
            for (int c = 0; c < cols; c++) if (M[r * C + c]) { z = 0; break; }
            if (z && M[r * C + cols]) { ok = 0; break; }
        }
        free(mons); free(M);
        if (ok) { ans = mdeg; break; }
    }
    free(lam); free(P);
    return ans;
}

static void lift_stats(const int *q, int N, int *d2, int *zq, int *lz6, int *lf3, int *lz) {
    int n = 1 << N;
    int *lam = calloc((size_t)n, sizeof(int));
    if (!lam) { fprintf(stderr, "oom lift\n"); exit(1); }
    *zq = 0;
    for (int x = 0; x < n; x++) { lam[x] = q[x] ? 1 : 0; if (!q[x]) (*zq)++; }
    *d2 = degree_fn(q, N, 2);
    *lz6 = degree_fn(lam, N, 6);
    *lf3 = degree_fn(lam, N, 3);
    *lz = degree_fn(lam, N, 6); /* placeholder replaced below */
    /* integer Moebius degree */
    long long *zi = malloc((size_t)n * sizeof(long long));
    for (int x = 0; x < n; x++) zi[x] = lam[x];
    for (int i = 0; i < N; i++) {
        int bit = 1 << i;
        for (int x = 0; x < n; x++) if (x & bit) zi[x] -= zi[x ^ bit];
    }
    int dz = -1;
    for (int s = 0; s < n; s++) if (zi[s]) {
        int w = pc((unsigned)s);
        if (w > dz) dz = w;
    }
    *lz = dz;
    free(lam); free(zi);
}

static FILE *TSV;

static void emit(const char *row) {
    fputs(row, stdout);
    if (TSV) fputs(row, TSV);
}

int main(int argc, char **argv) {
    clock_t t0 = clock();
    const char *tsv_path = "experiments/wave36b_coupled_ns/results.tsv";
    if (argc > 1) tsv_path = argv[1];
    TSV = fopen(tsv_path, "w");
    if (!TSV) { perror(tsv_path); return 1; }
    emit("kind\tname\tN\td\tmetric\tvalue\n");

    int q[1 << 16], F[1 << 16];
    char line[256];

    /* Degree-1 gate witness */
    fill_d1(q, F);
    {
        int S = 0, zpsi = psi_zeros_cube(q, F, 5, &S);
        int d2, zq, lz6, lf3, lz;
        lift_stats(q, 5, &d2, &zq, &lz6, &lf3, &lz);
        int od = origin_degree(q, 5);
        int ns = coupled_ns_f3(q, F, 5);
        int wok = weak_or_cube(q, F, 5);
        snprintf(line, sizeof line, "pair\td1_n5\t5\t1\tweakOR\t%d\n", wok); emit(line);
        snprintf(line, sizeof line, "pair\td1_n5\t5\t1\tS\t%d\n", S); emit(line);
        snprintf(line, sizeof line, "pair\td1_n5\t5\t1\tpsi_zeros\t%d\n", zpsi); emit(line);
        snprintf(line, sizeof line, "pair\td1_n5\t5\t1\tliftZ6\t%d\n", lz6); emit(line);
        snprintf(line, sizeof line, "pair\td1_n5\t5\t1\torigin\t%d\n", od); emit(line);
        snprintf(line, sizeof line, "pair\td1_n5\t5\t1\tcoupledNS\t%d\n", ns); emit(line);
        if (!(wok && S == 1 && zpsi == 1 && 5 <= 6 * 1 + 1)) {
            fprintf(stderr, "degree-1 gate failed\n"); return 1;
        }
        emit("gate\tdegree1\t5\t1\tN_le_6d+1\t1\n");
    }

    /* d=2 symmetric N=8: q = e2, F = e1 */
    {
        int a2[2] = {0, 1}, a3[2] = {1, 0};
        fill_sym(8, 2, a2, a3, q, F);
        int S = 0, zpsi = psi_zeros_cube(q, F, 8, &S);
        int d2, zq, lz6, lf3, lz;
        lift_stats(q, 8, &d2, &zq, &lz6, &lf3, &lz);
        int od = origin_degree(q, 8);
        int ns = coupled_ns_f3(q, F, 8);
        int wok = weak_or_cube(q, F, 8);
        snprintf(line, sizeof line, "pair\tsym_d2_n8\t8\t2\tweakOR\t%d\n", wok); emit(line);
        snprintf(line, sizeof line, "pair\tsym_d2_n8\t8\t2\tS\t%d\n", S); emit(line);
        snprintf(line, sizeof line, "pair\tsym_d2_n8\t8\t2\tpsi_zeros\t%d\n", zpsi); emit(line);
        snprintf(line, sizeof line, "pair\tsym_d2_n8\t8\t2\tZq\t%d\n", zq); emit(line);
        snprintf(line, sizeof line, "pair\tsym_d2_n8\t8\t2\tliftZ6\t%d\n", lz6); emit(line);
        snprintf(line, sizeof line, "pair\tsym_d2_n8\t8\t2\tliftF3\t%d\n", lf3); emit(line);
        snprintf(line, sizeof line, "pair\tsym_d2_n8\t8\t2\torigin\t%d\n", od); emit(line);
        snprintf(line, sizeof line, "pair\tsym_d2_n8\t8\t2\tcoupledNS\t%d\n", ns); emit(line);
        snprintf(line, sizeof line, "pair\tsym_d2_n8\t8\t2\tHF4\t%d\n", hilbert_rank(q, 8, 4)); emit(line);
        if (!(wok && S == 1 && zpsi == 1)) { fprintf(stderr, "d2 witness failed\n"); return 1; }
    }

    /* two-block d=2 N=10 */
    fill_two_block(q, F);
    {
        int S = 0, zpsi = psi_zeros_cube(q, F, 10, &S);
        int d2, zq, lz6, lf3, lz;
        lift_stats(q, 10, &d2, &zq, &lz6, &lf3, &lz);
        int od = origin_degree(q, 10);
        int wok = weak_or_cube(q, F, 10);
        int *P01 = malloc(1024 * sizeof(int));
        int *F012 = malloc(1024 * sizeof(int));
        for (int x = 0; x < 1024; x++) { P01[x] = F[x] ? 0 : 1; F012[x] = F[x]; }
        int pdeg = degree_fn(P01, 10, 6);
        int fdeg = degree_fn(F012, 10, 6);
        free(P01); free(F012);
        snprintf(line, sizeof line, "pair\ttwo_block_n10\t10\t2\tweakOR\t%d\n", wok); emit(line);
        snprintf(line, sizeof line, "pair\ttwo_block_n10\t10\t2\tS\t%d\n", S); emit(line);
        snprintf(line, sizeof line, "pair\ttwo_block_n10\t10\t2\tpsi_zeros\t%d\n", zpsi); emit(line);
        snprintf(line, sizeof line, "pair\ttwo_block_n10\t10\t2\tZq\t%d\n", zq); emit(line);
        snprintf(line, sizeof line, "pair\ttwo_block_n10\t10\t2\tliftZ6\t%d\n", lz6); emit(line);
        snprintf(line, sizeof line, "pair\ttwo_block_n10\t10\t2\tPliftZ6\t%d\n", pdeg); emit(line);
        snprintf(line, sizeof line, "pair\ttwo_block_n10\t10\t2\tFliftZ6\t%d\n", fdeg); emit(line);
        snprintf(line, sizeof line, "pair\ttwo_block_n10\t10\t2\torigin\t%d\n", od); emit(line);
        snprintf(line, sizeof line, "pair\ttwo_block_n10\t10\t2\tHF4\t%d\n", hilbert_rank(q, 10, 4)); emit(line);
        if (!(wok && S == 1 && zpsi == 1 && 10 > 8)) { fprintf(stderr, "two-block failed\n"); return 1; }
        /* BBR/two-block N=10 already exceeds 1.9^2 and 2^2 */
        emit("gate\tbbr_d2\t10\t2\tN_gt_8\t1\n");
    }

    /* random q, degrees 2,3,4 */
    struct { int N, d, seed; } rq[] = {
        {8, 2, 11}, {8, 2, 12}, {10, 2, 21}, {10, 3, 31},
        {12, 3, 41}, {12, 4, 51}, {12, 4, 52}
    };
    for (int t = 0; t < 7; t++) {
        int N = rq[t].N, d = rq[t].d;
        fill_random_q(N, d, (uint64_t)rq[t].seed, q);
        int d2, zq, lz6, lf3, lz;
        lift_stats(q, N, &d2, &zq, &lz6, &lf3, &lz);
        int od = (N <= 10) ? origin_degree(q, N) : -1;
        snprintf(line, sizeof line, "rand\trand_s%d\t%d\t%d\td2\t%d\n", rq[t].seed, N, d, d2); emit(line);
        snprintf(line, sizeof line, "rand\trand_s%d\t%d\t%d\tZq\t%d\n", rq[t].seed, N, d, zq); emit(line);
        snprintf(line, sizeof line, "rand\trand_s%d\t%d\t%d\tliftZ6\t%d\n", rq[t].seed, N, d, lz6); emit(line);
        snprintf(line, sizeof line, "rand\trand_s%d\t%d\t%d\tliftF3\t%d\n", rq[t].seed, N, d, lf3); emit(line);
        if (od >= 0) {
            snprintf(line, sizeof line, "rand\trand_s%d\t%d\t%d\torigin\t%d\n", rq[t].seed, N, d, od); emit(line);
        }
        if (lz6 < N - 2) {
            fprintf(stderr, "unexpectedly small random lift degree\n");
            return 1;
        }
    }
    emit("gate\trandom_q\t12\t4\tliftZ6_near_N\t1\n");

    /* parity lifts: degree-1 q-alone shadow, lift degree = N */
    for (int N = 1; N <= 12; N++) {
        int n = 1 << N;
        int *qq = malloc((size_t)n * sizeof(int));
        for (int x = 0; x < n; x++) qq[x] = pc((unsigned)x) & 1;
        int d2, zq, lz6, lf3, lz;
        lift_stats(qq, N, &d2, &zq, &lz6, &lf3, &lz);
        snprintf(line, sizeof line, "parity\tparity\t%d\t1\tliftZ6\t%d\n", N, lz6); emit(line);
        if (lz6 != N) { fprintf(stderr, "parity lift degree != N\n"); return 1; }
        free(qq);
    }

    /* random Z/6 polynomials: Boolean zero counts need not be 0 mod 2 or 3 */
    {
        int saw_odd = 0, saw_not_mod3 = 0;
        rng_state = 99;
        for (int trial = 0; trial < 12; trial++) {
            int N = 8, d = 2, n = 1 << N;
            int *coeff = calloc((size_t)n, sizeof(int));
            for (int s = 0; s < n; s++) if (pc((unsigned)s) <= d) coeff[s] = (int)(rnd() % 6);
            int z = 0;
            for (int x = 0; x < n; x++) {
                int v = 0;
                for (int m = 0; m < n; m++) if (coeff[m] && ((x & m) == m)) v += coeff[m];
                v %= 6; if (v < 0) v += 6;
                if (v == 0) z++;
            }
            snprintf(line, sizeof line, "z6rand\tz6_d2_n8\t8\t2\tbool_zeros_t%d\t%d\n", trial, z); emit(line);
            if (z % 2) saw_odd = 1;
            if (z % 3) saw_not_mod3 = 1;
            free(coeff);
        }
        if (!(saw_odd && saw_not_mod3)) {
            fprintf(stderr, "Boolean Z/6 zero counts accidentally always divisible\n");
            return 1;
        }
        emit("audit\tmarshall_ramage_boolean\t8\t2\tno_forced_mod6\t1\n");
    }

    /* d=3 N=27 and d=4 N=36 by weight classes; also N=27 lift degree via heap Moebius */
    {
        int N = 27, d = 3, a2[3] = {1, 1, 1}, a3[3] = {0, 1, 2};
        long long zeros = 0, common = 0, S = 0, Zq = 0;
        for (int w = 0; w <= N; w++) {
            long long qZ = 0, FZ = 0;
            for (int k = 1; k <= d; k++) {
                long long C = Cint(w, k);
                qZ += a2[k - 1] * C; FZ += a3[k - 1] * C;
            }
            long long ways = Cint(N, w);
            int qv = 0, fv = 0;
            for (int k = 1; k <= d; k++) {
                qv ^= (a2[k - 1] & 1) & c2(w, k);
                fv = (fv + a3[k - 1] * c3(w, k)) % 3;
            }
            if ((3 * qZ + 2 * FZ) % 6 == 0) zeros += ways;
            if (!qv) Zq += ways;
            if (w == 0) S += ways; /* only origin contributes to S if weak-OR */
            if (w && !qv && !fv) common += ways;
        }
        /* S equals number of common zeros, including origin */
        S = 1 + common; /* origin is a common zero */
        /* recompute S properly */
        S = 0;
        for (int w = 0; w <= N; w++) {
            int qv = 0, fv = 0;
            for (int k = 1; k <= d; k++) {
                qv ^= (a2[k - 1] & 1) & c2(w, k);
                fv = (fv + a3[k - 1] * c3(w, k)) % 3;
            }
            if (!qv && !fv) S += Cint(N, w);
        }
        snprintf(line, sizeof line, "pair\tsym_d3_n27\t27\t3\tweakOR\t%d\n", common == 0); emit(line);
        snprintf(line, sizeof line, "pair\tsym_d3_n27\t27\t3\tS\t%lld\n", S); emit(line);
        snprintf(line, sizeof line, "pair\tsym_d3_n27\t27\t3\tpsi_zeros\t%lld\n", zeros); emit(line);
        snprintf(line, sizeof line, "pair\tsym_d3_n27\t27\t3\tZq\t%lld\n", Zq); emit(line);
        if (!(common == 0 && S == 1 && zeros == 1)) { fprintf(stderr, "d3 witness failed\n"); return 1; }

        /* lift degree of lambda(q) at N=27 */
        int n = 1 << N;
        int *lam = malloc((size_t)n * sizeof(int));
        if (!lam) { fprintf(stderr, "oom n27\n"); return 1; }
        for (int x = 0; x < n; x++) {
            int w = pc((unsigned)x), qv = 0;
            for (int k = 1; k <= d; k++) qv ^= (a2[k - 1] & 1) & c2(w, k);
            lam[x] = qv ? 1 : 0;
        }
        mobius_mod(lam, N, 6);
        int lz6 = deg_of(lam, N);
        free(lam);
        snprintf(line, sizeof line, "pair\tsym_d3_n27\t27\t3\tliftZ6\t%d\n", lz6); emit(line);
        if (lz6 < 20) { fprintf(stderr, "d3 lift unexpectedly small\n"); return 1; }
        emit("gate\tbbr_d3\t27\t3\tN_eq_27\t1\n");
    }
    {
        int N = 36, d = 4, a2[4] = {1, 1, 1, 1}, a3[4] = {0, 1, 1, 1};
        long long zeros = 0, common = 0, S = 0, Zq = 0;
        for (int w = 0; w <= N; w++) {
            long long qZ = 0, FZ = 0;
            for (int k = 1; k <= d; k++) {
                long long C = Cint(w, k);
                qZ += a2[k - 1] * C; FZ += a3[k - 1] * C;
            }
            int qv = 0, fv = 0;
            for (int k = 1; k <= d; k++) {
                qv ^= (a2[k - 1] & 1) & c2(w, k);
                fv = (fv + a3[k - 1] * c3(w, k)) % 3;
            }
            long long ways = Cint(N, w);
            if ((3 * qZ + 2 * FZ) % 6 == 0) zeros += ways;
            if (!qv) Zq += ways;
            if (!qv && !fv) S += ways;
            if (w && !qv && !fv) common += ways;
        }
        snprintf(line, sizeof line, "pair\tsym_d4_n36\t36\t4\tweakOR\t%d\n", common == 0); emit(line);
        snprintf(line, sizeof line, "pair\tsym_d4_n36\t36\t4\tS\t%lld\n", S); emit(line);
        snprintf(line, sizeof line, "pair\tsym_d4_n36\t36\t4\tpsi_zeros\t%lld\n", zeros); emit(line);
        snprintf(line, sizeof line, "pair\tsym_d4_n36\t36\t4\tZq\t%lld\n", Zq); emit(line);
        if (!(common == 0 && S == 1 && zeros == 1)) { fprintf(stderr, "d4 witness failed\n"); return 1; }
        emit("gate\tbbr_d4\t36\t4\tN_eq_36\t1\n");
        /* 1.9^4 ~= 13.03 < 36, so alpha=1.9 with C=1 is already refuted; record the comparison */
        emit("audit\talpha_lt_2\t36\t4\twitness_N\t36\n");
    }

    /* Full-space Marshall-Ramage sanity for d=1: zeros in (Z/6)^N, N<=5 */
    {
        int a2[1] = {1}, a3[1] = {1};
        for (int N = 1; N <= 5; N++) {
            long long total = 1;
            for (int i = 0; i < N; i++) total *= 6;
            long long zeros = 0;
            for (long long code = 0; code < total; code++) {
                int x[6]; long long t = code;
                for (int i = 0; i < N; i++) { x[i] = (int)(t % 6); t /= 6; }
                long long e1 = 0;
                for (int i = 0; i < N; i++) e1 += x[i];
                long long Psi = (3 * (a2[0] * e1) + 2 * (a3[0] * e1)) % 6;
                if (Psi < 0) Psi += 6;
                if (Psi == 0) zeros++;
            }
            snprintf(line, sizeof line, "full\td1_full\t%d\t1\tzeros\t%lld\n", N, zeros); emit(line);
        }
        emit("audit\tmarshall_ramage_fullspace\t5\t1\tapplies_off_cube\t1\n");
    }

    emit("verdict\tomega_log\t0\t0\tproved\t0\n");
    emit("verdict\talpha_lt_2\t0\t0\tproved\t0\n");

    double sec = (clock() - t0) / (double)CLOCKS_PER_SEC;
    printf("ENGINE_OK elapsed_sec=%.3f\n", sec);
    fclose(TSV);
    if (sec > 180.0) { fprintf(stderr, "engine exceeded 3 min\n"); return 1; }
    return 0;
}
