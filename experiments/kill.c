/* Kill tests for quadratic separator degree over F3.
   Compile: gcc -O3 -march=native -o /tmp/kill /tmp/kill.c
*/
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

static int popcnt(uint32_t x) { return __builtin_popcount(x); }

/* Exact minimal separator degree of a zero-set containing 0.
   zeros_bit is a bitset only for N<=12? We'll pass an array of masks. */
static int solvable(const uint32_t *Z, int nZ, const uint32_t *M, int nM) {
    if (nZ == 0) return 1;
    if (nM == 0) return 0;
    /* Dense RREF, rows <= 4096, cols <= 512 for the calls we make.
       Allocate dynamically. */
    int cols = nM + 1;
    uint8_t *A = calloc((size_t)nZ * cols, 1);
    if (!A) { fprintf(stderr, "oom\n"); exit(1); }
    for (int i = 0; i < nZ; i++) {
        uint32_t z = Z[i];
        uint8_t *row = A + (size_t)i * cols;
        for (int j = 0; j < nM; j++) {
            uint32_t m = M[j];
            if ((z & m) == m) row[j] = 1;
        }
        row[nM] = 2;
    }
    int row = 0;
    for (int col = 0; col < nM && row < nZ; col++) {
        int piv = -1;
        for (int i = row; i < nZ; i++) {
            if (A[(size_t)i * cols + col]) { piv = i; break; }
        }
        if (piv < 0) continue;
        if (piv != row) {
            for (int j = col; j < cols; j++) {
                uint8_t tmp = A[(size_t)row * cols + j];
                A[(size_t)row * cols + j] = A[(size_t)piv * cols + j];
                A[(size_t)piv * cols + j] = tmp;
            }
        }
        if (A[(size_t)row * cols + col] == 2) {
            for (int j = col; j < cols; j++)
                A[(size_t)row * cols + j] = (uint8_t)((2 * A[(size_t)row * cols + j]) % 3);
        }
        for (int i = 0; i < nZ; i++) {
            if (i == row) continue;
            uint8_t f = A[(size_t)i * cols + col];
            if (!f) continue;
            if (f == 1) {
                for (int j = col; j < cols; j++) {
                    int v = (int)A[(size_t)i * cols + j] - A[(size_t)row * cols + j];
                    A[(size_t)i * cols + j] = (uint8_t)((v % 3 + 3) % 3);
                }
            } else {
                for (int j = col; j < cols; j++) {
                    int v = (int)A[(size_t)i * cols + j] - 2 * A[(size_t)row * cols + j];
                    A[(size_t)i * cols + j] = (uint8_t)((v % 3 + 3) % 3);
                }
            }
        }
        row++;
    }
    int ok = 1;
    for (int i = row; i < nZ; i++) {
        int all0 = 1;
        for (int j = 0; j < nM; j++) if (A[(size_t)i * cols + j]) { all0 = 0; break; }
        if (all0 && A[(size_t)i * cols + nM]) { ok = 0; break; }
    }
    free(A);
    return ok;
}

static int sep_degree(const uint32_t *zeros, int nzeros, int N) {
    /* zeros includes only nonempty */
    if (nzeros == 0) return 0;
    uint32_t *M = malloc(sizeof(uint32_t) * ((1u << N)));
    int nM = 0;
    int D = 0;
    for (int d = 1; d <= N; d++) {
        for (uint32_t m = 1; m < (1u << N); m++) {
            if (popcnt(m) == d) M[nM++] = m;
        }
        if (solvable(zeros, nzeros, M, nM)) { D = d; break; }
    }
    free(M);
    return D;
}

/* Quadratic eval: lin bits in low N, then pairs. */
static void quad_zeros(int N, uint64_t coeff, uint32_t *Z, int *nZ) {
    int nP = N * (N - 1) / 2;
    (void)nP;
    int pairs[64][2];
    int np = 0;
    for (int i = 0; i < N; i++)
        for (int j = i + 1; j < N; j++) {
            pairs[np][0] = i; pairs[np][1] = j; np++;
        }
    *nZ = 0;
    int total = 1 << N;
    for (int x = 1; x < total; x++) {
        int s = 0;
        for (int i = 0; i < N; i++)
            if ((x >> i) & 1) s ^= (int)((coeff >> i) & 1);
        for (int p = 0; p < np; p++) {
            if ((coeff >> (N + p)) & 1) {
                if (((x >> pairs[p][0]) & 1) && ((x >> pairs[p][1]) & 1)) s ^= 1;
            }
        }
        if (s == 0) Z[(*nZ)++] = (uint32_t)x;
    }
}

static int threshold_K(int N) {
    /* ceil((N-2)/3) ; violation if K < this, i.e. K <= this-1.
       N <= 3K+2 iff K >= ceil((N-2)/3). */
    if (N < 2) return 0;
    return (N - 2 + 2) / 3; /* ceil((N-2)/3) = floor((N-2+2)/3) */
}

static void exhaustive(int N) {
    int ncoef = N + N * (N - 1) / 2;
    if (ncoef > 24) { printf("skip exhaustive N=%d ncoef=%d\n", N, ncoef); return; }
    uint64_t total = 1ull << ncoef;
    uint32_t *Z = malloc(sizeof(uint32_t) * (1u << N));
    int need = threshold_K(N); /* K >= need to satisfy bound */
    printf("exhaustive N=%d quadratics=%llu need K>=%d\n", N, (unsigned long long)total, need);
    fflush(stdout);
    uint64_t viol = 0, nK[32] = {0};
    int max_excess = -1000, max_at_K = -1;
    clock_t t0 = clock();
    for (uint64_t c = 0; c < total; c++) {
        int nZ = 0;
        quad_zeros(N, c, Z, &nZ);
        int K = sep_degree(Z, nZ, N);
        if (K < 32) nK[K]++;
        int excess = N - 3 * K;
        if (excess > max_excess) { max_excess = excess; max_at_K = K; }
        if (K < need) {
            viol++;
            if (viol <= 5) {
                printf("  VIOLATION coeff=%llu K=%d excess=%d nZ=%d\n",
                       (unsigned long long)c, K, excess, nZ);
            }
        }
    }
    double sec = (double)(clock() - t0) / CLOCKS_PER_SEC;
    printf("  done %.2fs violations=%llu max N-3K=%d (at K=%d)\n", sec,
           (unsigned long long)viol, max_excess, max_at_K);
    printf("  K histogram:");
    for (int k = 0; k <= N; k++) if (nK[k]) printf(" %d:%llu", k, (unsigned long long)nK[k]);
    printf("\n");
    free(Z);
}

/* Existence of a quadratic with a degree-1 separator given weights a in F3.
   Returns 1 if some q has K<=1 for this a. */
static int exists_q_for_a(int N, const int *a) {
    int np = N * (N - 1) / 2;
    int ncoef = N + np;
    int pairs[64][2];
    int p = 0;
    for (int i = 0; i < N; i++)
        for (int j = i + 1; j < N; j++) { pairs[p][0] = i; pairs[p][1] = j; p++; }
    /* Collect equations q(x)=1 over F2 for x with weighted sum != 2. */
    int total = 1 << N;
    /* We'll RREF a bit matrix of width ncoef, up to `total` rows but stop at ncoef+1. */
    uint64_t rows[80];
    int nrows = 0;
    int width = ncoef; /* bits 0..width-1 coeffs, we store rhs in bit `width` if width<63 */
    if (width + 1 > 62) return -1;
    for (int x = 1; x < total; x++) {
        int s = 0;
        for (int i = 0; i < N; i++) if ((x >> i) & 1) s += a[i];
        s %= 3;
        if (s == 2) continue; /* allowed to be a zero */
        /* equation: q(x) = 1 */
        uint64_t row = 0;
        for (int i = 0; i < N; i++) if ((x >> i) & 1) row |= 1ull << i;
        for (int k = 0; k < np; k++) {
            if (((x >> pairs[k][0]) & 1) && ((x >> pairs[k][1]) & 1))
                row |= 1ull << (N + k);
        }
        row |= 1ull << width; /* rhs 1 */
        /* insert into RREF */
        uint64_t r = row;
        int placed = 0;
        for (int i = 0; i < nrows; i++) {
            uint64_t pivmask = rows[i] & -rows[i]; /* lowest set bit of pivot row; but rhs complicates */
            /* pivot is lowest bit among coefficient bits */
            uint64_t coeffbits = rows[i] & ((1ull << width) - 1);
            if (!coeffbits) continue;
            uint64_t piv = coeffbits & -coeffbits;
            if (r & piv) r ^= rows[i];
        }
        uint64_t coeffbits = r & ((1ull << width) - 1);
        if (!coeffbits) {
            if (r & (1ull << width)) return 0; /* 0=1 inconsistent */
            continue;
        }
        /* eliminate this pivot from existing rows and insert */
        uint64_t piv = coeffbits & -coeffbits;
        for (int i = 0; i < nrows; i++) if (rows[i] & piv) rows[i] ^= r;
        rows[nrows++] = r;
        (void)placed;
        if (nrows > ncoef + 2) break;
    }
    return 1;
}

static void scan_K_le_1(int N) {
    int need = threshold_K(N);
    printf("scan K<=1 N=%d (bound needs K>=%d; K<=1 violates if %d>1 or always if need>1)\n",
           N, need, need);
    fflush(stdout);
    int a[16];
    int found = 0;
    long long checked = 0;
    /* enumerate a in F3^N via base-3 integer, skip 0 */
    long long total = 1;
    for (int i = 0; i < N; i++) total *= 3;
    clock_t t0 = clock();
    for (long long t = 1; t < total; t++) {
        long long x = t;
        int all0 = 1;
        for (int i = 0; i < N; i++) { a[i] = (int)(x % 3); x /= 3; if (a[i]) all0 = 0; }
        if (all0) continue;
        checked++;
        if (exists_q_for_a(N, a)) {
            found++;
            if (found <= 8) {
                printf("  FOUND a=[");
                for (int i = 0; i < N; i++) printf("%d%s", a[i], i + 1 < N ? "," : "");
                printf("]\n");
            }
        }
    }
    double sec = (double)(clock() - t0) / CLOCKS_PER_SEC;
    printf("  checked %lld nonzero a in %.2fs, witnesses=%d\n", checked, sec, found);
}

int main(int argc, char **argv) {
    const char *mode = argc > 1 ? argv[1] : "small";
    if (strcmp(mode, "exh") == 0) {
        int n0 = argc > 2 ? atoi(argv[2]) : 1;
        int n1 = argc > 3 ? atoi(argv[3]) : 6;
        for (int n = n0; n <= n1; n++) exhaustive(n);
    } else if (strcmp(mode, "kle1") == 0) {
        int n0 = argc > 2 ? atoi(argv[2]) : 3;
        int n1 = argc > 3 ? atoi(argv[3]) : 8;
        for (int n = n0; n <= n1; n++) scan_K_le_1(n);
    } else if (strcmp(mode, "one") == 0) {
        /* verify known: e2 on N, coeff all pairs 1, no linear */
        int N = argc > 2 ? atoi(argv[2]) : 8;
        int np = N * (N - 1) / 2;
        uint64_t c = 0;
        for (int p = 0; p < np; p++) c |= 1ull << (N + p);
        uint32_t *Z = malloc(sizeof(uint32_t) * (1u << N));
        int nZ; quad_zeros(N, c, Z, &nZ);
        int K = sep_degree(Z, nZ, N);
        printf("e2 N=%d K=%d nZ=%d threshold=%d excess=%d\n", N, K, nZ, threshold_K(N), N - 3 * K);
        free(Z);
    } else {
        printf("usage: kill exh|kle1|one\n");
    }
    return 0;
}
