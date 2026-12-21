/* Wave 24B independent evaluator.
 *
 * Sparse ANF witness, full Boolean cube via Möbius transform.
 *
 *   n d
 *   nq
 *   k i1 ... ik
 *   nf
 *   c k i1 ... ik
 *
 *   wave24b_eval cube|tamper|first witness.txt
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

static double now(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return ts.tv_sec + ts.tv_nsec * 1e-9;
}

static int N, D;
static uint32_t LIMIT;
static uint64_t *QWORDS;
static uint8_t *FANF, *FEV;

static inline int qbit(uint32_t mask) {
    return (int)((QWORDS[mask >> 6] >> (mask & 63)) & 1ULL);
}

static void load_witness(const char *path, int tamper) {
    FILE *fp = fopen(path, "r");
    if (!fp) { perror(path); exit(1); }
    if (fscanf(fp, "%d %d", &N, &D) != 2) { fprintf(stderr, "bad header\n"); exit(1); }
    if (N < 1 || N > 28) { fprintf(stderr, "cube checker supports 1<=N<=28\n"); exit(1); }
    LIMIT = 1u << N;
    QWORDS = calloc((LIMIT + 63) / 64, sizeof(uint64_t));
    FANF = calloc(LIMIT, 1);
    FEV = malloc(LIMIT);
    if (!QWORDS || !FANF || !FEV) { fprintf(stderr, "oom\n"); exit(1); }
    int nq;
    if (fscanf(fp, "%d", &nq) != 1) exit(1);
    int tampered = 0;
    for (int t = 0; t < nq; t++) {
        int k;
        if (fscanf(fp, "%d", &k) != 1) exit(1);
        if (k < 1 || k > D) { fprintf(stderr, "q degree %d\n", k); exit(1); }
        uint32_t m = 0;
        for (int i = 0; i < k; i++) {
            int v; if (fscanf(fp, "%d", &v) != 1) exit(1);
            if (v < 0 || v >= N) exit(1);
            m |= 1u << v;
        }
        QWORDS[m >> 6] ^= 1ULL << (m & 63);
        if (tamper && !tampered) {
            QWORDS[m >> 6] ^= 1ULL << (m & 63);
            tampered = 1;
        }
    }
    int nf;
    if (fscanf(fp, "%d", &nf) != 1) exit(1);
    for (int t = 0; t < nf; t++) {
        int c, k;
        if (fscanf(fp, "%d %d", &c, &k) != 2) exit(1);
        if (k < 1 || k > D) { fprintf(stderr, "F degree %d\n", k); exit(1); }
        uint32_t m = 0;
        for (int i = 0; i < k; i++) {
            int v; if (fscanf(fp, "%d", &v) != 1) exit(1);
            if (v < 0 || v >= N) exit(1);
            m |= 1u << v;
        }
        FANF[m] = (uint8_t)((FANF[m] + (c % 3) + 3) % 3);
        if (tamper && !tampered) {
            FANF[m] = (uint8_t)((FANF[m] + 1) % 3);
            tampered = 1;
        }
    }
    fclose(fp);
    if ((QWORDS[0] & 1ULL) || FANF[0]) { fprintf(stderr, "nonzero constant term\n"); exit(1); }
}

static void mobius_f2(void) {
    uint32_t nwords = LIMIT >> 6;
    for (int i = 0; i < N; i++) {
        uint32_t bit = 1u << i;
        if (i >= 6) {
            uint32_t wbit = bit >> 6;
            for (uint32_t w = 0; w < nwords; w++)
                if (w & wbit) QWORDS[w] ^= QWORDS[w ^ wbit];
        } else {
            uint64_t keep;
            switch (i) {
            case 0: keep = 0x5555555555555555ULL; break;
            case 1: keep = 0x3333333333333333ULL; break;
            case 2: keep = 0x0F0F0F0F0F0F0F0FULL; break;
            case 3: keep = 0x00FF00FF00FF00FFULL; break;
            case 4: keep = 0x0000FFFF0000FFFFULL; break;
            default: keep = 0x00000000FFFFFFFFULL; break;
            }
            for (uint32_t w = 0; w < nwords; w++)
                QWORDS[w] ^= (QWORDS[w] & keep) << bit;
        }
    }
}

static void mobius_f3(void) {
    memcpy(FEV, FANF, LIMIT);
    for (int i = 0; i < N; i++) {
        uint32_t bit = 1u << i, step = bit << 1;
        for (uint32_t base = 0; base < LIMIT; base += step) {
            uint8_t *f = FEV + base + bit;
            uint8_t *f0 = FEV + base;
            for (uint32_t off = 0; off < bit; off++) {
                unsigned s = (unsigned)f[off] + (unsigned)f0[off];
                f[off] = (uint8_t)(s >= 3 ? s - 3 : s);
            }
        }
    }
}

static int scan(int *first, int stop_first, int *out, int maxout, int *nout) {
    int bad = 0;
    *first = -1;
    *nout = 0;
    for (uint32_t mask = 1; mask < LIMIT; mask++) {
        if (qbit(mask) == 0 && FEV[mask] == 0) {
            if (!bad) *first = (int)mask;
            if (*nout < maxout) out[(*nout)++] = (int)mask;
            bad++;
            if (stop_first) return bad;
        }
    }
    return bad;
}

int main(int argc, char **argv) {
    if (argc < 3) {
        fprintf(stderr, "usage: %s cube|tamper|first witness.txt\n", argv[0]);
        return 1;
    }
    double t0 = now();
    int tamper = strcmp(argv[1], "tamper") == 0;
    int stop_first = strcmp(argv[1], "first") == 0;
    int batch = strcmp(argv[1], "bads") == 0;
    int maxout = 1;
    if (batch) maxout = (argc >= 4) ? atoi(argv[3]) : 32;
    load_witness(argv[2], tamper);
    mobius_f2();
    mobius_f3();
    int first = -1, nout = 0;
    int out[256];
    if (maxout > 256) maxout = 256;
    int bad = scan(&first, stop_first && !tamper, out, batch ? maxout : 1, &nout);
    printf("CUBE n=%d d=%d inputs=%u bad=%d first=%d time=%.3f tamper=%d origin_q=%d origin_f=%d\n",
           N, D, LIMIT, bad, first, now() - t0, tamper, qbit(0), FEV[0]);
    if (batch) {
        printf("BADS %d", nout);
        for (int i = 0; i < nout; i++) printf(" %d", out[i]);
        printf("\n");
    }
    if (tamper) return bad ? 0 : 1;
    return bad ? 1 : 0;
}
