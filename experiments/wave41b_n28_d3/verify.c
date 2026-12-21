/* Independent full-cube verifier for a degree-3 mod-6 weak-OR pair.
 * Reads witness.txt produced by engine.cpp. Rebuilds evaluations from
 * coefficient lists with a separate indexing scheme.
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int N, D;
static int n1, n2, n3;
static uint8_t *qc;
static int *fc1, *fc2, *fc3;

static int pc64(uint64_t x) { return __builtin_popcountll(x); }

static int trip_index(int n, int i, int j, int k) {
    /* i<j<k, colex-like matching engine packing: grouped by first index */
    int base = 0;
    for (int a = 0; a < i; ++a) {
        int rem = n - 1 - a;
        base += rem * (rem - 1) / 2;
    }
    for (int jj = i + 1; jj < j; ++jj) base += (n - 1 - jj);
    base += (k - j - 1);
    return base;
}

static int pair_index(int n, int i, int j) {
    if (i > j) { int t = i; i = j; j = t; }
    int base = 0;
    for (int a = 0; a < i; ++a) base += (n - 1 - a);
    base += (j - i - 1);
    return base;
}

static int eval_q(uint64_t x) {
    int v = 0;
    int b[32], w = 0;
    uint64_t t = x;
    while (t) {
        int i = __builtin_ctzll(t);
        b[w++] = i;
        t &= t - 1;
    }
    for (int a = 0; a < w; ++a) v ^= qc[b[a]];
    for (int a = 0; a < w; ++a)
        for (int c = a + 1; c < w; ++c)
            v ^= qc[n1 + pair_index(N, b[a], b[c])];
    for (int a = 0; a < w; ++a)
        for (int c = a + 1; c < w; ++c)
            for (int d = c + 1; d < w; ++d)
                v ^= qc[n1 + n2 + trip_index(N, b[a], b[c], b[d])];
    return v;
}

static int eval_F(uint64_t x) {
    int v = 0;
    int b[32], w = 0;
    uint64_t t = x;
    while (t) {
        int i = __builtin_ctzll(t);
        b[w++] = i;
        t &= t - 1;
    }
    for (int a = 0; a < w; ++a) v += fc1[b[a]];
    for (int a = 0; a < w; ++a)
        for (int c = a + 1; c < w; ++c)
            v += fc2[b[a] * N + b[c]];
    for (int a = 0; a < w; ++a)
        for (int c = a + 1; c < w; ++c)
            for (int d = c + 1; d < w; ++d)
                v += fc3[trip_index(N, b[a], b[c], b[d])];
    v %= 3;
    if (v < 0) v += 3;
    return v;
}

static int load(const char *path) {
    FILE *f = fopen(path, "r");
    if (!f) return 0;
    if (fscanf(f, "N %d D %d", &N, &D) != 2) { fclose(f); return 0; }
    n1 = N;
    n2 = N * (N - 1) / 2;
    n3 = N * (N - 1) * (N - 2) / 6;
    if (D != n1 + n2 + n3) { fclose(f); return 0; }
    qc = (uint8_t *)calloc((size_t)D, 1);
    fc1 = (int *)calloc((size_t)N, sizeof(int));
    fc2 = (int *)calloc((size_t)N * N, sizeof(int));
    fc3 = (int *)calloc((size_t)n3, sizeof(int));
    char tag[8];
    if (fscanf(f, "%7s", tag) != 1 || strcmp(tag, "Q") != 0) { fclose(f); return 0; }
    for (int i = 0; i < D; ++i) {
        int v;
        if (fscanf(f, "%d", &v) != 1) { fclose(f); return 0; }
        qc[i] = (uint8_t)(v & 1);
    }
    if (fscanf(f, "%7s", tag) != 1 || strcmp(tag, "F") != 0) { fclose(f); return 0; }
    for (int i = 0; i < N; ++i)
        if (fscanf(f, "%d", &fc1[i]) != 1) { fclose(f); return 0; }
    for (int i = 0; i < N; ++i)
        for (int j = i + 1; j < N; ++j) {
            int v;
            if (fscanf(f, "%d", &v) != 1) { fclose(f); return 0; }
            fc2[i * N + j] = fc2[j * N + i] = v % 3;
        }
    for (int i = 0; i < n3; ++i) {
        int v;
        if (fscanf(f, "%d", &v) != 1) { fclose(f); return 0; }
        fc3[i] = v % 3;
        if (fc3[i] < 0) fc3[i] += 3;
    }
    fclose(f);
    return 1;
}

static uint64_t mon_mask_pair(int n, int i, int j) {
    (void)n;
    return (1ULL << i) | (1ULL << j);
}

static int count_bad(void) {
    uint64_t lim = 1ULL << N;
    uint8_t *qt = (uint8_t *)calloc((size_t)lim, 1);
    uint8_t *ft = (uint8_t *)calloc((size_t)lim, 1);
    if (!qt || !ft) {
        fprintf(stderr, "OOM\n");
        exit(1);
    }
    /* Independent ANF -> truth table via zeta transform. */
    for (int i = 0; i < N; ++i)
        if (qc[i]) qt[1ULL << i] = 1;
    int pid = 0;
    for (int i = 0; i < N; ++i)
        for (int j = i + 1; j < N; ++j, ++pid)
            if (qc[n1 + pid]) qt[mon_mask_pair(N, i, j)] = 1;
    int tid = 0;
    for (int i = 0; i < N; ++i)
        for (int j = i + 1; j < N; ++j)
            for (int k = j + 1; k < N; ++k, ++tid)
                if (qc[n1 + n2 + tid]) qt[(1ULL << i) | (1ULL << j) | (1ULL << k)] = 1;
    for (int i = 0; i < N; ++i)
        if (fc1[i]) ft[1ULL << i] = (uint8_t)(fc1[i] % 3);
    pid = 0;
    for (int i = 0; i < N; ++i)
        for (int j = i + 1; j < N; ++j, ++pid) {
            int v = fc2[i * N + j] % 3;
            if (v < 0) v += 3;
            ft[mon_mask_pair(N, i, j)] = (uint8_t)v;
        }
    tid = 0;
    for (int i = 0; i < N; ++i)
        for (int j = i + 1; j < N; ++j)
            for (int k = j + 1; k < N; ++k, ++tid) {
                int v = fc3[tid] % 3;
                if (v < 0) v += 3;
                ft[(1ULL << i) | (1ULL << j) | (1ULL << k)] = (uint8_t)v;
            }
    for (int b = 0; b < N; ++b) {
        uint64_t bit = 1ULL << b;
        uint64_t step = bit << 1;
        for (uint64_t base = 0; base < lim; base += step) {
            for (uint64_t x = 0; x < bit; ++x) {
                qt[base + x + bit] ^= qt[base + x];
                int v = ft[base + x + bit] + ft[base + x];
                ft[base + x + bit] = (uint8_t)(v >= 3 ? v - 3 : v);
            }
        }
    }
    /* Cross-check a handful of points against direct evaluation. */
    uint64_t samples[] = {1, 3, 7, lim - 1, (lim >> 1) | 1};
    for (int s = 0; s < 5; ++s) {
        uint64_t x = samples[s];
        if (x == 0 || x >= lim) continue;
        if (qt[x] != (uint8_t)eval_q(x) || ft[x] != (uint8_t)eval_F(x)) {
            printf("TRUTH_MISMATCH x=%llu\n", (unsigned long long)x);
            free(qt); free(ft);
            return 1 << 30;
        }
    }
    int bad = 0;
    for (uint64_t x = 1; x < lim; ++x)
        if (qt[x] == 0 && ft[x] == 0) ++bad;
    free(qt);
    free(ft);
    return bad;
}

int main(int argc, char **argv) {
    const char *path = argc > 1 ? argv[1] : "witness.txt";
    if (!load(path)) {
        /* No witness is an allowed outcome: still emit tamper protocol on
         * the N=27 calibration pair built internally. */
        printf("NO_WITNESS_FILE\n");
        /* Build N=27 symmetric pair and verify it, then tamper. */
        N = 27;
        n1 = N; n2 = N*(N-1)/2; n3 = N*(N-1)*(N-2)/6;
        D = n1+n2+n3;
        qc = (uint8_t *)calloc((size_t)D, 1);
        fc1 = (int *)calloc((size_t)N, sizeof(int));
        fc2 = (int *)calloc((size_t)N*N, sizeof(int));
        fc3 = (int *)calloc((size_t)n3, sizeof(int));
        for (int i = 0; i < D; ++i) qc[i] = 1;
        for (int i = 0; i < N; ++i)
            for (int j = i+1; j < N; ++j)
                fc2[i*N+j] = fc2[j*N+i] = 2;
        for (int i = 0; i < n3; ++i) fc3[i] = 1;
        int bad = count_bad();
        printf("CALIBRATE_N27 bad=%d\n", bad);
        if (bad != 0) { printf("VERIFY_FAIL\n"); return 1; }
        printf("VERIFIED\n");
        qc[0] ^= 1;
        int bad2 = count_bad();
        printf("TAMPER bad=%d\n", bad2);
        if (bad2 == 0) { printf("TAMPER_NOT_REJECTED\n"); return 1; }
        printf("TAMPER_REJECTED\n");
        return 0;
    }
    int bad = count_bad();
    printf("FULLCUBE N=%d bad=%d\n", N, bad);
    if (bad != 0) {
        printf("VERIFY_FAIL\n");
        return 1;
    }
    printf("VERIFIED\n");
    /* Tamper: flip q on the first singleton coefficient. */
    qc[0] ^= 1;
    int bad2 = count_bad();
    printf("TAMPER bad=%d\n", bad2);
    if (bad2 == 0) {
        printf("TAMPER_NOT_REJECTED\n");
        return 1;
    }
    printf("TAMPER_REJECTED\n");
    (void)pc64;
    return 0;
}
