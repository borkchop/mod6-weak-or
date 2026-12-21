/* Exact Boolean-cube slice census for Wave 22B.
 *
 * Symmetric families are enumerated by Hamming weight with binomial
 * multiplicities, so N=30 is instantaneous. Bent quadratics are streamed.
 *
 * Compile: gcc -O3 -std=c11 -o slice_census slice_census.c
 * Usage:   ./slice_census FAMILY N
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

static int popcnt(uint32_t x) { return __builtin_popcount(x); }

static int binom_mod2(int w, int k) { return ((w & k) == k) ? 1 : 0; }

static uint64_t binom_u64(int n, int k) {
    if (k < 0 || k > n) return 0;
    if (k > n - k) k = n - k;
    uint64_t r = 1;
    for (int i = 1; i <= k; i++) {
        r = r * (uint64_t)(n - k + i) / (uint64_t)i;
    }
    return r;
}

static int q_weight(const char *fam, int w) {
    if (strcmp(fam, "e1e4") == 0)
        return binom_mod2(w, 1) ^ binom_mod2(w, 4);
    if (strcmp(fam, "e1e4e5") == 0)
        return binom_mod2(w, 1) ^ binom_mod2(w, 4) ^ binom_mod2(w, 5);
    if (strcmp(fam, "e123") == 0 || strcmp(fam, "bbr4") == 0)
        return (w % 4 == 0) ? 0 : 1;
    if (strcmp(fam, "parity") == 0)
        return w & 1;
    return -1;
}

/* Partners, values in {0,1,2}. Weight-only partners ignore the mask. */
static int F_pair_bits(int x0, int x1) { return (x0 + x1 + x0 * x1) % 3; }
static int F_bbr3_w(int w) { return (w % 3 == 0) ? 0 : 1; }
static int F_wt3_w(int w) { return w % 3; }

typedef struct {
    uint64_t cube[3];
    uint64_t slice[3];
} Hist;

static void hist_add(Hist *h, int fv, uint64_t mult, int onZ) {
    h->cube[fv] += mult;
    if (onZ) h->slice[fv] += mult;
}

static void emit(const char *fam, int N, uint64_t npts, uint64_t zq, int64_t bias,
                 uint64_t common_bbr, Hist *pair, Hist *bent3, Hist *wt3, Hist *bbr3,
                 Hist *cubic) {
    printf("{\n");
    printf("  \"family\": \"%s\",\n", fam);
    printf("  \"N\": %d,\n", N);
    printf("  \"npts\": %llu,\n", (unsigned long long)npts);
    printf("  \"Zq\": %llu,\n", (unsigned long long)zq);
    printf("  \"bias_num\": %lld,\n", (long long)bias);
    printf("  \"common_bbr3\": %llu,\n", (unsigned long long)common_bbr);
    printf("  \"partners\": {\n");
    Hist *hs[] = {pair, bent3, wt3, bbr3, cubic};
    const char *ns[] = {"pair", "bent3", "wt3", "bbr3", "cubic012"};
    for (int p = 0; p < 5; p++) {
        printf("    \"%s\": {\"cube\": [%llu,%llu,%llu], \"slice\": [%llu,%llu,%llu]}%s\n",
               ns[p],
               (unsigned long long)hs[p]->cube[0],
               (unsigned long long)hs[p]->cube[1],
               (unsigned long long)hs[p]->cube[2],
               (unsigned long long)hs[p]->slice[0],
               (unsigned long long)hs[p]->slice[1],
               (unsigned long long)hs[p]->slice[2],
               p == 4 ? "" : ",");
    }
    printf("  }\n}\n");
}

static int census_symmetric(const char *fam, int N) {
    uint64_t npts = 1ULL << N;
    uint64_t zq = 0, common_bbr = 0;
    int64_t bias = 0;
    Hist pair = {0}, bent3 = {0}, wt3 = {0}, bbr3 = {0}, cubic = {0};

    /* Precompute C(N,w). */
    uint64_t C[31];
    for (int w = 0; w <= N; w++) C[w] = binom_u64(N, w);

    if (q_weight(fam, 0) != 0) {
        fprintf(stderr, "q(0) != 0\n");
        return 3;
    }

    for (int w = 0; w <= N; w++) {
        int q = q_weight(fam, w);
        int onZ = (q == 0);
        uint64_t mult = C[w];
        bias += (q ? -1 : 1) * (int64_t)mult;
        if (onZ) zq += mult;
        if (onZ && F_bbr3_w(w) == 0) common_bbr += mult;

        hist_add(&wt3, F_wt3_w(w), mult, onZ);
        hist_add(&bbr3, F_bbr3_w(w), mult, onZ);

        /* pair = x0+x1+x0x1 depends on two bits; average over the weight class
         * by enumerating the four local patterns with hypergeometric counts. */
        for (int x0 = 0; x0 <= 1; x0++) {
            for (int x1 = 0; x1 <= 1; x1++) {
                int used = x0 + x1;
                if (used > w) continue;
                if (w - used > N - 2) continue;
                uint64_t m2 = (N >= 2) ? binom_u64(N - 2, w - used) : (w == used ? 1 : 0);
                if (N < 2) m2 = (w == used && N == used) ? 1 : 0;
                hist_add(&pair, F_pair_bits(x0, x1), m2, onZ);
            }
        }

        /* bent3 = sum_{i} x_{2i} x_{2i+1} mod 3. Enumerate pair-occupation.
         * Number of pair slots m = floor(N/2). Choose k pairs occupied, then
         * remaining weight on leftover bits. This is exact but a bit heavier;
         * for N<=30, m<=15, we DP the distribution of the number of occupied pairs
         * among weight-w vectors. */
        {
            int m = N / 2;
            int leftover = N - 2 * m; /* 0 or 1 */
            /* dp[j][t] = number of ways to occupy t pairs using j bits from 2m pair-bits? 
             * Simpler: for each possible number of occupied pairs t=0..m,
             * the pair contribution is t mod 3, and leftover bit does not enter bent3.
             * Count vectors of weight w with exactly t occupied pairs. */
            for (int t = 0; t <= m; t++) {
                /* choose t pairs out of m, both bits 1: C(m,t)
                 * remaining weight r = w - 2t placed on the other 2(m-t)+leftover bits,
                 * but the unoccupied pairs cannot both be 1. Inclusion:
                 * total weight-w with exactly t full pairs. */
                int rem_w = w - 2 * t;
                int rem_bits = N - 2 * t;
                if (rem_w < 0 || rem_w > rem_bits) continue;
                /* From the m-t unused pairs, we must NOT take both bits.
                 * DP over unused pairs. */
                int u = m - t;
                /* ways[p][s] after p unused pairs, s bits used */
                uint64_t ways[16][32];
                memset(ways, 0, sizeof ways);
                ways[0][0] = 1;
                for (int p = 0; p < u; p++) {
                    for (int s = 0; s <= rem_w; s++) {
                        uint64_t cur = ways[p][s];
                        if (!cur) continue;
                        ways[p + 1][s] += cur;           /* 00 */
                        if (s + 1 <= rem_w) {
                            ways[p + 1][s + 1] += 2 * cur; /* 10 or 01 */
                        }
                        /* 11 forbidden */
                    }
                }
                uint64_t cnt_pairs = binom_u64(m, t) * ways[u][rem_w];
                /* leftover bit */
                uint64_t cnt = 0;
                if (leftover == 0) {
                    if (rem_w <= 2 * u) cnt = cnt_pairs; /* rem_w already accounted; leftover none */
                    /* rem_bits = 2u, rem_w placed there. ways already uses rem_w. */
                    cnt = cnt_pairs;
                } else {
                    /* leftover bit 0: rem_w on unused pairs */
                    cnt += cnt_pairs;
                    /* leftover bit 1: rem_w-1 on unused pairs */
                    if (rem_w >= 1) {
                        /* recompute ways for rem_w-1 */
                        uint64_t ways2[16][32];
                        memset(ways2, 0, sizeof ways2);
                        ways2[0][0] = 1;
                        int rw = rem_w - 1;
                        for (int p = 0; p < u; p++) {
                            for (int s = 0; s <= rw; s++) {
                                uint64_t cur = ways2[p][s];
                                if (!cur) continue;
                                ways2[p + 1][s] += cur;
                                if (s + 1 <= rw) ways2[p + 1][s + 1] += 2 * cur;
                            }
                        }
                        cnt += binom_u64(m, t) * ways2[u][rw];
                    }
                }
                hist_add(&bent3, t % 3, cnt, onZ);
            }
        }

        /* cubic012 = x0 x1 x2 over F3, values 0 or 1. */
        if (N >= 3) {
            for (int x0 = 0; x0 <= 1; x0++)
                for (int x1 = 0; x1 <= 1; x1++)
                    for (int x2 = 0; x2 <= 1; x2++) {
                        int used = x0 + x1 + x2;
                        if (used > w || w - used > N - 3) continue;
                        uint64_t m3 = binom_u64(N - 3, w - used);
                        int fv = (x0 & x1 & x2) ? 1 : 0;
                        hist_add(&cubic, fv, m3, onZ);
                    }
        } else {
            /* fall back: only the all-one cube if N<3 */
            for (uint32_t x = 0; x < (1u << N); x++) {
                if (popcnt(x) != w) continue;
                int fv = 0;
                if (N == 3) fv = ((x & 1) && (x & 2) && (x & 4)) ? 1 : 0;
                hist_add(&cubic, fv, 1, onZ);
            }
        }
    }

    emit(fam, N, npts, zq, bias, common_bbr, &pair, &bent3, &wt3, &bbr3, &cubic);
    return 0;
}

static int eval_bent(uint32_t x, int N) {
    int v = 0;
    for (int i = 0; i + 1 < N; i += 2)
        v ^= (int)(((x >> i) & 1) & ((x >> (i + 1)) & 1));
    return v;
}

static int census_bent(int N) {
    if (N & 1) {
        fprintf(stderr, "bent requires even N\n");
        return 2;
    }
    uint64_t npts = 1ULL << N;
    uint64_t zq = 0, common_bbr = 0;
    int64_t bias = 0;
    Hist pair = {0}, bent3 = {0}, wt3 = {0}, bbr3 = {0}, cubic = {0};

    for (uint64_t xx = 0; xx < npts; xx++) {
        uint32_t x = (uint32_t)xx;
        int w = popcnt(x);
        int q = eval_bent(x, N);
        int onZ = (q == 0);
        bias += q ? -1 : 1;
        if (onZ) zq++;
        int x0 = x & 1, x1 = (x >> 1) & 1;
        hist_add(&pair, F_pair_bits(x0, x1), 1, onZ);
        int b3 = 0;
        for (int i = 0; i + 1 < N; i += 2)
            b3 += (int)(((x >> i) & 1) & ((x >> (i + 1)) & 1));
        hist_add(&bent3, b3 % 3, 1, onZ);
        hist_add(&wt3, w % 3, 1, onZ);
        int fb = F_bbr3_w(w);
        hist_add(&bbr3, fb, 1, onZ);
        if (onZ && fb == 0) common_bbr++;
        int cub = ((x & 1) && (x & 2) && (x & 4)) ? 1 : 0;
        hist_add(&cubic, cub, 1, onZ);
    }
    emit("bent", N, npts, zq, bias, common_bbr, &pair, &bent3, &wt3, &bbr3, &cubic);
    return 0;
}

int main(int argc, char **argv) {
    if (argc != 3) {
        fprintf(stderr, "usage: %s FAMILY N\n", argv[0]);
        return 2;
    }
    const char *fam = argv[1];
    int N = atoi(argv[2]);
    if (N < 1 || N > 30) {
        fprintf(stderr, "N must be in 1..30\n");
        return 2;
    }
    if (strcmp(fam, "bent") == 0) return census_bent(N);
    if (q_weight(fam, 0) < 0) {
        fprintf(stderr, "unknown family %s\n", fam);
        return 2;
    }
    return census_symmetric(fam, N);
}
