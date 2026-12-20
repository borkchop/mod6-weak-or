/* Exact 14-cube dual for the weight-2 derivative of e1+e2+e3 at N=28.
 *
 * Pairs {2j,2j+1} for j=0..13. A cube point selects a subset of pairs and
 * sets both bits of each selected pair. Alternating weights (-1)^{|T|} give
 * a dual through degree 13.
 *
 * Build: gcc -O3 -std=c11 -o cube_dual cube_dual.c
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int popcnt(uint32_t x) { return __builtin_popcount(x); }

static uint32_t pair_mask(int j) {
    return (1u << (2 * j)) | (1u << (2 * j + 1));
}

static uint32_t cube_point(int T) {
    uint32_t x = 0;
    for (int j = 0; j < 14; j++)
        if (T & (1 << j)) x |= pair_mask(j);
    return x;
}

static int q_e123(uint32_t x) { return (popcnt(x) % 4) != 0; }

static int deriv_zero(uint32_t a, uint32_t x) {
    int D = q_e123(x ^ a) ^ q_e123(x) ^ q_e123(a);
    return D == 0;
}

/* Enumerate submasks of x with popcount <= kmax, adding mu mod 3. */
static void add_submasks(uint32_t x, int mu, int kmax, uint8_t *mom) {
    /* Collect bits of x. */
    int bits[32], nb = 0;
    for (int i = 0; i < 28; i++)
        if (x & (1u << i)) bits[nb++] = i;
    /* Iterate combinations of size 0..min(kmax,nb) via nested loops is messy;
     * use recursive combination generation. */
    int idx[16];
    mom[0] = (uint8_t)((mom[0] + mu) % 3);
    int maxd = nb < kmax ? nb : kmax;
    for (int d = 1; d <= maxd; d++) {
        for (int i = 0; i < d; i++) idx[i] = i;
        for (;;) {
            uint32_t m = 0;
            for (int i = 0; i < d; i++) m |= 1u << bits[idx[i]];
            mom[m] = (uint8_t)((mom[m] + mu) % 3);
            int t = d - 1;
            while (t >= 0 && idx[t] == nb - d + t) t--;
            if (t < 0) break;
            idx[t]++;
            for (int i = t + 1; i < d; i++) idx[i] = idx[i - 1] + 1;
        }
    }
}

static int next_comb_unused(void) { return 0; }

int main(int argc, char **argv) {
    int tamper = 0;
    const char *out_path = NULL;
    for (int i = 1; i < argc; i++) {
        if (!strcmp(argv[i], "--tamper")) tamper = 1;
        else if (!strcmp(argv[i], "--write") && i + 1 < argc) out_path = argv[++i];
        else {
            fprintf(stderr, "usage: cube_dual [--tamper] [--write PATH]\n");
            return 1;
        }
    }
    (void)next_comb_unused;

    uint32_t a = pair_mask(0);
    if (q_e123(a) != 1) {
        fprintf(stderr, "weight-2 shift is not positive\n");
        return 1;
    }

    uint32_t pts[1 << 14];
    int mu[1 << 14];
    for (int T = 0; T < (1 << 14); T++) {
        pts[T] = cube_point(T);
        mu[T] = (popcnt((uint32_t)T) & 1) ? 2 : 1; /* (-1)^{|T|} in F3 */
        if (!deriv_zero(a, pts[T])) {
            fprintf(stderr, "cube point %u is not a derivative zero\n", pts[T]);
            return 1;
        }
    }
    if (tamper) mu[1] = (mu[1] == 1) ? 2 : 1;

    if (out_path) {
        FILE *f = fopen(out_path, "w");
        if (!f) { perror(out_path); return 1; }
        fprintf(f, "DUAL %d\n", 1 << 14);
        for (int T = 0; T < (1 << 14); T++)
            fprintf(f, "%u %d\n", pts[T], mu[T]);
        fclose(f);
    }

    /* Moments through degree 13. 2^28 bytes = 256 MiB. */
    uint8_t *mom = calloc(1u << 28, 1);
    if (!mom) { fprintf(stderr, "oom moments\n"); return 1; }
    for (int T = 0; T < (1 << 14); T++)
        add_submasks(pts[T], mu[T], 13, mom);

    int origin = 0;
    for (int T = 0; T < (1 << 14); T++)
        if (pts[T] == 0) origin = mu[T];
    if (origin == 0) {
        fprintf(stderr, "origin weight is zero\n");
        free(mom);
        return 1;
    }

    long tested = 0;
    int bad = 0;
    uint32_t first_bad = 0;
    /* Check every monomial of degree <= 13 by scanning masks with small popcount.
     * Scanning all 2^28 masks is acceptable. */
    for (uint32_t m = 0; m < (1u << 28); m++) {
        int d = popcnt(m);
        if (d > 13) continue;
        tested++;
        if (mom[m] % 3) {
            if (!bad) first_bad = m;
            bad++;
        }
    }
    free(mom);

    if (tamper) {
        if (bad) {
            printf("TAMPER rejected bad_moments=%d first_bad=%u origin=%d tested=%ld\n",
                   bad, first_bad, origin, tested);
            return 0;
        }
        fprintf(stderr, "TAMPER was accepted\n");
        return 1;
    }
    if (bad) {
        fprintf(stderr, "VERIFY FAIL bad_moments=%d first_bad=%u\n", bad, first_bad);
        return 1;
    }
    printf("VERIFY ok support=%d origin=%d moments=%ld tamper_ready=1\n",
           1 << 14, origin, tested);
    return 0;
}
