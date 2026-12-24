#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

enum { WMAX = 420, JMAX = 40 };

static int b2[WMAX+1][JMAX+1];
static int b3[WMAX+1][JMAX+1];

static void init_binom(void) {
    for (int w = 0; w <= WMAX; w++) {
        b2[w][0] = 1; b3[w][0] = 1;
        for (int j = 1; j <= JMAX; j++) {
            if (j > w) { b2[w][j] = 0; b3[w][j] = 0; continue; }
            /* Pascal mod p, careful with overflow: use iterative product */
            long long c2 = 1, c3 = 1;
            /* compute C(w,j) mod 2 and mod 3 via multiplicative formula with care */
            c2 = 1; c3 = 1;
            for (int i = 1; i <= j; i++) {
                /* C(w,i) = C(w,i-1) * (w-i+1) / i */
                /* do exact then mod, values fit in 64-bit for these ranges? C(420,40) is huge.
                   Use Lucas-like or modular inverse only when dividing.
                   Simpler: Pascal triangle row by row stored separately. */
            }
        }
    }
    /* Pascal */
    static int p2[JMAX+1], p3[JMAX+1];
    memset(p2, 0, sizeof p2); memset(p3, 0, sizeof p3);
    p2[0] = 1; p3[0] = 1;
    for (int w = 0; w <= WMAX; w++) {
        for (int j = 0; j <= JMAX && j <= w; j++) {
            b2[w][j] = p2[j];
            b3[w][j] = p3[j];
        }
        for (int j = (w+1 < JMAX ? w+1 : JMAX); j >= 1; j--) {
            p2[j] = (p2[j] + p2[j-1]) & 1;
            p3[j] = (p3[j] + p3[j-1]) % 3;
        }
    }
}

static int qval(int mask, int d, int w) {
    int v = 0;
    for (int j = 1; j <= d; j++) if ((mask >> (j-1)) & 1) v ^= b2[w][j];
    return v;
}
static int fval(const int *c, int s, int w) {
    int v = 0;
    for (int j = 1; j <= s; j++) v += c[j] * b3[w][j];
    return v % 3;
}

/* max N such that for all w=1..N, q(w)=0 implies F(w)!=0. N capped at WMAX. */
static int cover_len(int qmask, int d, const int *c, int s, int cap) {
    for (int w = 1; w <= cap; w++) {
        if (qval(qmask, d, w) == 0 && fval(c, s, w) == 0) return w - 1;
    }
    return cap;
}

int main(int argc, char **argv) {
    init_binom();
    int d = atoi(argv[1]);
    int s = atoi(argv[2]);
    int cap = argc > 3 ? atoi(argv[3]) : 300;
    if (cap > WMAX) cap = WMAX;
    int best = 0, bq = 0;
    int bc[JMAX+1];
    memset(bc, 0, sizeof bc);
    int nq = 1 << d;
    /* enumerate F coefficients c1..cs in 0..2, c0=0 */
    int cf[JMAX+1];
    memset(cf, 0, sizeof cf);
    long long total = 1;
    for (int j = 0; j < s; j++) total *= 3;
    for (long long code = 0; code < total; code++) {
        long long t = code;
        for (int j = 1; j <= s; j++) { cf[j] = (int)(t % 3); t /= 3; }
        for (int qm = 1; qm < nq; qm++) { /* skip q=0 */
            int L = cover_len(qm, d, cf, s, cap);
            if (L > best) {
                best = L; bq = qm; memcpy(bc, cf, sizeof bc);
                printf("BEST d=%d s=%d N=%d qmask=%d F=", d, s, best, bq);
                for (int j = 1; j <= s; j++) printf("%d", bc[j]);
                printf("\n");
                fflush(stdout);
            }
        }
    }
    printf("FINAL d=%d s=%d bestN=%d qmask=%d\n", d, s, best, bq);
    return 0;
}
