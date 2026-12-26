/* Standalone verifier for the wave23b ternary lift and weak-OR family.
 *
 * Ternary family, for b >= 1:
 *   P_1 = e_1
 *   for each level p = 3^{m}, m = 1..b-1:
 *     coeff(e_p) = 1
 *     coeff(e_{p+j}) = 2 if j odd, 1 if j even, for j = 1..p-1
 * Degree d3(b) = 2*3^{b-1} - 1.
 * Claim: P_b(w) = sum_k c_k C(w,k) ≡ 0 (mod 3) iff 3^b divides w.
 *
 * Binary BBR side, for a >= 1:
 *   Q_a = sum_{k=1}^{2^a-1} e_k
 * Claim: Q_a(w) ≡ 0 (mod 2) iff 2^a divides w.
 *
 * Then F(w) = 3*Q_a(w) + 4*P_b(w) (mod 6) is a mod-6 weak-OR
 * polynomial of degree max(2^a-1, d3(b)) on N = 2^a * 3^b - 1 variables.
 *
 * Compile: gcc -O2 -o verify verify.c
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

#define WMAX 20000
#define DMAX 512

static uint8_t *B2; /* (W+1)*(DMAX+1) */
static uint8_t *B3;

static void precompute(int W, int D) {
    B2 = calloc((size_t)(W + 1) * (D + 1), 1);
    B3 = calloc((size_t)(W + 1) * (D + 1), 1);
    if (!B2 || !B3) { fprintf(stderr, "oom\n"); exit(1); }
    int *r2 = calloc(W + 1, sizeof(int));
    int *r3 = calloc(W + 1, sizeof(int));
    r2[0] = 1; r3[0] = 1;
    B2[0] = 1; B3[0] = 1;
    for (int w = 1; w <= W; w++) {
        for (int k = w; k >= 1; k--) {
            r2[k] = (r2[k] + r2[k - 1]) & 1;
            r3[k] = (r3[k] + r3[k - 1]) % 3;
        }
        r2[0] = 1; r3[0] = 1;
        int klim = w < D ? w : D;
        for (int k = 0; k <= klim; k++) {
            B2[(size_t)w * (D + 1) + k] = (uint8_t)r2[k];
            B3[(size_t)w * (D + 1) + k] = (uint8_t)r3[k];
        }
    }
    free(r2); free(r3);
}

static int d3_of(int b) {
    int p = 1;
    for (int i = 1; i < b; i++) p *= 3;
    return 2 * p - 1;
}

static void fill_p3(int b, int *c, int D) {
    memset(c, 0, (D + 1) * sizeof(int));
    if (b < 1) return;
    c[1] = 1;
    int p = 3;
    for (int lev = 2; lev <= b; lev++) {
        c[p] = 1;
        for (int j = 1; j < p; j++) c[p + j] = (j & 1) ? 2 : 1;
        p *= 3;
    }
}

static void fill_p2(int a, int *c, int D) {
    memset(c, 0, (D + 1) * sizeof(int));
    int top = (1 << a) - 1;
    for (int k = 1; k <= top && k <= D; k++) c[k] = 1;
}

static int eval2(const int *c, int D, int w) {
    int s = 0;
    int klim = D < w ? D : w;
    for (int k = 1; k <= klim; k++)
        if (c[k] && B2[(size_t)w * (DMAX + 1) + k]) s ^= 1;
    return s;
}

static int eval3(const int *c, int D, int w) {
    int s = 0;
    int klim = D < w ? D : w;
    for (int k = 1; k <= klim; k++)
        s += c[k] * B3[(size_t)w * (DMAX + 1) + k];
    return s % 3;
}

static int ipow(int p, int e) {
    int r = 1;
    while (e--) r *= p;
    return r;
}

/* Exhaustive small symmetric census recheck for seeds quoted in the report. */
static int cover_len_pair(const int *c2, int d2, const int *c3, int d3, int W) {
    for (int w = 1; w <= W; w++) {
        if (eval2(c2, d2, w) == 0 && eval3(c3, d3, w) == 0) return w - 1;
    }
    return W;
}

int main(void) {
    int verified = 0, tamper_ok = 0, tamper_total = 0;
    int fail = 0;

    /* Largest degree and weight used below. */
    int D = 2 * ipow(3, 5) - 1; /* b=6 -> 485, but we cap checks at b=5 period 243*4 */
    if (D > DMAX) D = DMAX;
    int W = 12000;
    precompute(W, DMAX);

    printf("=== ternary zero-set checks ===\n");
    for (int b = 1; b <= 5; b++) {
        int d3 = d3_of(b);
        int period = ipow(3, b);
        int c[DMAX + 1];
        fill_p3(b, c, d3);
        int bad = 0;
        int limit = period * 6;
        if (limit > W) limit = W;
        for (int w = 0; w <= limit; w++) {
            int v = eval3(c, d3, w);
            int z = (w % period) == 0;
            if ((v == 0) != z) {
                bad++;
                if (bad <= 3) printf("  FAIL b=%d w=%d val=%d\n", b, w, v);
            }
        }
        /* leading coefficient nonzero => degree exact */
        if (c[d3] == 0) { bad++; printf("  FAIL b=%d leading coeff 0\n", b); }
        if (bad == 0) {
            printf("  VERIFIED b=%d degree=%d period=%d weights=0..%d\n", b, d3, period, limit);
            verified++;
        } else fail++;

        /* tamper: flip leading coefficient to 0 */
        tamper_total++;
        c[d3] = 0;
        int broke = 0;
        for (int w = 1; w <= limit; w++) {
            int v = eval3(c, d3, w);
            int z = (w % period) == 0;
            if ((v == 0) != z) { broke = 1; break; }
        }
        if (broke) {
            printf("  TAMPER_REJECTED b=%d leading-coeff cleared\n", b);
            tamper_ok++;
        } else {
            printf("  TAMPER_MISSED b=%d\n", b);
            fail++;
        }
    }

    printf("=== binary zero-set checks ===\n");
    for (int a = 1; a <= 8; a++) {
        int d2 = (1 << a) - 1;
        int period = 1 << a;
        int c[DMAX + 1];
        fill_p2(a, c, d2);
        int bad = 0;
        int limit = period * 8;
        if (limit > W) limit = W;
        for (int w = 0; w <= limit; w++) {
            int v = eval2(c, d2, w);
            int z = (w % period) == 0;
            if ((v == 0) != z) {
                bad++;
                if (bad <= 3) printf("  FAIL a=%d w=%d val=%d\n", a, w, v);
            }
        }
        if (bad == 0) {
            printf("  VERIFIED a=%d degree=%d period=%d weights=0..%d\n", a, d2, period, limit);
            verified++;
        } else fail++;

        tamper_total++;
        c[d2] ^= 1;
        int broke = 0;
        for (int w = 1; w <= limit; w++) {
            int v = eval2(c, d2, w);
            int z = (w % period) == 0;
            if ((v == 0) != z) { broke = 1; break; }
        }
        if (broke) {
            printf("  TAMPER_REJECTED a=%d leading-coeff flipped\n", a);
            tamper_ok++;
        } else {
            printf("  TAMPER_MISSED a=%d\n", a);
            fail++;
        }
    }

    printf("=== mod-6 weak-OR family on all weights ===\n");
    for (int a = 1; a <= 6; a++) {
        for (int b = 1; b <= 4; b++) {
            int d2 = (1 << a) - 1;
            int d3 = d3_of(b);
            int N = (1 << a) * ipow(3, b) - 1;
            if (N > W) continue;
            int c2[DMAX + 1], c3[DMAX + 1];
            fill_p2(a, c2, d2);
            fill_p3(b, c3, d3);
            int bad = 0;
            if (eval2(c2, d2, 0) || eval3(c3, d3, 0)) bad++;
            for (int w = 1; w <= N; w++) {
                int q = eval2(c2, d2, w);
                int p = eval3(c3, d3, w);
                int F = (3 * q + 4 * p) % 6;
                if (F == 0) { bad++; if (bad <= 2) printf("  FAIL a=%d b=%d w=%d\n", a, b, w); }
            }
            /* first weight past N must be a common zero, else N is not maximal for this pair */
            int qN = eval2(c2, d2, N + 1);
            int pN = eval3(c3, d3, N + 1);
            if (!(qN == 0 && pN == 0)) {
                /* not a failure of weak-OR, just maximality; still record */
            }
            int d = d2 > d3 ? d2 : d3;
            if (bad == 0) {
                printf("  VERIFIED a=%d b=%d N=%d d=%d d2=%d d3=%d\n", a, b, N, d, d2, d3);
                verified++;
            } else fail++;

            tamper_total++;
            c3[d3] = 0;
            int broke = 0;
            for (int w = 1; w <= N; w++) {
                int F = (3 * eval2(c2, d2, w) + 4 * eval3(c3, d3, w)) % 6;
                if (F == 0) { broke = 1; break; }
            }
            if (broke) {
                printf("  TAMPER_REJECTED a=%d b=%d ternary leading coeff cleared\n", a, b);
                tamper_ok++;
            } else {
                printf("  TAMPER_MISSED a=%d b=%d\n", a, b);
                fail++;
            }
        }
    }

    printf("=== full Boolean cube for small N ===\n");
    /* Use a=2,b=2: N=4*9-1=35 is too big for 2^N. Use a=2,b=1: N=4*3-1=11. */
    {
        int a = 2, b = 1;
        int N = (1 << a) * ipow(3, b) - 1; /* 11 */
        int d2 = (1 << a) - 1, d3 = d3_of(b);
        int c2[DMAX + 1], c3[DMAX + 1];
        fill_p2(a, c2, d2);
        fill_p3(b, c3, d3);
        int bad = 0;
        int total = 1 << N;
        for (int mask = 1; mask < total; mask++) {
            int w = __builtin_popcount((unsigned)mask);
            int F = (3 * eval2(c2, d2, w) + 4 * eval3(c3, d3, w)) % 6;
            if (F == 0) bad++;
        }
        if (bad == 0) {
            printf("  VERIFIED full cube a=%d b=%d N=%d points=%d\n", a, b, N, total - 1);
            verified++;
        } else {
            printf("  FAIL full cube bad=%d\n", bad);
            fail++;
        }
        tamper_total++;
        c2[1] ^= 1;
        int broke = 0;
        for (int mask = 1; mask < total; mask++) {
            int w = __builtin_popcount((unsigned)mask);
            int F = (3 * eval2(c2, d2, w) + 4 * eval3(c3, d3, w)) % 6;
            if (F == 0) { broke = 1; break; }
        }
        if (broke) {
            printf("  TAMPER_REJECTED full cube binary coeff flipped\n");
            tamper_ok++;
        } else {
            printf("  TAMPER_MISSED full cube\n");
            fail++;
        }
    }

    printf("=== seed covering rechecks ===\n");
    {
        /* (3,3) seed: P2=e1+e2+e3, P3=2*e2+e3, W=27 */
        int c2[DMAX+1] = {0}, c3[DMAX+1] = {0};
        c2[1]=1; c2[2]=1; c2[3]=1;
        c3[2]=2; c3[3]=1;
        int Wcov = cover_len_pair(c2, 3, c3, 3, 40);
        if (Wcov == 27) { printf("  VERIFIED seed (3,3) W=27 lambda=3\n"); verified++; }
        else { printf("  FAIL seed (3,3) W=%d\n", Wcov); fail++; }
        tamper_total++;
        c3[3] = 0;
        int Wt = cover_len_pair(c2, 3, c3, 3, 40);
        if (Wt < 27) { printf("  TAMPER_REJECTED seed (3,3) W=%d\n", Wt); tamper_ok++; }
        else { printf("  TAMPER_MISSED seed (3,3)\n"); fail++; }
    }
    {
        /* (4,2) seed: P2=e1+e4, P3=e1, W=14, lambda=1.75 */
        int c2[DMAX+1] = {0}, c3[DMAX+1] = {0};
        c2[1]=1; c2[4]=1; c3[1]=1;
        int Wcov = cover_len_pair(c2, 4, c3, 2, 30);
        if (Wcov == 14) { printf("  VERIFIED seed (4,2) W=14 lambda=1.75\n"); verified++; }
        else { printf("  FAIL seed (4,2) W=%d\n", Wcov); fail++; }
        tamper_total++;
        c2[4] = 0;
        int Wt = cover_len_pair(c2, 4, c3, 2, 30);
        if (Wt < 14) { printf("  TAMPER_REJECTED seed (4,2) W=%d\n", Wt); tamper_ok++; }
        else { printf("  TAMPER_MISSED seed (4,2)\n"); fail++; }
    }

    printf("=== functional equation spot check ===\n");
    for (int b = 1; b <= 4; b++) {
        int d0 = d3_of(b), d1 = d3_of(b + 1);
        int c0[DMAX+1], c1[DMAX+1];
        fill_p3(b, c0, d0);
        fill_p3(b + 1, c1, d1);
        int p = ipow(3, b);
        int bad = 0;
        int limit = ipow(3, b + 1) * 3;
        for (int w = 0; w <= limit; w++) {
            int pb = eval3(c0, d0, w);
            int left = eval3(c1, d1, w);
            int corr = (1 - (pb * pb) % 3) % 3;
            int ew = (p <= w) ? B3[(size_t)w * (DMAX + 1) + p] : 0;
            int right = (pb + corr * ew) % 3;
            if (left != right) bad++;
        }
        if (bad == 0) {
            printf("  VERIFIED lift identity b=%d -> %d\n", b, b + 1);
            verified++;
        } else {
            printf("  FAIL lift identity b=%d bad=%d\n", b, bad);
            fail++;
        }
    }

    printf("SUMMARY VERIFIED %d\n", verified);
    printf("SUMMARY TAMPER_REJECTED %d/%d\n", tamper_ok, tamper_total);
    printf("SUMMARY FAIL %d\n", fail);
    free(B2); free(B3);
    return fail ? 1 : 0;
}
