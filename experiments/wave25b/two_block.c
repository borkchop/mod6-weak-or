/* Exhaustive / SAT-free two-block weak-OR search for small degree.
 * Evaluation depends only on the two block weights.
 * Compile: gcc -O3 -o two_block two_block.c
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

static int binom(int n, int k) {
    if (k < 0 || k > n) return 0;
    if (k == 0 || k == n) return 1;
    long r = 1;
    for (int i = 1; i <= k; i++) r = r * (n - k + i) / i;
    return (int)r;
}

/* types: pairs (i,j) with 1 <= i+j <= d, i<=a, j<=b */
static int ti[64], tj[64], nt;

static void build_types(int a, int b, int d) {
    nt = 0;
    for (int s = 1; s <= d; s++)
        for (int i = 0; i <= s; i++) {
            int j = s - i;
            if (i <= a && j <= b && i <= d && j <= d) {
                ti[nt] = i; tj[nt] = j; nt++;
            }
        }
}

static int eval_block(int wa, int wb, const int *coeff, int mod) {
    int s = 0;
    for (int t = 0; t < nt; t++) {
        int c = coeff[t] % mod;
        if (!c) continue;
        int term = (binom(wa, ti[t]) * binom(wb, tj[t])) % mod;
        s += c * term;
    }
    return s % mod;
}

static int covers(int a, int b, const int *cq, const int *cf) {
    for (int wa = 0; wa <= a; wa++)
        for (int wb = 0; wb <= b; wb++) {
            if (wa == 0 && wb == 0) continue;
            if (eval_block(wa, wb, cq, 2) == 0 && eval_block(wa, wb, cf, 3) == 0)
                return 0;
        }
    return 1;
}

static int search_profile(int a, int b, int d, int *cq_out, int *cf_out) {
    build_types(a, b, d);
    if (nt > 10) return 0; /* exhaustive only for small type counts */
    int qtot = 1 << nt;
    int cq[16], cf[16];
    int badA[2048], badB[2048], nbad;
    for (int qm = 1; qm < qtot; qm++) { /* skip q identically zero */
        for (int t = 0; t < nt; t++) cq[t] = (qm >> t) & 1;
        nbad = 0;
        for (int wa = 0; wa <= a; wa++)
            for (int wb = 0; wb <= b; wb++) {
                if (wa == 0 && wb == 0) continue;
                if (eval_block(wa, wb, cq, 2) == 0) {
                    badA[nbad] = wa; badB[nbad] = wb; nbad++;
                }
            }
        /* DFS over F coefficients, prune when a bad count is already forced? 
           plain enumeration with early cover check is fine for nt<=9 */
        int ftot = 1;
        for (int i = 0; i < nt; i++) ftot *= 3;
        for (int fm = 0; fm < ftot; fm++) {
            int x = fm;
            for (int t = 0; t < nt; t++) { cf[t] = x % 3; x /= 3; }
            int ok = 1;
            for (int i = 0; i < nbad; i++) {
                if (eval_block(badA[i], badB[i], cf, 3) == 0) { ok = 0; break; }
            }
            if (ok) {
                memcpy(cq_out, cq, nt * sizeof(int));
                memcpy(cf_out, cf, nt * sizeof(int));
                return 1;
            }
        }
    }
    return 0;
}

int main(int argc, char **argv) {
    int d = argc > 1 ? atoi(argv[1]) : 2;
    int nmax = argc > 2 ? atoi(argv[2]) : 16;
    printf("two-block exhaustive d=%d nmax=%d\n", d, nmax);
    int bestN = 0, bestA = 0, bestB = 0;
    int cq[16], cf[16];
    for (int N = 1; N <= nmax; N++) {
        int found = 0;
        for (int a = 0; a <= N; a++) {
            int b = N - a;
            if (a > b) continue; /* symmetry of swapping blocks */
            build_types(a, b, d);
            if (nt > 10) {
                printf("SKIP N=%d profile=(%d,%d) types=%d\n", N, a, b, nt);
                continue;
            }
            if (search_profile(a, b, d, cq, cf)) {
                found = 1;
                bestN = N; bestA = a; bestB = b;
                printf("HIT N=%d blocks=(%d,%d) types=%d\n", N, a, b, nt);
                printf("  q:");
                for (int t = 0; t < nt; t++) if (cq[t]) printf(" (%d,%d)", ti[t], tj[t]);
                printf("\n  F:");
                for (int t = 0; t < nt; t++) if (cf[t]) printf(" (%d,%d):%d", ti[t], tj[t], cf[t]);
                printf("\n");
                break;
            }
        }
        if (!found) printf("NOHIT N=%d\n", N);
        else printf("OK N=%d\n", N);
    }
    printf("BEST N=%d blocks=(%d,%d) d=%d\n", bestN, bestA, bestB, d);
    return 0;
}
