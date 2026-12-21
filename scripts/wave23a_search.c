/* Exhaustive maximum covering range for symmetric (d2, d3) pairs. */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <time.h>

#define MAXD 16
#define WMAX 900

static uint8_t C2[WMAX + 1][MAXD + 1], C3[WMAX + 1][MAXD + 1];

static void precompute(void) {
    static uint8_t p2[WMAX + 2][MAXD + 2], p3[WMAX + 2][MAXD + 2];
    for (int n = 0; n <= WMAX; n++) {
        p2[n][0] = 1;
        p3[n][0] = 1;
        for (int k = 1; k <= MAXD; k++) {
            if (k > n) {
                p2[n][k] = 0;
                p3[n][k] = 0;
            } else if (k == n) {
                p2[n][k] = 1;
                p3[n][k] = 1;
            } else {
                p2[n][k] = (uint8_t)((p2[n - 1][k - 1] + p2[n - 1][k]) & 1);
                p3[n][k] = (uint8_t)((p3[n - 1][k - 1] + p3[n - 1][k]) % 3);
            }
        }
        for (int k = 0; k <= MAXD; k++) {
            C2[n][k] = p2[n][k];
            C3[n][k] = p3[n][k];
        }
    }
}

static int ipow3(int d) {
    int n = 1;
    while (d--) n *= 3;
    return n;
}

int main(int argc, char **argv) {
    int d2max = 12, d3max = 12;
    if (argc > 1) d2max = atoi(argv[1]);
    if (argc > 2) d3max = atoi(argv[2]);
    if (d2max > MAXD) d2max = MAXD;
    if (d3max > MAXD) d3max = MAXD;
    precompute();
    clock_t t0 = clock();
    long pairs = 0;
    double bestlam = -1, bestrho = -1;
    int bestW = -1, bl_W = 0, bl_d2 = 0, bl_d3 = 0, br_W = 0, br_d2 = 0, br_d3 = 0;
    printf("d2 d3 W fail d2e d3e lam rho\n");
    for (int d2 = 1; d2 <= d2max; d2++) {
        int n2 = 1 << d2;
        uint8_t *ev2 = malloc((size_t)n2 * (WMAX + 1));
        if (!ev2) return 1;
        for (int m = 0; m < n2; m++) {
            for (int s = 0; s <= WMAX; s++) {
                int v = 0;
                for (int k = 1; k <= d2; k++)
                    if (m & (1 << (k - 1))) v ^= C2[s][k];
                ev2[m * (WMAX + 1) + s] = (uint8_t)v;
            }
        }
        for (int d3 = 1; d3 <= d3max; d3++) {
            int n3 = ipow3(d3);
            uint8_t *ev3 = malloc((size_t)n3 * (WMAX + 1));
            if (!ev3) return 1;
            for (int m = 0; m < n3; m++) {
                int coeff[MAXD + 1];
                int x = m;
                for (int k = 1; k <= d3; k++) {
                    coeff[k] = x % 3;
                    x /= 3;
                }
                for (int s = 0; s <= WMAX; s++) {
                    int v = 0;
                    for (int k = 1; k <= d3; k++)
                        if (coeff[k]) v += coeff[k] * C3[s][k];
                    ev3[m * (WMAX + 1) + s] = (uint8_t)(v % 3);
                }
            }
            int locW = -1, locm2 = 0, locm3 = 0;
            for (int m2 = 1; m2 < n2; m2++) {
                uint8_t *a = ev2 + m2 * (WMAX + 1);
                for (int m3 = 1; m3 < n3; m3++) {
                    uint8_t *b = ev3 + m3 * (WMAX + 1);
                    pairs++;
                    int W = 0;
                    for (int s = 1; s <= WMAX; s++) {
                        if (a[s] == 0 && b[s] == 0) break;
                        W = s;
                    }
                    if (W > locW) {
                        locW = W;
                        locm2 = m2;
                        locm3 = m3;
                    }
                }
            }
            int d2e = 0, d3e = 0;
            for (int k = d2; k >= 1; k--)
                if (locm2 & (1 << (k - 1))) {
                    d2e = k;
                    break;
                }
            int x = locm3, coeff[MAXD + 1];
            for (int k = 1; k <= d3; k++) {
                coeff[k] = x % 3;
                x /= 3;
            }
            for (int k = d3; k >= 1; k--)
                if (coeff[k]) {
                    d3e = k;
                    break;
                }
            double lam = (d2e && d3e) ? (double)locW / (d2e * d3e) : 0;
            int dm = d2e > d3e ? d2e : d3e;
            double rho = dm ? (double)locW / (dm * dm) : 0;
            printf("%d %d %d %d %d %d %.6f %.6f\n", d2, d3, locW, locW + 1, d2e, d3e, lam, rho);
            fflush(stdout);
            if (lam > bestlam) {
                bestlam = lam;
                bl_W = locW;
                bl_d2 = d2e;
                bl_d3 = d3e;
            }
            if (rho > bestrho) {
                bestrho = rho;
                br_W = locW;
                br_d2 = d2e;
                br_d3 = d3e;
            }
            if (locW > bestW) bestW = locW;
            free(ev3);
        }
        free(ev2);
    }
    printf("BEST_LAMBDA %.6f W=%d d=(%d,%d)\n", bestlam, bl_W, bl_d2, bl_d3);
    printf("BEST_RHO %.6f W=%d d=(%d,%d)\n", bestrho, br_W, br_d2, br_d3);
    printf("BEST_W %d PAIRS %ld TIME %.2f\n", bestW, pairs, (double)(clock() - t0) / CLOCKS_PER_SEC);
    return 0;
}
