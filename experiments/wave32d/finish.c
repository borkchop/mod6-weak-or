/* Fast Gray-code completion of the Wave 32D grid searches that the first
 * engine pass left incomplete: 3D s=3 exhaustive, 2D N=28 exhaustive,
 * and 3D s=4 rejection sampling. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <time.h>

static clock_t T0;
static double LIMIT = 170.0;
static int timed_out(void) {
    return ((double)(clock() - T0) / CLOCKS_PER_SEC) > LIMIT;
}

static int C2[64][16], C3[64][16];
static void init_binom(void) {
    memset(C2, 0, sizeof C2);
    memset(C3, 0, sizeof C3);
    for (int n = 0; n < 64; n++) {
        C2[n][0] = C3[n][0] = 1;
        for (int k = 1; k <= n && k < 16; k++) {
            C2[n][k] = (C2[n-1][k] + C2[n-1][k-1]) & 1;
            C3[n][k] = (C3[n-1][k] + C3[n-1][k-1]) % 3;
        }
    }
}
static int G2(int w, int deg) {
    int s = 0;
    for (int j = 1; j <= deg; j++) {
        int term = C2[w][j];
        if ((j & 1) == 0) term = -term;
        s += term;
    }
    return (s % 2 + 2) % 2;
}
static int G3(int w, int deg) {
    int s = 0;
    for (int j = 1; j <= deg; j++) {
        int term = C3[w][j];
        if ((j & 1) == 0) term = (3 - term) % 3;
        s += term;
    }
    return (s % 3 + 3) % 3;
}

static int d3_of_b(int b) {
    int d = 1;
    for (int i = 0; i < b; i++) d *= 3;
    return d - 1;
}

/* ---------- 2D N=28 Gray code ---------- */
static void search_n28(void) {
    printf("SECTION n28\n");
    int shapes[][2] = {{4,7},{7,4},{2,14},{14,2}};
    int checked = 0, hits = 0, incomplete = 0;
    for (int s = 0; s < 4; s++) {
        int R = shapes[s][0], C = shapes[s][1], N = R * C;
        for (int a = 2; a <= 2; a++) {
            int d2 = (1 << a) - 1;
            for (int b = 1; b <= 2; b++) {
                int d3 = d3_of_b(b);
                int d = d2 > d3 ? d2 : d3;
                for (int mode = 0; mode <= 5; mode++) {
                    if (mode == 3) continue;
                    if (timed_out()) {
                        printf("N28_TIMEOUT checked=%d hits=%d\n", checked, hits);
                        printf("UNKNOWN n28\n");
                        return;
                    }
                    int rows[16] = {0}, cols[16] = {0}, tot = 0;
                    uint64_t x = 0;
                    int bad = 0;
                    uint64_t wit = 0;
                    uint64_t lim = 1ULL << N;
                    for (uint64_t g = 1; g < lim; g++) {
                        /* Gray code: flip bit ctz(g) */
                        int bit = __builtin_ctzll(g);
                        x ^= 1ULL << bit;
                        int i = bit / C, j = bit % C;
                        int delta = ((x >> bit) & 1) ? 1 : -1;
                        rows[i] += delta;
                        cols[j] += delta;
                        tot += delta;
                        int q = 0, F = 0;
                        if (mode == 1) q = G2(tot, d2);
                        else if (mode == 4) {
                            for (int r = 0; r < R; r++) q ^= G2(rows[r], d2);
                            for (int c = 0; c < C; c++) q ^= G2(cols[c], d2);
                        } else {
                            for (int r = 0; r < R; r++) q ^= G2(rows[r], d2);
                        }
                        if (mode == 2 || mode == 5) F = G3(tot, d3);
                        else if (mode == 1) {
                            int sF = 0;
                            for (int c = 0; c < C; c++) sF += G3(cols[c], d3);
                            F = sF % 3;
                        } else if (mode == 4) {
                            int sF = 0;
                            for (int r = 0; r < R; r++) sF += G3(rows[r], d3);
                            for (int c = 0; c < C; c++) sF += G3(cols[c], d3);
                            F = sF % 3;
                        } else {
                            int sF = 0;
                            for (int c = 0; c < C; c++) sF += G3(cols[c], d3);
                            F = sF % 3;
                        }
                        if (q == 0 && F == 0) {
                            bad++;
                            if (!wit) wit = x;
                            /* early reject */
                            break;
                        }
                    }
                    checked++;
                    printf("N28 r=%d c=%d a=%d b=%d mode=%d d<=%d bad=%d wit=%llu\n",
                           R, C, a, b, mode, d, bad, (unsigned long long)wit);
                    if (bad == 0) {
                        hits++;
                        if (d <= 3 && N >= 28)
                            printf("CAPTURE n28_r%d_c%d_mode%d\n", R, C, mode);
                    }
                    (void)incomplete;
                }
            }
        }
    }
    printf("N28_DONE checked=%d hits=%d\n", checked, hits);
}

/* ---------- 3D s=3 Gray code ---------- */
static void search_s3(void) {
    printf("SECTION grid3d_s3\n");
    int S = 3, N = 27;
    int checked = 0, hits = 0;
    for (int a = 1; a <= 3; a++) {
        int d2 = (1 << a) - 1;
        for (int b = 1; b <= 2; b++) {
            int d3 = d3_of_b(b);
            int d = d2 > d3 ? d2 : d3;
            for (int mode = 0; mode <= 3; mode++) {
                if (timed_out()) {
                    printf("S3_TIMEOUT checked=%d hits=%d\n", checked, hits);
                    printf("UNKNOWN grid3d_s3\n");
                    return;
                }
                int lx[9] = {0}, ly[9] = {0}, lz[9] = {0}, tot = 0;
                uint64_t x = 0, lim = 1ULL << N;
                int bad = 0;
                uint64_t wit = 0;
                for (uint64_t g = 1; g < lim; g++) {
                    int bit = __builtin_ctzll(g);
                    x ^= 1ULL << bit;
                    int delta = ((x >> bit) & 1) ? 1 : -1;
                    int i = bit / 9;
                    int rem = bit % 9;
                    int j = rem / 3;
                    int k = rem % 3;
                    lx[j * 3 + k] += delta;
                    ly[i * 3 + k] += delta;
                    lz[i * 3 + j] += delta;
                    tot += delta;
                    int q = 0, F = 0;
                    if (mode == 2) {
                        q = G2(tot, d2);
                        F = G3(tot, d3);
                    } else if (mode == 0) {
                        for (int t = 0; t < 9; t++) q ^= G2(lx[t], d2);
                        int sF = 0;
                        for (int t = 0; t < 9; t++) sF += G3(ly[t], d3);
                        F = sF % 3;
                    } else if (mode == 1) {
                        for (int t = 0; t < 9; t++) { q ^= G2(lx[t], d2); q ^= G2(ly[t], d2); }
                        int sF = 0;
                        for (int t = 0; t < 9; t++) sF += G3(lz[t], d3);
                        F = sF % 3;
                    } else {
                        for (int t = 0; t < 9; t++) {
                            q ^= G2(lx[t], d2); q ^= G2(ly[t], d2); q ^= G2(lz[t], d2);
                        }
                        int sF = 0;
                        for (int t = 0; t < 9; t++)
                            sF += G3(lx[t], d3) + G3(ly[t], d3) + G3(lz[t], d3);
                        F = sF % 3;
                    }
                    if (q == 0 && F == 0) {
                        bad++;
                        if (!wit) wit = x;
                        break;
                    }
                }
                checked++;
                printf("S3 a=%d b=%d mode=%d d<=%d bad=%d wit=%llu\n",
                       a, b, mode, d, bad, (unsigned long long)wit);
                if (bad == 0) {
                    hits++;
                    if (N > d * d) printf("S3_SUPERQUAD d=%d\n", d);
                    if (d <= 3 && N >= 28) printf("CAPTURE s3\n");
                }
            }
        }
    }
    printf("S3_DONE checked=%d hits=%d\n", checked, hits);
}

/* 3D s=4: try to reject by finding a common zero. Not exhaustive. */
static uint64_t rng = 0x243f6a8885a308d3ULL;
static uint64_t rnd(void) {
    rng ^= rng << 7; rng ^= rng >> 9; return rng;
}
static void sample_s4(void) {
    printf("SECTION grid3d_s4\n");
    int S = 4, N = 64;
    for (int a = 1; a <= 3; a++) {
        int d2 = (1 << a) - 1;
        for (int b = 1; b <= 2; b++) {
            int d3 = d3_of_b(b);
            int d = d2 > d3 ? d2 : d3;
            for (int mode = 0; mode <= 3; mode++) {
                if (timed_out()) {
                    printf("S4_TIMEOUT\nUNKNOWN grid3d_s4\n");
                    return;
                }
                int found = 0;
                uint64_t wit = 0;
                for (int t = 0; t < 400000 && !found; t++) {
                    uint64_t x = rnd();
                    if (!x) continue;
                    int lx[16] = {0}, ly[16] = {0}, lz[16] = {0}, tot = 0;
                    for (int i = 0; i < S; i++)
                        for (int j = 0; j < S; j++)
                            for (int k = 0; k < S; k++) {
                                int idx = (i * S + j) * S + k;
                                int bit = (int)((x >> idx) & 1);
                                lx[j * S + k] += bit;
                                ly[i * S + k] += bit;
                                lz[i * S + j] += bit;
                                tot += bit;
                            }
                    int q = 0, F = 0;
                    if (mode == 2) { q = G2(tot, d2); F = G3(tot, d3); }
                    else if (mode == 0) {
                        for (int u = 0; u < 16; u++) q ^= G2(lx[u], d2);
                        int sF = 0; for (int u = 0; u < 16; u++) sF += G3(ly[u], d3);
                        F = sF % 3;
                    } else if (mode == 1) {
                        for (int u = 0; u < 16; u++) { q ^= G2(lx[u], d2); q ^= G2(ly[u], d2); }
                        int sF = 0; for (int u = 0; u < 16; u++) sF += G3(lz[u], d3);
                        F = sF % 3;
                    } else {
                        for (int u = 0; u < 16; u++) {
                            q ^= G2(lx[u], d2); q ^= G2(ly[u], d2); q ^= G2(lz[u], d2);
                        }
                        int sF = 0;
                        for (int u = 0; u < 16; u++)
                            sF += G3(lx[u], d3) + G3(ly[u], d3) + G3(lz[u], d3);
                        F = sF % 3;
                    }
                    if (q == 0 && F == 0) { found = 1; wit = x; }
                }
                /* also weight-1 */
                if (!found) {
                    for (int bidx = 0; bidx < N && !found; bidx++) {
                        uint64_t x = 1ULL << bidx;
                        int lx[16] = {0}, ly[16] = {0}, lz[16] = {0}, tot = 0;
                        for (int ii = 0; ii < S; ii++)
                            for (int j = 0; j < S; j++)
                                for (int k = 0; k < S; k++) {
                                    int idx = (ii * S + j) * S + k;
                                    int bit = (int)((x >> idx) & 1);
                                    lx[j * S + k] += bit;
                                    ly[ii * S + k] += bit;
                                    lz[ii * S + j] += bit;
                                    tot += bit;
                                }
                        int q = 0, F = 0;
                        if (mode == 2) { q = G2(tot, d2); F = G3(tot, d3); }
                        else if (mode == 0) {
                            for (int u = 0; u < 16; u++) q ^= G2(lx[u], d2);
                            int sF = 0; for (int u = 0; u < 16; u++) sF += G3(ly[u], d3);
                            F = sF % 3;
                        } else if (mode == 1) {
                            for (int u = 0; u < 16; u++) { q ^= G2(lx[u], d2); q ^= G2(ly[u], d2); }
                            int sF = 0; for (int u = 0; u < 16; u++) sF += G3(lz[u], d3);
                            F = sF % 3;
                        } else {
                            for (int u = 0; u < 16; u++) {
                                q ^= G2(lx[u], d2); q ^= G2(ly[u], d2); q ^= G2(lz[u], d2);
                            }
                            int sF = 0;
                            for (int u = 0; u < 16; u++)
                                sF += G3(lx[u], d3) + G3(ly[u], d3) + G3(lz[u], d3);
                            F = sF % 3;
                        }
                        if (q == 0 && F == 0) { found = 1; wit = x; }
                    }
                }
                printf("S4 a=%d b=%d mode=%d d<=%d rejected=%d wit=%llu exhaustive=UNKNOWN\n",
                       a, b, mode, d, found, (unsigned long long)wit);
                (void)d;
            }
        }
    }
    printf("S4_DONE\n");
}

int main(int argc, char **argv) {
    T0 = clock();
    init_binom();
    const char *mode = argc > 1 ? argv[1] : "all";
    if (argc > 2) LIMIT = atof(argv[2]);
    if (!strcmp(mode, "s3") || !strcmp(mode, "all")) search_s3();
    if (!timed_out() && (!strcmp(mode, "n28") || !strcmp(mode, "all"))) search_n28();
    if (!timed_out() && (!strcmp(mode, "s4") || !strcmp(mode, "all"))) sample_s4();
    printf("ELAPSED %.3f\n", (double)(clock() - T0) / CLOCKS_PER_SEC);
    return 0;
}
