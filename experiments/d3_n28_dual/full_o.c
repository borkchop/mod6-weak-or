/* Full F3 origin degree of the e1+e2+e3 derivative, for N<=14.
 * Independent of the bi-symmetric reduction.
 * Build: gcc -O3 -std=c11 -o full_o full_o.c
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int mod3(int x) { x %= 3; return x < 0 ? x + 3 : x; }

static int q_wt(int w) { return (w % 4) != 0; }

static int q_mask(uint32_t x) { return q_wt(__builtin_popcount(x)); }

static int choose_small(int n, int k) {
    if (k < 0 || k > n) return 0;
    int r = 1;
    for (int i = 1; i <= k; i++) r = r * (n - k + i) / i;
    return r;
}

/* unused but keeps weight formula honest */
static int q_e123(uint32_t x) {
    int w = __builtin_popcount(x);
    return (choose_small(w, 1) + choose_small(w, 2) + choose_small(w, 3)) & 1;
}

int main(int argc, char **argv) {
    if (argc < 3) { fprintf(stderr, "usage: full_o N wa\n"); return 1; }
    int N = atoi(argv[1]), wa = atoi(argv[2]);
    if (N < 1 || N > 14 || wa < 0 || wa > N) return 1;
    uint32_t a = (wa == 32) ? 0xffffffffu : ((1u << wa) - 1u);
    int L = 1 << N;
    uint32_t *zeros = malloc((size_t)L * sizeof(uint32_t));
    int nZ = 0;
    for (int x = 0; x < L; x++) {
        int D = q_mask((uint32_t)x ^ a) ^ q_mask((uint32_t)x) ^ q_mask(a);
        if (D == 0) zeros[nZ++] = (uint32_t)x;
    }
    if (nZ == 0 || zeros[0] != 0) { fprintf(stderr, "bad zeros\n"); return 1; }
    /* sanity: weight formula matches binomial formula */
    if (q_e123(a) != q_mask(a)) { fprintf(stderr, "q mismatch\n"); return 1; }

    int best = N + 1;
    for (int k = 0; k <= N; k++) {
        /* enumerate monomials degree <= k */
        int cols = 0;
        for (int d = 0; d <= k; d++) {
            int c = 1;
            for (int i = 1; i <= d; i++) c = c * (N - d + i) / i;
            cols += (d == 0) ? 1 : c;
        }
        uint8_t *basis = calloc((size_t)cols * (size_t)nZ, 1);
        int *piv = malloc((size_t)cols * sizeof(int));
        int rank = 0;
        uint8_t *col = malloc((size_t)nZ);
        /* generate monomials in colex via nested loops over combinations */
        int idx[16];
        for (int d = 0; d <= k; d++) {
            if (d == 0) {
                for (int i = 0; i < nZ; i++) col[i] = 1;
            } else {
                for (int i = 0; i < d; i++) idx[i] = i;
            }
            int more = 1;
            while (more) {
                if (d > 0) {
                    uint32_t m = 0;
                    for (int i = 0; i < d; i++) m |= 1u << idx[i];
                    for (int i = 0; i < nZ; i++) col[i] = (zeros[i] & m) == m ? 1 : 0;
                }
                /* reduce col */
                for (int r = 0; r < rank; r++) {
                    int p = piv[r];
                    int f = col[p];
                    if (!f) continue;
                    uint8_t *b = basis + (size_t)r * nZ;
                    for (int i = 0; i < nZ; i++)
                        col[i] = (uint8_t)mod3(col[i] - f * b[i]);
                }
                int p = -1;
                for (int i = 0; i < nZ; i++) if (col[i]) { p = i; break; }
                if (p >= 0) {
                    if (col[p] == 2)
                        for (int i = 0; i < nZ; i++) col[i] = (uint8_t)mod3(2 * col[i]);
                    for (int r = 0; r < rank; r++) {
                        uint8_t *b = basis + (size_t)r * nZ;
                        int f = b[p];
                        if (!f) continue;
                        for (int i = 0; i < nZ; i++)
                            b[i] = (uint8_t)mod3(b[i] - f * col[i]);
                    }
                    if (rank >= cols) { fprintf(stderr, "rank overflow\n"); return 1; }
                    memcpy(basis + (size_t)rank * nZ, col, (size_t)nZ);
                    piv[rank++] = p;
                }
                if (d == 0) break;
                int t = d - 1;
                while (t >= 0 && idx[t] == N - d + t) t--;
                if (t < 0) more = 0;
                else {
                    idx[t]++;
                    for (int i = t + 1; i < d; i++) idx[i] = idx[i - 1] + 1;
                }
            }
        }
        /* reduce origin indicator */
        memset(col, 0, (size_t)nZ);
        col[0] = 1;
        for (int r = 0; r < rank; r++) {
            int p = piv[r];
            int f = col[p];
            if (!f) continue;
            uint8_t *b = basis + (size_t)r * nZ;
            for (int i = 0; i < nZ; i++)
                col[i] = (uint8_t)mod3(col[i] - f * b[i]);
        }
        int inspan = 1;
        for (int i = 0; i < nZ; i++) if (col[i]) inspan = 0;
        free(basis); free(piv); free(col);
        if (inspan) { best = k; break; }
    }
    printf("FULL N=%d wa=%d q=%d zeros=%d oDa=%d\n", N, wa, q_mask(a), nZ, best);
    free(zeros);
    return 0;
}
