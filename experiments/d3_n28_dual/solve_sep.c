/* Solve for a degree-<=K separator of the e123 derivative and verify it. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int mod3(int x) { x %= 3; return x < 0 ? x + 3 : x; }
static int q_wt(int w) { return (w % 4) != 0; }
static int q_mask(uint32_t x) { return q_wt(__builtin_popcount(x)); }

int main(int argc, char **argv) {
    int N = atoi(argv[1]), wa = atoi(argv[2]), K = atoi(argv[3]);
    uint32_t a = (1u << wa) - 1u;
    int L = 1 << N;
    uint32_t *zeros = malloc((size_t)L * sizeof(uint32_t));
    int nZ = 0;
    for (int x = 0; x < L; x++) {
        int D = q_mask((uint32_t)x ^ a) ^ q_mask((uint32_t)x) ^ q_mask(a);
        if (!D) zeros[nZ++] = (uint32_t)x;
    }
    /* monomials */
    uint32_t mons[8000];
    int M = 0;
    mons[M++] = 0;
    int idx[16];
    for (int d = 1; d <= K; d++) {
        for (int i = 0; i < d; i++) idx[i] = i;
        for (;;) {
            uint32_t m = 0;
            for (int i = 0; i < d; i++) m |= 1u << idx[i];
            mons[M++] = m;
            int t = d - 1;
            while (t >= 0 && idx[t] == N - d + t) t--;
            if (t < 0) break;
            idx[t]++;
            for (int i = t + 1; i < d; i++) idx[i] = idx[i - 1] + 1;
        }
    }
    int stride = M + 1;
    uint8_t *A = calloc((size_t)nZ * stride, 1);
    for (int r = 0; r < nZ; r++) {
        for (int c = 0; c < M; c++)
            A[r * stride + c] = (zeros[r] & mons[c]) == mons[c] ? 1 : 0;
        A[r * stride + M] = (r == 0) ? 1 : 0;
    }
    int rank = 0;
    int *where = malloc((size_t)M * sizeof(int));
    for (int c = 0; c < M; c++) where[c] = -1;
    for (int col = 0; col < M && rank < nZ; col++) {
        int piv = -1;
        for (int r = rank; r < nZ; r++) if (A[r * stride + col]) { piv = r; break; }
        if (piv < 0) continue;
        if (piv != rank)
            for (int j = 0; j <= M; j++) {
                uint8_t tmp = A[piv * stride + j];
                A[piv * stride + j] = A[rank * stride + j];
                A[rank * stride + j] = tmp;
            }
        if (A[rank * stride + col] == 2)
            for (int j = 0; j <= M; j++)
                A[rank * stride + j] = (uint8_t)mod3(2 * A[rank * stride + j]);
        for (int r = 0; r < nZ; r++) {
            if (r == rank) continue;
            int f = A[r * stride + col];
            if (!f) continue;
            for (int j = 0; j <= M; j++)
                A[r * stride + j] = (uint8_t)mod3(A[r * stride + j] - f * A[rank * stride + j]);
        }
        where[col] = rank++;
    }
    int badrow = 0;
    for (int r = 0; r < nZ; r++) {
        int nz = 0;
        for (int c = 0; c < M; c++) if (A[r * stride + c]) nz = 1;
        if (!nz && A[r * stride + M]) badrow++;
    }
    uint8_t *coeff = calloc(L, 1);
    for (int c = 0; c < M; c++)
        if (where[c] >= 0) coeff[mons[c]] = A[where[c] * stride + M];
    /* evaluate */
    int viol = 0, origin = 0;
    for (int x = 0; x < L; x++) {
        int D = q_mask((uint32_t)x ^ a) ^ q_mask((uint32_t)x) ^ q_mask(a);
        if (D) continue;
        int s = 0;
        uint32_t sub = (uint32_t)x;
        for (;;) {
            s += coeff[sub];
            if (!sub) break;
            sub = (sub - 1) & (uint32_t)x;
        }
        s = mod3(s);
        if (x == 0) origin = s;
        else if (s) viol++;
    }
    printf("SOLVE N=%d wa=%d K=%d zeros=%d mons=%d badrow=%d origin=%d viol=%d\n",
           N, wa, K, nZ, M, badrow, origin, viol);
    free(A); free(where); free(coeff); free(zeros);
    return (badrow || viol || origin == 0) ? 2 : 0;
}
