/* Exact F3 solver for the face-parity system A_L(q) v = 1.
 *
 * A_L(q): rows U subset [N] with L <= |U| <= H (H = N for the gate), columns T != 0 with 3 | |T| and
 * q(T) = 1, entry [T subset U].  (L = K + 3.)
 *
 * Method: Gauss-Jordan on the C column vectors a_T (length R = #rows), each
 * augmented with an identity tracking block, plus the all-ones vector.  After
 * reduction the all-ones row is r = 1 - sum c_T a_T.
 *   r == 0  -> PRIMAL: v = c, A v = 1.
 *   r != 0  -> DUAL: for a non-pivot coordinate j with r_j != 0,
 *              w = e_j - sum_i R_i[j] e_{p_i} has A^T w = 0, 1^T w = r_j != 0.
 *              j is chosen to minimise |supp w| (smallest fundamental circuit).
 *
 * Input:  N L H \n bitstring q (length 2^N, q[0] = 0)
 * Output: RANK rank C R
 *         PRIMAL nnz \n (T v)*      or      DUAL j supp \n (U w)*
 * Build:  gcc -O3 -march=native -fopenmp -o b3_f3 b3_f3.c
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#ifdef _OPENMP
#include <omp.h>
#endif

typedef struct { uint64_t one, two; } Block;

static inline int rd(const Block *a, int i) {
    Block b = a[i >> 6];
    return (int)((b.one >> (i & 63)) & 1) + 2 * (int)((b.two >> (i & 63)) & 1);
}
static inline void wr1(Block *a, int i) { a[i >> 6].one |= 1ULL << (i & 63); }

/* row := row - f * pivot, f in {1,2} */
static void elim(Block *restrict a, const Block *restrict b, int len, int f) {
    if (f == 1) {
        for (int j = 0; j < len; j++) {
            uint64_t p = a[j].one, m = a[j].two, s = b[j].two, t = b[j].one;
            uint64_t z = ~(p | m), w = ~(s | t);
            a[j].one = (p & w) | (m & t) | (z & s);
            a[j].two = (m & w) | (p & s) | (z & t);
        }
    } else {
        for (int j = 0; j < len; j++) {
            uint64_t p = a[j].one, m = a[j].two, s = b[j].one, t = b[j].two;
            uint64_t z = ~(p | m), w = ~(s | t);
            a[j].one = (p & w) | (m & t) | (z & s);
            a[j].two = (m & w) | (p & s) | (z & t);
        }
    }
}
static void neg(Block *a, int len) {
    for (int j = 0; j < len; j++) { uint64_t t = a[j].one; a[j].one = a[j].two; a[j].two = t; }
}

int main(void) {
    int N, L, H;
    if (scanf("%d %d %d", &N, &L, &H) != 3 || N < 1 || N > 20) return 1;
    int FULL = 1 << N;
    char *qs = malloc((size_t)FULL + 2);
    if (scanf("%s", qs) != 1 || (int)strlen(qs) != FULL || qs[0] != '0') { fprintf(stderr, "bad q\n"); return 1; }

    int *sup = malloc(sizeof(int) * FULL), C = 0;
    for (int T = 1; T < FULL; T++)
        if (__builtin_popcount(T) % 3 == 0 && qs[T] == '1') sup[C++] = T;
    int *ridx = malloc(sizeof(int) * FULL), *rows = malloc(sizeof(int) * FULL), R = 0;
    for (int u = H; u >= L; u--)
        for (int U = 0; U < FULL; U++)
            if (__builtin_popcount(U) == u) { ridx[U] = R; rows[R++] = U; }
    for (int U = 0; U < FULL; U++)
        if (__builtin_popcount(U) < L || __builtin_popcount(U) > H) ridx[U] = -1;
    if (R == 0) { printf("RANK 0 %d 0\nPRIMAL 0\n", C); return 0; }

    int W = R + C, len = (W + 63) >> 6, nrow = C + 1;
    Block *M = calloc((size_t)nrow * len, sizeof(Block));
    if (!M) { fprintf(stderr, "oom\n"); return 1; }
    for (int i = 0; i < C; i++) {
        Block *row = M + (size_t)i * len;
        int T = sup[i], comp = (FULL - 1) ^ T;
        for (int s = comp;; s = (s - 1) & comp) {
            int k = ridx[T | s];
            if (k >= 0) wr1(row, k);
            if (!s) break;
        }
        wr1(row, R + i);
    }
    Block *ones = M + (size_t)C * len;
    for (int k = 0; k < R; k++) wr1(ones, k);

    int rank = 0;
    int *pivc = malloc(sizeof(int) * (C + 1));
    for (int col = 0; col < R && rank < C; col++) {
        int piv = -1;
        for (int r = rank; r < C; r++) if (rd(M + (size_t)r * len, col)) { piv = r; break; }
        if (piv < 0) continue;
        if (piv != rank) {
            Block *a = M + (size_t)piv * len, *b = M + (size_t)rank * len;
            for (int j = 0; j < len; j++) { Block t = a[j]; a[j] = b[j]; b[j] = t; }
        }
        Block *p = M + (size_t)rank * len;
        if (rd(p, col) == 2) neg(p, len);
        int prk = rank;
#pragma omp parallel for schedule(dynamic, 16) if (nrow > 256)
        for (int r = 0; r < nrow; r++) {
            if (r == prk) continue;
            Block *row = M + (size_t)r * len;
            int f = rd(row, col);
            if (f) elim(row, p, len, f);
        }
        pivc[rank++] = col;
    }
    printf("RANK %d %d %d\n", rank, C, R);

    int nz = 0;
    for (int k = 0; k < R; k++) if (rd(ones, k)) { nz = 1; break; }
    if (!nz) {
        int cnt = 0;
        for (int i = 0; i < C; i++) if (rd(ones, R + i)) cnt++;
        printf("PRIMAL %d\n", cnt);
        for (int i = 0; i < C; i++) {
            int t = rd(ones, R + i);
            if (t) printf("%d %d\n", sup[i], (3 - t) % 3);
        }
        return 0;
    }
    /* dual: choose the non-pivot j with r_j != 0 of smallest column support */
    char *ispiv = calloc(R, 1);
    for (int i = 0; i < rank; i++) ispiv[pivc[i]] = 1;
    int *cnt = calloc(R, sizeof(int));
    for (int i = 0; i < rank; i++) {
        Block *row = M + (size_t)i * len;
        for (int k = 0; k < R; k++) if (!ispiv[k] && rd(row, k)) cnt[k]++;
    }
    int best = -1;
    for (int k = 0; k < R; k++)
        if (!ispiv[k] && rd(ones, k) && (best < 0 || cnt[k] < cnt[best])) best = k;
    printf("DUAL %d %d\n", rows[best], cnt[best] + 1);
    printf("%d 1\n", rows[best]);
    for (int i = 0; i < rank; i++) {
        int x = rd(M + (size_t)i * len, best);
        if (x) printf("%d %d\n", rows[pivc[i]], (3 - x) % 3);
    }
    return 0;
}
