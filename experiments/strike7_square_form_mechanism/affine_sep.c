/* Affine space of F3 origin separators of degree <= D.
 *   P(0) = 1, P = 0 on Z(q)\{0}, deg P <= D.
 * Input: N D \n bitstring q
 * Output: DIM <kappa> RANK <r> MONS <m>
 *         PART <c0 c1 ...>          particular coefficients, constant first
 *         KER <k> then k lines of coefficients
 * Constant term is fixed to 1; remaining monomials have weight 1..D.
 * Hard abort is the caller's timeout(1); this binary has no sleeps.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

static int N, D, L, M;
static int *monos; /* monos[0]=0, then weight 1..D */

static int wt(int x) { return __builtin_popcount((unsigned)x); }

static int build_monos(void) {
    int cap = 1;
    for (int d = 1; d <= D; d++) {
        int c = 1;
        for (int i = 1; i <= d; i++) c = c * (N - d + i) / i;
        cap += c;
    }
    monos = malloc((size_t)cap * sizeof(int));
    int m = 0;
    monos[m++] = 0;
    int idx[16];
    for (int d = 1; d <= D; d++) {
        for (int i = 0; i < d; i++) idx[i] = i;
        for (;;) {
            int mask = 0;
            for (int i = 0; i < d; i++) mask |= 1 << idx[i];
            monos[m++] = mask;
            int t = d - 1;
            while (t >= 0 && idx[t] == N - d + t) t--;
            if (t < 0) break;
            idx[t]++;
            for (int i = t + 1; i < d; i++) idx[i] = idx[i - 1] + 1;
        }
    }
    return m;
}

static int mod3(int x) { x %= 3; return x < 0 ? x + 3 : x; }

int main(void) {
    if (scanf("%d %d", &N, &D) != 2) return 1;
    if (N < 1 || N > 16 || D < 0 || D > N) return 1;
    L = 1 << N;
    char *q = malloc((size_t)L + 2);
    if (scanf("%s", q) != 1) return 1;
    if ((int)strlen(q) != L || q[0] != '0') return 1;
    M = build_monos();
    int cols = M - 1; /* non-constant coefficients */
    int *zeros = malloc((size_t)L * sizeof(int));
    int nZ = 0;
    for (int x = 1; x < L; x++) if (q[x] == '0') zeros[nZ++] = x;

    /* Augmented matrix: nZ rows, cols unknowns, rhs = -1 = 2 because
     * constant 1 plus sum_{S subset x} c_S = 0. */
    int rows = nZ;
    int width = cols + 1;
    uint8_t *A = calloc((size_t)rows * (size_t)width, 1);
    if (!A) return 1;
    for (int r = 0; r < rows; r++) {
        int x = zeros[r];
        uint8_t *row = A + (size_t)r * width;
        for (int j = 1; j < M; j++)
            if ((x & monos[j]) == monos[j]) row[j - 1] = 1;
        row[cols] = 2; /* rhs 2 ≡ -1 */
    }

    int *where = malloc((size_t)cols * sizeof(int));
    for (int c = 0; c < cols; c++) where[c] = -1;
    int rank = 0;
    for (int col = 0; col < cols && rank < rows; col++) {
        int piv = -1;
        for (int r = rank; r < rows; r++)
            if (A[(size_t)r * width + col]) { piv = r; break; }
        if (piv < 0) continue;
        if (piv != rank) {
            uint8_t *a = A + (size_t)piv * width;
            uint8_t *b = A + (size_t)rank * width;
            for (int j = col; j < width; j++) {
                uint8_t t = a[j]; a[j] = b[j]; b[j] = t;
            }
        }
        uint8_t *prow = A + (size_t)rank * width;
        if (prow[col] == 2)
            for (int j = col; j < width; j++) prow[j] = (uint8_t)((prow[j] * 2) % 3);
        for (int r = 0; r < rows; r++) {
            if (r == rank) continue;
            uint8_t *row = A + (size_t)r * width;
            int f = row[col];
            if (!f) continue;
            for (int j = col; j < width; j++)
                row[j] = (uint8_t)mod3(row[j] - f * prow[j]);
        }
        where[col] = rank++;
    }
    for (int r = rank; r < rows; r++)
        if (A[(size_t)r * width + cols]) {
            printf("UNSAT_LINEAR\n");
            return 0;
        }

    int kappa = 0;
    for (int c = 0; c < cols; c++) if (where[c] < 0) kappa++;
    printf("DIM %d RANK %d MONS %d ZNZ %d\n", kappa, rank, M, nZ);

    /* particular solution: free vars 0 */
    int *part = calloc((size_t)M, sizeof(int));
    part[0] = 1;
    for (int c = 0; c < cols; c++)
        if (where[c] >= 0) part[c + 1] = A[(size_t)where[c] * width + cols];
    printf("PART");
    for (int j = 0; j < M; j++) printf(" %d", part[j]);
    printf("\n");

    printf("KER %d\n", kappa);
    for (int f = 0; f < cols; f++) {
        if (where[f] >= 0) continue;
        int *v = calloc((size_t)M, sizeof(int));
        v[f + 1] = 1;
        for (int c = 0; c < cols; c++)
            if (where[c] >= 0)
                v[c + 1] = mod3(-A[(size_t)where[c] * width + f]);
        for (int j = 0; j < M; j++) printf("%d%c", v[j], j + 1 == M ? '\n' : ' ');
        free(v);
    }
    free(A); free(where); free(part); free(zeros); free(q); free(monos);
    return 0;
}
