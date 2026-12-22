/* Boolean rank of a ternary quadratic form on {0,1}^N: min over diagonals D in F_3^N of rank_{F_3}(M + D),
   where M_ij = 2 q_ij (i != j) so that x^T M x = sum_{i<j} q_ij x_i x_j + (linear).  Exhaustive over 3^N
   diagonals with early exit at the running minimum.  N <= 16. */
#include <stdint.h>
#include <string.h>
static int rank3(int n, int8_t A[16][16], int stop)
{
    int8_t B[16][16]; memcpy(B, A, sizeof(B));
    int r = 0;
    for (int c = 0; c < n && r < n; c++) {
        int p = -1;
        for (int i = r; i < n; i++) if (B[i][c]) { p = i; break; }
        if (p < 0) continue;
        if (p != r) for (int j = 0; j < n; j++) { int8_t t = B[p][j]; B[p][j] = B[r][j]; B[r][j] = t; }
        int inv = B[r][c];                       /* 1 or 2, self-inverse mod 3 */
        for (int j = 0; j < n; j++) B[r][j] = (B[r][j] * inv) % 3;
        for (int i = r + 1; i < n; i++) if (B[i][c]) {
            int f = B[i][c];
            for (int j = 0; j < n; j++) B[i][j] = (int8_t)(((B[i][j] - f * B[r][j]) % 3 + 3) % 3);
        }
        r++;
        if (r >= stop) return r;
    }
    return r;
}
int brank(int n, const int8_t *q /* n*n, symmetric, q_ij */)
{
    int8_t A[16][16];
    for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) A[i][j] = (i == j) ? 0 : (int8_t)((2 * q[i * n + j]) % 3);
    int best = n + 1; long tot = 1; for (int i = 0; i < n; i++) tot *= 3;
    for (long t = 0; t < tot; t++) {
        long u = t;
        for (int i = 0; i < n; i++) { A[i][i] = u % 3; u /= 3; }
        int r = rank3(n, A, best);
        if (r < best) { best = r; if (best == 0) break; }
    }
    return best;
}
