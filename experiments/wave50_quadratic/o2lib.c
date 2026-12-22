/* Exact F2 origin degree of a point set Z in {0,1}^N:
   o2(Z) = min k such that some g of F2-degree <= k has g(0)=1 and g = 0 on Z\{0}.
   Columns = monomials (by increasing degree) evaluated on Z; e0 in span <=> g exists.
   Incremental XOR basis keyed by lowest set bit.  Z is given as a byte mask over 2^N points;
   the origin must be in Z (index 0).  Returns o2, or -1 if Z = {0} only (then o2 = 0). */
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

static int popc(unsigned x){ return __builtin_popcount(x); }

int o2(int N, const uint8_t *mask, int kmax)
{
    int P = 1 << N, M = 0;
    int *pts = malloc(sizeof(int) * P);
    for (int x = 0; x < P; x++) if (mask[x]) pts[M++] = x;   /* pts[0] = 0 */
    int W = (M + 63) / 64;
    uint64_t *basis = calloc((size_t)M * W, 8);
    char *has = calloc(M, 1);
    uint64_t *v = malloc(8 * W), *t = malloc(8 * W);
    int ans = -1;
    for (int k = 0; k <= N && k <= kmax; k++) {
        for (int m = 0; m < P; m++) {
            if (popc(m) != k) continue;
            memset(v, 0, 8 * W);
            for (int i = 0; i < M; i++) if ((pts[i] & m) == m) v[i >> 6] |= 1ULL << (i & 63);
            for (;;) {           /* reduce v */
                int w = 0; while (w < W && !v[w]) w++;
                if (w == W) break;
                int p = w * 64 + __builtin_ctzll(v[w]);
                if (!has[p]) { memcpy(basis + (size_t)p * W, v, 8 * W); has[p] = 1; break; }
                uint64_t *b = basis + (size_t)p * W;
                for (int j = w; j < W; j++) v[j] ^= b[j];
            }
        }
        memset(t, 0, 8 * W); t[0] = 1;          /* e0 */
        for (;;) {
            int w = 0; while (w < W && !t[w]) w++;
            if (w == W) { ans = k; break; }
            int p = w * 64 + __builtin_ctzll(t[w]);
            if (!has[p]) break;
            uint64_t *b = basis + (size_t)p * W;
            for (int j = w; j < W; j++) t[j] ^= b[j];
        }
        if (ans >= 0) break;
    }
    free(pts); free(basis); free(has); free(v); free(t);
    return ans;          /* -1: > kmax */
}

/* Hitting threshold: largest k such that the monomials of degree <= k are linearly independent as functions
   on Z \ {0}  (i.e. no nonzero g of degree <= k vanishes on Z\{0}; then o2(Z) > k).  Returns -1 if even the
   constant vanishes there (Z = {0}). */
int hit(int N, const uint8_t *mask, int kmax)
{
    int P = 1 << N, M = 0;
    int *pts = malloc(sizeof(int) * P);
    for (int x = 1; x < P; x++) if (mask[x]) pts[M++] = x;
    int W = (M + 63) / 64; if (W == 0) { free(pts); return -1; }
    uint64_t *basis = calloc((size_t)M * W, 8);
    char *has = calloc(M, 1);
    uint64_t *v = malloc(8 * W);
    int ans = N;
    for (int k = 0; k <= N && k <= kmax; k++) {
        int dep = 0;
        for (int m = 0; m < P && !dep; m++) {
            if (popc(m) != k) continue;
            memset(v, 0, 8 * W);
            for (int i = 0; i < M; i++) if ((pts[i] & m) == m) v[i >> 6] |= 1ULL << (i & 63);
            for (;;) {
                int w = 0; while (w < W && !v[w]) w++;
                if (w == W) { dep = 1; break; }
                int p = w * 64 + __builtin_ctzll(v[w]);
                if (!has[p]) { memcpy(basis + (size_t)p * W, v, 8 * W); has[p] = 1; break; }
                uint64_t *b = basis + (size_t)p * W;
                for (int j = w; j < W; j++) v[j] ^= b[j];
            }
        }
        if (dep) { ans = k - 1; break; }
    }
    free(pts); free(basis); free(has); free(v);
    return ans;
}
