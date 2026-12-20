/* Exhaustive search for t in F_3^k with P0(x) + sum_i t_i B_i(x) != 2 (mod 3) at every point x.
 * V: U x (k+1) values, column 0 = P0. Points are checked as soon as their last nonzero basis
 * coordinate is assigned. Returns #solutions found (stops at cap), writes the first to sol. */
#include <stdint.h>
#include <stdlib.h>
static int K, U, *last, *ord, *start; static const uint8_t *V; static int t[64];
static long long nodes, nsol, cap; static uint8_t *first;
static void rec(int d) {
    nodes++;
    if (d == K) { if (nsol == 0) for (int i = 0; i < K; i++) first[i] = t[i]; nsol++; return; }
    for (int v = 0; v < 3 && nsol < cap; v++) {
        t[d] = v; int ok = 1;
        for (int j = start[d + 1]; j < start[d + 2] && ok; j++) {
            const uint8_t *row = V + (size_t)ord[j] * (K + 1); int s = row[0];
            for (int i = 0; i <= d; i++) s += t[i] * row[i + 1];
            if (s % 3 == 2) ok = 0;
        }
        if (ok) rec(d + 1);
    }
}
/* returns -1 if some point is violated with no free variable (k-independent), else #solutions */
long long dfs01(int k, int u, const uint8_t *vals, long long capn, uint8_t *sol, long long *nodes_out) {
    K = k; U = u; V = vals; cap = capn; first = sol; nodes = 0; nsol = 0;
    last = malloc(sizeof(int) * U); ord = malloc(sizeof(int) * U); start = calloc(K + 3, sizeof(int));
    int *cnt = calloc(K + 2, sizeof(int));
    for (int x = 0; x < U; x++) { int L = -1; for (int i = 0; i < K; i++) if (V[(size_t)x * (K + 1) + i + 1]) L = i; last[x] = L; cnt[L + 1]++; }
    for (int i = 0; i < K + 1; i++) start[i + 1] = start[i] + cnt[i];
    int *pos = calloc(K + 2, sizeof(int));
    for (int x = 0; x < U; x++) { int b = last[x] + 1; ord[start[b] + pos[b]++] = x; }
    long long res = 0;
    for (int j = start[0]; j < start[1]; j++) if (V[(size_t)ord[j] * (K + 1)] % 3 == 2) { res = -1; break; }
    if (res == 0) { rec(0); res = nsol; }
    *nodes_out = nodes;
    free(last); free(ord); free(start); free(cnt); free(pos);
    return res;
}
