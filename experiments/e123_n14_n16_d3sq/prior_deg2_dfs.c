/* Independent exhaustive check (no SAT): is there b of F3-degree <= 2, b(0)=0,
 * b != 0 on Z\{0}?  DFS over ANF coefficients a_k, a_{ik} (i<k) coordinate by
 * coordinate; after fixing coordinate k every x with top bit k is evaluated
 * incrementally, b(x) = b(x - e_k) + a_k + sum_{i in x-e_k} a_{ik}, and the
 * branch dies if b(x) = 0 on a point of Z.  Sign symmetry is not used.
 * Input: N \n bitstring q.  Output: SAT + ANF, or UNSAT and node count. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static int N; static char *q; static int *bv; static int a1[32], a2[32][32];
static long long nodes;
static int dfs(int k) {
    if (k == N) return 1;
    int nv = k + 1; long long tot = 1; for (int i = 0; i < nv; i++) tot *= 3;
    for (long long c = 0; c < tot; c++) {
        long long t = c; a1[k] = t % 3; t /= 3;
        for (int i = 0; i < k; i++) { a2[i][k] = t % 3; t /= 3; }
        nodes++;
        int ok = 1, base = 1 << k;
        for (int y = 0; y < base && ok; y++) {
            int s = bv[y] + a1[k];
            for (int i = 0; i < k; i++) if (y >> i & 1) s += a2[i][k];
            s %= 3; bv[y | base] = s;
            if (q[y | base] == '0' && s == 0) ok = 0;
        }
        if (ok && dfs(k + 1)) return 1;
    }
    return 0;
}
int main(void) {
    if (scanf("%d", &N) != 1) return 1;
    q = malloc((1 << N) + 2); scanf("%s", q);
    bv = calloc(1 << N, sizeof(int));
    int r = dfs(0);
    printf("%s nodes=%lld\n", r ? "SAT" : "UNSAT", nodes);
    if (r) { for (int i = 0; i < N; i++) printf("a%d=%d ", i, a1[i]); printf("\n");
             for (int i = 0; i < N; i++) for (int j = i + 1; j < N; j++) printf("a%d,%d=%d ", i, j, a2[i][j]); printf("\n"); }
    return 0;
}
