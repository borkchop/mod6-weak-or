/* Exhaustive non-SAT check: exists b of F3-degree <= 2, b(0)=0, b != 0 on Z\{0}?
 * Independent of any SAT solver. Sign symmetry unused.
 * Input: N \n bitstring q
 * Output: SAT nodes=... or UNSAT nodes=...
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

static int N, L;
static char *q;
static int *bv;
static int a1[16], a2[16][16];
static long long nodes;
static volatile int stop_flag;

static int dfs(int k) {
    if (k == N) return 1;
    int nv = k + 1;
    long long tot = 1;
    for (int i = 0; i < nv; i++) tot *= 3;
    for (long long c = 0; c < tot; c++) {
        long long t = c;
        a1[k] = (int)(t % 3); t /= 3;
        for (int i = 0; i < k; i++) { a2[i][k] = (int)(t % 3); t /= 3; }
        nodes++;
        int ok = 1, base = 1 << k;
        for (int y = 0; y < base && ok; y++) {
            int s = bv[y] + a1[k];
            for (int i = 0; i < k; i++) if (y >> i & 1) s += a2[i][k];
            s %= 3;
            bv[y | base] = s;
            if (q[y | base] == '0' && s == 0) ok = 0;
        }
        if (ok && dfs(k + 1)) return 1;
    }
    return 0;
}

int main(void) {
    if (scanf("%d", &N) != 1) return 1;
    if (N < 1 || N > 12) return 1; /* exhaustive only through N=12 */
    L = 1 << N;
    q = malloc((size_t)L + 2);
    if (scanf("%s", q) != 1) return 1;
    bv = calloc((size_t)L, sizeof(int));
    nodes = 0;
    int r = dfs(0);
    printf("%s nodes=%lld\n", r ? "SAT" : "UNSAT", nodes);
    if (r) {
        for (int i = 0; i < N; i++) printf("a%d=%d ", i, a1[i]);
        printf("\n");
        for (int i = 0; i < N; i++)
            for (int j = i + 1; j < N; j++)
                printf("a%d,%d=%d ", i, j, a2[i][j]);
        printf("\n");
    }
    return 0;
}
