/* Independent enumeration of the closed-form separator spaces.
 * N=14,15: every linear form t. N=16: sum t_i = 0.
 * Also checks the stored N=14 cores.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

static int Cbin(int n, int k) {
    if (k < 0 || n < 0 || k > n) return 0;
    long r = 1;
    for (int i = 1; i <= k; i++) r = r * (n - k + i) / i;
    return (int)r;
}
static int g(int w) { return w ? (2 * w + Cbin(w - 1, 3)) % 3 : 0; }
static int s_low(int w) { return (1 + Cbin(w, 2) + 2 * Cbin(w, 3)) % 3; }
static int s_high(int w) { return (1 + 2 * Cbin(w, 1) + 2 * Cbin(w, 2) + 2 * Cbin(w, 3) + Cbin(w, 4)) % 3; }

static int hits(int N, int (*sf)(int), const int *t, int x) {
    int w = __builtin_popcount((unsigned)x), td = 0;
    for (int i = 0; i < N; i++) if (x >> i & 1) td += t[i];
    return (sf(w) + g(w) * (td % 3)) % 3 == 2;
}

static long long enum01(int N, int sum0, int (*sf)(int)) {
    int L = 1 << N, t[20];
    long long total = 1, n01 = 0, checked = 0;
    for (int i = 0; i < N; i++) total *= 3;
    for (long long code = 0; code < total; code++) {
        long long c = code; int sm = 0;
        for (int i = 0; i < N; i++) { t[i] = (int)(c % 3); c /= 3; sm += t[i]; }
        if (sum0 && sm % 3) continue;
        checked++;
        int bad = 0;
        for (int w = 1; w <= N && !bad; w++) {
            if (!g(w) && sf(w) != 2) continue;
            for (int x = 1; x < L; x++) {
                if (__builtin_popcount((unsigned)x) != w) continue;
                if (!g(w)) { if (sf(w) == 2) { bad = 1; break; } continue; }
                if (hits(N, sf, t, x)) { bad = 1; break; }
            }
        }
        if (!bad) n01++;
    }
    printf("ENUM N=%d checked=%lld n01=%lld\n", N, checked, n01);
    return n01;
}

static int core_escape(int N, const int *pts, int m, int drop) {
    int t[20];
    long long total = 1;
    for (int i = 0; i < N; i++) total *= 3;
    for (long long code = 0; code < total; code++) {
        long long c = code;
        for (int i = 0; i < N; i++) { t[i] = (int)(c % 3); c /= 3; }
        int hit = 0;
        for (int j = 0; j < m; j++) if (j != drop && hits(N, s_low, t, pts[j])) { hit = 1; break; }
        if (!hit) return 1;
    }
    return 0;
}

int main(int argc, char **argv) {
    if (argc < 2) return 1;
    if (!strcmp(argv[1], "enum")) {
        long long a = enum01(14, 0, s_low);
        long long b = enum01(15, 0, s_low);
        long long c = enum01(16, 1, s_high);
        return (a || b || c) ? 2 : 0;
    }
    if (!strcmp(argv[1], "cores")) {
        int c32[] = {15838,882,9606,9073,9539,8309,2064,11270,9545,6266,15112,2363,11514,11200,16289,9365,2263,15009,15483,2893,15930,1022,13007,9470,15299,11781,2552,5510,12927,12956,12902,5678};
        int c19[] = {1,2,4,8,16,32,64,128,31,227,124,189,256,462,466,34,357,377,191};
        int e32 = core_escape(14, c32, 32, -1);
        int e19 = core_escape(14, c19, 19, -1);
        int irr = 1;
        for (int d = 0; d < 19; d++) if (!core_escape(14, c19, 19, d)) irr = 0;
        int tamper = core_escape(14, c19, 19, 0); /* drop first point: must escape */
        printf("CORE32 escape=%d\nCORE19 escape=%d irr=%d tamper_escape=%d\n", e32, e19, irr, tamper);
        return (e32 || e19 || !irr || !tamper) ? 2 : 0;
    }
    return 1;
}
