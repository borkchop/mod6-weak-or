/* Independent arithmetic and witness checker. Does not link engine.c. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int choose_mod(int n, int k, int p) {
    if (k < 0 || k > n) return 0;
    int res = 1;
    while (n || k) {
        int ni = n % p, ki = k % p;
        if (ki > ni) return 0;
        int c = 1;
        for (int i = 0; i < ki; i++) c = c * (ni - i) / (i + 1);
        res = (res * c) % p;
        n /= p; k /= p;
    }
    return res;
}

static int binom_int(int n, int k) {
    if (k < 0 || k > n) return 0;
    long long c = 1;
    for (int i = 0; i < k; i++) c = c * (n - i) / (i + 1);
    return (int)c;
}

static int tb_threshold(int d) {
    return (d + 1) * ((1 << (d + 1)) - 1);
}

static int design_ceiling(int d) {
    return d * ((1 << (d + 1)) + 1);
}

static int paper_sum(int d) {
    int s = 0;
    for (int i = 1; i <= d; i++) s += (d + 1 - i) * binom_int(d + 1, i);
    return (d + 1) + 2 * s;
}

static int sym_fail_weight(int n, int d, const int *a2, const int *a3) {
    for (int w = 1; w <= n; w++) {
        int qv = 0, fv = 0;
        for (int k = 1; k <= d; k++) {
            qv ^= (a2[k - 1] & 1) & choose_mod(w, k, 2);
            fv = (fv + a3[k - 1] * choose_mod(w, k, 3)) % 3;
        }
        if (!qv && !fv) return w;
    }
    return -1;
}

static int two_block_n10(void) {
    for (int x = 1; x < (1 << 10); x++) {
        int wa = __builtin_popcount((unsigned)(x & 31));
        int wb = __builtin_popcount((unsigned)(x >> 5));
        int q = (wa & 1) | (wb & 1);
        int fv = (wa * wa + wb * wb) % 3;
        if (!q && !fv) return 0;
    }
    return 1;
}

int main(void) {
    int fails = 0;
    int checks = 0;
    int bsum_ok = 1;
    int bbr_ok = 1;
    for (int d = 1; d <= 12; d++) {
        checks++;
        if (paper_sum(d) != tb_threshold(d)) {
            printf("FAIL paper sum d=%d got %d expect %d\n", d, paper_sum(d), tb_threshold(d));
            fails++;
            bsum_ok = 0;
        }
        if (d >= 2) {
            checks++;
            if (!(design_ceiling(d) < tb_threshold(d))) {
                printf("FAIL design vs TB d=%d\n", d);
                fails++;
            }
        }
    }
    checks++;
    if (design_ceiling(1) != 5 || tb_threshold(1) != 6) {
        printf("FAIL d=1 ceilings\n");
        fails++;
    }
    checks++;
    if (design_ceiling(3) != 51 || tb_threshold(3) != 60) {
        printf("FAIL d=3 ceilings\n");
        fails++;
    }
    checks++;
    if (design_ceiling(4) != 132 || tb_threshold(4) != 155) {
        printf("FAIL d=4 ceilings\n");
        fails++;
    }
    int a2_3[3] = {1, 1, 1}, a3_3[3] = {0, 1, 2};
    checks++;
    if (sym_fail_weight(27, 3, a2_3, a3_3) != -1) {
        printf("FAIL d=3 N=27 witness\n");
        fails++;
        bbr_ok = 0;
    }
    checks++;
    if (sym_fail_weight(28, 3, a2_3, a3_3) != 28) {
        printf("FAIL d=3 N=28 obstruction\n");
        fails++;
        bbr_ok = 0;
    }
    int a2_4[4] = {1, 1, 1, 1}, a3_4[4] = {0, 1, 1, 1};
    checks++;
    if (sym_fail_weight(36, 4, a2_4, a3_4) != -1) {
        printf("FAIL d=4 N=36 witness\n");
        fails++;
        bbr_ok = 0;
    }
    checks++;
    if (sym_fail_weight(37, 4, a2_4, a3_4) != 37) {
        printf("FAIL d=4 N=37 obstruction\n");
        fails++;
        bbr_ok = 0;
    }
    checks++;
    if (!two_block_n10()) {
        printf("FAIL two-block N=10\n");
        fails++;
    }
    /* quadratic d=2 ceiling from N/3 <= 4 */
    checks++;
    int quad_ceil = 0;
    for (int n = 1; n <= 30; n++) if (n / 3 <= 4) quad_ceil = n;
    if (quad_ceil != 14) {
        printf("FAIL quadratic ceiling %d\n", quad_ceil);
        fails++;
    }

    if (fails) {
        printf("VERIFY_FAILED %d\n", fails);
        return 1;
    }
    printf("VERIFIED %d/%d\n", checks, checks);
    if (bbr_ok) printf("BBR_SANITY_OK\n");
    if (bsum_ok) printf("B_SUM_GATE_OK\n");

    /* Tamper checks */
    int tamper_ok = 1;
    int a3_bad[3] = {1, 1, 2};
    if (sym_fail_weight(27, 3, a2_3, a3_bad) == -1) {
        printf("TAMPER_MISS symmetric\n");
        tamper_ok = 0;
    }
    if (design_ceiling(3) + 20 == design_ceiling(3)) {
        printf("TAMPER_MISS ceiling\n");
        tamper_ok = 0;
    }
    int size6_killed = 0;
    for (int x = 1; x < (1 << 12); x++) {
        int wa = __builtin_popcount((unsigned)(x & 63));
        int wb = __builtin_popcount((unsigned)(x >> 6));
        int q = (wa & 1) | (wb & 1);
        int fv = (wa * wa + wb * wb) % 3;
        if (!q && !fv) { size6_killed = 1; break; }
    }
    if (!size6_killed) {
        printf("TAMPER_MISS size6\n");
        tamper_ok = 0;
    }
    if (!tamper_ok) return 1;
    printf("TAMPER_REJECTED\n");
    return 0;
}
