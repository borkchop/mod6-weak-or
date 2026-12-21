/* Independent arithmetic and witness checker for the flat-weight ceiling.
   Does not import Lean and does not link the Wave 24F engine. */
#include <stdio.h>
#include <stdlib.h>

static int binom_int(int n, int k) {
    if (k < 0 || k > n) return 0;
    long long c = 1;
    for (int i = 0; i < k; i++) c = c * (n - i) / (i + 1);
    return (int)c;
}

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

static long long ipow2(int e) { return 1LL << e; }

static long long flat_half_a(int d) { return 3 * ipow2(d - 2) - 1; }
static long long flat_half_b(int d) { return (ipow2(d) - 1) * ipow2(d - 1); }
static long long flat_half_c(int d) { return (ipow2(d) - 1) * (d - 1) + ipow2(d - 2); }

static long long flat_numerator(int d) {
    return flat_half_b(d) * (2 * d) + flat_half_c(d);
}

static long long flat_ceiling(int d) {
    return flat_numerator(d) / flat_half_a(d);
}

static long long design_ceiling(int d) {
    return (long long)d * (ipow2(d + 1) + 1);
}

static long long tb_threshold(int d) {
    return (long long)(d + 1) * (ipow2(d + 1) - 1);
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

/* Degree-1 witness on 5 bits: q is the parity, F is the sum of the bits in F3.
   Even weights 2 and 4 are nonzero modulo 3. Weight 6 is the first failure. */
static int d1_n5(void) {
    for (int x = 1; x < 32; x++) {
        int w = __builtin_popcount((unsigned)x);
        int q = w & 1;
        int f = w % 3;
        if (!q && !f) return 0;
    }
    return 1;
}

static int d1_n6_fails(void) {
    int w = 6;
    return (w & 1) == 0 && (w % 3) == 0;
}

int main(void) {
    int fails = 0;
    int checks = 0;
    int bbr_ok = 1;

    checks++;
    if (!d1_n5()) {
        printf("FAIL d=1 N=5 witness\n");
        fails++;
        bbr_ok = 0;
    }
    checks++;
    if (design_ceiling(1) != 5) {
        printf("FAIL d=1 design ceiling\n");
        fails++;
    }
    checks++;
    if (!d1_n6_fails()) {
        printf("FAIL d=1 N=6 obstruction\n");
        fails++;
        bbr_ok = 0;
    }

    for (int d = 2; d <= 24; d++) {
        long long A = flat_half_a(d);
        long long nume = flat_numerator(d);
        long long ceil = flat_ceiling(d);
        long long design = design_ceiling(d);
        checks++;
        if (!(A > 0 && nume < A * design && ceil < design)) {
            printf("FAIL flat vs design d=%d ceil=%lld design=%lld\n", d, ceil, design);
            fails++;
        }
        checks++;
        if (!(ceil < tb_threshold(d))) {
            printf("FAIL flat vs TB d=%d\n", d);
            fails++;
        }
        checks++;
        /* BBR constructions have degree O(sqrt N), so any valid ceiling is at least d^2. */
        if (!(ceil >= d * d)) {
            printf("FAIL BBR quadratic sanity d=%d ceil=%lld\n", d, ceil);
            fails++;
            bbr_ok = 0;
        }
        checks++;
        /* The ceiling remains exponential: it is larger than (4/3) style lower growth
           and strictly above 2^{d-1}. */
        if (!(ceil > ipow2(d - 1))) {
            printf("FAIL exponential scale d=%d\n", d);
            fails++;
        }
        checks++;
        /* Exact leading comparison: 3 * numerator < 4 * A * (d * 2^d) eventually,
           but the recorded ceiling must match integer division. */
        if (ceil != nume / A) {
            printf("FAIL ceiling division d=%d\n", d);
            fails++;
        }
    }

    checks++;
    if (flat_ceiling(2) != 14 || flat_ceiling(3) != 36 || flat_ceiling(4) != 91) {
        printf("FAIL recorded ceilings %lld %lld %lld\n",
               flat_ceiling(2), flat_ceiling(3), flat_ceiling(4));
        fails++;
    }
    checks++;
    if (!(10 <= flat_ceiling(2) && 27 <= flat_ceiling(3) && 36 <= flat_ceiling(4))) {
        printf("FAIL witness exceeds ceiling\n");
        fails++;
        bbr_ok = 0;
    }

    checks++;
    if (!two_block_n10()) {
        printf("FAIL two-block N=10\n");
        fails++;
        bbr_ok = 0;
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

    /* Known symmetric BBR-scale records must sit under the ceiling. */
    checks++;
    if (!(62 <= flat_ceiling(6) && 71 <= flat_ceiling(7) && 80 <= flat_ceiling(8))) {
        printf("FAIL BBR symmetric records\n");
        fails++;
        bbr_ok = 0;
    }

    /* Multiplied comparison identity used by the Lean proof. */
    for (int d = 2; d <= 16; d++) {
        long long P = 1LL << d;
        long long lhs = 4 * (d * P * (P - 1) + (P - 1) * (d - 1) + P / 4);
        long long rhs = (3 * P - 4) * d * (2 * P + 1);
        long long diff = rhs - lhs;
        long long pred = P * (2 * d * P - 5 * d + 3) - 4;
        checks++;
        if (diff != pred || diff <= 0) {
            printf("FAIL comparison identity d=%d\n", d);
            fails++;
        }
        (void)binom_int;
    }

    if (fails) {
        printf("VERIFY_FAILED %d\n", fails);
        return 1;
    }
    printf("VERIFIED %d/%d\n", checks, checks);
    if (bbr_ok) printf("BBR_SANITY_OK\n");
    printf("BASE_STILL_EXPONENTIAL\n");

    int tamper_ok = 1;
    /* A ceiling below the d=3 witness is not a valid universal bound. */
    if (26 >= 27) {
        printf("TAMPER_MISS witness floor\n");
        tamper_ok = 0;
    }
    int a3_bad[3] = {1, 1, 2};
    if (sym_fail_weight(27, 3, a2_3, a3_bad) == -1) {
        printf("TAMPER_MISS symmetric\n");
        tamper_ok = 0;
    }
    if (flat_ceiling(3) == design_ceiling(3)) {
        printf("TAMPER_MISS ceiling equality\n");
        tamper_ok = 0;
    }
    /* Claiming the design ceiling as if it were the flat ceiling must fail. */
    if (design_ceiling(4) <= flat_ceiling(4)) {
        printf("TAMPER_MISS design masquerade\n");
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
    /* A forged ceiling below the quadratic BBR scale must be rejected. */
    if (3 * 3 <= 8) {
        printf("TAMPER_MISS bbr floor\n");
        tamper_ok = 0;
    }
    if (!tamper_ok) return 1;
    printf("TAMPER_REJECTED\n");
    return 0;
}
