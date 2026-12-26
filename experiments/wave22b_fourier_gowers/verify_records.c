/* Standalone C checker for the Wave 22B record pairs and TB envelope.
 *
 * Checks:
 *   - e1+e4 vanishes on weight w iff bit0(w) == bit2(w)
 *   - e1+e4+e5 vanishes on weight w iff w ≡ 0 or 2 (mod 8)
 *   - F(w) = 0 iff w ≡ 0 (mod 3) meets those zero weights only at 0
 *     for N<=14 and N<=17 respectively, and fails at N=15 and N=18
 *   - Tardos-Barrington mod-6 envelope n_max(d)
 *
 * Compile: gcc -O2 -std=c11 -o verify_records verify_records.c
 * Usage:   ./verify_records
 *          ./verify_records --tamper
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int binom_mod2(int w, int k) { return ((w & k) == k) ? 1 : 0; }

static int q_e1e4(int w) { return binom_mod2(w, 1) ^ binom_mod2(w, 4); }
static int q_e1e4e5(int w) { return binom_mod2(w, 1) ^ binom_mod2(w, 4) ^ binom_mod2(w, 5); }

static long long binom_ll(int n, int k) {
    if (k < 0 || k > n) return 0;
    if (k > n - k) k = n - k;
    long long r = 1;
    for (int i = 1; i <= k; i++) r = r * (n - k + i) / i;
    return r;
}

static int tb_nmax(int d) {
    int k = d + 1;
    long long s = 0;
    for (int i = 1; i <= d; i++) s += (long long)(d + 1 - i) * binom_ll(k, i);
    return (int)(k + 2 * s - 1);
}

static int fail(const char *msg) {
    fprintf(stderr, "CHECK_FAILED %s\n", msg);
    return 1;
}

int main(int argc, char **argv) {
    int tamper = (argc > 1 && strcmp(argv[1], "--tamper") == 0);

    for (int w = 0; w <= 30; w++) {
        int rule4 = ((w & 1) == ((w >> 2) & 1)) ? 0 : 1;
        if (q_e1e4(w) != rule4) return fail("e1e4 weight rule");
        int rule5 = (((w & 1) == 0) && ((w & 4) == 0)) ? 0 : 1;
        if (q_e1e4e5(w) != rule5) return fail("e1e4e5 weight rule");
    }

    for (int N = 1; N <= 30; N++) {
        int bad4 = 0, bad5 = 0;
        for (int w = 1; w <= N; w++) {
            if (q_e1e4(w) == 0 && (w % 3) == 0) bad4++;
            if (q_e1e4e5(w) == 0 && (w % 3) == 0) bad5++;
        }
        int expect4 = (N <= 14) ? 0 : 1;
        int expect5 = (N <= 17) ? 0 : 1;
        if (tamper && N == 14) expect4 = 1; /* injected false claim */
        if ((bad4 == 0) != (expect4 == 0)) return fail("e1e4 window");
        if ((bad5 == 0) != (expect5 == 0)) return fail("e1e4e5 window");
    }

    /* First failures are exactly weights 15 and 18. */
    if (!(q_e1e4(15) == 0 && 15 % 3 == 0)) return fail("weight 15");
    if (!(q_e1e4e5(18) == 0 && 18 % 3 == 0)) return fail("weight 18");

    if (tb_nmax(1) != 5) return fail("TB d=1");
    if (tb_nmax(2) != 20) return fail("TB d=2");
    if (tb_nmax(3) != 59) return fail("TB d=3");
    if (tb_nmax(4) != 154) return fail("TB d=4");
    if (tb_nmax(5) != 377) return fail("TB d=5");
    if (tamper) return fail("tamper path must not verify");

    printf("VERIFIED\n");
    if (argc > 1 && strcmp(argv[1], "--self-test") == 0) {
        int bad4 = 0;
        for (int w = 1; w <= 14; w++)
            if (q_e1e4(w) == 0 && (w % 3) == 0) bad4++;
        /* Tamper: claim that N=14 is not weak-OR. The true count is bad4==0,
         * so the tampered expectation must be rejected. */
        int tampered_expect_failure = 1;
        if ((bad4 == 0) == (tampered_expect_failure == 0))
            return fail("self-test tamper was accepted");
        printf("TAMPER_REJECTED\n");
    }
    return 0;
}
