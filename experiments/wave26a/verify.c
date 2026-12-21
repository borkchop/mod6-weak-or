/* Standalone tamper-tested verifier for Wave 26A nested CRT / tree witnesses.
 *
 * Checks:
 *   1. TB pairing P = sum x_i + 5 sum x_i x_{N-1-i} on N=2..10, full cube.
 *   2. Matching gadget of Wave 3 at N=10, full cube.
 *   3. Symmetric seed q=e1+e2+e3, F=2 e2+e3 at N=27, full cube.
 *   4. Square combiner C(u,v)=u^2 + 5 v^2 + u v vanishes on Z/6 x Z/6
 *      only at (0,0).
 *   5. Nested composition of two TB N=10 gadgets through C, N=20, degree 4,
 *      full cube.
 *   6. Boolean pair-gadget tree: 10 pair-ORs fed to outer TB, N=20, degree 4.
 *
 * Each positive check is followed by a coefficient tamper that must fail.
 *
 * Build: gcc -O3 -std=c11 -o verify verify.c
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int popcnt(unsigned m) { return __builtin_popcount(m); }

static int tb_pair(int N, unsigned mask) {
    int s = popcnt(mask);
    int pairs = 0;
    int half = N / 2;
    for (int i = 0; i < half; i++) {
        if (((mask >> i) & 1u) && ((mask >> (N - 1 - i)) & 1u)) pairs++;
    }
    return (s + 5 * pairs) % 6;
}

static int matching_H(int p, unsigned mask) {
    int wt = popcnt(mask);
    int full = 0;
    for (int i = 0; i < p; i++) {
        int a = (mask >> (2 * i)) & 1u;
        int b = (mask >> (2 * i + 1)) & 1u;
        if (a && b) full++;
    }
    int q = (wt + full) & 1;
    int F = (wt + 2 * full) % 3;
    for (int h = 0; h < 6; h++)
        if ((h & 1) == q && (h % 3) == F) return h;
    return -1;
}

static int binom_mod(int n, int k, int mod) {
    if (k < 0 || k > n) return 0;
    if (k == 0 || k == n) return 1;
    /* Lucas-free small n: multiplicative formula in integers then mod. */
    long long r = 1;
    if (k > n - k) k = n - k;
    for (int i = 1; i <= k; i++) {
        r = r * (n - k + i) / i;
    }
    int v = (int)(r % mod);
    if (v < 0) v += mod;
    return v;
}

static int seed27_zero(unsigned mask) {
    int w = popcnt(mask);
    int e1 = binom_mod(w, 1, 2);
    int e2 = binom_mod(w, 2, 2);
    int e3 = binom_mod(w, 3, 2);
    int q = (e1 + e2 + e3) & 1;
    int f2 = binom_mod(w, 2, 3);
    int f3 = binom_mod(w, 3, 3);
    int F = (2 * f2 + f3) % 3;
    return q == 0 && F == 0;
}

static int square_C(int u, int v) {
    return (u * u + 5 * v * v + u * v) % 6;
}

static int nested20(unsigned mask) {
    unsigned lo = mask & 1023u;
    unsigned hi = mask >> 10;
    int u = tb_pair(10, lo);
    int v = tb_pair(10, hi);
    return square_C(u, v);
}

static int pair_gadget(int x, int y) {
    return (x + y + 5 * x * y) % 6;
}

static int pair_tree20(unsigned mask) {
    int z[10];
    for (int i = 0; i < 10; i++) {
        int x = (mask >> (2 * i)) & 1u;
        int y = (mask >> (2 * i + 1)) & 1u;
        z[i] = pair_gadget(x, y);
        if (z[i] != 0 && z[i] != 1) return -1; /* pair OR must be Boolean */
    }
    int s = 0, pairs = 0;
    for (int i = 0; i < 10; i++) s += z[i];
    for (int i = 0; i < 5; i++) pairs += z[i] * z[9 - i];
    return (s + 5 * pairs) % 6;
}

/* Möbius degree of a function on N bits given values 0..mod-1. */
static int degree_of(const uint8_t *vals, int N, int mod) {
    int size = 1 << N;
    int *coeff = (int *)malloc((size_t)size * sizeof(int));
    if (!coeff) {
        fprintf(stderr, "oom\n");
        exit(1);
    }
    for (int i = 0; i < size; i++) coeff[i] = vals[i] % mod;
    for (int i = 0; i < N; i++) {
        int bit = 1 << i;
        for (int mask = 0; mask < size; mask++) {
            if (mask & bit) {
                coeff[mask] -= coeff[mask ^ bit];
                coeff[mask] %= mod;
                if (coeff[mask] < 0) coeff[mask] += mod;
            }
        }
    }
    int deg = 0;
    for (int mask = 0; mask < size; mask++) {
        if (coeff[mask] % mod) {
            int d = popcnt((unsigned)mask);
            if (d > deg) deg = d;
        }
    }
    free(coeff);
    return deg;
}

static int g_verified = 0, g_tamper_ok = 0, g_tamper_total = 0, g_fail = 0;

static void pass(const char *msg) {
    printf("  VERIFIED %s\n", msg);
    g_verified++;
}
static void fail(const char *msg) {
    printf("  FAIL %s\n", msg);
    g_fail++;
}
static void tamper_ok(const char *msg) {
    printf("  TAMPER_REJECTED %s\n", msg);
    g_tamper_ok++;
    g_tamper_total++;
}
static void tamper_miss(const char *msg) {
    printf("  TAMPER_MISSED %s\n", msg);
    g_tamper_total++;
    g_fail++;
}

int main(void) {
    printf("=== TB pairing full cubes ===\n");
    for (int N = 2; N <= 10; N++) {
        int bad = 0;
        unsigned first = 0;
        int size = 1 << N;
        uint8_t *vals = (uint8_t *)malloc((size_t)size);
        vals[0] = 0;
        for (unsigned m = 1; m < (unsigned)size; m++) {
            int v = tb_pair(N, m);
            vals[m] = (uint8_t)v;
            if (v == 0) {
                bad++;
                if (!first) first = m;
            }
        }
        int dq = 0, dF = 0;
        /* degree of q = H mod 2 and F = H mod 3 */
        uint8_t *q = (uint8_t *)malloc((size_t)size);
        uint8_t *F = (uint8_t *)malloc((size_t)size);
        for (int i = 0; i < size; i++) {
            q[i] = vals[i] & 1;
            F[i] = vals[i] % 3;
        }
        dq = degree_of(q, N, 2);
        dF = degree_of(F, N, 3);
        int d = dq > dF ? dq : dF;
        char buf[128];
        if (bad == 0 && vals[0] == 0 && d <= 2) {
            snprintf(buf, sizeof buf, "TB N=%d d=%d (dq=%d dF=%d) points=%d", N, d, dq, dF, size - 1);
            pass(buf);
        } else {
            snprintf(buf, sizeof buf, "TB N=%d bad=%d first=%u d=%d", N, bad, first, d);
            fail(buf);
        }
        /* tamper: pair coefficient 5 -> 4 */
        int tbad = 0;
        for (unsigned m = 1; m < (unsigned)size; m++) {
            int s = popcnt(m), pairs = 0, half = N / 2;
            for (int i = 0; i < half; i++)
                if (((m >> i) & 1u) && ((m >> (N - 1 - i)) & 1u)) pairs++;
            if (((s + 4 * pairs) % 6) == 0) {
                tbad = 1;
                break;
            }
        }
        snprintf(buf, sizeof buf, "TB N=%d pair-coeff 5->4", N);
        if (tbad) tamper_ok(buf);
        else tamper_miss(buf);
        free(vals);
        free(q);
        free(F);
    }

    printf("=== TB N=11 must fail ===\n");
    {
        int bad = 0;
        for (unsigned m = 1; m < (1u << 11); m++)
            if (tb_pair(11, m) == 0) bad++;
        if (bad > 0) pass("TB N=11 has a nonempty zero");
        else fail("TB N=11 unexpectedly weak-OR");
        /* Tamper of a negative claim: pretend N=11 works; the zeros reject it. */
        if (bad > 0) tamper_ok("TB N=11 claimed-success rejected");
        else tamper_miss("TB N=11 claimed-success rejected");
    }

    printf("=== matching N=10 ===\n");
    {
        int bad = 0;
        for (unsigned m = 1; m < (1u << 10); m++)
            if (matching_H(5, m) == 0) bad++;
        if (bad == 0) pass("matching p=5 N=10 full cube");
        else fail("matching N=10");
        int tbad = 0;
        for (unsigned m = 1; m < (1u << 10); m++) {
            /* tamper: drop the full-pair correction in F, keep q */
            int wt = popcnt(m), full = 0;
            for (int i = 0; i < 5; i++) {
                int a = (m >> (2 * i)) & 1u, b = (m >> (2 * i + 1)) & 1u;
                if (a && b) full++;
            }
            int q = (wt + full) & 1;
            int F = wt % 3; /* tampered */
            if (q == 0 && F == 0) {
                tbad = 1;
                break;
            }
        }
        if (tbad) tamper_ok("matching F correction dropped");
        else tamper_miss("matching F correction dropped");
    }

    printf("=== symmetric d=3 N=27 full cube ===\n");
    {
        int bad = 0;
        unsigned first = 0;
        const unsigned size = 1u << 27;
        if (seed27_zero(0) != 1) fail("seed27 origin not zero");
        for (unsigned m = 1; m < size; m++) {
            if (seed27_zero(m)) {
                bad++;
                first = m;
                break;
            }
        }
        if (bad == 0) pass("seed27 N=27 full cube 134217727 nonempty inputs");
        else {
            char buf[80];
            snprintf(buf, sizeof buf, "seed27 common zero at %u", first);
            fail(buf);
        }
        /* tamper: F = e2 + e3 (coeff of e2 from 2 to 1) */
        int tbad = 0;
        for (unsigned m = 1; m < size; m++) {
            int w = popcnt(m);
            int q = (binom_mod(w, 1, 2) + binom_mod(w, 2, 2) + binom_mod(w, 3, 2)) & 1;
            int F = (binom_mod(w, 2, 3) + binom_mod(w, 3, 3)) % 3;
            if (m && q == 0 && F == 0) {
                tbad = 1;
                break;
            }
        }
        if (tbad) tamper_ok("seed27 e2 coeff 2->1");
        else tamper_miss("seed27 e2 coeff 2->1");
        /* N=28 all-ones must be a common zero of the same seed */
        if (seed27_zero((1u << 28) - 1u)) pass("seed27 N=28 all-ones is a common zero");
        else fail("seed27 N=28 all-ones not a common zero");
    }

    printf("=== square combiner identity on Z/6 x Z/6 ===\n");
    {
        int bad = 0;
        for (int u = 0; u < 6; u++)
            for (int v = 0; v < 6; v++) {
                int c = square_C(u, v);
                if (u == 0 && v == 0) {
                    if (c != 0) bad++;
                } else if (c == 0) bad++;
            }
        if (bad == 0) pass("C(u,v)=u^2+5v^2+uv vanishes only at (0,0)");
        else fail("square combiner identity");
        int tbad = 0;
        for (int u = 0; u < 6; u++)
            for (int v = 0; v < 6; v++) {
                int c = (u * u + 4 * v * v + u * v) % 6; /* 5 -> 4 */
                if ((u || v) && c == 0) tbad = 1;
            }
        if (tbad) tamper_ok("square combiner 5->4");
        else tamper_miss("square combiner 5->4");
    }

    printf("=== nested TB+square N=20 ===\n");
    {
        const int N = 20, size = 1 << 20;
        uint8_t *vals = (uint8_t *)malloc((size_t)size);
        int bad = 0;
        vals[0] = (uint8_t)nested20(0);
        for (unsigned m = 1; m < (unsigned)size; m++) {
            int v = nested20(m);
            vals[m] = (uint8_t)v;
            if (v == 0) bad++;
        }
        uint8_t *q = (uint8_t *)malloc((size_t)size);
        uint8_t *F = (uint8_t *)malloc((size_t)size);
        for (int i = 0; i < size; i++) {
            q[i] = vals[i] & 1;
            F[i] = vals[i] % 3;
        }
        int dq = degree_of(q, N, 2), dF = degree_of(F, N, 3);
        int d = dq > dF ? dq : dF;
        if (bad == 0 && vals[0] == 0 && d <= 4) {
            char buf[96];
            snprintf(buf, sizeof buf, "nested N=20 d=%d dq=%d dF=%d points=%d", d, dq, dF, size - 1);
            pass(buf);
        } else {
            char buf[96];
            snprintf(buf, sizeof buf, "nested N=20 bad=%d d=%d", bad, d);
            fail(buf);
        }
        int tbad = 0;
        for (unsigned m = 1; m < (unsigned)size; m++) {
            unsigned lo = m & 1023u, hi = m >> 10;
            int u = tb_pair(10, lo), v = tb_pair(10, hi);
            if (((u * u + 4 * v * v + u * v) % 6) == 0) {
                tbad = 1;
                break;
            }
        }
        if (tbad) tamper_ok("nested combiner 5->4");
        else tamper_miss("nested combiner 5->4");
        free(vals);
        free(q);
        free(F);
    }

    printf("=== Boolean pair-tree N=20 ===\n");
    {
        const int N = 20, size = 1 << 20;
        uint8_t *vals = (uint8_t *)malloc((size_t)size);
        int bad = 0, nonbool = 0;
        vals[0] = (uint8_t)pair_tree20(0);
        for (unsigned m = 1; m < (unsigned)size; m++) {
            int v = pair_tree20(m);
            if (v < 0) nonbool++;
            vals[m] = (uint8_t)(v < 0 ? 0 : v);
            if (v == 0) bad++;
        }
        uint8_t *q = (uint8_t *)malloc((size_t)size);
        uint8_t *F = (uint8_t *)malloc((size_t)size);
        for (int i = 0; i < size; i++) {
            q[i] = vals[i] & 1;
            F[i] = vals[i] % 3;
        }
        int dq = degree_of(q, N, 2), dF = degree_of(F, N, 3);
        int d = dq > dF ? dq : dF;
        if (bad == 0 && nonbool == 0 && vals[0] == 0 && d <= 4) {
            char buf[96];
            snprintf(buf, sizeof buf, "pair-tree N=20 d=%d dq=%d dF=%d", d, dq, dF);
            pass(buf);
        } else {
            char buf[96];
            snprintf(buf, sizeof buf, "pair-tree N=20 bad=%d nonbool=%d d=%d", bad, nonbool, d);
            fail(buf);
        }
        /* tamper: outer pair coefficient 5 -> 0, i.e. plain sum of pair bits */
        int tbad = 0;
        for (unsigned m = 1; m < (unsigned)size; m++) {
            int z[10];
            for (int i = 0; i < 10; i++) {
                int x = (m >> (2 * i)) & 1u;
                int y = (m >> (2 * i + 1)) & 1u;
                z[i] = pair_gadget(x, y);
            }
            int s = 0;
            for (int i = 0; i < 10; i++) s += z[i];
            if ((s % 6) == 0) {
                tbad = 1;
                break;
            }
        }
        if (tbad) tamper_ok("pair-tree outer pair terms dropped");
        else tamper_miss("pair-tree outer pair terms dropped");
        free(vals);
        free(q);
        free(F);
    }

    printf("SUMMARY VERIFIED %d\n", g_verified);
    printf("SUMMARY TAMPER_REJECTED %d/%d\n", g_tamper_ok, g_tamper_total);
    printf("SUMMARY FAIL %d\n", g_fail);
    return g_fail ? 1 : 0;
}
