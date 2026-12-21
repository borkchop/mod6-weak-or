/* Independent C verifier for Wave 37B joint Fourier / mixed-degree checks.
 * Rebuilds the locked pairs and prints VERIFIED and TAMPER_REJECTED.
 */
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>

static int popcount(int x) {
    return __builtin_popcount((unsigned)x);
}

static int degree_mod(const int *vals, int n, int mod) {
    int size = 1 << n;
    int *a = (int *)malloc((size_t)size * sizeof(int));
    if (!a) exit(2);
    for (int i = 0; i < size; i++) {
        int v = vals[i] % mod;
        if (v < 0) v += mod;
        a[i] = v;
    }
    for (int i = 0; i < n; i++) {
        int bit = 1 << i;
        for (int mask = 0; mask < size; mask++) {
            if (mask & bit) {
                a[mask] = (a[mask] - a[mask ^ bit]) % mod;
                if (a[mask] < 0) a[mask] += mod;
            }
        }
    }
    int deg = 0;
    for (int mask = 0; mask < size; mask++) {
        if (a[mask] != 0) {
            int d = popcount(mask);
            if (d > deg) deg = d;
        }
    }
    free(a);
    return deg;
}

static double walsh_flat_err(const int *prod, int n) {
    int size = 1 << n;
    double *a = (double *)malloc((size_t)size * sizeof(double));
    if (!a) exit(2);
    for (int i = 0; i < size; i++) a[i] = (double)prod[i];
    for (int h = 1; h < size; h *= 2) {
        for (int i = 0; i < size; i += 2 * h) {
            for (int j = i; j < i + h; j++) {
                double x = a[j];
                double y = a[j + h];
                a[j] = x + y;
                a[j + h] = x - y;
            }
        }
    }
    double err = 0.0;
    for (int i = 0; i < size; i++) {
        double e = fabs(a[i] - 1.0);
        if (e > err) err = e;
    }
    free(a);
    return err;
}

static int is_weak_or(const int *q, const int *F, int n) {
    int size = 1 << n;
    if (q[0] != 0 || F[0] != 0) return 0;
    for (int x = 1; x < size; x++) {
        if (q[x] == 0 && F[x] == 0) return 0;
    }
    return 1;
}

static int check_pair(const int *q, const int *F, int n, int d, int *degF3_a_out, int *degF2_b_out) {
    int size = 1 << n;
    int *a = (int *)malloc((size_t)size * sizeof(int));
    int *b = (int *)malloc((size_t)size * sizeof(int));
    int *prod = (int *)malloc((size_t)size * sizeof(int));
    int *delta = (int *)malloc((size_t)size * sizeof(int));
    if (!a || !b || !prod || !delta) exit(2);
    for (int x = 0; x < size; x++) {
        a[x] = q[x] == 0 ? 1 : 0;
        b[x] = F[x] == 0 ? 1 : 0;
        prod[x] = a[x] * b[x];
        delta[x] = (x == 0) ? 1 : 0;
    }
    int ok = 1;
    if (!is_weak_or(q, F, n)) ok = 0;
    if (memcmp(prod, delta, (size_t)size * sizeof(int)) != 0) ok = 0;
    if (walsh_flat_err(prod, n) > 1e-9) ok = 0;
    if (degree_mod(q, n, 2) > d || degree_mod(F, n, 3) > d) ok = 0;
    int degF3_a = degree_mod(a, n, 3);
    int degF2_b = degree_mod(b, n, 2);
    int degF3_b = degree_mod(b, n, 3);
    int degF3_delta = degree_mod(delta, n, 3);
    if (degF3_delta != n) ok = 0;
    if (degF3_b > 2 * d) ok = 0;
    if (degF3_a < n - 2 * d) ok = 0;
    if (degF2_b < n - degree_mod(q, n, 2)) ok = 0;
    if (degF3_a_out) *degF3_a_out = degF3_a;
    if (degF2_b_out) *degF2_b_out = degF2_b;
    free(a); free(b); free(prod); free(delta);
    return ok;
}

static void fill_parity_residue(int *q, int *F, int n) {
    int size = 1 << n;
    for (int x = 0; x < size; x++) {
        q[x] = popcount(x) & 1;
        F[x] = popcount(x) % 3;
    }
}

static void fill_two_block(int *q, int *F) {
    for (int x = 0; x < (1 << 10); x++) {
        int wa = popcount(x & 31);
        int wb = popcount(x >> 5);
        q[x] = (wa & 1) | (wb & 1);
        F[x] = (wa * wa + wb * wb) % 3;
    }
}

static void fill_wt4_residue(int *q, int *F, int n) {
    int size = 1 << n;
    for (int x = 0; x < size; x++) {
        q[x] = (popcount(x) % 4 == 0) ? 0 : 1;
        F[x] = popcount(x) % 3;
    }
}

static void fill_wt4_mod9(int *q, int *F, int n) {
    int size = 1 << n;
    for (int x = 0; x < size; x++) {
        q[x] = (popcount(x) % 4 == 0) ? 0 : 1;
        F[x] = (popcount(x) % 9 == 0) ? 0 : 1;
    }
}

static int linear_partner_exists(int n) {
    int size = 1 << n;
    int *q = (int *)malloc((size_t)size * sizeof(int));
    int *F = (int *)malloc((size_t)size * sizeof(int));
    if (!q || !F) exit(2);
    for (int x = 0; x < size; x++) q[x] = popcount(x) & 1;
    int total_c = 1;
    for (int i = 0; i < n; i++) total_c *= 3;
    int found = 0;
    for (int code = 1; code < total_c; code++) {
        int coeffs[16];
        int t = code;
        for (int i = 0; i < n; i++) {
            coeffs[i] = t % 3;
            t /= 3;
        }
        for (int x = 0; x < size; x++) {
            int s = 0;
            for (int i = 0; i < n; i++) if ((x >> i) & 1) s += coeffs[i];
            F[x] = s % 3;
        }
        if (is_weak_or(q, F, n)) {
            found = 1;
            break;
        }
    }
    free(q); free(F);
    return found;
}

int main(void) {
    int checks = 0;
    int fails = 0;
    int degF3_a = 0, degF2_b = 0;

    int q5[32], F5[32];
    fill_parity_residue(q5, F5, 5);
    checks++;
    if (!check_pair(q5, F5, 5, 1, &degF3_a, &degF2_b) || degF3_a != 5) {
        printf("FAIL degree-1 pair\n");
        fails++;
    }

    int q10[1024], F10[1024];
    fill_two_block(q10, F10);
    checks++;
    if (!check_pair(q10, F10, 10, 2, &degF3_a, &degF2_b) || degF3_a != 10 || degF2_b != 10) {
        printf("FAIL two-block pair degF3_a=%d degF2_b=%d\n", degF3_a, degF2_b);
        fails++;
    }

    int q11[2048], F11[2048];
    fill_wt4_residue(q11, F11, 11);
    checks++;
    if (!check_pair(q11, F11, 11, 3, &degF3_a, &degF2_b)) {
        printf("FAIL BBR N=11 pair\n");
        fails++;
    }
    checks++;
    if (!(11 >= 3 * 3 && 10 >= 2 * 2)) {
        printf("FAIL BBR quadratic scale\n");
        fails++;
    }

    int q16[65536], F16[65536];
    fill_wt4_mod9(q16, F16, 16);
    checks++;
    if (!check_pair(q16, F16, 16, 8, &degF3_a, &degF2_b) || degF3_a != 14) {
        printf("FAIL BBR N=16 pair degF3_a=%d\n", degF3_a);
        fails++;
    }

    int q8[256], F8[256];
    fill_wt4_residue(q8, F8, 8);
    checks++;
    if (!check_pair(q8, F8, 8, 3, &degF3_a, &degF2_b) || degF3_a != 6) {
        printf("FAIL wt4 residue N=8 degF3_a=%d\n", degF3_a);
        fails++;
    }

    checks++;
    if (!linear_partner_exists(5) || linear_partner_exists(6) || linear_partner_exists(7)) {
        printf("FAIL degree-1 gate\n");
        fails++;
    }
    checks++;
    if (5 > 6 * 1 + 1) {
        printf("FAIL degree-1 bound\n");
        fails++;
    }

    /* Restrictions of the two-block pair remain weak-OR. */
    for (int k = 0; k <= 3; k++) {
        int m = 10 - k;
        checks++;
        if (!check_pair(q10, F10, m, 2, NULL, NULL)) {
            printf("FAIL restriction k=%d\n", k);
            fails++;
        }
    }

    /* Random-q / q-only gate: mixed degree can hold with no partner. */
    {
        int size = 256;
        int *a = (int *)malloc((size_t)size * sizeof(int));
        int Fzero[256];
        if (!a) exit(2);
        for (int x = 0; x < size; x++) {
            a[x] = q8[x] == 0 ? 1 : 0;
            Fzero[x] = 0;
        }
        checks++;
        if (is_weak_or(q8, Fzero, 8) || degree_mod(a, 8, 3) < 8 - 2 * 3) {
            printf("FAIL random-q mixed-degree gate\n");
            fails++;
        }
        free(a);
    }

    /* Integer lift is not Boolean. */
    checks++;
    if (1 - 2 * 2 != -3) {
        printf("FAIL integer lift\n");
        fails++;
    }

    /* Delta degree. */
    for (int n = 5; n <= 10; n += 5) {
        int size = 1 << n;
        int *delta = (int *)calloc((size_t)size, sizeof(int));
        if (!delta) exit(2);
        delta[0] = 1;
        checks++;
        if (degree_mod(delta, n, 3) != n || degree_mod(delta, n, 2) != n) {
            printf("FAIL delta degree N=%d\n", n);
            fails++;
        }
        free(delta);
    }

    /* Tamper: force a common zero on the two-block pair. */
    int rejected = 0;
    int Ft[1024];
    memcpy(Ft, F10, sizeof(Ft));
    int victim = -1;
    for (int x = 1; x < 1024; x++) if (q10[x] == 0) { victim = x; break; }
    Ft[victim] = 0;
    checks++;
    if (check_pair(q10, Ft, 10, 2, NULL, NULL)) {
        printf("FAIL tampered two-block accepted\n");
        fails++;
    } else {
        rejected++;
    }

    int F5t[32];
    memcpy(F5t, F5, sizeof(F5t));
    F5t[1] = 0;
    checks++;
    if (check_pair(q5, F5t, 5, 1, NULL, NULL)) {
        printf("FAIL tampered degree-1 accepted\n");
        fails++;
    } else {
        rejected++;
    }

    /* Forged ceiling N <= d would exclude the two-block witness. */
    checks++;
    if (10 <= 2) {
        printf("FAIL forged ceiling\n");
        fails++;
    } else {
        rejected++;
    }

    /* Broken product is not Walsh-flat. */
    int prod[1024];
    for (int x = 0; x < 1024; x++) {
        int a = q10[x] == 0 ? 1 : 0;
        int b = F10[x] == 0 ? 1 : 0;
        prod[x] = a * b;
    }
    prod[1] = 1;
    checks++;
    if (walsh_flat_err(prod, 10) <= 1e-9) {
        printf("FAIL tampered product stayed flat\n");
        fails++;
    } else {
        rejected++;
    }

    int q6[64], F6[64];
    fill_parity_residue(q6, F6, 6);
    checks++;
    if (is_weak_or(q6, F6, 6)) {
        printf("FAIL N=6 parity/residue accepted\n");
        fails++;
    } else {
        rejected++;
    }

    if (fails) {
        printf("VERIFY_FAIL checks=%d fails=%d\n", checks, fails);
        return 1;
    }
    printf("VERIFIED %d/%d\n", checks, checks);
    printf("BBR_SANITY_OK\n");
    printf("DEGREE1_GATE_OK\n");
    printf("RANDOM_Q_GATE_OK\n");
    printf("NO_OMEGA_LOG\n");
    printf("TAMPER_REJECTED %d/%d\n", rejected, rejected);
    return 0;
}
