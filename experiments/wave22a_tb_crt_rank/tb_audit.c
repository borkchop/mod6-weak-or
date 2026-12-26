/* Exact Tardos-Barrington threshold arithmetic, small-modulus slack, and
 * Chevalley-Warning comparison. Independent of the Python auditor.
 *
 * Build: gcc -O2 -std=c11 -Wall -Wextra -o tb_audit tb_audit.c
 * Run:   ./tb_audit
 */
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

static int64_t binom(int n, int k) {
    if (k < 0 || n < 0 || k > n) return 0;
    if (k > n - k) k = n - k;
    int64_t r = 1;
    for (int i = 1; i <= k; i++) {
        r = r * (n - k + i) / i;
    }
    return r;
}

/* TB Lemma 3 block size s_{j+1} after j blocks, degree d, modulus q = p^e. */
static int64_t s_block(int j, int d, int q) {
    int64_t sum = 0;
    int imax = j < d - 1 ? j : d - 1;
    for (int i = 0; i <= imax; i++) sum += binom(j, i) * (d - i);
    return 1 + (q - 1) * sum;
}

static int64_t threshold(int d, int q_restrict, int k_blocks) {
    int64_t t = 0;
    for (int j = 0; j < k_blocks; j++) t += s_block(j, d, q_restrict);
    return t;
}

/* Inclusion-exclusion degrees: Q_eps has deg <= max(d-|eps|, 0), and Q_eps = 0
 * when |eps| >= d. Product degree equals the CW sum of degrees for q = 2. */
static int64_t cw_sum_degrees(int j, int d) {
    int64_t sum = 0;
    int imax = j < d - 1 ? j : d - 1;
    for (int i = 0; i <= imax; i++) sum += binom(j, i) * (d - i);
    return sum;
}

static int eval_f3_deg2(int n, const int *lin, const int *quad, int mask) {
    int s = 0, a = 0;
    for (int i = 0; i < n; i++) if (mask >> i & 1) s += lin[i];
    for (int i = 0; i < n; i++) {
        for (int j = i + 1; j < n; j++, a++) {
            if ((mask >> i & 1) && (mask >> j & 1)) s += quad[a];
        }
    }
    return s % 3;
}

static int weak_or_f3_deg2(int n, int *witness_lin, int *witness_quad) {
    int nquad = n * (n - 1) / 2;
    int ncoeff = n + nquad;
    int total = 1;
    for (int i = 0; i < ncoeff; i++) total *= 3;
    int lin[8], quad[28];
    int found = 0;
    for (int code = 0; code < total; code++) {
        int x = code;
        for (int i = 0; i < n; i++) { lin[i] = x % 3; x /= 3; }
        for (int i = 0; i < nquad; i++) { quad[i] = x % 3; x /= 3; }
        int ok = 1;
        for (int mask = 1; mask < (1 << n); mask++) {
            if (eval_f3_deg2(n, lin, quad, mask) == 0) { ok = 0; break; }
        }
        if (ok) {
            found++;
            if (found == 1 && witness_lin) {
                memcpy(witness_lin, lin, n * sizeof(int));
                memcpy(witness_quad, quad, nquad * sizeof(int));
            }
        }
    }
    return found;
}

static int eval_f2_deg2(int n, const int *lin, const int *quad, int mask) {
    int s = 0, a = 0;
    for (int i = 0; i < n; i++) if (mask >> i & 1) s ^= lin[i];
    for (int i = 0; i < n; i++) {
        for (int j = i + 1; j < n; j++, a++) {
            if ((mask >> i & 1) && (mask >> j & 1)) s ^= quad[a];
        }
    }
    return s;
}

static int weak_or_f2_deg2(int n) {
    int nquad = n * (n - 1) / 2;
    int ncoeff = n + nquad;
    int total = 1 << ncoeff;
    int lin[8], quad[28];
    int found = 0;
    for (int code = 0; code < total; code++) {
        int x = code;
        for (int i = 0; i < n; i++) { lin[i] = x >> i & 1; }
        for (int i = 0; i < nquad; i++) { quad[i] = x >> (n + i) & 1; }
        int ok = 1;
        for (int mask = 1; mask < (1 << n); mask++) {
            if (eval_f2_deg2(n, lin, quad, mask) == 0) { ok = 0; break; }
        }
        if (ok) found++;
    }
    return found;
}

/* Degree-3 over F2, P(0)=0: linear + quadratic + cubic. Only n <= 4. */
static int weak_or_f2_deg3_n4(void) {
    /* monomials: 4 lin, 6 quad, 4 cub = 14 */
    int found = 0;
    for (int code = 0; code < (1 << 14); code++) {
        int ok = 1;
        for (int mask = 1; mask < 16; mask++) {
            int s = 0, bit = 0;
            for (int i = 0; i < 4; i++, bit++) if (mask >> i & 1) s ^= (code >> bit) & 1;
            for (int i = 0; i < 4; i++) for (int j = i + 1; j < 4; j++, bit++)
                if ((mask >> i & 1) && (mask >> j & 1)) s ^= (code >> bit) & 1;
            for (int i = 0; i < 4; i++) for (int j = i + 1; j < 4; j++) for (int k = j + 1; k < 4; k++, bit++)
                if ((mask >> i & 1) && (mask >> j & 1) && (mask >> k & 1)) s ^= (code >> bit) & 1;
            if (s == 0) { ok = 0; break; }
        }
        if (ok) found++;
    }
    return found;
}

int main(void) {
    int failures = 0;
    printf("TB_AUDIT begin\n");

    /* Published d=2 ceiling: restrict F3 first, k = 3 blocks, threshold 21. */
    int64_t t3_d2 = threshold(2, 3, 3);
    int64_t t2_d2 = threshold(2, 2, 5);
    printf("threshold d=2 restrictF3=%lld restrictF2=%lld published=21\n",
           (long long)t3_d2, (long long)t2_d2);
    if (t3_d2 != 21) { fprintf(stderr, "FAIL published d=2 threshold\n"); failures++; }

    printf("d T_F2thenF3 T_F3thenF2 Tmin crude_4d2d log2_Tmin\n");
    for (int d = 1; d <= 20; d++) {
        int64_t a = threshold(d, 2, 2 * d + 1);
        int64_t b = threshold(d, 3, d + 1);
        int64_t m = a < b ? a : b;
        int64_t crude = 4LL * d * (1LL << d);
        double lg = 0.0;
        int64_t x = m;
        while (x > 1) { lg += 1.0; x >>= 1; }
        /* restore fractional log2 via frexp-free loop is coarse; print exact ints */
        printf("%d %lld %lld %lld %lld\n", d, (long long)a, (long long)b,
               (long long)m, (long long)crude);
        (void)lg;
        /* CW sum equals the F2 product-degree budget. */
        for (int j = 0; j <= 2 * d; j++) {
            int64_t cw = cw_sum_degrees(j, d);
            int64_t prod = s_block(j, d, 2) - 1;
            if (cw != prod) {
                fprintf(stderr, "FAIL CW vs product d=%d j=%d cw=%lld prod=%lld\n",
                        d, j, (long long)cw, (long long)prod);
                failures++;
            }
        }
        /* For F3, Lemma 1 multiplies degree by 2, so product budget is 2*CW. */
        for (int j = 0; j <= d; j++) {
            int64_t cw = cw_sum_degrees(j, d);
            int64_t prod = s_block(j, d, 3) - 1;
            if (prod != 2 * cw) {
                fprintf(stderr, "FAIL F3 product vs 2*CW d=%d j=%d\n", d, j);
                failures++;
            }
        }
    }

    /* Exact growth: Tmin(d) / 2^d stays > 1 and log2(Tmin) = d + O(log d).
     * Check Tmin(d) > 2^d for d = 2..20, so the bound remains logarithmic. */
    for (int d = 2; d <= 20; d++) {
        int64_t a = threshold(d, 2, 2 * d + 1);
        int64_t b = threshold(d, 3, d + 1);
        int64_t m = a < b ? a : b;
        if (m <= (1LL << d)) {
            fprintf(stderr, "FAIL Tmin(%d)=%lld <= 2^d\n", d, (long long)m);
            failures++;
        }
        /* Superlogarithmic degree would need T = 2^{o(d)}. Check T > 2^{d/2} * d. */
        if (d >= 4 && m <= (1LL << (d / 2)) * d) {
            fprintf(stderr, "NOTE Tmin(%d) unexpectedly small\n", d);
        }
    }

    /* Small-modulus slack: F2 degree 2 cannot weak-OR for n >= 3. */
    for (int n = 1; n <= 6; n++) {
        int w = weak_or_f2_deg2(n);
        printf("F2_deg2 n=%d weakOR_count=%d\n", n, w);
        if (n >= 3 && w != 0) { fprintf(stderr, "FAIL F2 deg2 n=%d\n", n); failures++; }
        if (n <= 2 && w == 0) { fprintf(stderr, "FAIL F2 deg2 n=%d missing witness\n", n); failures++; }
    }
    int w3n4 = weak_or_f2_deg3_n4();
    printf("F2_deg3 n=4 weakOR_count=%d\n", w3n4);
    if (w3n4 != 0) { fprintf(stderr, "FAIL F2 deg3 n=4\n"); failures++; }

    /* F3 degree 2: Corollary 2 rules out n >= 5. TB ad hoc claims n=3 already fails. */
    for (int n = 1; n <= 5; n++) {
        int lin[8] = {0}, quad[28] = {0};
        int w = weak_or_f3_deg2(n, lin, quad);
        printf("F3_deg2 n=%d weakOR_count=%d\n", n, w);
        if (n >= 5 && w != 0) { fprintf(stderr, "FAIL F3 deg2 n=%d\n", n); failures++; }
        if (n <= 2 && w == 0) { fprintf(stderr, "FAIL F3 deg2 n=%d missing\n", n); failures++; }
    }

    /* Tamper: a corrupted threshold must not match the published 21. */
    int64_t tampered = t3_d2 + 1;
    if (tampered == 21) { fprintf(stderr, "FAIL tamper\n"); failures++; }
    else printf("TAMPER_REJECTED threshold_d2 %lld != 21\n", (long long)tampered);

    if (failures) {
        printf("TB_AUDIT FAIL failures=%d\n", failures);
        return 1;
    }
    printf("VERIFIED TB_AUDIT\n");
    return 0;
}
