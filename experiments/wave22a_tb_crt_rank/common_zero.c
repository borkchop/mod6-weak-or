/* Finite slack search for the Tardos-Barrington recursive common-zero step.
 *
 * For degree d=2 over F2, the first block size from Lemma 3 is s1=3.
 * After one block, the next size is s2=4, matching the Chevalley-Warning
 * budget deg Q0 + deg Q1 <= 2+1 = 3, so |S|>=4. This program asks whether
 * |S|=3 already forces a common zero for every degree-2 polynomial, i.e.
 * whether the CW budget is loose on this structured family.
 *
 * Build: gcc -O2 -std=c11 -Wall -Wextra -o common_zero common_zero.c
 */
#include <stdio.h>
#include <stdint.h>

static int eval_f2_deg2(int n, const uint32_t *coeff, int ncoeff_lin_quad_layout, int mask) {
    (void)ncoeff_lin_quad_layout;
    int s = 0, bit = 0;
    for (int i = 0; i < n; i++, bit++) if (mask >> i & 1) s ^= (coeff[0] >> bit) & 1;
    for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++, bit++)
        if ((mask >> i & 1) && (mask >> j & 1)) s ^= (coeff[0] >> bit) & 1;
    return s;
}

/* Enumerate degree-<=2 F2 polynomials on n<=6 variables, P(0)=0.
 * Count how often there is NO nonzero zero. */
static int count_no_nonzero_zero(int n) {
    int ncoeff = n + n * (n - 1) / 2;
    int total = 1 << ncoeff;
    int bad = 0;
    uint32_t coeff[1];
    for (int code = 0; code < total; code++) {
        coeff[0] = (uint32_t)code;
        int has = 0;
        for (int mask = 1; mask < (1 << n); mask++) {
            if (eval_f2_deg2(n, coeff, ncoeff, mask) == 0) { has = 1; break; }
        }
        if (!has) bad++;
    }
    return bad;
}

/* After identifying a first block of 3 bits to a single super-variable? 
 * Direct recursive check for d=2, j=1, |S|=3:
 * Variables: S1 = bits 0,1,2 (block of size 3), S = bits 3,4,5.
 * For every degree-<=2 polynomial on 6 bits with P(0)=0, check whether
 * there is a nonempty subset T of S such that P(T)=0 and P(S1+T)=0,
 * whenever P(S1)=0. If P(S1)!=0 the first block would not have been chosen.
 *
 * TB guarantees this for |S|>=4. We test |S|=3. */
static int recursive_fail_count_s3(void) {
    int n = 6;
    int ncoeff = n + n * (n - 1) / 2; /* 6+15=21 */
    int total = 1 << ncoeff;
    int checked = 0, failed = 0;
    uint32_t coeff[1];
    int S1 = 0b000111;
    for (int code = 0; code < total; code++) {
        coeff[0] = (uint32_t)code;
        if (eval_f2_deg2(n, coeff, ncoeff, 0) != 0) continue;
        if (eval_f2_deg2(n, coeff, ncoeff, S1) != 0) continue; /* first block not a zero */
        checked++;
        int found = 0;
        for (int t = 1; t < 8; t++) {
            int T = t << 3;
            if (eval_f2_deg2(n, coeff, ncoeff, T) == 0 &&
                eval_f2_deg2(n, coeff, ncoeff, S1 | T) == 0) {
                found = 1;
                break;
            }
        }
        if (!found) failed++;
    }
    printf("recursive_s3 checked=%d failed=%d\n", checked, failed);
    return failed;
}

int main(void) {
    int failures = 0;
    printf("COMMON_ZERO begin\n");
    for (int n = 1; n <= 6; n++) {
        int bad = count_no_nonzero_zero(n);
        printf("F2_deg2 n=%d no_nonzero_zero=%d\n", n, bad);
        if (n >= 3 && bad != 0) failures++;
        if (n <= 2 && bad == 0) failures++;
    }
    int failed = recursive_fail_count_s3();
    /* If failed>0, |S|=3 is NOT always enough, so the CW/TB size 4 is tight
     * on this slice. If failed==0, there is finite slack at this one step. */
    if (failed == 0) {
        printf("SLACK |S|=3 always works for d=2 j=1 F2 on this 6-bit model\n");
    } else {
        printf("TIGHT |S|=3 fails on %d instances; TB/CW size 4 is needed here\n", failed);
    }

    /* Tamper: n=2 must have a weak-OR, so a claim of zero witnesses is false. */
    if (count_no_nonzero_zero(2) == 0) {
        fprintf(stderr, "FAIL tamper baseline\n");
        failures++;
    } else {
        printf("TAMPER_REJECTED false_claim_n2_no_witness\n");
    }

    if (failures) {
        printf("COMMON_ZERO FAIL\n");
        return 1;
    }
    printf("VERIFIED COMMON_ZERO\n");
    return 0;
}
