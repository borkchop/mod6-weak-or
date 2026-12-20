/* Upper bound for weight ≡ 2 (mod 4) derivatives: product of even-cube
 * origin separators on A=supp(a) and B=[N]\A.
 *
 * A symmetric even-cube separator of degree floor(m/2) is recovered by
 * solving P(w)=sum_{k<=t} c_k C(w,k) over F3.
 *
 * Build: gcc -O3 -std=c11 -o even_product_sep even_product_sep.c
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int C2[64][64];
static int C3[64][64];
static int mod3(int x) { x %= 3; return x < 0 ? x + 3 : x; }

static void init_choose(void) {
    for (int n = 0; n < 64; n++) {
        C2[n][0] = C3[n][0] = 1;
        for (int k = 1; k <= n; k++) {
            C2[n][k] = C2[n - 1][k - 1] + C2[n - 1][k];
            C3[n][k] = mod3(C3[n - 1][k - 1] + C3[n - 1][k]);
        }
    }
}

static int even_sep_coeffs(int m, int *c) {
    int t = m / 2;
    int vars = t + 1;
    int rows_n = m / 2 + 1;
    int *M = calloc((size_t)rows_n * (vars + 1), sizeof(int));
    int r = 0;
    for (int w = 0; w <= m; w += 2) {
        for (int k = 0; k < vars; k++) M[r * (vars + 1) + k] = C3[w][k];
        M[r * (vars + 1) + vars] = (w == 0) ? 1 : 0;
        r++;
    }
    int rank = 0;
    int piv[64];
    for (int i = 0; i < vars; i++) piv[i] = -1;
    for (int col = 0; col < vars; col++) {
        int p = -1;
        for (int i = rank; i < r; i++)
            if (M[i * (vars + 1) + col] % 3) { p = i; break; }
        if (p < 0) continue;
        if (p != rank)
            for (int j = 0; j <= vars; j++) {
                int tmp = M[p * (vars + 1) + j];
                M[p * (vars + 1) + j] = M[rank * (vars + 1) + j];
                M[rank * (vars + 1) + j] = tmp;
            }
        if (M[rank * (vars + 1) + col] == 2)
            for (int j = 0; j <= vars; j++)
                M[rank * (vars + 1) + j] = mod3(2 * M[rank * (vars + 1) + j]);
        for (int i = 0; i < r; i++) {
            if (i == rank) continue;
            int f = M[i * (vars + 1) + col];
            if (!f) continue;
            for (int j = 0; j <= vars; j++)
                M[i * (vars + 1) + j] =
                    mod3(M[i * (vars + 1) + j] - f * M[rank * (vars + 1) + j]);
        }
        piv[col] = rank++;
    }
    for (int i = 0; i < r; i++) {
        int nz = 0;
        for (int j = 0; j < vars; j++) if (M[i * (vars + 1) + j]) nz = 1;
        if (!nz && M[i * (vars + 1) + vars]) { free(M); return 0; }
    }
    for (int k = 0; k < vars; k++) c[k] = 0;
    for (int col = vars - 1; col >= 0; col--) {
        if (piv[col] < 0) continue;
        int s = M[piv[col] * (vars + 1) + vars];
        for (int j = col + 1; j < vars; j++)
            s = mod3(s - M[piv[col] * (vars + 1) + j] * c[j]);
        c[col] = s;
    }
    free(M);
    return 1;
}

static int eval_even(const int *c, int t, int w) {
    int s = 0;
    for (int k = 0; k <= t; k++) s = mod3(s + c[k] * C3[w][k]);
    return s;
}

int main(int argc, char **argv) {
    if (argc < 3) {
        fprintf(stderr, "usage: even_product_sep N wa\n");
        return 1;
    }
    init_choose();
    int N = atoi(argv[1]), wa = atoi(argv[2]);
    if (wa % 4 != 2 || wa < 2 || wa > N) {
        fprintf(stderr, "wa must be 2 mod 4\n");
        return 1;
    }
    int nb = N - wa;
    int tA = wa / 2, tB = nb / 2;
    int cA[32] = {0}, cB[32] = {0};
    if (!even_sep_coeffs(wa, cA) || !even_sep_coeffs(nb, cB)) {
        fprintf(stderr, "no even-cube separator\n");
        return 1;
    }
    /* Verify even-cube separators. */
    if (eval_even(cA, tA, 0) != 1 || eval_even(cB, tB, 0) != 1) {
        fprintf(stderr, "even separator origin fail\n");
        return 1;
    }
    for (int w = 2; w <= wa; w += 2)
        if (eval_even(cA, tA, w) != 0) {
            fprintf(stderr, "even A fail w=%d\n", w);
            return 1;
        }
    for (int w = 2; w <= nb; w += 2)
        if (eval_even(cB, tB, w) != 0) {
            fprintf(stderr, "even B fail w=%d\n", w);
            return 1;
        }

    /* Product separator on even-even zeros: P = P_A(wt_A) P_B(wt_B). */
    int origin = mod3(eval_even(cA, tA, 0) * eval_even(cB, tB, 0));
    long zeros = 0, viol = 0;
    for (int i = 0; i <= wa; i++) {
        if (i & 1) continue;
        for (int j = 0; j <= nb; j++) {
            if (j & 1) continue;
            zeros += (long)C2[wa][i] * (long)C2[nb][j];
            int val = mod3(eval_even(cA, tA, i) * eval_even(cB, tB, j));
            if (i == 0 && j == 0) continue;
            if (val) viol += (long)C2[wa][i] * (long)C2[nb][j];
        }
    }
    int deg = tA + tB;
    printf("PRODUCT N=%d wa=%d zeros=%ld origin=%d viol=%ld deg=%d tA=%d tB=%d\n",
           N, wa, zeros, origin, viol, deg, tA, tB);
    return (origin == 0 || viol) ? 1 : 0;
}
