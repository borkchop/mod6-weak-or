/* Exhaustive search for S_A x S_B invariant square-form partners.
 * An invariant degree-<=D polynomial is determined by coefficients
 * c[i][j] of e_i(A) e_j(B) with 1 <= i+j <= D.
 * Compile: gcc -O3 -std=c11 -o twoblock_sq twoblock_sq.c
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int N, A, B, D;
static int Cbin[32][32];
static int ncoeff;
static int ii[64], jj[64];
static int assign[64];
static int val[32][32]; /* b on weight pair, filled per candidate */

static int binom3(int n, int k) {
    if (k < 0 || n < 0 || k > n) return 0;
    return Cbin[n][k];
}

static int eval_pair(int wa, int wb) {
    int s = 0;
    for (int t = 0; t < ncoeff; t++) {
        int c = assign[t];
        if (!c) continue;
        s += c * binom3(wa, ii[t]) * binom3(wb, jj[t]);
    }
    return s % 3;
}

static int family_zero_weight(int w, int fam) {
    if (fam == 0) return (w % 2) == 0;          /* parity */
    return (w % 4) == 0;                         /* e123 */
}

static int check(int fam, int drop_antipode) {
    for (int wa = 0; wa <= A; wa++) {
        for (int wb = 0; wb <= B; wb++) {
            int w = wa + wb;
            if (w == 0) continue;
            if (drop_antipode && wa == A && wb == B) continue;
            if (!family_zero_weight(w, fam)) continue;
            if (eval_pair(wa, wb) == 0) return 0;
        }
    }
    return 1;
}

static int dfs(int k, int fam, int drop) {
    if (k == ncoeff) return check(fam, drop);
    for (int c = 0; c < 3; c++) {
        assign[k] = c;
        if (dfs(k + 1, fam, drop)) return 1;
    }
    return 0;
}

int main(int argc, char **argv) {
    if (argc < 5) {
        fprintf(stderr, "usage: twoblock_sq parity|e123 N A D [drop]\n");
        return 1;
    }
    int fam = strcmp(argv[1], "parity") ? 1 : 0;
    N = atoi(argv[2]); A = atoi(argv[3]); D = atoi(argv[4]);
    B = N - A;
    int drop = argc > 5 ? atoi(argv[5]) : 0;
    for (int n = 0; n <= N; n++) {
        Cbin[n][0] = 1;
        for (int k = 1; k <= n; k++)
            Cbin[n][k] = (Cbin[n - 1][k] + Cbin[n - 1][k - 1]) % 3;
    }
    ncoeff = 0;
    for (int d = 1; d <= D; d++)
        for (int i = 0; i <= d; i++) {
            int j = d - i;
            if (i <= A && j <= B) {
                ii[ncoeff] = i; jj[ncoeff] = j; ncoeff++;
            }
        }
    fprintf(stderr, "N=%d A=%d B=%d D=%d coeffs=%d\n", N, A, B, D, ncoeff);
    if (ncoeff > 16) {
        fprintf(stderr, "too many coeffs for exhaustive search\n");
        return 1;
    }
    memset(assign, 0, sizeof(assign));
    int sat = dfs(0, fam, drop);
    if (!sat) {
        printf("UNSAT_TWOBLOCK\n");
        return 3;
    }
    printf("SAT_TWOBLOCK");
    for (int t = 0; t < ncoeff; t++) printf(" %d,%d:%d", ii[t], jj[t], assign[t]);
    printf("\n");
    return 0;
}
