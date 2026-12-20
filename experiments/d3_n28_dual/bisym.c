/* Invariant origin degree for zero sets stable under S_A x S_B.
 *
 * This searches bi-symmetric polynomials only: products of elementary
 * symmetric sums on the two blocks. Evaluation of e_alpha(A) e_beta(B)
 * at a type (i,j) is C(i,alpha) C(j,beta) in F3.
 *
 * The result is an upper bound on the unrestricted origin degree.
 * It is not necessarily equal to it: |S_A x S_B| is divisible by 3,
 * so a separator cannot be averaged over the group inside F3.
 *
 * Build: gcc -O3 -std=c11 -o bisym bisym.c
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int mod3(int x) {
    x %= 3;
    return x < 0 ? x + 3 : x;
}

static int C3[64][64];

static void init_choose(void) {
    for (int n = 0; n < 64; n++) {
        C3[n][0] = 1;
        for (int k = 1; k <= n; k++)
            C3[n][k] = mod3(C3[n - 1][k - 1] + C3[n - 1][k]);
        for (int k = n + 1; k < 64; k++) C3[n][k] = 0;
    }
}

/* Return least k such that the origin indicator on the listed zero types
 * lies in the span of bi-symmetric monomials of degree <= k.
 * types: arrays Awt[t], Bwt[t], ntypes, origin is type 0 = (0,0) and must
 * be a zero. */
static int bisym_origin_degree(int na, int nb, const int *Awt, const int *Bwt,
                               int ntypes, int kmax) {
    /* types that are zeros are passed in; origin first */
    int maxdim = 0;
    for (int k = 0; k <= kmax; k++) {
        int cols = 0;
        for (int d = 0; d <= k; d++)
            for (int alpha = 0; alpha <= d; alpha++) {
                int beta = d - alpha;
                if (alpha <= na && beta <= nb) cols++;
            }
        if (cols > maxdim) maxdim = cols;
        /* matrix rows = zero types, cols = monomials, rhs = origin indicator */
        int rows = ntypes;
        int stride = cols + 1;
        uint8_t *M = calloc((size_t)rows * (size_t)stride, 1);
        int c = 0;
        for (int d = 0; d <= k; d++)
            for (int alpha = 0; alpha <= d; alpha++) {
                int beta = d - alpha;
                if (alpha > na || beta > nb) continue;
                for (int t = 0; t < rows; t++)
                    M[t * stride + c] = (uint8_t)mod3(C3[Awt[t]][alpha] * C3[Bwt[t]][beta]);
                c++;
            }
        M[0 * stride + cols] = 1; /* origin indicator */
        /* Gaussian elimination */
        int rank = 0;
        int solvable = 1;
        for (int col = 0; col < cols && rank < rows; col++) {
            int piv = -1;
            for (int r = rank; r < rows; r++)
                if (M[r * stride + col]) { piv = r; break; }
            if (piv < 0) continue;
            if (piv != rank)
                for (int j = 0; j <= cols; j++) {
                    uint8_t tmp = M[piv * stride + j];
                    M[piv * stride + j] = M[rank * stride + j];
                    M[rank * stride + j] = tmp;
                }
            if (M[rank * stride + col] == 2)
                for (int j = 0; j <= cols; j++)
                    M[rank * stride + j] = (uint8_t)mod3(2 * M[rank * stride + j]);
            for (int r = 0; r < rows; r++) {
                if (r == rank) continue;
                int f = M[r * stride + col];
                if (!f) continue;
                for (int j = 0; j <= cols; j++)
                    M[r * stride + j] = (uint8_t)mod3(M[r * stride + j] - f * M[rank * stride + j]);
            }
            rank++;
        }
        for (int r = 0; r < rows; r++) {
            int nz = 0;
            for (int j = 0; j < cols; j++) if (M[r * stride + j]) nz = 1;
            if (!nz && M[r * stride + cols]) solvable = 0;
        }
        free(M);
        if (solvable) return k;
    }
    return kmax + 1;
}

static int q_e123_wt(int w) {
    /* C(w,1)+C(w,2)+C(w,3) mod 2 = 1 iff w % 4 != 0 */
    return (w % 4) != 0;
}

static int deriv_zero_e123(int N, int wa, int i, int j) {
    int wt = i + j;
    int wt2 = (wa - i) + j;
    int D = q_e123_wt(wt2) ^ q_e123_wt(wt) ^ q_e123_wt(wa);
    (void)N;
    return D == 0;
}

static void scan_e123(int N) {
    printf("E123_DERIV N=%d\n", N);
    printf("wa q rank_note oDa nzero_types P_weight_rule\n");
    for (int wa = 0; wa <= N; wa++) {
        int na = wa, nb = N - wa;
        int Awt[1024], Bwt[1024], nt = 0;
        /* origin type first */
        Awt[nt] = 0; Bwt[nt] = 0; nt++;
        if (!deriv_zero_e123(N, wa, 0, 0)) {
            fprintf(stderr, "derivative nonzero at origin wa=%d\n", wa);
            exit(1);
        }
        for (int i = 0; i <= na; i++)
            for (int j = 0; j <= nb; j++) {
                if (i == 0 && j == 0) continue;
                if (deriv_zero_e123(N, wa, i, j)) {
                    Awt[nt] = i; Bwt[nt] = j; nt++;
                }
            }
        int o = bisym_origin_degree(na, nb, Awt, Bwt, nt, N);
        int q = wa == 0 ? 0 : q_e123_wt(wa);
        printf("wa=%d q=%d oDa=%d zero_types=%d\n", wa, q, o, nt);
    }
}

/* Fully symmetric origin degree of Z(e1+e2+e3): weights divisible by 4. */
static int sym_origin_e123(int N, int kmax) {
    int Awt[64], Bwt[64], nt = 0;
    for (int w = 0; w <= N; w++)
        if ((w % 4) == 0) {
            Awt[nt] = w; Bwt[nt] = 0; nt++;
        }
    /* origin weight 0 must be first */
    if (Awt[0] != 0) { fprintf(stderr, "origin missing\n"); exit(1); }
    return bisym_origin_degree(N, 0, Awt, Bwt, nt, kmax);
}

int main(int argc, char **argv) {
    init_choose();
    if (argc >= 2 && !strcmp(argv[1], "e123") && argc >= 3) {
        int N = atoi(argv[2]);
        int oq = sym_origin_e123(N, N);
        printf("E123_Q N=%d oZ=%d\n", N, oq);
        scan_e123(N);
        return 0;
    }
    fprintf(stderr, "usage: bisym e123 <N>\n");
    return 1;
}
