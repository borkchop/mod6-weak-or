/* Three-block-invariant F_2 certificates for o2(Z(F)), F = sum c_i x_i over F_3,
 * c = (0^n0, 1^n1, 2^n2).  Points are grouped by type w = (w0, w1, w2) (block weights);
 * Z(F) is the union of types with w1 = w2 (mod 3).
 *
 * Dual at degree k (proves o2 > k):  y : Z-types -> F_2, y(0,0,0) = 1, and for every
 *   monomial type j = (j0, j1, j2) with |j| <= k:  sum_w y(w) prod_b C(n_b - j_b, w_b - j_b) = 0 (mod 2).
 *   (prod_b C(n_b - j_b, w_b - j_b) = #points of type w containing a fixed monomial of type j.)
 * Primal at degree k (proves o2 <= k):  g = sum_j a_j prod_b e_{j_b}(block b), a_0 = 1, and
 *   g(w) = sum_j a_j prod_b C(w_b, j_b) = 0 (mod 2) for every Z-type w != 0.
 *
 * usage: invsolve NMIN NMAX OUTDIR
 *   For every (n0, n1 >= n2) prints  N n0 n1 n2 Kreq kd kg dual_at_Kreq-1
 *   where Kreq = ceil((N-2)/3) is the o2 lower bound the s = 1 inequality needs,
 *   kd = 1 + largest k with an invariant dual (o2 >= kd), kg = least k with invariant g (o2 <= kg),
 *   and writes OUTDIR/y_N_n0_n1_n2.txt (dual at k = Kreq-1) and OUTDIR/g_N_n0_n1_n2.txt (g at kg).
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

static int binpar(int n, int k) { /* C(n,k) mod 2 by Lucas */
    if (k < 0 || k > n) return 0;
    return (k & ~n) == 0;
}

/* Solve A x = b over F2. rows given as bitsets of nw words over ncols columns, rhs separately.
 * Returns 1 and fills x (bitset) if solvable. Destroys A. */
static int solve(uint64_t *A, uint8_t *rhs, int nrows, int ncols, uint64_t *x) {
    int nw = (ncols + 63) >> 6;
    int *pc = malloc(sizeof(int) * (nrows + 1));
    int r = 0;
    for (int c = 0; c < ncols && r < nrows; c++) {
        int p = -1;
        for (int i = r; i < nrows; i++) if ((A[(size_t)i * nw + (c >> 6)] >> (c & 63)) & 1) { p = i; break; }
        if (p < 0) continue;
        if (p != r) {
            for (int t = 0; t < nw; t++) { uint64_t s = A[(size_t)p * nw + t]; A[(size_t)p * nw + t] = A[(size_t)r * nw + t]; A[(size_t)r * nw + t] = s; }
            uint8_t s = rhs[p]; rhs[p] = rhs[r]; rhs[r] = s;
        }
        uint64_t *R = A + (size_t)r * nw;
        for (int i = 0; i < nrows; i++) if (i != r && ((A[(size_t)i * nw + (c >> 6)] >> (c & 63)) & 1)) {
            uint64_t *Q = A + (size_t)i * nw;
            for (int t = c >> 6; t < nw; t++) Q[t] ^= R[t];
            rhs[i] ^= rhs[r];
        }
        pc[r++] = c;
    }
    for (int i = r; i < nrows; i++) if (rhs[i]) { free(pc); return 0; }
    memset(x, 0, nw * 8);
    for (int i = 0; i < r; i++) if (rhs[i]) x[pc[i] >> 6] |= 1ULL << (pc[i] & 63);
    free(pc);
    return 1;
}

static int n[3];
typedef struct { int w[3]; } T3;
static T3 *zt; static int nzt;     /* nonzero Z-types */
static T3 *mt; static int nmt;     /* monomial types up to current k */

static void build_zt(void) {
    nzt = 0;
    zt = realloc(zt, sizeof(T3) * (n[0] + 1) * (n[1] + 1) * (n[2] + 1));
    for (int a = 0; a <= n[0]; a++) for (int b = 0; b <= n[1]; b++) for (int c = 0; c <= n[2]; c++) {
        if (a + b + c == 0) continue;
        if (((b - c) % 3 + 3) % 3) continue;
        zt[nzt].w[0] = a; zt[nzt].w[1] = b; zt[nzt].w[2] = c; nzt++;
    }
}
static void build_mt(int k) {
    nmt = 0;
    mt = realloc(mt, sizeof(T3) * (k + 1) * (k + 1) * (k + 1) + 8);
    for (int s = 0; s <= k; s++)
        for (int a = 0; a <= s && a <= n[0]; a++) for (int b = 0; a + b <= s && b <= n[1]; b++) {
            int c = s - a - b; if (c > n[2]) continue;
            mt[nmt].w[0] = a; mt[nmt].w[1] = b; mt[nmt].w[2] = c; nmt++;
        }
}
/* dual at degree k: unknowns y over nonzero Z-types; equation per monomial type j */
static int dual(int k, uint64_t *x) {
    build_mt(k);
    int nw = (nzt + 63) >> 6;
    uint64_t *A = calloc((size_t)nmt * nw, 8); uint8_t *rhs = calloc(nmt, 1);
    for (int i = 0; i < nmt; i++) {
        const int *j = mt[i].w;
        for (int t = 0; t < nzt; t++) {
            const int *w = zt[t].w;
            if (binpar(n[0] - j[0], w[0] - j[0]) && binpar(n[1] - j[1], w[1] - j[1]) && binpar(n[2] - j[2], w[2] - j[2]))
                A[(size_t)i * nw + (t >> 6)] |= 1ULL << (t & 63);
        }
        rhs[i] = (j[0] + j[1] + j[2] == 0); /* origin contributes prod C(n_b, 0) = 1 only to j = 0 */
    }
    int ok = solve(A, rhs, nmt, nzt, x);
    free(A); free(rhs);
    return ok;
}
/* primal at degree k: unknowns a_j for j != 0 (a_0 = 1); equation per nonzero Z-type w */
static int primal(int k, uint64_t *x) {
    build_mt(k);
    int nv = nmt - 1, nw = (nv + 63) >> 6; if (nw == 0) nw = 1;
    uint64_t *A = calloc((size_t)nzt * nw, 8); uint8_t *rhs = calloc(nzt, 1);
    for (int t = 0; t < nzt; t++) {
        const int *w = zt[t].w;
        for (int i = 1; i < nmt; i++) {
            const int *j = mt[i].w;
            if (binpar(w[0], j[0]) && binpar(w[1], j[1]) && binpar(w[2], j[2]))
                A[(size_t)t * nw + ((i - 1) >> 6)] |= 1ULL << ((i - 1) & 63);
        }
        rhs[t] = 1; /* a_0 * prod C(w_b, 0) = 1 moved to the right side */
    }
    int ok = (nv == 0) ? (nzt == 0) : solve(A, rhs, nzt, nv, x);
    if (nv == 0 && ok) memset(x, 0, 8);
    free(A); free(rhs);
    return ok;
}

int main(int argc, char **argv) {
    if (argc < 4) { fprintf(stderr, "usage: invsolve NMIN NMAX OUTDIR\n"); return 1; }
    int NMIN = atoi(argv[1]), NMAX = atoi(argv[2]); const char *od = argv[3];
    char fn[512];
    for (int N = NMIN; N <= NMAX; N++)
    for (int n0 = 0; n0 <= N; n0++) for (int n1 = N - n0; n1 >= 0; n1--) {
        int n2 = N - n0 - n1; if (n1 < n2) continue;
        n[0] = n0; n[1] = n1; n[2] = n2;
        build_zt();
        int Kreq = (N - 2 + 2) / 3; if (Kreq < 0) Kreq = 0;   /* ceil((N-2)/3) */
        uint64_t *x = malloc(((size_t)(nzt + 64) / 64 + (N + 3) * (N + 3) * (N + 3) / 64 + 8) * 8);
        /* dual at Kreq - 1 */
        int haveReq = 1;
        if (Kreq >= 1) {
            haveReq = dual(Kreq - 1, x);
            if (haveReq) {
                snprintf(fn, sizeof fn, "%s/y_%d_%d_%d_%d.txt", od, N, n0, n1, n2);
                FILE *f = fopen(fn, "w");
                fprintf(f, "# N=%d n0=%d n1=%d n2=%d k=%d  y types w0 w1 w2 (origin included)\n0 0 0\n", N, n0, n1, n2, Kreq - 1);
                for (int t = 0; t < nzt; t++) if ((x[t >> 6] >> (t & 63)) & 1) fprintf(f, "%d %d %d\n", zt[t].w[0], zt[t].w[1], zt[t].w[2]);
                fclose(f);
            }
        }
        /* kd: largest k with invariant dual (+1); kg: least k with invariant g */
        int kd = 0;
        for (int k = (haveReq && Kreq >= 1) ? Kreq : 0; k <= N; k++) { if (dual(k, x)) kd = k + 1; else break; }
        if (haveReq && Kreq >= 1 && kd < Kreq) kd = Kreq;
        int kg = -1;
        for (int k = kd; k <= N; k++) if (primal(k, x)) {
            kg = k;
            snprintf(fn, sizeof fn, "%s/g_%d_%d_%d_%d.txt", od, N, n0, n1, n2);
            FILE *f = fopen(fn, "w");
            fprintf(f, "# N=%d n0=%d n1=%d n2=%d deg=%d  g = sum a_j e_j0 e_j1 e_j2 ; listed j with a_j=1\n0 0 0\n", N, n0, n1, n2, k);
            for (int i = 1; i < nmt; i++) if ((x[(i - 1) >> 6] >> ((i - 1) & 63)) & 1) fprintf(f, "%d %d %d\n", mt[i].w[0], mt[i].w[1], mt[i].w[2]);
            fclose(f);
            break;
        }
        printf("%d\t%d\t%d\t%d\t%d\t%d\t%d\t%s\n", N, n0, n1, n2, Kreq, kd, kg, haveReq ? "DUAL_OK" : "NO_INV_DUAL");
        fflush(stdout);
        free(x);
    }
    return 0;
}
