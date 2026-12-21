/* Exact 2-block census for degree-3 mod-6 weak-OR pairs.
 *
 * Polynomials are invariant under S_{n1} x S_{n2}. The Boolean-degree <= 3
 * basis is the nine products C(w1,a) C(w2,c) with a+c <= 3.
 *
 * For every ternary coefficient vector b, Gaussian elimination over F2
 * decides whether some binary q equals 1 on the nonzero zeros of b.
 *
 * Build: gcc -O3 -std=c11 -o twoblock_d3 twoblock_d3.c
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define MAXN 64
#define NB 9

static int C2[MAXN + 1][4];
static int C3[MAXN + 1][4];

static const int MA[NB] = {1, 0, 2, 0, 1, 3, 0, 2, 1};
static const int MC[NB] = {0, 1, 0, 2, 1, 0, 3, 1, 2};

static int n1g, n2g, G1, G2, NG;
static uint8_t bas2[NB][MAXN + 1][MAXN + 1];
static uint8_t bas3[NB][MAXN + 1][MAXN + 1];

static void init_choose(void) {
    for (int n = 0; n <= MAXN; n++) {
        for (int k = 0; k < 4; k++) {
            if (k > n) {
                C2[n][k] = 0;
                C3[n][k] = 0;
            } else {
                long long c = 1;
                for (int i = 1; i <= k; i++) c = c * (n - k + i) / i;
                C2[n][k] = (int)(c & 1);
                C3[n][k] = (int)(c % 3);
            }
        }
    }
}

static void build_basis(int n1, int n2) {
    n1g = n1;
    n2g = n2;
    G1 = n1 + 1;
    G2 = n2 + 1;
    NG = G1 * G2;
    for (int m = 0; m < NB; m++) {
        for (int w1 = 0; w1 <= n1; w1++) {
            for (int w2 = 0; w2 <= n2; w2++) {
                int a = MA[m], c = MC[m];
                if (a > w1 || c > w2) {
                    bas2[m][w1][w2] = 0;
                    bas3[m][w1][w2] = 0;
                } else {
                    bas2[m][w1][w2] = (uint8_t)(C2[w1][a] & C2[w2][c]);
                    bas3[m][w1][w2] = (uint8_t)((C3[w1][a] * C3[w2][c]) % 3);
                }
            }
        }
    }
}

/* Decode ternary digits of code into coeff[NB], low digit = coeff 0. */
static void decode3(int code, int *coeff) {
    for (int i = 0; i < NB; i++) {
        coeff[i] = code % 3;
        code /= 3;
    }
}

static int eval_b(const int *coeff, int w1, int w2) {
    int s = 0;
    for (int m = 0; m < NB; m++) s += coeff[m] * bas3[m][w1][w2];
    return s % 3;
}

static int eval_q(const int *coeff, int w1, int w2) {
    int s = 0;
    for (int m = 0; m < NB; m++) s ^= coeff[m] & bas2[m][w1][w2];
    return s;
}

/* Solve A x = 1 over F2 for the zero set. Returns 1 if solvable.
 * On success, writes one solution into qcoeff. */
static int solve_q(const int *zw1, const int *zw2, int nz, int *qcoeff) {
    /* augmented matrix rows x (NB+1), packed bits: bit j is column j, bit NB is rhs */
    uint16_t row[/* max zeros */ 1];
    (void)row;
    uint16_t M[4096];
    if (nz > 4096) {
        fprintf(stderr, "zero set too large: %d\n", nz);
        exit(2);
    }
    for (int r = 0; r < nz; r++) {
        uint16_t bits = 0;
        for (int m = 0; m < NB; m++)
            if (bas2[m][zw1[r]][zw2[r]]) bits |= (uint16_t)(1u << m);
        bits |= (uint16_t)(1u << NB); /* rhs = 1 */
        M[r] = bits;
    }
    int rank = 0;
    int pivot_col[NB];
    int pivot_row[NB];
    for (int m = 0; m < NB; m++) pivot_col[m] = -1;
    for (int col = 0; col < NB && rank < nz; col++) {
        int piv = -1;
        for (int r = rank; r < nz; r++)
            if ((M[r] >> col) & 1) {
                piv = r;
                break;
            }
        if (piv < 0) continue;
        uint16_t tmp = M[piv];
        M[piv] = M[rank];
        M[rank] = tmp;
        for (int r = 0; r < nz; r++)
            if (r != rank && ((M[r] >> col) & 1)) M[r] ^= M[rank];
        pivot_col[rank] = col;
        pivot_row[rank] = rank;
        rank++;
    }
    for (int r = rank; r < nz; r++)
        if ((M[r] >> NB) & 1) return 0;
    for (int m = 0; m < NB; m++) qcoeff[m] = 0;
    for (int i = 0; i < rank; i++) {
        int col = pivot_col[i];
        qcoeff[col] = (M[i] >> NB) & 1;
    }
    return 1;
}

static int covers(const int *qc, const int *bc) {
    for (int w1 = 0; w1 <= n1g; w1++)
        for (int w2 = 0; w2 <= n2g; w2++) {
            if (!w1 && !w2) continue;
            if (eval_q(qc, w1, w2) == 0 && eval_b(bc, w1, w2) == 0) return 0;
        }
    return 1;
}

static int pow3(int e) {
    int r = 1;
    while (e--) r *= 3;
    return r;
}

typedef struct {
    int found;
    int nsol_b; /* number of b that admit some q; not unique pairs */
    int qcoeff[NB];
    int bcoeff[NB];
} Result;

static Result search_partition(int n1, int n2, int stop_first) {
    build_basis(n1, n2);
    Result res;
    memset(&res, 0, sizeof res);
    int total = pow3(NB);
    int zw1[4096], zw2[4096];
    int bcoeff[NB], qcoeff[NB];
    for (int code = 0; code < total; code++) {
        decode3(code, bcoeff);
        int nz = 0;
        for (int w1 = 0; w1 <= n1; w1++)
            for (int w2 = 0; w2 <= n2; w2++) {
                if (!w1 && !w2) continue;
                if (eval_b(bcoeff, w1, w2) == 0) {
                    zw1[nz] = w1;
                    zw2[nz] = w2;
                    nz++;
                }
            }
        int ok;
        if (nz == 0) {
            /* b never vanishes off origin: q = 0 works */
            memset(qcoeff, 0, sizeof qcoeff);
            ok = 1;
        } else {
            ok = solve_q(zw1, zw2, nz, qcoeff);
        }
        if (!ok) continue;
        if (!covers(qcoeff, bcoeff)) {
            fprintf(stderr, "internal cover failure n1=%d n2=%d code=%d\n", n1, n2, code);
            exit(3);
        }
        res.nsol_b++;
        if (!res.found) {
            res.found = 1;
            memcpy(res.qcoeff, qcoeff, sizeof qcoeff);
            memcpy(res.bcoeff, bcoeff, sizeof bcoeff);
            if (stop_first) return res;
        }
    }
    return res;
}

static void print_poly(const char *name, const int *c, int mod) {
    printf("%s =", name);
    int empty = 1;
    for (int m = 0; m < NB; m++) {
        if (!c[m]) continue;
        empty = 0;
        printf(" %s%d*C(w1,%d)*C(w2,%d)", empty ? "" : "+", c[m], MA[m], MC[m]);
        (void)mod;
    }
    if (empty) printf(" 0");
    printf("\n");
}

int main(int argc, char **argv) {
    init_choose();
    int nmin = 1, nmax = 40, d_unused = 3;
    int stop_first = 1;
    int only_n1 = -1, only_n2 = -1;
    (void)d_unused;
    for (int i = 1; i < argc; i++) {
        if (!strcmp(argv[i], "--nmin") && i + 1 < argc) nmin = atoi(argv[++i]);
        else if (!strcmp(argv[i], "--nmax") && i + 1 < argc) nmax = atoi(argv[++i]);
        else if (!strcmp(argv[i], "--all-b")) stop_first = 0;
        else if (!strcmp(argv[i], "--part") && i + 2 < argc) {
            only_n1 = atoi(argv[++i]);
            only_n2 = atoi(argv[++i]);
        } else {
            fprintf(stderr, "usage: %s [--nmin N] [--nmax N] [--all-b] [--part n1 n2]\n", argv[0]);
            return 1;
        }
    }
    clock_t t0 = clock();
    if (only_n1 > 0) {
        Result r = search_partition(only_n1, only_n2, stop_first);
        printf("PART %d %d N %d found %d nsol_b %d\n", only_n1, only_n2, only_n1 + only_n2,
               r.found, r.nsol_b);
        if (r.found) {
            print_poly("q", r.qcoeff, 2);
            print_poly("b", r.bcoeff, 3);
            printf("QCOEFF");
            for (int m = 0; m < NB; m++) printf(" %d", r.qcoeff[m]);
            printf("\nBCOEFF");
            for (int m = 0; m < NB; m++) printf(" %d", r.bcoeff[m]);
            printf("\n");
        }
        return 0;
    }
    int global_max = 0;
    int max_n1 = 0, max_n2 = 0;
    int max_q[NB], max_b[NB];
    memset(max_q, 0, sizeof max_q);
    memset(max_b, 0, sizeof max_b);
    for (int N = nmin; N <= nmax; N++) {
        int hit = 0;
        int hit_n1 = 0, hit_n2 = 0;
        int hq[NB], hb[NB];
        int nsol_sum = 0;
        for (int n1 = 1; n1 <= N / 2; n1++) {
            int n2 = N - n1;
            Result r = search_partition(n1, n2, stop_first);
            nsol_sum += r.nsol_b;
            if (r.found && !hit) {
                hit = 1;
                hit_n1 = n1;
                hit_n2 = n2;
                memcpy(hq, r.qcoeff, sizeof hq);
                memcpy(hb, r.bcoeff, sizeof hb);
                if (stop_first) break;
            }
        }
        double sec = (double)(clock() - t0) / CLOCKS_PER_SEC;
        if (hit) {
            printf("N %d SAT part %d %d nsol_b_seen %d time %.3f\n", N, hit_n1, hit_n2, nsol_sum,
                   sec);
            print_poly("q", hq, 2);
            print_poly("b", hb, 3);
            printf("QCOEFF");
            for (int m = 0; m < NB; m++) printf(" %d", hq[m]);
            printf("\nBCOEFF");
            for (int m = 0; m < NB; m++) printf(" %d", hb[m]);
            printf("\n");
            fflush(stdout);
            global_max = N;
            max_n1 = hit_n1;
            max_n2 = hit_n2;
            memcpy(max_q, hq, sizeof hq);
            memcpy(max_b, hb, sizeof hb);
        } else {
            printf("N %d UNSAT time %.3f\n", N, sec);
            fflush(stdout);
        }
    }
    printf("MAX_2BLOCK %d part %d %d\n", global_max, max_n1, max_n2);
    if (global_max) {
        print_poly("q", max_q, 2);
        print_poly("b", max_b, 3);
    }
    return 0;
}
