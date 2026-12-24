/* DIMACS generator for a ternary cover of a fixed binary zero set.
 *
 * usage: covercnf N s cnf_path map_path < h_table
 *
 * Variable layout, written to map_path:
 *   line 1: M
 *   next M lines: monomial masks in increasing order, degree 1..s
 * Coefficient of monomial t (0-based) uses variables 3*t+1, 3*t+2, 3*t+3
 * as one-hot indicators of values 0, 1, 2.
 */
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

static int N, S, P;
static int nvar;
static int *cl_data;
static int cl_len, cl_cap;
static int *cl_start, ncl, cl_start_cap;

static void ensure_clause(void) {
    if (ncl + 1 >= cl_start_cap) {
        cl_start_cap *= 2;
        cl_start = realloc(cl_start, sizeof(int) * cl_start_cap);
    }
}
static void lit(int x) {
    if (cl_len + 1 >= cl_cap) {
        cl_cap *= 2;
        cl_data = realloc(cl_data, sizeof(int) * cl_cap);
    }
    cl_data[cl_len++] = x;
}
static void endcl(void) {
    ensure_clause();
    cl_start[ncl++] = cl_len;
}
static int newvar(void) { return ++nvar; }

static void onehot(int v[3]) {
    v[0] = newvar(); v[1] = newvar(); v[2] = newvar();
    lit(v[0]); lit(v[1]); lit(v[2]); endcl();
    lit(-v[0]); lit(-v[1]); endcl();
    lit(-v[0]); lit(-v[2]); endcl();
    lit(-v[1]); lit(-v[2]); endcl();
}

/* s = a+b over F3, all one-hot triples */
static void add3(const int a[3], const int b[3], int s[3]) {
    onehot(s);
    for (int x = 0; x < 3; x++) for (int y = 0; y < 3; y++) {
        lit(-a[x]); lit(-b[y]); lit(s[(x + y) % 3]); endcl();
    }
}

int main(int argc, char **argv) {
    if (argc < 5) { fprintf(stderr, "usage: covercnf N s cnf map < h\n"); return 2; }
    N = atoi(argv[1]); S = atoi(argv[2]);
    if (N < 1 || N > 18 || S < 1 || S > 3) return 2;
    P = 1 << N;
    uint8_t *H = malloc(P);
    if (fread(H, 1, P, stdin) != (size_t)P) return 2;

    int mons[1 << 18], NM = 0;
    for (int m = 1; m < P; m++) if (__builtin_popcount(m) <= S) mons[NM++] = m;

    cl_cap = 1 << 20; cl_data = malloc(sizeof(int) * cl_cap);
    cl_start_cap = 1 << 16; cl_start = malloc(sizeof(int) * cl_start_cap);
    cl_start[0] = 0; ncl = 0; cl_len = 0; nvar = 0;

    int (*coeff)[3] = malloc(sizeof(int[3]) * (NM + 1));
    /* coeff[0] unused; monomial i stored at i */
    for (int i = 0; i < NM; i++) onehot(coeff[i]);

    /* F value one-hot at every point. F(0)=0. */
    int (*Fv)[3] = malloc(sizeof(int[3]) * P);
    Fv[0][0] = newvar(); Fv[0][1] = newvar(); Fv[0][2] = newvar();
    lit(Fv[0][0]); endcl(); lit(-Fv[0][1]); endcl(); lit(-Fv[0][2]); endcl();
    /* still onehot-ish */
    lit(Fv[0][0]); lit(Fv[0][1]); lit(Fv[0][2]); endcl();

    int zero[3] = {Fv[0][0], Fv[0][1], Fv[0][2]};

    for (int x = 1; x < P; x++) {
        int i = 31 - __builtin_clz(x);
        int xp = x ^ (1 << i);
        int inc[3] = {zero[0], zero[1], zero[2]};
        int sub = xp;
        while (1) {
            int mon = sub | (1 << i);
            if (__builtin_popcount(mon) <= S) {
                /* find monomial index: binary search */
                int lo = 0, hi = NM - 1, idx = -1;
                while (lo <= hi) {
                    int mid = (lo + hi) >> 1;
                    if (mons[mid] == mon) { idx = mid; break; }
                    if (mons[mid] < mon) lo = mid + 1; else hi = mid - 1;
                }
                int nxt[3];
                add3(inc, coeff[idx], nxt);
                inc[0] = nxt[0]; inc[1] = nxt[1]; inc[2] = nxt[2];
            }
            if (!sub) break;
            sub = (sub - 1) & xp;
        }
        add3(Fv[xp], inc, Fv[x]);
        if (H[x] == 0) {
            lit(-Fv[x][0]); endcl();
        }
    }

    FILE *cf = fopen(argv[3], "w");
    fprintf(cf, "p cnf %d %d\n", nvar, ncl);
    int prev = 0;
    for (int c = 0; c < ncl; c++) {
        for (int k = prev; k < cl_start[c]; k++) fprintf(cf, "%d ", cl_data[k]);
        fprintf(cf, "0\n");
        prev = cl_start[c];
    }
    fclose(cf);

    FILE *mf = fopen(argv[4], "w");
    fprintf(mf, "%d\n", NM);
    for (int i = 0; i < NM; i++) fprintf(mf, "%d\n", mons[i]);
    fclose(mf);
    return 0;
}
