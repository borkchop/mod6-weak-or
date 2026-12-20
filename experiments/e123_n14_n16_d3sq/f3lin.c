/* Bitsliced F_3 linear algebra: solve M t = rhs, return an affine basis (particular solution +
 * null-space basis) or, if infeasible, a dual certificate y (y^T M = 0, y^T rhs != 0).
 * Element x in F_3 is stored as two bit planes (p: x == 1, m: x == 2).
 * Rows are eliminated one at a time against pivots kept by leading column (echelon form);
 * each row carries an F_3 history over the rows that became pivots, which gives the dual.
 * Nothing here is trusted: verify.py re-checks every output independently. */
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
typedef uint64_t W;

static inline void addv(W *xp, W *xm, const W *yp, const W *ym, int n) { /* x += y */
    for (int i = 0; i < n; i++) {
        W a1 = xp[i], a2 = xm[i], b1 = yp[i], b2 = ym[i];
        W z1 = ~(a1 | a2), w1 = ~(b1 | b2);
        xp[i] = (a1 & w1) | (z1 & b1) | (a2 & b2);
        xm[i] = (a2 & w1) | (z1 & b2) | (a1 & b1);
    }
}
static inline int getv(const W *p, const W *m, int c) {
    return ((p[c >> 6] >> (c & 63)) & 1) ? 1 : (((m[c >> 6] >> (c & 63)) & 1) ? 2 : 0);
}
static inline void setv(W *p, W *m, int c, int v) {
    W b = (W)1 << (c & 63);
    p[c >> 6] &= ~b; m[c >> 6] &= ~b;
    if (v == 1) p[c >> 6] |= b; else if (v == 2) m[c >> 6] |= b;
}

/* M: nrows x ncols bytes in {0,1,2}; rhs: nrows. Returns -1 (infeasible, dual in dual_out[nrows])
 * or the null-space dimension k (sol_out[ncols] particular, basis_out[min(k,maxdim) x ncols]). */
int f3_solve(int ncols, int nrows, const uint8_t *M, const uint8_t *rhs, uint8_t *sol_out,
             uint8_t *basis_out, int maxdim, uint8_t *dual_out) {
    int C = ncols + 1;                       /* column ncols = rhs */
    int H = ncols + 2;                       /* history slots */
    int cw = (C + 63) / 64, hw = (H + 63) / 64, rw = cw + hw;
    W *P = calloc((size_t)ncols * rw, sizeof(W)), *Mm = calloc((size_t)ncols * rw, sizeof(W));
    int *has = calloc(ncols, sizeof(int)), *pivsrc = malloc(sizeof(int) * H);
    W *rp = malloc(sizeof(W) * rw), *rm = malloc(sizeof(W) * rw), *np_ = malloc(sizeof(W) * rw), *nm = malloc(sizeof(W) * rw);
    int npiv = 0, result = 0;
    for (int r = 0; r < nrows; r++) {
        memset(rp, 0, sizeof(W) * rw); memset(rm, 0, sizeof(W) * rw);
        const uint8_t *row = M + (size_t)r * ncols;
        for (int c = 0; c < ncols; c++) if (row[c]) setv(rp, rm, c, row[c]);
        if (rhs[r]) setv(rp, rm, ncols, rhs[r]);
        setv(rp + cw, rm + cw, npiv, 1);
        int lead = -1;
        for (int wi = 0; wi < cw && lead < 0; wi++) {
            while (1) {
                W nz = rp[wi] | rm[wi];
                if (wi == ncols >> 6) nz &= (((W)1 << (ncols & 63)) - 1);
                if (!nz) break;
                int c = wi * 64 + __builtin_ctzll(nz);
                if (c >= ncols) break;
                if (!has[c]) { lead = c; break; }
                int v = getv(rp, rm, c);       /* row -= v * pivot (pivot lead = 1) */
                W *pp = P + (size_t)c * rw, *pm = Mm + (size_t)c * rw;
                if (v == 1) addv(rp + wi, rm + wi, pm + wi, pp + wi, rw - wi);  /* add -pivot */
                else        addv(rp + wi, rm + wi, pp + wi, pm + wi, rw - wi);  /* add +pivot */
            }
        }
        if (lead < 0) {
            if (getv(rp, rm, ncols)) {         /* 0 = nonzero: infeasible */
                memset(dual_out, 0, nrows);
                pivsrc[npiv] = r;
                for (int i = 0; i <= npiv; i++) { int v = getv(rp + cw, rm + cw, i); if (v) dual_out[pivsrc[i]] = v; }
                result = -1; break;
            }
            continue;
        }
        if (getv(rp, rm, lead) == 2) {          /* normalize: multiply by 2 = swap planes */
            for (int i = 0; i < rw; i++) { W t = rp[i]; rp[i] = rm[i]; rm[i] = t; }
        }
        memcpy(P + (size_t)lead * rw, rp, sizeof(W) * rw);
        memcpy(Mm + (size_t)lead * rw, rm, sizeof(W) * rw);
        has[lead] = 1; pivsrc[npiv++] = r;
    }
    if (result == 0) {
        /* back-substitute to reduced form, high columns first */
        for (int c = ncols - 1; c >= 0; c--) {
            if (!has[c]) continue;
            W *cp = P + (size_t)c * rw, *cm = Mm + (size_t)c * rw;
            for (int j = c + 1; j < ncols; j++) {
                if (!has[j]) continue;
                int v = getv(cp, cm, j);
                if (!v) continue;
                W *jp = P + (size_t)j * rw, *jm = Mm + (size_t)j * rw;
                if (v == 1) addv(cp, cm, jm, jp, cw); else addv(cp, cm, jp, jm, cw);
            }
        }
        memset(sol_out, 0, ncols);
        for (int c = 0; c < ncols; c++) if (has[c]) sol_out[c] = getv(P + (size_t)c * rw, Mm + (size_t)c * rw, ncols);
        int k = 0;
        for (int f = 0; f < ncols; f++) {
            if (has[f]) continue;
            if (k < maxdim) {
                uint8_t *v = basis_out + (size_t)k * ncols;
                memset(v, 0, ncols);
                v[f] = 1;
                for (int c = 0; c < f; c++) if (has[c]) {
                    int a = getv(P + (size_t)c * rw, Mm + (size_t)c * rw, f);
                    v[c] = (3 - a) % 3;
                }
            }
            k++;
        }
        result = k;
    }
    free(P); free(Mm); free(has); free(pivsrc); free(rp); free(rm); free(np_); free(nm);
    return result;
}
