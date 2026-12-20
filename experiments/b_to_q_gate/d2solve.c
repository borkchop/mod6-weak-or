/* Exact d_2(b) solver: bitpacked F_2 Gaussian elimination.
 *
 * Input: N, S as a byte array of length 2^N (S[x] = 1 iff x != 0 and b(x) = 0 mod 3).
 * For k = 1, 2, ... decide whether some q with monomials of degree 1..k (no constant term,
 * so q(0) = 0) has q(x) = 1 on every x in S. Unknowns are the monomial coefficients; one
 * equation per x in S.
 *
 * Elimination is row-incremental in a random row order. Once the column rank is full, the
 * solution is unique: it is back-substituted, expanded by a Moebius transform, and checked on
 * all of S. A violating row is then eliminated and must reduce to 0 = 1. Each reduced row
 * carries a history bitset over the rows that became pivots, so a contradiction yields the dual
 * obstruction u, an odd subset of S whose degree-1..k monomial sums all vanish.
 *
 * d2(...) returns d = d_2(b). It writes the degree-d primal q into qcoef[2^N] (indexed by
 * monomial mask) and, if d >= 2, the degree-(d-1) dual u into uout[2^N]. Verification is done
 * independently in Python (verify.py); nothing here is trusted.
 */
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

typedef uint64_t W;

static uint64_t rng_state = 0x9E3779B97F4A7C15ULL;
static uint64_t rnd(void) { rng_state ^= rng_state << 13; rng_state ^= rng_state >> 7; rng_state ^= rng_state << 17; return rng_state; }

/* solve one k. returns 1 feasible (q written), 0 infeasible (u written if want_dual). */
static int solve_k(int N, const uint8_t *S, int k, const int *order, int ns,
                   uint8_t *qcoef, uint8_t *uout, int want_dual) {
    int P = 1 << N;
    /* columns: monomial masks with 1 <= popcount <= k */
    int *cols = malloc(sizeof(int) * P), nc = 0;
    for (int m = 1; m < P; m++) if (__builtin_popcount(m) <= k) cols[nc++] = m;
    int cw = (nc + 1 + 63) / 64;            /* coefficient words + rhs bit at index nc */
    int hn = want_dual ? nc + 2 : 0;          /* history over pivot rows (+ final row) */
    int hw = (hn + 63) / 64;
    int rw = cw + hw;
    W *piv = calloc((size_t)(nc + 1) * rw, sizeof(W));  /* pivot slot by leading column */
    int *has = calloc(nc + 1, sizeof(int));
    int *pivrow = malloc(sizeof(int) * (nc + 2));        /* original point of pivot index */
    int *pivslot_of_idx = malloc(sizeof(int) * (nc + 2));
    int npiv = 0, rank = 0, result = -1;
    W *row = malloc(sizeof(W) * rw);
    int r = 0;
    int checked_full = 0;
    while (1) {
        int x;
        if (rank == nc && !checked_full) {
            /* unique solution: back-substitute, expand, find violator */
            checked_full = 1;
            uint8_t *sol = calloc(nc, 1);
            for (int c = nc - 1; c >= 0; c--) {
                W *p = piv + (size_t)c * rw;
                int v = (p[nc >> 6] >> (nc & 63)) & 1;
                for (int j = c + 1; j < nc; j++) if (sol[j] && ((p[j >> 6] >> (j & 63)) & 1)) v ^= 1;
                sol[c] = v;
            }
            uint8_t *tt = calloc(P, 1);
            for (int c = 0; c < nc; c++) tt[cols[c]] = sol[c];
            for (int i = 0; i < N; i++) for (int m = 0; m < P; m++) if (m >> i & 1) tt[m] ^= tt[m ^ (1 << i)];
            int viol = -1;
            for (int y = 1; y < P; y++) if (S[y] && !tt[y]) { viol = y; break; }
            if (viol < 0) {
                memset(qcoef, 0, P);
                for (int c = 0; c < nc; c++) qcoef[cols[c]] = sol[c];
                free(sol); free(tt); result = 1; break;
            }
            free(sol); free(tt);
            x = viol;            /* eliminate violator: must give 0 = 1 */
        } else {
            if (r >= ns) break;
            x = order[r++];
        }
        memset(row, 0, sizeof(W) * rw);
        for (int c = 0; c < nc; c++) if ((cols[c] & x) == cols[c]) row[c >> 6] |= (W)1 << (c & 63);
        row[nc >> 6] |= (W)1 << (nc & 63);
        int myidx = npiv;
        if (want_dual) row[cw + (myidx >> 6)] |= (W)1 << (myidx & 63);
        /* reduce */
        int lead = -1;
        for (int wi = 0; wi < cw; wi++) {
            while (1) {
                W m = row[wi];
                if (wi == (nc >> 6)) m &= (((W)1 << (nc & 63)) - 1);
                if (!m) break;
                int c = wi * 64 + __builtin_ctzll(m);
                if (c >= nc) break;
                if (!has[c]) { lead = c; break; }
                W *p = piv + (size_t)c * rw;
                for (int t = wi; t < rw; t++) row[t] ^= p[t];
            }
            if (lead >= 0) break;
        }
        if (lead < 0) {
            int rhs = (row[nc >> 6] >> (nc & 63)) & 1;
            if (rhs) { /* contradiction */
                if (want_dual) {
                    memset(uout, 0, P);
                    pivrow[myidx] = x;
                    for (int i = 0; i <= myidx; i++) if ((row[cw + (i >> 6)] >> (i & 63)) & 1) uout[pivrow[i]] ^= 1;
                }
                result = 0; break;
            }
            continue; /* dependent consistent row */
        }
        memcpy(piv + (size_t)lead * rw, row, sizeof(W) * rw);
        has[lead] = 1; pivrow[myidx] = x; pivslot_of_idx[myidx] = lead; npiv++; rank++;
    }
    if (result < 0) {
        /* rows exhausted, consistent, rank-deficient: free columns = 0 */
        uint8_t *sol = calloc(nc, 1);
        for (int c = nc - 1; c >= 0; c--) {
            if (!has[c]) continue;
            W *p = piv + (size_t)c * rw;
            int v = (p[nc >> 6] >> (nc & 63)) & 1;
            for (int j = c + 1; j < nc; j++) if (sol[j] && ((p[j >> 6] >> (j & 63)) & 1)) v ^= 1;
            sol[c] = v;
        }
        memset(qcoef, 0, P);
        for (int c = 0; c < nc; c++) qcoef[cols[c]] = sol[c];
        free(sol); result = 1;
    }
    free(cols); free(piv); free(has); free(pivrow); free(pivslot_of_idx); free(row);
    return result;
}

/* returns d_2; ranks k from kmin (lower bound known to the caller, >= 1). If kcap reached
 * without feasibility returns -1. */
int d2(int N, const uint8_t *S, int kcap, uint8_t *qcoef, uint8_t *uout, uint64_t seed) {
    int P = 1 << N;
    int ns = 0;
    int *order = malloc(sizeof(int) * P);
    for (int y = 1; y < P; y++) if (S[y]) order[ns++] = y;
    if (ns == 0) { memset(qcoef, 0, P); free(order); return 0; }
    rng_state = seed ? seed : 0x9E3779B97F4A7C15ULL;
    for (int i = ns - 1; i > 0; i--) { int j = rnd() % (i + 1); int t = order[i]; order[i] = order[j]; order[j] = t; }
    int d = -1;
    for (int k = 1; k <= kcap && k <= N; k++) {
        if (solve_k(N, S, k, order, ns, qcoef, NULL, 0)) { d = k; break; }
    }
    if (d >= 2) solve_k(N, S, d - 1, order, ns, qcoef + 0 /*unused*/ , uout, 1) ; /* dual only */
    if (d >= 1) solve_k(N, S, d, order, ns, qcoef, NULL, 0);    /* rewrite primal at d */
    free(order);
    return d;
}

/* feasibility only at a fixed k (for fast searches): 1 feasible, 0 not */
int feasible(int N, const uint8_t *S, int k, uint8_t *qcoef, uint64_t seed) {
    int P = 1 << N, ns = 0;
    int *order = malloc(sizeof(int) * P);
    for (int y = 1; y < P; y++) if (S[y]) order[ns++] = y;
    if (ns == 0) { free(order); return 1; }
    rng_state = seed ? seed : 0x9E3779B97F4A7C15ULL;
    for (int i = ns - 1; i > 0; i--) { int j = rnd() % (i + 1); int t = order[i]; order[i] = order[j]; order[j] = t; }
    int f = solve_k(N, S, k, order, ns, qcoef, NULL, 0);
    free(order);
    return f;
}
