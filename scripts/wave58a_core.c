/* Wave 58A core: F2/F3 evaluation on the Boolean cube, F3 evaluation rank,
 * origin degree, partner local search, and symmetric W(d) scans.
 *
 * Compile: gcc -O3 -std=c11 -o /tmp/wave58a_core scripts/wave58a_core.c
 *
 * Polynomials are multilinear ANF coefficient arrays of length 2^N,
 * coeff[0] = 0, unused high-degree slots 0. Point x is an integer bitmask.
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>

static int popcnt(uint32_t x) { return __builtin_popcount(x); }

static void die(const char *m) { fprintf(stderr, "%s\n", m); exit(1); }

/* In-place zeta transform: coeff -> values on the cube. */
static void zeta_f2(int N, uint8_t *a) {
    int n = 1 << N;
    for (int i = 0; i < N; i++) {
        int bit = 1 << i;
        for (int x = 0; x < n; x++) if (x & bit) a[x] ^= a[x ^ bit];
    }
}
static void zeta_f3(int N, uint8_t *a) {
    int n = 1 << N;
    for (int i = 0; i < N; i++) {
        int bit = 1 << i;
        for (int x = 0; x < n; x++) if (x & bit) {
            int v = a[x] + a[x ^ bit];
            a[x] = (uint8_t)(v >= 3 ? v - 3 : v);
        }
    }
}

static int binom(int n, int k) {
    if (k < 0 || k > n) return 0;
    if (k > n - k) k = n - k;
    long r = 1;
    for (int i = 1; i <= k; i++) r = r * (n - k + i) / i;
    return (int)r;
}

static int dim_le(int N, int k) {
    int s = 0;
    for (int j = 0; j <= k && j <= N; j++) s += binom(N, j);
    return s;
}

/* Column index of every monomial of degree <= k; -1 otherwise. */
static int *monomial_index(int N, int k, int *D_out) {
    int n = 1 << N;
    int *idx = (int *)malloc(sizeof(int) * n);
    if (!idx) die("oom idx");
    int D = 0;
    for (int m = 0; m < n; m++) {
        if (popcnt((uint32_t)m) <= k) idx[m] = D++;
        else idx[m] = -1;
    }
    *D_out = D;
    return idx;
}

/* Incremental Gaussian rank over F3 of evaluation rows of degree-<=k
 * monomials on the points where mask[x] != 0. */
static int rank_on_mask(int N, int k, const uint8_t *mask) {
    int n = 1 << N;
    int D;
    int *idx = monomial_index(N, k, &D);
    uint8_t **basis = (uint8_t **)calloc(D, sizeof(uint8_t *));
    int *piv = (int *)malloc(sizeof(int) * D);
    uint8_t *row = (uint8_t *)malloc(D);
    if (!basis || !piv || !row) die("oom rank");
    int rank = 0;
    for (int x = 0; x < n; x++) {
        if (!mask[x]) continue;
        memset(row, 0, D);
        for (uint32_t s = (uint32_t)x;; s = (s - 1) & (uint32_t)x) {
            if (popcnt(s) <= k) {
                int c = idx[s];
                if (c >= 0) row[c] = 1;
            }
            if (s == 0) break;
        }
        /* reduce */
        for (int r = 0; r < rank; r++) {
            uint8_t f = row[piv[r]];
            if (!f) continue;
            uint8_t *b = basis[r];
            if (f == 1) {
                for (int c = 0; c < D; c++) {
                    int v = row[c] - b[c];
                    row[c] = (uint8_t)(v < 0 ? v + 3 : v);
                }
            } else { /* f == 2, pivot of basis is 1 so subtract 2*b */
                for (int c = 0; c < D; c++) {
                    int v = row[c] - 2 * b[c];
                    v %= 3; if (v < 0) v += 3;
                    row[c] = (uint8_t)v;
                }
            }
        }
        int p = -1;
        for (int c = 0; c < D; c++) if (row[c]) { p = c; break; }
        if (p < 0) continue;
        /* normalize pivot to 1 */
        if (row[p] == 2) {
            for (int c = 0; c < D; c++) row[c] = (uint8_t)((2 * row[c]) % 3);
        }
        basis[rank] = (uint8_t *)malloc(D);
        memcpy(basis[rank], row, D);
        piv[rank] = p;
        rank++;
        if (rank == D) break;
    }
    for (int r = 0; r < rank; r++) free(basis[r]);
    free(basis); free(piv); free(row); free(idx);
    return rank;
}

/* Least k such that origin row is NOT in the span of Z\{0} rows at degree k.
 * Returns -1 if still dependent at kmax. Zmask includes origin. */
static int origin_degree(int N, const uint8_t *Z, int kmax) {
    int n = 1 << N;
    uint8_t *Zp = (uint8_t *)malloc(n);
    memcpy(Zp, Z, n);
    Zp[0] = 0;
    uint8_t *Z0 = (uint8_t *)malloc(n);
    memcpy(Z0, Zp, n);
    Z0[0] = 1;
    for (int k = 0; k <= kmax; k++) {
        int r1 = rank_on_mask(N, k, Zp);
        int r2 = rank_on_mask(N, k, Z0);
        if (r2 > r1) { free(Zp); free(Z0); return k; }
    }
    free(Zp); free(Z0);
    return -1;
}

static uint64_t rng_state = 0x9e3779b97f4a7c15ULL;
static uint32_t rnd(void) {
    rng_state ^= rng_state << 7;
    rng_state ^= rng_state >> 9;
    return (uint32_t)rng_state;
}

static int score_pair(int n, const uint8_t *qv, const uint8_t *Fv) {
    int score = 0;
    for (int x = 1; x < n; x++) if (qv[x] == 0 && Fv[x] == 0) score++;
    return score;
}

/* WalkSAT-style partner search. qcoeff is an F2 ANF array. Returns the
 * number of remaining common zeros; 0 means a partner was found. */
static int search_partner(int N, int d, const uint8_t *qcoeff, uint8_t *Fbest,
                          int restarts, int steps) {
    int n = 1 << N;
    uint8_t *qv = (uint8_t *)malloc(n);
    memcpy(qv, qcoeff, n);
    zeta_f2(N, qv);
    int *mons = (int *)malloc(sizeof(int) * n);
    int D = 0;
    for (int m = 1; m < n; m++) if (popcnt((uint32_t)m) <= d) mons[D++] = m;
    int *viol = (int *)malloc(sizeof(int) * n);
    uint8_t *Fc = (uint8_t *)calloc(n, 1);
    uint8_t *Fv = (uint8_t *)malloc(n);
    int best = n + 1;
    memset(Fbest, 0, n);

    /* Structured seeds: F = sum x_i, F = e_2, F = e_d, then random. */
    for (int rst = 0; rst < restarts; rst++) {
        memset(Fc, 0, n);
        if (rst == 0) {
            for (int i = 0; i < N; i++) Fc[1 << i] = 1;
        } else if (rst == 1 && d >= 2) {
            for (int i = 0; i < N; i++) for (int j = 0; j < i; j++)
                Fc[(1 << i) | (1 << j)] = 1;
        } else if (rst == 2) {
            for (int i = 0; i < D; i++) if (popcnt((uint32_t)mons[i]) == d)
                Fc[mons[i]] = (uint8_t)(1 + (rnd() % 2));
        } else {
            for (int i = 0; i < D; i++) Fc[mons[i]] = (uint8_t)(rnd() % 3);
        }
        memcpy(Fv, Fc, n);
        zeta_f3(N, Fv);
        int cur = score_pair(n, qv, Fv);
        for (int st = 0; st < steps && cur > 0; st++) {
            int nv = 0;
            for (int x = 1; x < n; x++) if (qv[x] == 0 && Fv[x] == 0) viol[nv++] = x;
            if (nv == 0) { cur = 0; break; }
            int x = viol[rnd() % nv];
            /* Candidate monomials: submasks of x of degree 1..d. */
            int best_m = -1, best_sc = cur;
            uint8_t best_val = 0;
            int trials = 0;
            for (uint32_t s = (uint32_t)x; s; s = (s - 1) & (uint32_t)x) {
                if (popcnt(s) > d) continue;
                uint8_t old = Fc[s];
                for (uint8_t neu = 0; neu < 3; neu++) {
                    if (neu == old) continue;
                    Fc[s] = neu;
                    memcpy(Fv, Fc, n);
                    zeta_f3(N, Fv);
                    int sc = score_pair(n, qv, Fv);
                    if (sc < best_sc || (sc == best_sc && (rnd() & 1))) {
                        best_sc = sc; best_m = (int)s; best_val = neu;
                    }
                    trials++;
                    if (trials > 48) break;
                }
                Fc[s] = old;
                if (trials > 48) break;
            }
            if (best_m < 0 || (best_sc >= cur && (rnd() % 8) != 0)) {
                /* Random sideways/uphill kick. */
                int mi = mons[rnd() % D];
                Fc[mi] = (uint8_t)((Fc[mi] + 1 + (rnd() % 2)) % 3);
            } else {
                Fc[best_m] = best_val;
            }
            memcpy(Fv, Fc, n);
            zeta_f3(N, Fv);
            cur = score_pair(n, qv, Fv);
            if (cur < best) {
                best = cur;
                memcpy(Fbest, Fc, n);
                if (best == 0) {
                    free(qv); free(mons); free(viol); free(Fc); free(Fv);
                    return 0;
                }
            }
        }
        if (cur < best) { best = cur; memcpy(Fbest, Fc, n); }
    }
    free(qv); free(mons); free(viol); free(Fc); free(Fv);
    return best;
}

/* Symmetric elementary evaluations: e_k(w) mod p. */
static int e_mod(int w, int k, int p) {
    /* Lucas / Pascal mod p */
    int C[64];
    memset(C, 0, sizeof(C));
    C[0] = 1;
    for (int i = 1; i <= w; i++) {
        for (int j = i; j >= 1; j--) C[j] = (C[j] + C[j - 1]) % p;
    }
    return C[k] % p;
}

/* Exhaustive symmetric scan: max N such that some degree-d symmetric pair
 * covers weights 1..N. Also writes one witness at the maximum. */
static int scan_W(int d, int Nmax, int *bestN, int *qmask, int *Fcoeff) {
    int qcount = 1 << d;          /* bits for e1..ed */
    int fcount = 1;
    for (int i = 0; i < d; i++) fcount *= 3;
    int best = 0;
    int bq = 0, bF[16];
    memset(bF, 0, sizeof(bF));
    for (int fi = 0; fi < fcount; fi++) {
        int Fc[16];
        int t = fi;
        Fc[0] = 0;
        for (int k = 1; k <= d; k++) { Fc[k] = t % 3; t /= 3; }
        /* For each N, check if some q covers. Scan N downward from Nmax. */
        for (int N = Nmax; N > best; N--) {
            int found = 0, foundq = 0;
            for (int qm = 0; qm < qcount && !found; qm++) {
                int ok = 1;
                for (int w = 1; w <= N; w++) {
                    int qv = 0, Fv = 0;
                    for (int k = 1; k <= d; k++) {
                        if (qm & (1 << (k - 1))) qv ^= e_mod(w, k, 2);
                        Fv = (Fv + Fc[k] * e_mod(w, k, 3)) % 3;
                    }
                    if (qv == 0 && Fv == 0) { ok = 0; break; }
                }
                if (ok) { found = 1; foundq = qm; }
            }
            if (found) {
                best = N; bq = foundq;
                for (int k = 0; k <= d; k++) bF[k] = Fc[k];
                break;
            }
        }
    }
    *bestN = best;
    *qmask = bq;
    for (int k = 0; k <= d; k++) Fcoeff[k] = bF[k];
    return best;
}

static void read_u8(uint8_t *a, int n) {
    if ((int)fread(a, 1, n, stdin) != n) die("short stdin");
}

int main(int argc, char **argv) {
    if (argc < 2) die("usage: wave58a_core CMD ...");
    if (!strcmp(argv[1], "rank")) {
        int N = atoi(argv[2]), k = atoi(argv[3]);
        int n = 1 << N;
        uint8_t *mask = (uint8_t *)malloc(n);
        read_u8(mask, n);
        printf("%d\n", rank_on_mask(N, k, mask));
        free(mask);
        return 0;
    }
    if (!strcmp(argv[1], "origindeg")) {
        int N = atoi(argv[2]), kmax = atoi(argv[3]);
        int n = 1 << N;
        uint8_t *Z = (uint8_t *)malloc(n);
        read_u8(Z, n);
        printf("%d\n", origin_degree(N, Z, kmax));
        free(Z);
        return 0;
    }
    if (!strcmp(argv[1], "search")) {
        int N = atoi(argv[2]), d = atoi(argv[3]);
        int restarts = argc > 4 ? atoi(argv[4]) : 8;
        int steps = argc > 5 ? atoi(argv[5]) : 4000;
        int seed = argc > 6 ? atoi(argv[6]) : 1;
        rng_state = 0x9e3779b97f4a7c15ULL ^ (uint64_t)seed * 0x100000001b3ULL;
        int n = 1 << N;
        uint8_t *q = (uint8_t *)malloc(n);
        uint8_t *F = (uint8_t *)malloc(n);
        read_u8(q, n);
        int best = search_partner(N, d, q, F, restarts, steps);
        printf("%d\n", best);
        fwrite(F, 1, n, stdout);
        free(q); free(F);
        return 0;
    }
    if (!strcmp(argv[1], "W")) {
        int d = atoi(argv[2]), Nmax = atoi(argv[3]);
        int best, qmask, Fc[16];
        scan_W(d, Nmax, &best, &qmask, Fc);
        printf("%d %d", best, qmask);
        for (int k = 0; k <= d; k++) printf(" %d", Fc[k]);
        printf("\n");
        return 0;
    }
    if (!strcmp(argv[1], "dim")) {
        printf("%d\n", dim_le(atoi(argv[2]), atoi(argv[3])));
        return 0;
    }
    die("unknown command");
    return 1;
}
