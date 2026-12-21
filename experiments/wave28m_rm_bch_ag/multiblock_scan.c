/* Multi-block weak-OR scan.
 *
 * Polynomials constant on block-weight tuples. Degree <= d means every
 * monomial e_{i1}(block1)*...*e_{ib}(blockb) has i1+...+ib <= d.
 *
 * Modes:
 *   d=3, exhaustive q, solve F=1 on Z(q)   (sufficient, fast)
 *   d=4, random/structured q, solve F=1
 *
 * Build: gcc -O3 -march=native -o multiblock_scan multiblock_scan.c
 */
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

enum { MAXB = 4, MAXD = 4, MAXTYP = 80, MAXCELL = 4096 };

static int C2[64][8], C3[64][8];
static uint64_t rng_state = 0xD1B54A32D192ED03ULL;

static uint64_t rnd(void) {
    uint64_t x = rng_state;
    x ^= x >> 12; x ^= x << 25; x ^= x >> 27;
    rng_state = x * 0x2545F4914F6CDD1DULL;
    return x;
}

static int binom_small(int n, int k) {
    if (k < 0 || k > n || n < 0) return 0;
    int r = 1;
    for (int i = 1; i <= k; i++) r = r * (n - k + i) / i;
    return r;
}

static void init_binom(void) {
    for (int n = 0; n < 64; n++)
        for (int k = 0; k < 8; k++) {
            int b = binom_small(n, k);
            C2[n][k] = b & 1;
            C3[n][k] = b % 3;
        }
}

typedef struct { int e[MAXB]; } Typ;

static int gen_types_rec(int d, int b, int idx, int left, int *cur, Typ *T, int *nt) {
    if (idx == b) {
        if (left < d) { /* total degree = d-left, already placed; accept if >=1 */
            int sum = 0;
            for (int i = 0; i < b; i++) sum += cur[i];
            if (sum >= 1 && sum <= d) {
                for (int i = 0; i < b; i++) T[*nt].e[i] = cur[i];
                (*nt)++;
            }
        }
        return 0;
    }
    for (int v = 0; v <= left; v++) {
        cur[idx] = v;
        gen_types_rec(d, b, idx + 1, left - v, cur, T, nt);
    }
    return 0;
}

static int make_types(int d, int b, Typ *T) {
    int nt = 0, cur[MAXB] = {0};
    gen_types_rec(d, b, 0, d, cur, T, &nt);
    return nt;
}

static int mono2(const int *w, const Typ *t, int b) {
    int p = 1;
    for (int i = 0; i < b; i++) p &= C2[w[i]][t->e[i]];
    return p;
}
static int mono3(const int *w, const Typ *t, int b) {
    int p = 1;
    for (int i = 0; i < b; i++) p = (p * C3[w[i]][t->e[i]]) % 3;
    return p;
}

static int eval2(const int *w, int b, const Typ *T, int nt, const uint8_t *q) {
    int s = 0;
    for (int t = 0; t < nt; t++) if (q[t] && mono2(w, &T[t], b)) s ^= 1;
    return s;
}
static int eval3(const int *w, int b, const Typ *T, int nt, const uint8_t *f) {
    int s = 0;
    for (int t = 0; t < nt; t++) s += f[t] * mono3(w, &T[t], b);
    return s % 3;
}

/* Enumerate weight cells. */
static int ncells(const int *sz, int b) {
    int n = 1;
    for (int i = 0; i < b; i++) n *= (sz[i] + 1);
    return n;
}

static void cell_weight(int idx, const int *sz, int b, int *w) {
    for (int i = 0; i < b; i++) {
        int base = sz[i] + 1;
        w[i] = idx % base;
        idx /= base;
    }
}

static int is_origin(const int *w, int b) {
    for (int i = 0; i < b; i++) if (w[i]) return 0;
    return 1;
}

/* Solve F = 1 on listed zero cells over F3. */
static int solve_F_ones(int b, const Typ *T, int nt,
                        int zeros[][MAXB], int nz, uint8_t *f) {
    int cols = nt + 1;
    int8_t *A = calloc((size_t)nz * (size_t)cols, 1);
    if (!A) return 0;
    for (int r = 0; r < nz; r++) {
        for (int t = 0; t < nt; t++)
            A[r * cols + t] = (int8_t)mono3(zeros[r], &T[t], b);
        A[r * cols + nt] = 1;
    }
    int rank = 0, pivcol[MAXTYP];
    for (int c = 0; c < nt && rank < nz; c++) {
        int piv = -1;
        for (int r = rank; r < nz; r++) if (A[r * cols + c]) { piv = r; break; }
        if (piv < 0) continue;
        if (piv != rank)
            for (int j = c; j < cols; j++) {
                int8_t tmp = A[rank * cols + j];
                A[rank * cols + j] = A[piv * cols + j];
                A[piv * cols + j] = tmp;
            }
        if (A[rank * cols + c] == 2)
            for (int j = c; j < cols; j++)
                A[rank * cols + j] = (int8_t)((2 * A[rank * cols + j]) % 3);
        for (int r = 0; r < nz; r++) {
            if (r == rank) continue;
            int fct = A[r * cols + c];
            if (!fct) continue;
            for (int j = c; j < cols; j++) {
                int v = A[r * cols + j] - fct * A[rank * cols + j];
                v %= 3; if (v < 0) v += 3;
                A[r * cols + j] = (int8_t)v;
            }
        }
        pivcol[rank++] = c;
    }
    for (int r = rank; r < nz; r++) {
        int z = 1;
        for (int c = 0; c < nt; c++) if (A[r * cols + c]) { z = 0; break; }
        if (z && A[r * cols + nt]) { free(A); return 0; }
    }
    memset(f, 0, (size_t)nt);
    for (int i = 0; i < rank; i++) f[pivcol[i]] = (uint8_t)A[i * cols + nt];
    free(A);
    return 1;
}

static int covers(const int *sz, int b, const Typ *T, int nt,
                  const uint8_t *q, const uint8_t *f) {
    int nc = ncells(sz, b), w[MAXB];
    for (int i = 0; i < nc; i++) {
        cell_weight(i, sz, b, w);
        if (is_origin(w, b)) continue;
        if (eval2(w, b, T, nt, q) == 0 && eval3(w, b, T, nt, f) == 0) return 0;
    }
    return 1;
}

static void print_poly(const char *name, int b, const Typ *T, int nt, const uint8_t *c) {
    printf("%s", name);
    for (int t = 0; t < nt; t++) if (c[t]) {
        printf(" %d:(", c[t]);
        for (int i = 0; i < b; i++) printf("%d%s", T[t].e[i], i + 1 == b ? "" : ",");
        printf(")");
    }
    printf("\n");
}

static int try_q(const int *sz, int b, const Typ *T, int nt, const uint8_t *q,
                 uint8_t *f) {
    int zeros[MAXCELL][MAXB], nz = 0, w[MAXB];
    int nc = ncells(sz, b);
    if (nc > MAXCELL) return 0;
    for (int i = 0; i < nc; i++) {
        cell_weight(i, sz, b, w);
        if (is_origin(w, b)) continue;
        if (eval2(w, b, T, nt, q) == 0) {
            memcpy(zeros[nz], w, sizeof(int) * (size_t)b);
            nz++;
        }
    }
    if (nz == 0) { memset(f, 0, (size_t)nt); return 1; }
    if (!solve_F_ones(b, T, nt, zeros, nz, f)) return 0;
    return covers(sz, b, T, nt, q, f);
}

static int exhaustive_q(const int *sz, int b, int d, uint8_t *qbest, uint8_t *fbest,
                        Typ *Tbest, int *ntbest) {
    Typ T[MAXTYP];
    int nt = make_types(d, b, T);
    if (nt > 20) return 0; /* 2^20 = 1e6, ok; above too big */
    uint8_t q[MAXTYP], f[MAXTYP];
    uint64_t total = 1ULL << nt;
    for (uint64_t mask = 1; mask < total; mask++) {
        for (int t = 0; t < nt; t++) q[t] = (mask >> t) & 1ULL;
        if (try_q(sz, b, T, nt, q, f)) {
            memcpy(qbest, q, (size_t)nt);
            memcpy(fbest, f, (size_t)nt);
            memcpy(Tbest, T, sizeof(Typ) * (size_t)nt);
            *ntbest = nt;
            return 1;
        }
    }
    return 0;
}

static int random_q(const int *sz, int b, int d, int trials,
                    uint8_t *qbest, uint8_t *fbest, Typ *Tbest, int *ntbest) {
    Typ T[MAXTYP];
    int nt = make_types(d, b, T);
    uint8_t q[MAXTYP], f[MAXTYP];
    /* include the fully-symmetric seed lifted to blocks: all types with
       total degree k present equally if they are pure powers? skip */
    for (int tr = 0; tr < trials; tr++) {
        for (int t = 0; t < nt; t++) q[t] = (uint8_t)(rnd() & 1ULL);
        /* force at least one top monomial */
        q[rnd() % nt] = 1;
        if (try_q(sz, b, T, nt, q, f)) {
            memcpy(qbest, q, (size_t)nt);
            memcpy(fbest, f, (size_t)nt);
            memcpy(Tbest, T, sizeof(Typ) * (size_t)nt);
            *ntbest = nt;
            return 1;
        }
    }
    /* structured: q depends on total weight only, i.e. all block-symmetric
       monomials of a given degree pattern matching elementary symmetric.
       Build q = e2+e4 of total weight by expanding. */
    memset(q, 0, sizeof q);
    /* Mark every type whose exponents sum to 2 or 4, coefficient = multinomial?
       For total-weight elementary symmetric, the coefficient of
       prod e_{k_i}(block i) is 1 if sum k_i = k and we take e_k of the union,
       because e_k(union) = sum_{k1+...+kb=k} prod e_{ki}. Over F2 this is exact. */
    for (int t = 0; t < nt; t++) {
        int sum = 0;
        for (int i = 0; i < b; i++) sum += T[t].e[i];
        if (sum == 2 || sum == 4 || sum == 1 || sum == 3) {
            /* try a few symmetric seeds outside the loop */
        }
    }
    int seeds[4][5] = {
        {1,1,1,1,0}, /* e1+e2+e3+e4 */
        {0,1,0,1,0}, /* e2+e4 */
        {1,1,1,0,0},
        {0,1,1,1,0}
    };
    for (int s = 0; s < 4; s++) {
        memset(q, 0, sizeof q);
        for (int t = 0; t < nt; t++) {
            int sum = 0;
            for (int i = 0; i < b; i++) sum += T[t].e[i];
            if (sum >= 1 && sum <= d && seeds[s][sum - 1]) q[t] = 1;
        }
        if (try_q(sz, b, T, nt, q, f)) {
            memcpy(qbest, q, (size_t)nt);
            memcpy(fbest, f, (size_t)nt);
            memcpy(Tbest, T, sizeof(Typ) * (size_t)nt);
            *ntbest = nt;
            return 1;
        }
    }
    *ntbest = nt;
    memcpy(Tbest, T, sizeof(Typ) * (size_t)nt);
    return 0;
}

static void print_sizes(const int *sz, int b) {
    printf("(");
    for (int i = 0; i < b; i++) printf("%d%s", sz[i], i + 1 == b ? "" : ",");
    printf(")");
}

int main(int argc, char **argv) {
    init_binom();
    int d = argc > 1 ? atoi(argv[1]) : 3;
    int N = argc > 2 ? atoi(argv[2]) : 28;
    int b = argc > 3 ? atoi(argv[3]) : 3;
    int trials = argc > 4 ? atoi(argv[4]) : 20000;
    clock_t t0 = clock();
    Typ Ttmp[MAXTYP];
    int nt = make_types(d, b, Ttmp);
    printf("multiblock d=%d N=%d blocks=%d types=%d trials=%d\n", d, N, b, nt, trials);
    fflush(stdout);

    uint8_t qb[MAXTYP], fb[MAXTYP];
    Typ Tb[MAXTYP];
    int ntb = 0;
    int hits = 0, shapes = 0;

    /* enumerate nondecreasing block sizes summing to N, each >=1 */
    int sz[MAXB];
    /* recursive generation */
    int stack_idx[MAXB];
    (void)stack_idx;

    /* iterative nested loops up to b=4 */
    int maxs = N - (b - 1);
    if (b == 3) {
        for (int a = 1; a <= maxs; a++)
            for (int c = a; c <= maxs; c++) {
                int e = N - a - c;
                if (e < c) continue;
                sz[0] = a; sz[1] = c; sz[2] = e;
                shapes++;
                int ok = (nt <= 20) ? exhaustive_q(sz, b, d, qb, fb, Tb, &ntb)
                                    : random_q(sz, b, d, trials, qb, fb, Tb, &ntb);
                if (ok) {
                    printf("HIT N=%d sizes=", N); print_sizes(sz, b); printf("\n");
                    print_poly("Q", b, Tb, ntb, qb);
                    print_poly("F", b, Tb, ntb, fb);
                    hits++;
                    goto done;
                }
                if ((clock() - t0) / CLOCKS_PER_SEC > 170) goto done;
            }
    } else if (b == 4) {
        for (int a = 1; a <= maxs; a++)
            for (int c = a; c <= maxs; c++)
                for (int e = c; e <= maxs; e++) {
                    int f4 = N - a - c - e;
                    if (f4 < e) continue;
                    sz[0] = a; sz[1] = c; sz[2] = e; sz[3] = f4;
                    shapes++;
                    int ok = random_q(sz, b, d, trials, qb, fb, Tb, &ntb);
                    if (ok) {
                        printf("HIT N=%d sizes=", N); print_sizes(sz, b); printf("\n");
                        print_poly("Q", b, Tb, ntb, qb);
                        print_poly("F", b, Tb, ntb, fb);
                        hits++;
                        goto done;
                    }
                    if ((clock() - t0) / CLOCKS_PER_SEC > 170) goto done;
                }
    } else if (b == 2) {
        for (int a = 1; a <= N / 2; a++) {
            sz[0] = a; sz[1] = N - a;
            shapes++;
            int ok = (nt <= 20) ? exhaustive_q(sz, b, d, qb, fb, Tb, &ntb)
                                : random_q(sz, b, d, trials, qb, fb, Tb, &ntb);
            if (ok) {
                printf("HIT N=%d sizes=", N); print_sizes(sz, b); printf("\n");
                print_poly("Q", b, Tb, ntb, qb);
                print_poly("F", b, Tb, ntb, fb);
                hits++;
                goto done;
            }
        }
    }

done:
    printf("SUMMARY hits=%d shapes=%d time=%.2fs\n", hits, shapes,
           (double)(clock() - t0) / CLOCKS_PER_SEC);
    return hits ? 0 : 1;
}
