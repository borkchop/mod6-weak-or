/* Exhaustive two-block weak-OR scan for small degree.
 *
 * A two-block pair is constant on block-weight pairs (wA, wB).
 * Evaluation: sum c_{ij} * C(wA,i) * C(wB,j).
 *
 * Build: gcc -O3 -march=native -o twoblock_scan twoblock_scan.c
 */
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

static int C2[80][8];
static int C3[80][8];

static int binom_small(int n, int k) {
    if (k < 0 || k > n) return 0;
    int r = 1;
    for (int i = 1; i <= k; i++) r = r * (n - k + i) / i;
    return r;
}

static void init_binom(void) {
    for (int n = 0; n < 80; n++) {
        for (int k = 0; k < 8; k++) {
            int b = binom_small(n, k);
            C2[n][k] = b & 1;
            C3[n][k] = b % 3;
        }
    }
}

typedef struct { int i, j; } Typ;

static int make_types(int d, Typ *T) {
    int n = 0;
    for (int s = 1; s <= d; s++)
        for (int i = 0; i <= s; i++) {
            T[n].i = i;
            T[n].j = s - i;
            n++;
        }
    return n;
}

static int eval2(int wA, int wB, const Typ *T, int nt, const int *c) {
    int s = 0;
    for (int t = 0; t < nt; t++)
        if (c[t]) s ^= C2[wA][T[t].i] & C2[wB][T[t].j];
    return s;
}

static int eval3(int wA, int wB, const Typ *T, int nt, const int *c) {
    int s = 0;
    for (int t = 0; t < nt; t++)
        s += c[t] * C3[wA][T[t].i] * C3[wB][T[t].j];
    return s % 3;
}

/* Incremental F2 rank: add equation <row, q> = 1. Return 0 if inconsistent. */
typedef struct {
    int nt;
    uint64_t row[64];
    int piv[64];
    int rank;
} F2Sys;

static void f2_reset(F2Sys *S, int nt) {
    S->nt = nt;
    S->rank = 0;
    memset(S->row, 0, sizeof S->row);
    for (int i = 0; i < 64; i++) S->piv[i] = -1;
}

static int f2_add(F2Sys *S, uint64_t mask, int rhs) {
    /* mask bit t is coefficient of type t; bit nt is rhs */
    uint64_t r = mask | ((uint64_t)rhs << S->nt);
    for (int i = 0; i < S->rank; i++) {
        int p = S->piv[i];
        if ((r >> p) & 1ULL) r ^= S->row[i];
    }
    uint64_t vars = r & ((1ULL << S->nt) - 1ULL);
    if (!vars) return ((r >> S->nt) & 1ULL) == 0;
    int p = __builtin_ctzll(vars);
    /* reduce existing rows */
    for (int i = 0; i < S->rank; i++)
        if ((S->row[i] >> p) & 1ULL) S->row[i] ^= r;
    S->piv[S->rank] = p;
    S->row[S->rank] = r;
    S->rank++;
    return 1;
}

static int f2_solve(const F2Sys *S, int *q) {
    memset(q, 0, (size_t)S->nt * sizeof(int));
    for (int i = 0; i < S->rank; i++) {
        int p = S->piv[i];
        q[p] = (int)((S->row[i] >> S->nt) & 1ULL);
    }
    return 1;
}

/* F3: solve F = 1 on given weight-pairs. Incomplete but fast. */
static int f3_solve_all_ones(int a, int b, const Typ *T, int nt,
                             const int *zA, const int *zB, int nz, int *f) {
    int cols = nt + 1;
    int rows = nz;
    int8_t *A = calloc((size_t)rows * (size_t)cols, 1);
    if (!A) return 0;
    for (int r = 0; r < rows; r++) {
        for (int t = 0; t < nt; t++)
            A[r * cols + t] = (int8_t)((C3[zA[r]][T[t].i] * C3[zB[r]][T[t].j]) % 3);
        A[r * cols + nt] = 1;
    }
    int rank = 0;
    int pivcol[64];
    for (int c = 0; c < nt && rank < rows; c++) {
        int piv = -1;
        for (int r = rank; r < rows; r++)
            if (A[r * cols + c]) { piv = r; break; }
        if (piv < 0) continue;
        if (piv != rank) {
            for (int j = c; j < cols; j++) {
                int8_t tmp = A[rank * cols + j];
                A[rank * cols + j] = A[piv * cols + j];
                A[piv * cols + j] = tmp;
            }
        }
        if (A[rank * cols + c] == 2)
            for (int j = c; j < cols; j++)
                A[rank * cols + j] = (int8_t)((2 * A[rank * cols + j]) % 3);
        for (int r = 0; r < rows; r++) {
            if (r == rank) continue;
            int fct = A[r * cols + c];
            if (!fct) continue;
            for (int j = c; j < cols; j++) {
                int v = A[r * cols + j] - fct * A[rank * cols + j];
                v %= 3; if (v < 0) v += 3;
                A[r * cols + j] = (int8_t)v;
            }
        }
        pivcol[rank] = c;
        rank++;
    }
    for (int r = rank; r < rows; r++) {
        int all0 = 1;
        for (int c = 0; c < nt; c++) if (A[r * cols + c]) { all0 = 0; break; }
        if (all0 && A[r * cols + nt]) { free(A); return 0; }
    }
    memset(f, 0, (size_t)nt * sizeof(int));
    for (int i = 0; i < rank; i++) f[pivcol[i]] = A[i * cols + nt];
    free(A);
    return 1;
}

static int covers(int a, int b, const Typ *T, int nt, const int *q, const int *f) {
    for (int wA = 0; wA <= a; wA++)
        for (int wB = 0; wB <= b; wB++) {
            if (wA == 0 && wB == 0) continue;
            if (eval2(wA, wB, T, nt, q) == 0 && eval3(wA, wB, T, nt, f) == 0)
                return 0;
        }
    return 1;
}

static void print_wit(int d, int a, int b, const Typ *T, int nt,
                      const int *q, const int *f) {
    printf("WITNESS d=%d N=%d blocks=(%d,%d)\n", d, a + b, a, b);
    printf("Q");
    for (int t = 0; t < nt; t++)
        if (q[t]) printf(" %d:%d%d", q[t], T[t].i, T[t].j);
    printf("\nF");
    for (int t = 0; t < nt; t++)
        if (f[t]) printf(" %d:%d%d", f[t], T[t].i, T[t].j);
    printf("\n");
}

/* Complete search: enumerate F, solve q=1 on Z(F). */
static int scan_complete_F(int d, int a, int b, int *qout, int *fout, Typ *Tout, int *ntout) {
    Typ T[64];
    int nt = make_types(d, T);
    int f[64];
    int q[64];
    memset(f, 0, sizeof f);
    long long total = 1;
    for (int i = 0; i < nt; i++) total *= 3;
    int found = 0;
    for (long long idx = 1; idx < total; idx++) {
        long long x = idx;
        for (int t = 0; t < nt; t++) { f[t] = (int)(x % 3); x /= 3; }
        F2Sys S; f2_reset(&S, nt);
        int ok = 1;
        int zeros = 0;
        for (int wA = 0; wA <= a && ok; wA++)
            for (int wB = 0; wB <= b && ok; wB++) {
                if (wA == 0 && wB == 0) continue;
                if (eval3(wA, wB, T, nt, f) != 0) continue;
                zeros++;
                uint64_t mask = 0;
                for (int t = 0; t < nt; t++)
                    if (C2[wA][T[t].i] & C2[wB][T[t].j]) mask |= 1ULL << t;
                if (!f2_add(&S, mask, 1)) ok = 0;
            }
        if (!ok) continue;
        if (zeros == 0) continue; /* F never zero: then q can be 0, but q=0 is not a pair with F covering? if F never 0 on nonempty, any q works including 0. Weak-OR requires no common zero, so F never zero on nonempty is enough. But F(0)=0 always. If F never vanishes on nonempty, it is already a weak representation mod 3, hence mod 6. Degree of such F is at least something large typically. Keep it. */
        f2_solve(&S, q);
        if (!covers(a, b, T, nt, q, f)) continue;
        memcpy(qout, q, sizeof(int) * (size_t)nt);
        memcpy(fout, f, sizeof(int) * (size_t)nt);
        memcpy(Tout, T, sizeof(Typ) * (size_t)nt);
        *ntout = nt;
        found = 1;
        break;
    }
    return found;
}

/* Incomplete: enumerate q, solve F=1 on Z(q). */
static int scan_q_ones(int d, int a, int b, int *qout, int *fout, Typ *Tout, int *ntout) {
    Typ T[64];
    int nt = make_types(d, T);
    int q[64], f[64];
    int zA[4096], zB[4096];
    long long total = 1LL << nt;
    for (long long idx = 1; idx < total; idx++) {
        for (int t = 0; t < nt; t++) q[t] = (int)((idx >> t) & 1);
        int nz = 0;
        for (int wA = 0; wA <= a; wA++)
            for (int wB = 0; wB <= b; wB++) {
                if (wA == 0 && wB == 0) continue;
                if (eval2(wA, wB, T, nt, q) == 0) {
                    zA[nz] = wA; zB[nz] = wB; nz++;
                }
            }
        if (nz == 0) {
            memset(f, 0, sizeof(int) * (size_t)nt);
            memcpy(qout, q, sizeof(int) * (size_t)nt);
            memcpy(fout, f, sizeof(int) * (size_t)nt);
            memcpy(Tout, T, sizeof(Typ) * (size_t)nt);
            *ntout = nt;
            return 1;
        }
        if (!f3_solve_all_ones(a, b, T, nt, zA, zB, nz, f)) continue;
        if (!covers(a, b, T, nt, q, f)) continue;
        memcpy(qout, q, sizeof(int) * (size_t)nt);
        memcpy(fout, f, sizeof(int) * (size_t)nt);
        memcpy(Tout, T, sizeof(Typ) * (size_t)nt);
        *ntout = nt;
        return 1;
    }
    return 0;
}

int main(int argc, char **argv) {
    init_binom();
    int d = argc > 1 ? atoi(argv[1]) : 3;
    int Nmin = argc > 2 ? atoi(argv[2]) : 28;
    int Nmax = argc > 3 ? atoi(argv[3]) : 35;
    int mode = argc > 4 ? atoi(argv[4]) : 0; /* 0 complete-F if 3^nt small, else q-ones */
    clock_t t0 = clock();
    Typ Ttmp[64];
    int nt = make_types(d, Ttmp);
    long long fcount = 1;
    for (int i = 0; i < nt; i++) fcount *= 3;
    int use_complete = (mode == 0 && fcount <= 5000000LL) || mode == 1;
    printf("d=%d types=%d Fcount=%lld complete=%d N=%d..%d\n",
           d, nt, fcount, use_complete, Nmin, Nmax);
    int bestN = 0, bestA = 0, bestB = 0;
    int bq[64], bf[64];
    Typ bT[64];
    int bnt = 0;
    for (int N = Nmin; N <= Nmax; N++) {
        int hit = 0;
        for (int a = 1; a < N; a++) {
            int b = N - a;
            if (a > b) break; /* unordered, swap later if needed */
            int q[64], f[64];
            Typ T[64];
            int ntt = 0;
            int ok = use_complete ? scan_complete_F(d, a, b, q, f, T, &ntt)
                                  : scan_q_ones(d, a, b, q, f, T, &ntt);
            if (!ok && a != b) {
                ok = use_complete ? scan_complete_F(d, b, a, q, f, T, &ntt)
                                  : scan_q_ones(d, b, a, q, f, T, &ntt);
                if (ok) { int tmp = a; a = b; b = tmp; }
            }
            if (ok) {
                printf("HIT N=%d blocks=(%d,%d)\n", N, a, b);
                print_wit(d, a, b, T, ntt, q, f);
                hit = 1;
                if (N > bestN) {
                    bestN = N; bestA = a; bestB = b; bnt = ntt;
                    memcpy(bq, q, sizeof bq); memcpy(bf, f, sizeof bf); memcpy(bT, T, sizeof bT);
                }
                break;
            }
        }
        if (!hit) printf("MISS N=%d\n", N);
        fflush(stdout);
        double sec = (double)(clock() - t0) / CLOCKS_PER_SEC;
        if (sec > 170.0) { printf("TIME_CAP %.1fs\n", sec); break; }
    }
    printf("BEST N=%d blocks=(%d,%d) time=%.2fs\n", bestN, bestA, bestB,
           (double)(clock() - t0) / CLOCKS_PER_SEC);
    if (bestN) print_wit(d, bestA, bestB, bT, bnt, bq, bf);
    return bestN ? 0 : 1;
}
