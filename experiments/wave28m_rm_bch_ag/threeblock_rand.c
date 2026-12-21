/* Three-block weak-OR search.
 *
 * Fix a ternary three-block polynomial F and solve the complete F2 system
 * q = 1 on every nonzero cell where F vanishes. This is necessary and
 * sufficient for that F, because q takes values in {0,1}.
 *
 * Build: gcc -O3 -march=native -o threeblock_rand threeblock_rand.c
 */
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

enum { MAXTYP = 64 };

static int C2[64][8], C3[64][8];
static uint64_t rng_state = 0xA0761D6478BD642FULL;
static uint64_t rnd(void) {
    uint64_t x = rng_state;
    x ^= x >> 12; x ^= x << 25; x ^= x >> 27;
    rng_state = x * 0x2545F4914F6CDD1DULL;
    return x;
}
static int binom_small(int n, int k) {
    if (k < 0 || n < 0 || k > n) return 0;
    int r = 1;
    for (int i = 1; i <= k; i++) r = r * (n - k + i) / i;
    return r;
}
static void init_binom(void) {
    for (int n = 0; n < 64; n++)
        for (int k = 0; k < 8; k++) {
            int b = binom_small(n, k);
            C2[n][k] = b & 1; C3[n][k] = b % 3;
        }
}

typedef struct { int e[3]; } Typ;

static int make_types(int d, Typ *T) {
    int nt = 0;
    for (int i = 0; i <= d; i++)
        for (int j = 0; j <= d - i; j++)
            for (int k = 0; k <= d - i - j; k++)
                if (i + j + k >= 1) {
                    T[nt].e[0] = i; T[nt].e[1] = j; T[nt].e[2] = k; nt++;
                }
    return nt;
}

static int mono2(int w0, int w1, int w2, Typ t) {
    return C2[w0][t.e[0]] & C2[w1][t.e[1]] & C2[w2][t.e[2]];
}
static int mono3(int w0, int w1, int w2, Typ t) {
    return (C3[w0][t.e[0]] * C3[w1][t.e[1]] * C3[w2][t.e[2]]) % 3;
}
static int eval2(int w0, int w1, int w2, const Typ *T, int nt, const uint8_t *q) {
    int s = 0;
    for (int t = 0; t < nt; t++) if (q[t] && mono2(w0, w1, w2, T[t])) s ^= 1;
    return s;
}
static int eval3(int w0, int w1, int w2, const Typ *T, int nt, const uint8_t *f) {
    int s = 0;
    for (int t = 0; t < nt; t++) s += f[t] * mono3(w0, w1, w2, T[t]);
    return s % 3;
}

/* Solve q = 1 on F-zero cells. nt <= 64. */
static int solve_q(int a, int b, int c, const Typ *T, int nt, const uint8_t *f, uint8_t *q) {
    uint64_t row[64];
    int piv[64];
    int rank = 0;
    memset(row, 0, sizeof row);
    for (int w0 = 0; w0 <= a; w0++)
        for (int w1 = 0; w1 <= b; w1++)
            for (int w2 = 0; w2 <= c; w2++) {
                if (!w0 && !w1 && !w2) continue;
                if (eval3(w0, w1, w2, T, nt, f) != 0) continue;
                uint64_t mask = 0;
                for (int t = 0; t < nt; t++)
                    if (mono2(w0, w1, w2, T[t])) mask |= 1ULL << t;
                uint64_t r = mask | (1ULL << nt); /* rhs = 1 */
                for (int i = 0; i < rank; i++)
                    if ((r >> piv[i]) & 1ULL) r ^= row[i];
                uint64_t vars = r & ((nt == 64) ? ~0ULL : ((1ULL << nt) - 1ULL));
                if (!vars) {
                    if ((r >> nt) & 1ULL) return 0;
                    continue;
                }
                int p = __builtin_ctzll(vars);
                for (int i = 0; i < rank; i++)
                    if ((row[i] >> p) & 1ULL) row[i] ^= r;
                piv[rank] = p;
                row[rank] = r;
                rank++;
            }
    memset(q, 0, (size_t)nt);
    for (int i = 0; i < rank; i++) q[piv[i]] = (uint8_t)((row[i] >> nt) & 1ULL);
    /* free variables stay 0; verify */
    for (int w0 = 0; w0 <= a; w0++)
        for (int w1 = 0; w1 <= b; w1++)
            for (int w2 = 0; w2 <= c; w2++) {
                if (!w0 && !w1 && !w2) continue;
                if (eval3(w0, w1, w2, T, nt, f) == 0 && eval2(w0, w1, w2, T, nt, q) == 0)
                    return 0;
            }
    return 1;
}

static void set_symmetric_seed(int d, const Typ *T, int nt, uint8_t *f, const int *coeff3) {
    /* coeff3[k] = coefficient of e_k(total), k=1..d */
    memset(f, 0, (size_t)nt);
    for (int t = 0; t < nt; t++) {
        int deg = T[t].e[0] + T[t].e[1] + T[t].e[2];
        f[t] = (uint8_t)coeff3[deg];
    }
}

static void print_hit(int N, int a, int b, int c, const Typ *T, int nt,
                      const uint8_t *q, const uint8_t *f) {
    printf("HIT N=%d sizes=(%d,%d,%d)\nQ", N, a, b, c);
    for (int t = 0; t < nt; t++) if (q[t])
        printf(" 1:(%d,%d,%d)", T[t].e[0], T[t].e[1], T[t].e[2]);
    printf("\nF");
    for (int t = 0; t < nt; t++) if (f[t])
        printf(" %d:(%d,%d,%d)", f[t], T[t].e[0], T[t].e[1], T[t].e[2]);
    printf("\n");
    fflush(stdout);
}

int main(int argc, char **argv) {
    init_binom();
    int d = argc > 1 ? atoi(argv[1]) : 4;
    int N = argc > 2 ? atoi(argv[2]) : 37;
    int trials = argc > 3 ? atoi(argv[3]) : 20000;
    Typ T[MAXTYP];
    int nt = make_types(d, T);
    printf("threeblock_rand d=%d N=%d types=%d trials/shape=%d\n", d, N, nt, trials);
    fflush(stdout);
    clock_t t0 = clock();
    uint8_t q[MAXTYP], f[MAXTYP];
    int shapes = 0, hits = 0;

    int seeds3[4][5] = {
        {0, 0, 2, 1, 0}, /* 2 e2 + e3 */
        {0, 0, 1, 2, 0},
        {0, 1, 1, 1, 0},
        {0, 0, 1, 1, 0},
    };
    int seeds4[4][5] = {
        {0, 0, 1, 1, 1}, /* e2+e3+e4 */
        {0, 1, 1, 1, 1},
        {0, 0, 2, 1, 1},
        {0, 1, 0, 1, 2},
    };

    for (int a = 1; a <= N - 2; a++)
        for (int b = a; b <= N - a - 1; b++) {
            int c = N - a - b;
            if (c < b) continue;
            shapes++;
            int (*seeds)[5] = (d == 3) ? seeds3 : seeds4;
            for (int s = 0; s < 4; s++) {
                set_symmetric_seed(d, T, nt, f, seeds[s]);
                if (solve_q(a, b, c, T, nt, f, q)) {
                    print_hit(N, a, b, c, T, nt, q, f); hits++; goto done;
                }
            }
            for (int tr = 0; tr < trials; tr++) {
                for (int t = 0; t < nt; t++) f[t] = (uint8_t)(rnd() % 3);
                if (solve_q(a, b, c, T, nt, f, q)) {
                    print_hit(N, a, b, c, T, nt, q, f); hits++; goto done;
                }
                for (int step = 0; step < 6; step++) {
                    int bit = (int)(rnd() % (uint64_t)nt);
                    f[bit] = (uint8_t)(rnd() % 3);
                    if (solve_q(a, b, c, T, nt, f, q)) {
                        print_hit(N, a, b, c, T, nt, q, f); hits++; goto done;
                    }
                }
            }
            if ((clock() - t0) / CLOCKS_PER_SEC > 170) goto done;
        }
done:
    printf("SUMMARY hits=%d shapes=%d time=%.2fs\n", hits, shapes,
           (double)(clock() - t0) / CLOCKS_PER_SEC);
    return hits ? 0 : 1;
}
