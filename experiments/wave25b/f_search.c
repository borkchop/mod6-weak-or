/* Given a binary q (coeff file), local-search a ternary F of degree <= d.
 * usage: f_search N degQ degF q.coeff seconds seed
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>

#define MAXN 16
#define MAXM (1 << MAXN)
#define MAXMON 4096

static int N, DQ, DF, NM;
static uint8_t qtab[MAXM];
static uint32_t zeros[MAXM];
static int NZ;
static uint32_t mon[MAXMON];
static uint8_t fc[MAXMON], best[MAXMON];
static uint32_t rngs = 1;
static uint32_t rnd(void) { rngs = rngs * 1664525u + 1013904223u; return rngs; }

static int popcnt(uint32_t x) { return __builtin_popcount(x); }

static int load_q(const char *path) {
    FILE *f = fopen(path, "r");
    if (!f) return -1;
    memset(qtab, 0, sizeof qtab);
    unsigned m, c;
    while (fscanf(f, "%u %u", &m, &c) == 2) {
        if (m && m < (1u << N) && popcnt(m) <= DQ) qtab[m] = c & 1;
    }
    fclose(f);
    return 0;
}

static uint8_t eval2(uint32_t x) {
    uint8_t s = 0; uint32_t m = x;
    while (1) { s ^= qtab[m]; if (!m) break; m = (m - 1) & x; }
    return s;
}

static int eval3(uint32_t x) {
    int s = 0;
    for (int i = 0; i < NM; i++) if ((mon[i] & ~x) == 0) s += fc[i];
    return s % 3;
}

static int score(void) {
    int bad = 0;
    for (int i = 0; i < NZ; i++) if (eval3(zeros[i]) == 0) bad++;
    return bad;
}

int main(int argc, char **argv) {
    if (argc < 7) {
        fprintf(stderr, "usage: %s N degQ degF q.coeff seconds seed\n", argv[0]);
        return 2;
    }
    N = atoi(argv[1]); DQ = atoi(argv[2]); DF = atoi(argv[3]);
    int seconds = atoi(argv[5]);
    rngs = (uint32_t)atoi(argv[6]) | 1u;
    if (N > MAXN || load_q(argv[4])) return 2;
    NM = 0;
    for (uint32_t m = 1; m < (1u << N); m++)
        if (popcnt(m) <= DF) mon[NM++] = m;
    NZ = 0;
    for (uint32_t x = 1; x < (1u << N); x++) if (eval2(x) == 0) zeros[NZ++] = x;
    for (int i = 0; i < NM; i++) fc[i] = rnd() % 3;
    int cur = score(), bests = cur;
    memcpy(best, fc, NM);
    time_t t0 = time(NULL);
    long steps = 0;
    printf("FSEARCH N=%d zeros=%d mons=%d start_bad=%d\n", N, NZ, NM, cur);
    while ((int)(time(NULL) - t0) < seconds && bests > 0) {
        steps++;
        int i = rnd() % NM;
        uint8_t old = fc[i];
        fc[i] = (fc[i] + 1 + (rnd() % 2)) % 3;
        int nxt = score();
        if (nxt <= cur || (rnd() % 50) == 0) {
            cur = nxt;
            if (cur < bests) {
                bests = cur;
                memcpy(best, fc, NM);
                printf("  best_bad=%d step=%ld\n", bests, steps);
                if (bests == 0) break;
            }
        } else fc[i] = old;
        if (steps % 5000 == 0) {
            for (int j = 0; j < NM; j++) fc[j] = rnd() % 3;
            cur = score();
        }
    }
    printf("DONE best_bad=%d steps=%ld\n", bests, steps);
    if (bests == 0) {
        FILE *f = fopen("/tmp/wave25b/fsearch.f", "w");
        for (int i = 0; i < NM; i++) if (best[i]) fprintf(f, "%u %u\n", mon[i], best[i]);
        fclose(f);
        return 0;
    }
    return 1;
}
