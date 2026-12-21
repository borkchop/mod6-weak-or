/* Local search for low-degree mod-6 weak-OR pairs.
 * usage: local_search N deg seconds seed
 * Compile: gcc -O3 -march=native -o local_search local_search.c
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>

#define MAXN 20
#define MAXMON 8192

static int N, D, NM;
static uint32_t mon[MAXMON];
static uint8_t qc[MAXMON], fc[MAXMON];
static uint8_t best_qc[MAXMON], best_fc[MAXMON];

static uint32_t rng_state = 1;
static uint32_t rnd(void) {
    rng_state = rng_state * 1664525u + 1013904223u;
    return rng_state;
}

static int build_mons(void) {
    NM = 0;
    for (uint32_t m = 1; m < (1u << N); m++) {
        if (__builtin_popcount(m) <= D) mon[NM++] = m;
    }
    return NM;
}

static void random_poly(void) {
    for (int i = 0; i < NM; i++) {
        qc[i] = rnd() & 1;
        fc[i] = rnd() % 3;
    }
}

static int eval2(uint32_t x) {
    uint8_t s = 0;
    for (int i = 0; i < NM; i++) if ((mon[i] & ~x) == 0) s ^= qc[i];
    return s;
}
static int eval3(uint32_t x) {
    int s = 0;
    for (int i = 0; i < NM; i++) if ((mon[i] & ~x) == 0) s += fc[i];
    return s % 3;
}

static int score(void) {
    int bad = 0;
    uint32_t lim = 1u << N;
    for (uint32_t x = 1; x < lim; x++) {
        if (eval2(x) == 0 && eval3(x) == 0) bad++;
    }
    return bad;
}

static void dump(const char *qp, const char *fp) {
    FILE *q = fopen(qp, "w"), *f = fopen(fp, "w");
    for (int i = 0; i < NM; i++) {
        if (best_qc[i]) fprintf(q, "%u %u\n", mon[i], best_qc[i]);
        if (best_fc[i]) fprintf(f, "%u %u\n", mon[i], best_fc[i]);
    }
    fclose(q); fclose(f);
}

int main(int argc, char **argv) {
    if (argc < 5) {
        fprintf(stderr, "usage: %s N deg seconds seed\n", argv[0]);
        return 2;
    }
    N = atoi(argv[1]); D = atoi(argv[2]);
    int seconds = atoi(argv[3]);
    rng_state = (uint32_t)atoi(argv[4]) | 1u;
    if (N < 1 || N > MAXN || D < 1 || D > 4) return 2;
    build_mons();
    if (NM >= MAXMON) { fprintf(stderr, "too many monomials %d\n", NM); return 2; }

    time_t t0 = time(NULL);
    int best = 1 << 30;
    long steps = 0, accepts = 0;
    random_poly();
    int cur = score();
    best = cur;
    memcpy(best_qc, qc, NM);
    memcpy(best_fc, fc, NM);
    printf("start N=%d d=%d mons=%d bad=%d\n", N, D, NM, cur);

    while ((int)(time(NULL) - t0) < seconds) {
        steps++;
        int i = rnd() % NM;
        uint8_t oq = qc[i], of = fc[i];
        int which = rnd() % 3;
        if (which == 0) qc[i] ^= 1;
        else if (which == 1) fc[i] = (fc[i] + 1 + (rnd() & 1)) % 3;
        else { qc[i] ^= 1; fc[i] = (fc[i] + 1) % 3; }
        int nxt = score();
        int temp_ok = (nxt <= cur) || ((rnd() % 100) < 2);
        if (temp_ok) {
            cur = nxt;
            accepts++;
            if (cur < best) {
                best = cur;
                memcpy(best_qc, qc, NM);
                memcpy(best_fc, fc, NM);
                printf("best bad=%d step=%ld t=%ld\n", best, steps, (long)(time(NULL) - t0));
                fflush(stdout);
                if (best == 0) break;
            }
        } else {
            qc[i] = oq; fc[i] = of;
        }
        /* occasional restart */
        if (steps % 2000 == 0 && best > 0) {
            random_poly();
            cur = score();
        }
    }
    printf("DONE best_bad=%d steps=%ld accepts=%ld time=%ld\n",
           best, steps, accepts, (long)(time(NULL) - t0));
    dump("/tmp/wave25b/ls.q", "/tmp/wave25b/ls.f");
    return best == 0 ? 0 : 1;
}
