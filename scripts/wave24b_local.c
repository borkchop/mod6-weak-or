/* Unrestricted local search for d=3 weak-OR on N=28. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define N 28
#define D 3
#define LIMIT (1u << N)

static uint8_t QANF[LIMIT], FANF[LIMIT], QEV[LIMIT], FEV[LIMIT];
static uint32_t MONO[4096];
static int NM;
static uint64_t RNG = 0x9e3779b97f4a7c15ULL;

static uint64_t rnd(void) {
    RNG ^= RNG << 7;
    RNG ^= RNG >> 9;
    return RNG;
}
static double now(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return ts.tv_sec + ts.tv_nsec * 1e-9;
}

static void collect_monomials(void) {
    NM = 0;
    for (uint32_t m = 1; m < LIMIT; m++) {
        int k = __builtin_popcount(m);
        if (k >= 1 && k <= D) MONO[NM++] = m;
    }
}

static void mobius(void) {
    memcpy(QEV, QANF, LIMIT);
    memcpy(FEV, FANF, LIMIT);
    for (int i = 0; i < N; i++) {
        uint32_t bit = 1u << i, step = bit << 1;
        for (uint32_t base = 0; base < LIMIT; base += step) {
            uint8_t *q = QEV + base + bit, *q0 = QEV + base;
            uint8_t *f = FEV + base + bit, *f0 = FEV + base;
            for (uint32_t off = 0; off < bit; off++) {
                q[off] ^= q0[off];
                unsigned s = (unsigned)f[off] + (unsigned)f0[off];
                f[off] = (uint8_t)(s >= 3 ? s - 3 : s);
            }
        }
    }
}

static int count_bad(void) {
    int bad = 0;
    for (uint32_t m = 1; m < LIMIT; m++)
        if (QEV[m] == 0 && FEV[m] == 0) bad++;
    return bad;
}

static void load_seed(void) {
    memset(QANF, 0, LIMIT);
    memset(FANF, 0, LIMIT);
    for (int i = 0; i < NM; i++) {
        uint32_t m = MONO[i];
        if (m & (1u << 27)) continue;
        int k = __builtin_popcount(m);
        QANF[m] = 1;
        if (k == 2) FANF[m] = 1;
        if (k == 3) FANF[m] = 2;
    }
    /* give the extra bit a linear presence so the singleton is covered */
    QANF[1u << 27] = 1;
}

static void write_witness(const char *path) {
    FILE *fp = fopen(path, "w");
    int nq = 0, nf = 0;
    for (int i = 0; i < NM; i++) if (QANF[MONO[i]]) nq++;
    for (int i = 0; i < NM; i++) if (FANF[MONO[i]]) nf++;
    fprintf(fp, "%d %d\n%d\n", N, D, nq);
    for (int i = 0; i < NM; i++) if (QANF[MONO[i]]) {
        uint32_t m = MONO[i];
        fprintf(fp, "%d", __builtin_popcount(m));
        for (int b = 0; b < N; b++) if (m & (1u << b)) fprintf(fp, " %d", b);
        fprintf(fp, "\n");
    }
    fprintf(fp, "%d\n", nf);
    for (int i = 0; i < NM; i++) if (FANF[MONO[i]]) {
        uint32_t m = MONO[i];
        fprintf(fp, "%d %d", FANF[m], __builtin_popcount(m));
        for (int b = 0; b < N; b++) if (m & (1u << b)) fprintf(fp, " %d", b);
        fprintf(fp, "\n");
    }
    fclose(fp);
}

static void apply_q(uint32_t mono) {
    QANF[mono] ^= 1;
    uint32_t rest = (LIMIT - 1) ^ mono;
    uint32_t sub = 0;
    for (;;) {
        QEV[sub | mono] ^= 1;
        if (sub == rest) break;
        sub = (sub - rest) & rest;
    }
}
static void apply_f(uint32_t mono, int delta) {
    FANF[mono] = (uint8_t)((FANF[mono] + delta) % 3);
    uint32_t rest = (LIMIT - 1) ^ mono;
    uint32_t sub = 0;
    for (;;) {
        uint32_t s = sub | mono;
        unsigned v = FEV[s] + (unsigned)delta;
        FEV[s] = (uint8_t)(v >= 3 ? v - 3 : v);
        if (sub == rest) break;
        sub = (sub - rest) & rest;
    }
}

int main(int argc, char **argv) {
    double budget = argc > 1 ? atof(argv[1]) : 50.0;
    const char *out = argc > 2 ? argv[2] : "/tmp/wave24b_local_witness.txt";
    double t0 = now();
    collect_monomials();
    load_seed();
    mobius();
    int bad = count_bad();
    int best = bad;
    fprintf(stderr, "seed bad=%d monomials=%d\n", bad, NM);
    int steps = 0, accepts = 0;
    static uint8_t bestQ[LIMIT], bestF[LIMIT];
    memcpy(bestQ, QANF, LIMIT);
    memcpy(bestF, FANF, LIMIT);
    while (now() - t0 < budget) {
        int idx = (int)(rnd() % (uint64_t)NM);
        uint32_t mono = MONO[idx];
        int which = (int)(rnd() % 2);
        int delta = 0;
        int oldbad = bad;
        if (which == 0) apply_q(mono);
        else {
            delta = (rnd() & 1) ? 1 : 2;
            apply_f(mono, delta);
        }
        bad = count_bad();
        steps++;
        int accept = 0;
        if (bad <= oldbad) accept = 1;
        else {
            double temp = 12.0 * (1.0 - (now() - t0) / budget) + 0.1;
            double p = temp / (temp + (double)(bad - oldbad));
            if ((rnd() % 100000) < (uint64_t)(p * 100000.0)) accept = 1;
        }
        if (!accept) {
            if (which == 0) apply_q(mono);
            else apply_f(mono, (3 - delta) % 3);
            bad = oldbad;
        } else {
            accepts++;
            if (bad < best) {
                best = bad;
                memcpy(bestQ, QANF, LIMIT);
                memcpy(bestF, FANF, LIMIT);
                fprintf(stderr, "best bad=%d step=%d acc=%d t=%.2f\n",
                        best, steps, accepts, now() - t0);
                if (best == 0) break;
            }
        }
        if ((steps & 63) == 0) {
            mobius();
            bad = count_bad();
        }
    }
    memcpy(QANF, bestQ, LIMIT);
    memcpy(FANF, bestF, LIMIT);
    write_witness(out);
    printf("LOCAL_DONE best=%d steps=%d accepts=%d\n", best, steps, accepts);
    return best == 0 ? 0 : 1;
}
