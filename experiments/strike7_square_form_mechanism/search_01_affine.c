/* Search the affine space of degree-<=D separators for a {0,1}-valued point.
 * Reads affine_sep stdout on stdin; argv: N qbits [seed] [restarts] [steps].
 * Incremental WalkSAT on F3 kernel coefficients. Prints SAT + VALS, or FAIL.
 * Not a proof of UNSAT. Hard alarm 170s.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <signal.h>
#include <unistd.h>

static int N, L, M, KAPPA, nC;
static int *monos, *part, *ker, *comp;
static char *qstr;
static uint8_t *pval, *kval;
static uint8_t *cur;
static int *asg;
static int score;
static uint32_t rng;
static volatile sig_atomic_t timed_out = 0;
static void on_alarm(int s) { (void)s; timed_out = 1; }

static uint32_t rnd(void) {
    rng = rng * 1664525u + 1013904223u;
    return rng;
}

static int eval_coef(const int *c, int x) {
    int s = c[0];
    for (int j = 1; j < M; j++)
        if ((x & monos[j]) == monos[j]) s += c[j];
    return s % 3;
}

static int build_monos_from_M(void) {
    int D = 0, cap = 1;
    while (cap != M && D < N) {
        D++;
        cap = 1;
        for (int d = 1; d <= D; d++) {
            int c = 1;
            for (int i = 1; i <= d; i++) c = c * (N - d + i) / i;
            cap += c;
        }
    }
    monos = malloc((size_t)M * sizeof(int));
    int m = 0;
    monos[m++] = 0;
    int idx[16];
    for (int d = 1; d <= D; d++) {
        for (int i = 0; i < d; i++) idx[i] = i;
        for (;;) {
            int mask = 0;
            for (int i = 0; i < d; i++) mask |= 1 << idx[i];
            monos[m++] = mask;
            int t = d - 1;
            while (t >= 0 && idx[t] == N - d + t) t--;
            if (t < 0) break;
            idx[t]++;
            for (int i = t + 1; i < d; i++) idx[i] = idx[i - 1] + 1;
        }
    }
    return m == M ? D : -1;
}

static int compute_score(void) {
    int s = 0;
    for (int i = 0; i < nC; i++) if (cur[i] == 2) s++;
    return s;
}

static void rebuild(void) {
    memcpy(cur, pval, (size_t)nC);
    for (int k = 0; k < KAPPA; k++) {
        int a = asg[k];
        if (!a) continue;
        const uint8_t *kv = kval + (size_t)k * nC;
        if (a == 1) {
            for (int i = 0; i < nC; i++) {
                int v = cur[i] + kv[i];
                cur[i] = (uint8_t)(v >= 3 ? v - 3 : v);
            }
        } else {
            for (int i = 0; i < nC; i++)
                cur[i] = (uint8_t)((cur[i] + 2 * kv[i]) % 3);
        }
    }
    score = compute_score();
}

/* delta score if kernel k is increased by d in {1,2} */
static int delta_score(int k, int d) {
    const uint8_t *kv = kval + (size_t)k * nC;
    int ds = 0;
    for (int i = 0; i < nC; i++) {
        int add = kv[i] * d;
        if (!add) continue;
        int old = cur[i];
        int nw = old + add;
        if (nw >= 3) nw -= 3;
        if (old == 2) ds--;
        if (nw == 2) ds++;
    }
    return ds;
}

static void apply_move(int k, int d) {
    const uint8_t *kv = kval + (size_t)k * nC;
    for (int i = 0; i < nC; i++) {
        int add = kv[i] * d;
        if (!add) continue;
        int old = cur[i];
        int nw = old + add;
        if (nw >= 3) nw -= 3;
        if (old == 2) score--;
        if (nw == 2) score++;
        cur[i] = (uint8_t)nw;
    }
    asg[k] = (asg[k] + d) % 3;
}

int main(int argc, char **argv) {
    signal(SIGALRM, on_alarm);
    alarm(170);
    if (argc < 3) return 1;
    N = atoi(argv[1]);
    qstr = argv[2];
    L = 1 << N;
    unsigned seed = argc > 3 ? (unsigned)atoi(argv[3]) : 1u;
    int restarts = argc > 4 ? atoi(argv[4]) : 20;
    int steps = argc > 5 ? atoi(argv[5]) : 4000;
    rng = seed ? seed : 1u;

    char tag[16];
    int rank, znz;
    if (scanf("%s", tag) != 1) return 1;
    if (!strcmp(tag, "UNSAT_LINEAR")) { printf("NO_SEPARATOR\n"); return 0; }
    if (strcmp(tag, "DIM")) return 1;
    if (scanf("%d %s %d %s %d %s %d", &KAPPA, tag, &rank, tag, &M, tag, &znz) != 7) return 1;
    if (build_monos_from_M() < 0) return 1;
    if (scanf("%s", tag) != 1 || strcmp(tag, "PART")) return 1;
    part = malloc((size_t)M * sizeof(int));
    for (int j = 0; j < M; j++) if (scanf("%d", &part[j]) != 1) return 1;
    int kclaim;
    if (scanf("%s %d", tag, &kclaim) != 2 || kclaim != KAPPA) return 1;
    ker = calloc((size_t)(KAPPA ? KAPPA : 1) * (size_t)M, sizeof(int));
    for (int i = 0; i < KAPPA; i++)
        for (int j = 0; j < M; j++)
            if (scanf("%d", &ker[i * M + j]) != 1) return 1;

    comp = malloc((size_t)L * sizeof(int));
    nC = 0;
    for (int x = 0; x < L; x++) if (qstr[x] == '1') comp[nC++] = x;
    pval = malloc((size_t)nC);
    kval = malloc((size_t)(KAPPA ? KAPPA : 1) * (size_t)nC);
    cur = malloc((size_t)nC);
    asg = calloc((size_t)(KAPPA ? KAPPA : 1), sizeof(int));
    for (int i = 0; i < nC; i++) pval[i] = (uint8_t)eval_coef(part, comp[i]);
    for (int k = 0; k < KAPPA; k++)
        for (int i = 0; i < nC; i++)
            kval[(size_t)k * nC + i] = (uint8_t)eval_coef(ker + k * M, comp[i]);

    int best = nC + 1;
    int *best_asg = calloc((size_t)(KAPPA ? KAPPA : 1), sizeof(int));
    for (int r = 0; r < restarts && !timed_out; r++) {
        for (int k = 0; k < KAPPA; k++) asg[k] = (int)(rnd() % 3);
        rebuild();
        for (int s = 0; s < steps && score && !timed_out; s++) {
            int best_k = -1, best_d = 0, best_ds = 1;
            int trials = KAPPA < 48 ? KAPPA : 48;
            for (int t = 0; t < trials; t++) {
                int k = (KAPPA < 48) ? t : (int)(rnd() % (unsigned)KAPPA);
                for (int d = 1; d <= 2; d++) {
                    int ds = delta_score(k, d);
                    if (ds < best_ds) { best_ds = ds; best_k = k; best_d = d; }
                }
            }
            if (best_k < 0 || (best_ds >= 0 && (rnd() % 5) == 0)) {
                int k = (int)(rnd() % (unsigned)(KAPPA ? KAPPA : 1));
                int d = 1 + (int)(rnd() % 2);
                apply_move(k, d);
            } else {
                apply_move(best_k, best_d);
            }
        }
        if (score < best) {
            best = score;
            memcpy(best_asg, asg, (size_t)KAPPA * sizeof(int));
        }
        if (best == 0) break;
    }

    if (best != 0) {
        printf("FAIL bestscore=%d DIM=%d COMP=%d timeout=%d\n", best, KAPPA, nC, (int)timed_out);
        return 0;
    }
    memcpy(asg, best_asg, (size_t)KAPPA * sizeof(int));
    rebuild();
    int *coef = malloc((size_t)M * sizeof(int));
    for (int j = 0; j < M; j++) coef[j] = part[j];
    for (int k = 0; k < KAPPA; k++)
        for (int j = 0; j < M; j++)
            coef[j] = (coef[j] + asg[k] * ker[k * M + j]) % 3;
    printf("SAT bestscore=0 DIM=%d COMP=%d\n", KAPPA, nC);
    printf("VALS ");
    for (int x = 0; x < L; x++) printf("%d", eval_coef(coef, x));
    printf("\n");
    return 0;
}
