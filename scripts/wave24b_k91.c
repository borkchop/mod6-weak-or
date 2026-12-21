/* S9-invariant weak-OR on K9 edges plus one extra bit (N=37), degree d.
 * Checks every unlabeled 9-vertex graph and both values of the extra bit.
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define MAXM 64
#define MAXG 300000
#define NV 9
#define NE 36
#define NVAR 37

static int DEG, NORB;
static int ED_U[NE], ED_V[NE], EIX[NV][NV];
static int *ORB1, *ORB2, *ORB3, *ORB4;       /* monomials without extra */
static int *XORB1, *XORB2, *XORB3;           /* monomials with extra, size 1..3 plus extra? */
/* Simpler: store orbit id for every monomial as we enumerate; use maps keyed by rank among combinations that include extra or not. */

static int NGRAPH;
static uint64_t GRAPH[MAXG]; /* 36-bit edge masks */
static uint32_t FEAT0[MAXG][MAXM]; /* extra=0 */
static uint32_t FEAT1[MAXG][MAXM]; /* extra=1 */

static int binom(int n, int k) {
    if (k < 0 || k > n) return 0;
    if (k > n - k) k = n - k;
    long long r = 1;
    for (int i = 1; i <= k; i++) r = r * (n - k + i) / i;
    return (int)r;
}
static int rank2(int i, int j) { return i * NE - i * (i + 1) / 2 + (j - i - 1); }
static int rank3(int a, int b, int c) { return binom(c, 3) + binom(b, 2) + a; }
static int rank4(int a, int b, int c, int d) { return binom(d, 4) + binom(c, 3) + binom(b, 2) + a; }

static void init_edges(void) {
    int e = 0;
    for (int i = 0; i < NV; i++)
        for (int j = i + 1; j < NV; j++) {
            ED_U[e] = i; ED_V[e] = j; EIX[i][j] = EIX[j][i] = e; e++;
        }
}

static int act_var(const int *perm, int v) {
    if (v == 36) return 36;
    int a = perm[ED_U[v]], b = perm[ED_V[v]];
    if (a > b) { int t = a; a = b; b = t; }
    return EIX[a][b];
}
static void sortk(int *a, int k) {
    for (int i = 0; i < k; i++)
        for (int j = i + 1; j < k; j++)
            if (a[j] < a[i]) { int t = a[i]; a[i] = a[j]; a[j] = t; }
}

/* Global monomial orbit map: we store orbits by listing combinations.
 * For evaluation we recompute orbit ids on the fly from a hash table.
 */
#define HSIZE (1 << 20)
static int HT_KEYK[HSIZE];
static int HT_KEY[HSIZE][4];
static int HT_VAL[HSIZE];

static uint32_t hsh(int k, const int *m) {
    uint32_t h = 2166136261u ^ (uint32_t)k;
    for (int i = 0; i < k; i++) { h ^= (uint32_t)m[i] + 0x9e3779b9; h *= 16777619u; }
    return h;
}
static void ht_put(int k, const int *m, int val) {
    uint32_t h = hsh(k, m) & (HSIZE - 1);
    while (HT_VAL[h] != -1) h = (h + 1) & (HSIZE - 1);
    HT_KEYK[h] = k;
    for (int i = 0; i < k; i++) HT_KEY[h][i] = m[i];
    HT_VAL[h] = val;
}
static int ht_get(int k, const int *m) {
    uint32_t h = hsh(k, m) & (HSIZE - 1);
    while (HT_VAL[h] != -1) {
        if (HT_KEYK[h] == k) {
            int eq = 1;
            for (int i = 0; i < k; i++) if (HT_KEY[h][i] != m[i]) { eq = 0; break; }
            if (eq) return HT_VAL[h];
        }
        h = (h + 1) & (HSIZE - 1);
    }
    return -1;
}

static int ORB_K[MAXM];

static void build_orbits(void) {
    for (int i = 0; i < HSIZE; i++) HT_VAL[i] = -1;
    NORB = 0;
    int gens[NV][NV];
    for (int g = 0; g < NV - 1; g++) {
        for (int i = 0; i < NV; i++) gens[g][i] = i;
        gens[g][g] = g + 1; gens[g][g + 1] = g;
    }
    int comb[4];
    for (int k = 1; k <= DEG; k++) {
        /* enumerate combinations of NVAR vars */
        int idx[4];
        /* nested loops depending on k */
        int n = NVAR;
        if (k == 1) {
            for (int a = 0; a < n; a++) {
                comb[0] = a;
                if (ht_get(1, comb) != -1) continue;
                int oid = NORB++;
                ORB_K[oid] = 1;
                int stack[4096][1];
                int sp = 0;
                stack[sp][0] = a; sp++;
                ht_put(1, comb, oid);
                while (sp) {
                    sp--;
                    int cur[1] = {stack[sp][0]};
                    for (int g = 0; g < NV - 1; g++) {
                        int nxt[1] = {act_var(gens[g], cur[0])};
                        if (ht_get(1, nxt) == -1) {
                            ht_put(1, nxt, oid);
                            stack[sp][0] = nxt[0]; sp++;
                        }
                    }
                }
            }
        } else if (k == 2) {
            for (int a = 0; a < n; a++) for (int b = a + 1; b < n; b++) {
                comb[0] = a; comb[1] = b;
                if (ht_get(2, comb) != -1) continue;
                int oid = NORB++; ORB_K[oid] = 2;
                int stack[20000][2]; int sp = 0;
                stack[sp][0] = a; stack[sp][1] = b; sp++;
                ht_put(2, comb, oid);
                while (sp) {
                    sp--;
                    int cur[2] = {stack[sp][0], stack[sp][1]};
                    for (int g = 0; g < NV - 1; g++) {
                        int nxt[2] = {act_var(gens[g], cur[0]), act_var(gens[g], cur[1])};
                        sortk(nxt, 2);
                        if (ht_get(2, nxt) == -1) {
                            ht_put(2, nxt, oid);
                            stack[sp][0] = nxt[0]; stack[sp][1] = nxt[1]; sp++;
                        }
                    }
                }
            }
        } else if (k == 3) {
            for (int a = 0; a < n; a++) for (int b = a + 1; b < n; b++) for (int c = b + 1; c < n; c++) {
                comb[0] = a; comb[1] = b; comb[2] = c;
                if (ht_get(3, comb) != -1) continue;
                int oid = NORB++; ORB_K[oid] = 3;
                int (*stack)[3] = malloc(sizeof(int) * 3 * 200000);
                int sp = 0;
                stack[sp][0] = a; stack[sp][1] = b; stack[sp][2] = c; sp++;
                ht_put(3, comb, oid);
                while (sp) {
                    sp--;
                    int cur[3] = {stack[sp][0], stack[sp][1], stack[sp][2]};
                    for (int g = 0; g < NV - 1; g++) {
                        int nxt[3] = {act_var(gens[g], cur[0]), act_var(gens[g], cur[1]), act_var(gens[g], cur[2])};
                        sortk(nxt, 3);
                        if (ht_get(3, nxt) == -1) {
                            ht_put(3, nxt, oid);
                            stack[sp][0] = nxt[0]; stack[sp][1] = nxt[1]; stack[sp][2] = nxt[2]; sp++;
                        }
                    }
                }
                free(stack);
            }
        } else {
            for (int a = 0; a < n; a++) for (int b = a + 1; b < n; b++) for (int c = b + 1; c < n; c++) for (int d = c + 1; d < n; d++) {
                comb[0] = a; comb[1] = b; comb[2] = c; comb[3] = d;
                if (ht_get(4, comb) != -1) continue;
                int oid = NORB++; ORB_K[oid] = 4;
                int (*stack)[4] = malloc(sizeof(int) * 4 * 400000);
                int sp = 0;
                stack[sp][0] = a; stack[sp][1] = b; stack[sp][2] = c; stack[sp][3] = d; sp++;
                ht_put(4, comb, oid);
                while (sp) {
                    sp--;
                    int cur[4] = {stack[sp][0], stack[sp][1], stack[sp][2], stack[sp][3]};
                    for (int g = 0; g < NV - 1; g++) {
                        int nxt[4] = {act_var(gens[g], cur[0]), act_var(gens[g], cur[1]),
                                      act_var(gens[g], cur[2]), act_var(gens[g], cur[3])};
                        sortk(nxt, 4);
                        if (ht_get(4, nxt) == -1) {
                            ht_put(4, nxt, oid);
                            stack[sp][0] = nxt[0]; stack[sp][1] = nxt[1];
                            stack[sp][2] = nxt[2]; stack[sp][3] = nxt[3]; sp++;
                        }
                    }
                }
                free(stack);
            }
        }
        fprintf(stderr, "k=%d norb=%d\n", k, NORB);
        (void)idx;
    }
}

static uint64_t parse_graph6_9(const char *s) {
    uint64_t g = 0;
    const unsigned char *p = (const unsigned char *)s + 1;
    int i = 0, rem = 0, val = 0;
    for (int y = 1; y < NV; y++) for (int x = 0; x < y; x++) {
        if (rem == 0) { val = p[i++] - 63; rem = 6; }
        rem--;
        if ((val >> rem) & 1) g |= 1ULL << EIX[x][y];
    }
    return g;
}

static void load_geng(void) {
    FILE *fp = popen("nauty-geng 9 -q", "r");
    char line[256];
    NGRAPH = 0;
    while (fgets(line, sizeof line, fp)) {
        size_t L = strlen(line);
        while (L && (line[L-1]=='\n' || line[L-1]=='\r')) line[--L]=0;
        if (!L) continue;
        GRAPH[NGRAPH++] = parse_graph6_9(line);
    }
    pclose(fp);
    fprintf(stderr, "graphs %d\n", NGRAPH);
}

static void count_feat(uint64_t g, int extra, uint32_t *feat) {
    for (int o = 0; o < NORB; o++) feat[o] = 0;
    int vars[NVAR];
    int nv = 0;
    for (int i = 0; i < NE; i++) if (g & (1ULL << i)) vars[nv++] = i;
    if (extra) vars[nv++] = 36;
    int m[4];
    if (DEG >= 1) for (int a = 0; a < nv; a++) { m[0] = vars[a]; feat[ht_get(1, m)]++; }
    if (DEG >= 2) for (int a = 0; a < nv; a++) for (int b = a+1; b < nv; b++) {
        m[0] = vars[a]; m[1] = vars[b]; feat[ht_get(2, m)]++;
    }
    if (DEG >= 3) for (int a = 0; a < nv; a++) for (int b = a+1; b < nv; b++) for (int c = b+1; c < nv; c++) {
        m[0] = vars[a]; m[1] = vars[b]; m[2] = vars[c]; feat[ht_get(3, m)]++;
    }
    if (DEG >= 4) for (int a = 0; a < nv; a++) for (int b = a+1; b < nv; b++) for (int c = b+1; c < nv; c++) for (int d = c+1; d < nv; d++) {
        m[0] = vars[a]; m[1] = vars[b]; m[2] = vars[c]; m[3] = vars[d]; feat[ht_get(4, m)]++;
    }
}

static int eval2(const uint32_t *feat, const int *c2) {
    int s = 0;
    for (int o = 0; o < NORB; o++) if (c2[o] & 1) s ^= (feat[o] & 1);
    return s;
}
static int eval3(const uint32_t *feat, const int *c3) {
    int s = 0;
    for (int o = 0; o < NORB; o++) s += c3[o] * (feat[o] % 3);
    return s % 3;
}

static int count_bad(const int *c2, const int *c3) {
    int bad = 0;
    for (int g = 0; g < NGRAPH; g++) {
        if (GRAPH[g] == 0) {
            /* extra=0 is origin; extra=1 is the singleton extra bit */
            if (eval2(FEAT1[g], c2) == 0 && eval3(FEAT1[g], c3) == 0) bad++;
            continue;
        }
        if (eval2(FEAT0[g], c2) == 0 && eval3(FEAT0[g], c3) == 0) bad++;
        if (eval2(FEAT1[g], c2) == 0 && eval3(FEAT1[g], c3) == 0) bad++;
    }
    return bad;
}

int main(int argc, char **argv) {
    if (argc < 3) { fprintf(stderr, "usage: %s census|features|check d ...\n", argv[0]); return 1; }
    const char *mode = argv[1];
    DEG = atoi(argv[2]);
    init_edges();
    build_orbits();
    load_geng();
    for (int g = 0; g < NGRAPH; g++) {
        count_feat(GRAPH[g], 0, FEAT0[g]);
        count_feat(GRAPH[g], 1, FEAT1[g]);
    }
    fprintf(stderr, "features ready norb=%d\n", NORB);
    if (strcmp(mode, "features") == 0) {
        printf("%d %d\n", NGRAPH, NORB);
        for (int g = 0; g < NGRAPH; g++) {
            printf("0 %d", g);
            for (int o = 0; o < NORB; o++) printf(" %u", FEAT0[g][o]);
            printf("\n1 %d", g);
            for (int o = 0; o < NORB; o++) printf(" %u", FEAT1[g][o]);
            printf("\n");
        }
        return 0;
    }
    if (strcmp(mode, "check") == 0) {
        int c2[MAXM], c3[MAXM];
        for (int o = 0; o < NORB; o++) c2[o] = atoi(argv[3+o]);
        for (int o = 0; o < NORB; o++) c3[o] = atoi(argv[3+NORB+o]);
        int bad = count_bad(c2, c3);
        printf("CHECK N=37 d=%d bad=%d norb=%d\n", DEG, bad, NORB);
        return bad ? 1 : 0;
    }
    /* census: random + hillclimb, plus exhaustive if norb<=8 */
    int c2[MAXM], c3[MAXM], best2[MAXM], best3[MAXM];
    uint64_t rng = 1234567;
    int best = 1<<30;
    double t0 = (double)clock()/CLOCKS_PER_SEC;
    double budget = argc > 3 ? atof(argv[3]) : 40.0;
    /* try symmetric-like: all orbits coeff 1 */
    for (int trial = 0; trial < 100000000; trial++) {
        if (((double)clock()/CLOCKS_PER_SEC) - t0 > budget) break;
        if (trial == 0) {
            for (int o = 0; o < NORB; o++) { c2[o] = 1; c3[o] = o % 3; }
        } else if (trial < 200) {
            for (int o = 0; o < NORB; o++) { c2[o] = rand() & 1; c3[o] = rand() % 3; }
        } else {
            memcpy(c2, best2, sizeof c2); memcpy(c3, best3, sizeof c3);
            int o = rand() % NORB;
            if (rand() & 1) c2[o] ^= 1;
            else c3[o] = rand() % 3;
        }
        int bad = count_bad(c2, c3);
        if (bad < best) {
            best = bad;
            memcpy(best2, c2, sizeof c2); memcpy(best3, c3, sizeof c3);
            fprintf(stderr, "best bad=%d trial=%d\n", best, trial);
            if (best == 0) {
                printf("WITNESS N=37 d=%d norb=%d\nc2", DEG, NORB);
                for (int o = 0; o < NORB; o++) printf(" %d", c2[o]);
                printf("\nc3");
                for (int o = 0; o < NORB; o++) printf(" %d", c3[o]);
                printf("\n");
                return 0;
            }
        }
        (void)rng;
    }
    printf("NO_WITNESS N=37 d=%d best_bad=%d norb=%d\n", DEG, best, NORB);
    return 0;
}
