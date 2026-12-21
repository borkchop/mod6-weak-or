/* Wave 24B: Johnson-scheme / S_n-invariant mod-6 weak-OR search on K_n edges.
 *
 * Variables are the C(n,2) edges of K_n. An S_n-invariant multilinear
 * polynomial is a linear combination of orbit-sums of edge monomials.
 * Evaluation depends only on orbit counts of the input graph, so every
 * unlabeled graph is a complete check.
 *
 * Modes:
 *   census n d          exhaustive / backtrack search, print best N and witness
 *   check n d q... f... evaluate a stored coefficient list on all geng graphs
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define MAXN 10
#define MAXE 45
#define MAXM 64
#define MAXG 300000

static int NVERT, NEDGE, DEG;
static int ED_U[MAXE], ED_V[MAXE];
static int EIX[MAXN][MAXN];

static int NORB;
static int ORB_K[MAXM];
static int NMON[MAXM]; /* unused */
static int8_t MONORB[1 << 0]; /* placeholder replaced by maps below */

/* orbit id of every monomial of size 1..DEG, stored separately */
static int *ORB1;          /* [NEDGE] */
static int *ORB2;          /* [NEDGE*NEDGE] flattened i<j */
static int *ORB3;          /* C(NEDGE,3) via rank */
static int *ORB4;

static int NGRAPH;
static uint64_t GRAPH[MAXG];
static uint8_t FEAT[MAXG][MAXM]; /* raw counts, saturated at 255 is NOT ok; use uint16 */
static uint16_t FEATC[MAXG][MAXM];

static double T0;
static double deadline = 170.0;

static double now(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return ts.tv_sec + ts.tv_nsec * 1e-9;
}
static int timed_out(void) { return now() - T0 > deadline; }

static int binom(int n, int k) {
    if (k < 0 || k > n) return 0;
    if (k > n - k) k = n - k;
    long long r = 1;
    for (int i = 1; i <= k; i++) r = r * (n - k + i) / i;
    return (int)r;
}

static int rank2(int i, int j) { /* i < j */
    return i * NEDGE - i * (i + 1) / 2 + (j - i - 1);
}
static int rank3(int i, int j, int k) { /* i<j<k */
    return binom(k, 3) + binom(j, 2) + i;
}
static int rank4(int i, int j, int k, int l) {
    return binom(l, 4) + binom(k, 3) + binom(j, 2) + i;
}

static void init_edges(int n) {
    NVERT = n;
    NEDGE = n * (n - 1) / 2;
    int e = 0;
    for (int i = 0; i < n; i++)
        for (int j = i + 1; j < n; j++) {
            ED_U[e] = i;
            ED_V[e] = j;
            EIX[i][j] = EIX[j][i] = e;
            e++;
        }
}

/* Apply a permutation of vertices to an edge index. */
static int act_edge(const int *perm, int e) {
    int a = perm[ED_U[e]], b = perm[ED_V[e]];
    if (a > b) { int t = a; a = b; b = t; }
    return EIX[a][b];
}

static void sortk(int *a, int k) {
    for (int i = 0; i < k; i++)
        for (int j = i + 1; j < k; j++)
            if (a[j] < a[i]) { int t = a[i]; a[i] = a[j]; a[j] = t; }
}

static int *orbmap(int k) {
    if (k == 1) return ORB1;
    if (k == 2) return ORB2;
    if (k == 3) return ORB3;
    return ORB4;
}

static int mon_rank(const int *m, int k) {
    if (k == 1) return m[0];
    if (k == 2) return rank2(m[0], m[1]);
    if (k == 3) return rank3(m[0], m[1], m[2]);
    return rank4(m[0], m[1], m[2], m[3]);
}

static void alloc_maps(void) {
    ORB1 = malloc(sizeof(int) * NEDGE);
    ORB2 = malloc(sizeof(int) * binom(NEDGE, 2));
    if (DEG >= 3) ORB3 = malloc(sizeof(int) * binom(NEDGE, 3));
    if (DEG >= 4) ORB4 = malloc(sizeof(int) * binom(NEDGE, 4));
    if (DEG >= 5) {
        fprintf(stderr, "degree > 4 not supported\n");
        exit(1);
    }
}

/* Enumerate combinations and BFS orbits under adjacent transpositions. */
static void build_orbits(void) {
    NORB = 0;
    int gens[MAXN][MAXN];
    int ng = NVERT - 1;
    for (int g = 0; g < ng; g++) {
        for (int i = 0; i < NVERT; i++) gens[g][i] = i;
        gens[g][g] = g + 1;
        gens[g][g + 1] = g;
    }
    for (int k = 1; k <= DEG; k++) {
        int nmon = binom(NEDGE, k);
        int *map = orbmap(k);
        for (int i = 0; i < nmon; i++) map[i] = -1;
        int comb[4];
        /* iterate combinations in colex via nested loops */
        int idx[4];
        /* Use a simple recursive fill */
        /* We'll scan ranks 0..nmon-1 and unrank */
        for (int r = 0; r < nmon; r++) {
            if (map[r] != -1) continue;
            /* unrank combination r in colex? We stored rank as colex.
               Easier: reconstruct by scanning. For correctness use colex unrank. */
            int rr = r;
            if (k == 1) {
                comb[0] = r;
            } else if (k == 2) {
                int j = 1;
                while (rank2(0, j) <= r && j < NEDGE) j++;
                /* brute unrank */
                int found = 0;
                for (int a = 0; a < NEDGE && !found; a++)
                    for (int b = a + 1; b < NEDGE; b++)
                        if (rank2(a, b) == r) { comb[0] = a; comb[1] = b; found = 1; break; }
            } else if (k == 3) {
                int found = 0;
                for (int a = 0; a < NEDGE && !found; a++)
                    for (int b = a + 1; b < NEDGE && !found; b++)
                        for (int c = b + 1; c < NEDGE; c++)
                            if (rank3(a, b, c) == r) {
                                comb[0] = a; comb[1] = b; comb[2] = c; found = 1; break;
                            }
            } else {
                int found = 0;
                for (int a = 0; a < NEDGE && !found; a++)
                    for (int b = a + 1; b < NEDGE && !found; b++)
                        for (int c = b + 1; c < NEDGE && !found; c++)
                            for (int d = c + 1; d < NEDGE; d++)
                                if (rank4(a, b, c, d) == r) {
                                    comb[0] = a; comb[1] = b; comb[2] = c; comb[3] = d;
                                    found = 1; break;
                                }
            }
            (void)rr; (void)idx;
            /* BFS orbit */
            int oid = NORB++;
            if (NORB > MAXM) { fprintf(stderr, "too many orbits\n"); exit(1); }
            ORB_K[oid] = k;
            int cap = nmon;
            int *stack = malloc(sizeof(int) * cap * k);
            int sp = 0;
            memcpy(stack, comb, sizeof(int) * k);
            sp = 1;
            map[r] = oid;
            while (sp) {
                sp--;
                int cur[4];
                memcpy(cur, stack + sp * k, sizeof(int) * k);
                for (int g = 0; g < ng; g++) {
                    int nxt[4];
                    for (int t = 0; t < k; t++) nxt[t] = act_edge(gens[g], cur[t]);
                    sortk(nxt, k);
                    int rk = mon_rank(nxt, k);
                    if (map[rk] == -1) {
                        map[rk] = oid;
                        memcpy(stack + sp * k, nxt, sizeof(int) * k);
                        sp++;
                    }
                }
            }
            free(stack);
        }
        fprintf(stderr, "degree %d: orbits so far %d\n", k, NORB);
    }
}

/* graph6: first byte n+63, then bits of upper triangle columnwise? nauty graph6
 * is row-major upper triangle: bit for (0,1), (0,2),(1,2), (0,3),(1,3),(2,3), ...
 */
static uint64_t parse_graph6(const char *s) {
    int n = (unsigned char)s[0] - 63;
    if (n != NVERT) { fprintf(stderr, "graph6 n mismatch\n"); exit(1); }
    uint64_t g = 0;
    int bitpos = 0;
    const unsigned char *p = (const unsigned char *)s + 1;
    int nbits = NEDGE;
    int i = 0;
    while (nbits > 0) {
        int val = p[i++] - 63;
        for (int b = 5; b >= 0 && nbits > 0; b--, nbits--) {
            int bit = (val >> b) & 1;
            /* graph6 order: for y=1..n-1, for x=0..y-1: edge (x,y) */
            /* We'll decode after collecting bits in that order. */
            (void)bitpos;
            bitpos++;
        }
    }
    /* redo properly */
    g = 0;
    nbits = 0;
    i = 0;
    int remaining_in_byte = 0;
    int val = 0;
    for (int y = 1; y < NVERT; y++) {
        for (int x = 0; x < y; x++) {
            if (remaining_in_byte == 0) {
                val = p[i++] - 63;
                remaining_in_byte = 6;
            }
            remaining_in_byte--;
            int bit = (val >> remaining_in_byte) & 1;
            if (bit) g |= 1ULL << EIX[x][y];
            nbits++;
        }
    }
    return g;
}

static void load_geng(void) {
    char cmd[128];
    snprintf(cmd, sizeof cmd, "nauty-geng %d -q", NVERT);
    FILE *fp = popen(cmd, "r");
    if (!fp) { perror("geng"); exit(1); }
    char line[256];
    NGRAPH = 0;
    while (fgets(line, sizeof line, fp)) {
        size_t L = strlen(line);
        while (L && (line[L - 1] == '\n' || line[L - 1] == '\r')) line[--L] = 0;
        if (!L) continue;
        if (NGRAPH >= MAXG) { fprintf(stderr, "too many graphs\n"); exit(1); }
        GRAPH[NGRAPH++] = parse_graph6(line);
    }
    pclose(fp);
    fprintf(stderr, "loaded %d unlabeled graphs on %d vertices\n", NGRAPH, NVERT);
}

static void count_features_one(uint64_t g, uint16_t *feat) {
    for (int o = 0; o < NORB; o++) feat[o] = 0;
    int edges[MAXE];
    int e = 0;
    for (int i = 0; i < NEDGE; i++) if (g & (1ULL << i)) edges[e++] = i;
    /* k=1 */
    if (DEG >= 1) {
        for (int a = 0; a < e; a++) feat[ORB1[edges[a]]]++;
    }
    if (DEG >= 2) {
        for (int a = 0; a < e; a++)
            for (int b = a + 1; b < e; b++)
                feat[ORB2[rank2(edges[a], edges[b])]]++;
    }
    if (DEG >= 3) {
        for (int a = 0; a < e; a++)
            for (int b = a + 1; b < e; b++)
                for (int c = b + 1; c < e; c++)
                    feat[ORB3[rank3(edges[a], edges[b], edges[c])]]++;
    }
    if (DEG >= 4) {
        for (int a = 0; a < e; a++)
            for (int b = a + 1; b < e; b++)
                for (int c = b + 1; c < e; c++)
                    for (int d = c + 1; d < e; d++)
                        feat[ORB4[rank4(edges[a], edges[b], edges[c], edges[d])]]++;
    }
}

static void count_all(void) {
    for (int g = 0; g < NGRAPH; g++) {
        count_features_one(GRAPH[g], FEATC[g]);
        if ((g & 4095) == 0 && timed_out()) {
            fprintf(stderr, "timeout during feature count\n");
            exit(2);
        }
    }
}

static int eval2(const uint16_t *feat, const int *c2) {
    int s = 0;
    for (int o = 0; o < NORB; o++) if (c2[o] & 1) s ^= (feat[o] & 1);
    return s;
}
static int eval3(const uint16_t *feat, const int *c3) {
    int s = 0;
    for (int o = 0; o < NORB; o++) s += c3[o] * (feat[o] % 3);
    return s % 3;
}

static int find_empty(void) {
    for (int g = 0; g < NGRAPH; g++) if (GRAPH[g] == 0) return g;
    return -1;
}

/* Check a pair on all unlabeled graphs. Return number of common zeros. */
static int count_bad(const int *c2, const int *c3, int *first_bad) {
    int bad = 0;
    int empty = find_empty();
    for (int g = 0; g < NGRAPH; g++) {
        if (g == empty) continue;
        if (eval2(FEATC[g], c2) == 0 && eval3(FEATC[g], c3) == 0) {
            if (bad == 0 && first_bad) *first_bad = g;
            bad++;
        }
    }
    return bad;
}

static void print_witness(const int *c2, const int *c3) {
    printf("WITNESS n=%d N=%d d=%d orbits=%d\n", NVERT, NEDGE, DEG, NORB);
    printf("c2");
    for (int o = 0; o < NORB; o++) printf(" %d", c2[o]);
    printf("\nc3");
    for (int o = 0; o < NORB; o++) printf(" %d", c3[o]);
    printf("\n");
}

/* Exhaustive search for NORB small. */
static int exhaustive(int *best_c2, int *best_c3) {
    int c2[MAXM], c3[MAXM];
    int found = 0;
    long long n2 = 1, n3 = 1;
    for (int i = 0; i < NORB; i++) { n2 *= 2; n3 *= 3; }
    fprintf(stderr, "exhaustive space %lld x %lld\n", n2, n3);
    /* Precompute feat mod 2 and mod 3 packed if NORB<=8 */
    for (long long m2 = 1; m2 < n2; m2++) { /* skip q=0 first; try q=0 later */
        if (timed_out()) { fprintf(stderr, "timeout exhaustive\n"); return found; }
        long long x = m2;
        for (int o = 0; o < NORB; o++) { c2[o] = (int)(x & 1); x >>= 1; }
        /* collect graphs with q=0 */
        int zeros[MAXG];
        int nz = 0;
        int empty = find_empty();
        for (int g = 0; g < NGRAPH; g++) {
            if (g == empty) continue;
            if (eval2(FEATC[g], c2) == 0) zeros[nz++] = g;
        }
        if (nz == 0) {
            /* q never vanishes: F=0 works */
            memset(c3, 0, sizeof c3);
            memcpy(best_c2, c2, sizeof(int) * NORB);
            memcpy(best_c3, c3, sizeof(int) * NORB);
            return 1;
        }
        for (long long m3 = 0; m3 < n3; m3++) {
            long long y = m3;
            for (int o = 0; o < NORB; o++) { c3[o] = (int)(y % 3); y /= 3; }
            int ok = 1;
            for (int i = 0; i < nz; i++) {
                if (eval3(FEATC[zeros[i]], c3) == 0) { ok = 0; break; }
            }
            if (ok) {
                memcpy(best_c2, c2, sizeof(int) * NORB);
                memcpy(best_c3, c3, sizeof(int) * NORB);
                found = 1;
                return 1;
            }
        }
    }
    /* q = 0: need F never zero */
    memset(c2, 0, sizeof c2);
    int empty = find_empty();
    for (long long m3 = 1; m3 < n3; m3++) {
        long long y = m3;
        for (int o = 0; o < NORB; o++) { c3[o] = (int)(y % 3); y /= 3; }
        int ok = 1;
        for (int g = 0; g < NGRAPH; g++) {
            if (g == empty) continue;
            if (eval3(FEATC[g], c3) == 0) { ok = 0; break; }
        }
        if (ok) {
            memcpy(best_c2, c2, sizeof(int) * NORB);
            memcpy(best_c3, c3, sizeof(int) * NORB);
            return 1;
        }
    }
    return found;
}

/* Backtracking search: assign c2 bits then c3 trits, prune with graphs. */
static int C2[MAXM], C3[MAXM];
static int BT_FOUND;
static int BT_C2[MAXM], BT_C3[MAXM];

static int partial_conflict_after_full(void) {
    int dummy;
    return count_bad(C2, C3, &dummy) != 0;
}

static void bt_f(int pos); 
static void bt_q(int pos) {
    if (BT_FOUND || timed_out()) return;
    if (pos == NORB) {
        memset(C3, 0, sizeof C3);
        bt_f(0);
        return;
    }
    for (int v = 0; v <= 1; v++) {
        C2[pos] = v;
        bt_q(pos + 1);
        if (BT_FOUND) return;
    }
}
static void bt_f(int pos) {
    if (BT_FOUND || timed_out()) return;
    if (pos == NORB) {
        if (!partial_conflict_after_full()) {
            BT_FOUND = 1;
            memcpy(BT_C2, C2, sizeof C2);
            memcpy(BT_C3, C3, sizeof C3);
        }
        return;
    }
    /* prune: if some graph already has q=0 and the partial F is forced?
       Without assigned remaining coeffs we cannot know F. Only prune at leaf.
       Cheap prune: none. */
    for (int v = 0; v < 3; v++) {
        C3[pos] = v;
        bt_f(pos + 1);
        if (BT_FOUND) return;
    }
}

static int dump_features_mode(void) {
    /* stdout: ngraphs norb; then for each graph, norb counts */
    printf("%d %d %d\n", NGRAPH, NORB, NEDGE);
    int empty = find_empty();
    printf("empty %d\n", empty);
    for (int g = 0; g < NGRAPH; g++) {
        printf("%d", g);
        for (int o = 0; o < NORB; o++) printf(" %u", FEATC[g][o]);
        printf("\n");
    }
    return 0;
}

int main(int argc, char **argv) {
    T0 = now();
    if (argc < 4) {
        fprintf(stderr, "usage: %s census|check|features n d [deadline] [coeffs]\n", argv[0]);
        return 1;
    }
    const char *mode = argv[1];
    int n = atoi(argv[2]);
    DEG = atoi(argv[3]);
    if (argc >= 5 && (strcmp(mode, "census") == 0 || strcmp(mode, "features") == 0))
        deadline = atof(argv[4]);
    init_edges(n);
    if (NEDGE > 45) { fprintf(stderr, "N too big\n"); return 1; }
    alloc_maps();
    build_orbits();
    load_geng();
    count_all();
    fprintf(stderr, "features done t=%.2f norb=%d\n", now() - T0, NORB);

    if (strcmp(mode, "features") == 0) return dump_features_mode();

    if (strcmp(mode, "check") == 0) {
        /* argv: check n d c2[0]..c2[norb-1] c3[...] */
        int need = 4 + 2 * NORB;
        if (argc < need) { fprintf(stderr, "need %d args, got %d norb=%d\n", need, argc, NORB); return 1; }
        int c2[MAXM], c3[MAXM];
        for (int o = 0; o < NORB; o++) c2[o] = atoi(argv[4 + o]);
        for (int o = 0; o < NORB; o++) c3[o] = atoi(argv[4 + NORB + o]);
        int first = -1;
        int bad = count_bad(c2, c3, &first);
        printf("CHECK n=%d N=%d d=%d bad=%d first=%d graphs=%d\n", n, NEDGE, DEG, bad, first, NGRAPH);
        return bad ? 1 : 0;
    }

    int best_c2[MAXM], best_c3[MAXM];
    int found = 0;
    if (NORB <= 8) found = exhaustive(best_c2, best_c3);
    else {
        BT_FOUND = 0;
        bt_q(0);
        found = BT_FOUND;
        if (found) {
            memcpy(best_c2, BT_C2, sizeof best_c2);
            memcpy(best_c3, BT_C3, sizeof best_c3);
        }
        if (timed_out() && !found) fprintf(stderr, "backtrack timeout\n");
    }
    if (found) {
        print_witness(best_c2, best_c3);
        int first = -1;
        int bad = count_bad(best_c2, best_c3, &first);
        printf("RECHECK bad=%d\n", bad);
        return bad ? 1 : 0;
    }
    printf("NO_WITNESS n=%d N=%d d=%d orbits=%d graphs=%d timeout=%d\n",
           NVERT, NEDGE, DEG, NORB, NGRAPH, timed_out());
    return 0;
}
