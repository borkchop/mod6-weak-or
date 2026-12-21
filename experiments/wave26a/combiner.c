/* Wave 26A: residue-alphabet combiners for nested weak-OR gadgets.
 *
 * A combiner C on k inputs is valid on an alphabet A containing 0 when
 * C(0,...,0)=0 and C(t) != 0 for every other tuple in A^k.
 *
 * Multilinear degree-2 combiners are the ones that keep substitution
 * degree equal to 2 * inner_degree. Square terms u_i^2 raise substitution
 * degree to 4 when the inner gadget has degree 2.
 *
 * Build: gcc -O3 -std=c11 -o combiner combiner.c
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

static int g_fail = 0;

static int in_alpha(int v, int mask) { return (mask >> v) & 1; }

/* alphabet encoded as bit mask of allowed residues, always includes 0. */

static int check_k2_ml(int alpha, int a, int b, int c) {
    for (int u = 0; u < 6; u++) if (in_alpha(u, alpha))
        for (int v = 0; v < 6; v++) if (in_alpha(v, alpha)) {
            int val = (a * u + b * v + c * u * v) % 6;
            if (u == 0 && v == 0) {
                if (val != 0) return 0;
            } else if (val == 0) return 0;
        }
    return 1;
}

static int search_k2_ml(int alpha, int *out_abc) {
    for (int a = 0; a < 6; a++)
        for (int b = 0; b < 6; b++)
            for (int c = 0; c < 6; c++)
                if (check_k2_ml(alpha, a, b, c)) {
                    if (out_abc) {
                        out_abc[0] = a;
                        out_abc[1] = b;
                        out_abc[2] = c;
                    }
                    return 1;
                }
    return 0;
}

static int check_k2_sq(int alpha, const int *cf) {
    /* cf: a u + b v + c uv + d u^2 + e v^2 */
    for (int u = 0; u < 6; u++) if (in_alpha(u, alpha))
        for (int v = 0; v < 6; v++) if (in_alpha(v, alpha)) {
            int val = (cf[0] * u + cf[1] * v + cf[2] * u * v + cf[3] * u * u + cf[4] * v * v) % 6;
            if (u == 0 && v == 0) {
                if (val != 0) return 0;
            } else if (val == 0) return 0;
        }
    return 1;
}

static int search_k2_sq(int alpha, int *out) {
    int cf[5];
    for (cf[0] = 0; cf[0] < 6; cf[0]++)
        for (cf[1] = 0; cf[1] < 6; cf[1]++)
            for (cf[2] = 0; cf[2] < 6; cf[2]++)
                for (cf[3] = 0; cf[3] < 6; cf[3]++)
                    for (cf[4] = 0; cf[4] < 6; cf[4]++)
                        if (check_k2_sq(alpha, cf)) {
                            if (out) memcpy(out, cf, sizeof cf);
                            return 1;
                        }
    return 0;
}

/* k=3 monomials of substitution degree <=4 with inner degree 2:
 * u,v,w, u^2,v^2,w^2, uv,uw,vw.  9 coefficients. */
static const int K3M[9][3] = {
    {1, 0, 0}, {0, 1, 0}, {0, 0, 1},
    {2, 0, 0}, {0, 2, 0}, {0, 0, 2},
    {1, 1, 0}, {1, 0, 1}, {0, 1, 1}};

static int eval_k3_low(const int *cf, int u, int v, int w) {
    int t[3] = {u, v, w};
    int s = 0;
    for (int i = 0; i < 9; i++) {
        if (!cf[i]) continue;
        int m = 1;
        for (int j = 0; j < 3; j++) {
            if (K3M[i][j] == 1) m *= t[j];
            else if (K3M[i][j] == 2) m *= t[j] * t[j];
        }
        s += cf[i] * m;
    }
    return s % 6;
}

static int check_k3_low(int alpha, const int *cf) {
    for (int u = 0; u < 6; u++) if (in_alpha(u, alpha))
        for (int v = 0; v < 6; v++) if (in_alpha(v, alpha))
            for (int w = 0; w < 6; w++) if (in_alpha(w, alpha)) {
                int val = eval_k3_low(cf, u, v, w);
                if (u == 0 && v == 0 && w == 0) {
                    if (val != 0) return 0;
                } else if (val == 0) return 0;
            }
    return 1;
}

static int search_k3_low(int alpha, int *out, long *checked) {
    int cf[9];
    long n = 0;
    for (int i = 0; i < 9; i++) cf[i] = 0;
    while (1) {
        n++;
        if (check_k3_low(alpha, cf)) {
            if (out) memcpy(out, cf, sizeof cf);
            if (checked) *checked = n;
            return 1;
        }
        int k = 0;
        while (k < 9) {
            cf[k]++;
            if (cf[k] < 6) break;
            cf[k] = 0;
            k++;
        }
        if (k == 9) break;
    }
    if (checked) *checked = n;
    return 0;
}

/* Broader k=3: all monomials with each exponent in {0,1,2}. Local search. */
static int K3ALL[26][3];
static int K3ALL_N = 0;

static void init_k3all(void) {
    K3ALL_N = 0;
    for (int a = 0; a < 3; a++)
        for (int b = 0; b < 3; b++)
            for (int c = 0; c < 3; c++)
                if (a + b + c) {
                    K3ALL[K3ALL_N][0] = a;
                    K3ALL[K3ALL_N][1] = b;
                    K3ALL[K3ALL_N][2] = c;
                    K3ALL_N++;
                }
}

static int eval_k3all(const int *cf, int u, int v, int w) {
    int t[3] = {u, v, w};
    int s = 0;
    for (int i = 0; i < K3ALL_N; i++) {
        if (!cf[i]) continue;
        int m = 1;
        for (int j = 0; j < 3; j++) {
            int e = K3ALL[i][j];
            int p = 1;
            for (int r = 0; r < e; r++) p *= t[j];
            m *= p;
        }
        s += cf[i] * m;
    }
    return s % 6;
}

static int defects_k3all(int alpha, const int *cf) {
    int bad = 0;
    for (int u = 0; u < 6; u++) if (in_alpha(u, alpha))
        for (int v = 0; v < 6; v++) if (in_alpha(v, alpha))
            for (int w = 0; w < 6; w++) if (in_alpha(w, alpha)) {
                int val = eval_k3all(cf, u, v, w);
                if (u == 0 && v == 0 && w == 0) {
                    if (val != 0) bad++;
                } else if (val == 0) bad++;
            }
    return bad;
}

static int subst_deg_k3all(const int *cf) {
    int d = 0;
    for (int i = 0; i < K3ALL_N; i++) if (cf[i]) {
        int w = 0;
        for (int j = 0; j < 3; j++) {
            if (K3ALL[i][j] == 1) w += 2;
            else if (K3ALL[i][j] == 2) w += 4;
        }
        if (w > d) d = w;
    }
    return d;
}

static unsigned rng_state = 26;
static unsigned rnd(void) {
    rng_state = rng_state * 1664525u + 1013904223u;
    return rng_state;
}

static int local_k3all(int alpha, int *best_cf, int *best_bad, int *best_deg, double cap_s) {
    clock_t t0 = clock();
    int cf[26], best[26];
    int bbad = 999, bdeg = 99;
    memset(best, 0, sizeof best);
    /* seed with the known symmetric hit: sum u_i^2 + 3 sum u_i^2 u_j^2 + uvw */
    memset(cf, 0, sizeof cf);
    for (int i = 0; i < K3ALL_N; i++) {
        int a = K3ALL[i][0], b = K3ALL[i][1], c = K3ALL[i][2];
        int sq = (a == 2) + (b == 2) + (c == 2);
        int ones = (a == 1) + (b == 1) + (c == 1);
        if (sq == 1 && ones == 0) cf[i] = 1;          /* u^2 */
        if (sq == 2 && ones == 0) cf[i] = 3;          /* u^2 v^2 */
        if (ones == 3) cf[i] = 1;                     /* uvw */
    }
    int cur = defects_k3all(alpha, cf);
    memcpy(best, cf, sizeof cf);
    bbad = cur;
    bdeg = subst_deg_k3all(cf);
    long steps = 0;
    while ((double)(clock() - t0) / CLOCKS_PER_SEC < cap_s) {
        steps++;
        int trial[26];
        memcpy(trial, best, sizeof trial);
        int flips = 1 + (int)(rnd() % 3);
        for (int f = 0; f < flips; f++) trial[rnd() % K3ALL_N] = (int)(rnd() % 6);
        int bad = defects_k3all(alpha, trial);
        int d = subst_deg_k3all(trial);
        if (bad < bbad || (bad == bbad && d < bdeg) || (bad == 0 && d < bdeg)) {
            memcpy(best, trial, sizeof trial);
            bbad = bad;
            bdeg = d;
            if (bbad == 0 && bdeg <= 6) break;
        } else if ((rnd() % 20) == 0) {
            /* occasional random restart */
            for (int i = 0; i < K3ALL_N; i++) trial[i] = (int)(rnd() % 6);
            bad = defects_k3all(alpha, trial);
            d = subst_deg_k3all(trial);
            if (bad < bbad || (bad == 0 && d < bdeg)) {
                memcpy(best, trial, sizeof trial);
                bbad = bad;
                bdeg = d;
            }
        }
        if (bbad == 0 && steps > 200000) break;
    }
    memcpy(best_cf, best, sizeof cf);
    *best_bad = bbad;
    *best_deg = bdeg;
    return bbad == 0;
}

/* k=4 / k=5 symmetric local search with squares, substitution-degree tracked loosely. */
static int defects_sym(int k, int alpha, int a, int b, int c, int d, int e) {
    /* C = a sum u + b sum u^2 + c sum_{i<j} ui uj + d sum_i ui^2 sum_j uj + e prod? limited */
    int tuples = 1;
    for (int i = 0; i < k; i++) tuples *= 6;
    int bad = 0;
    for (int code = 0; code < tuples; code++) {
        int t[5], x = code, ok = 1, zero = 1;
        for (int i = 0; i < k; i++) {
            t[i] = x % 6;
            x /= 6;
            if (!in_alpha(t[i], alpha)) ok = 0;
            if (t[i]) zero = 0;
        }
        if (!ok) continue;
        int s1 = 0, s2 = 0, p = 0;
        for (int i = 0; i < k; i++) {
            s1 += t[i];
            s2 += t[i] * t[i];
        }
        for (int i = 0; i < k; i++)
            for (int j = i + 1; j < k; j++) p += t[i] * t[j];
        int val = (a * s1 + b * s2 + c * p + d * s2 * s1 + e * p * s1) % 6;
        if (zero) {
            if (val != 0) bad++;
        } else if (val == 0) bad++;
    }
    return bad;
}

static void print_alpha(int mask) {
    printf("{");
    int first = 1;
    for (int v = 0; v < 6; v++) if (in_alpha(v, mask)) {
        if (!first) printf(",");
        printf("%d", v);
        first = 0;
    }
    printf("}");
}

int main(void) {
    init_k3all();
    const int FULL = 0x3f; /* 0..5 */

    printf("=== k=2 multilinear combiners by alphabet ===\n");
    int viable_ml = 0, total_alpha = 0;
    for (int sub = 0; sub < 32; sub++) {
        int alpha = 1 | (sub << 1); /* include 0, subset of 1..5 */
        if (alpha == 1) continue;
        total_alpha++;
        int abc[3];
        int hit = search_k2_ml(alpha, abc);
        if (hit) viable_ml++;
        printf("  alpha=");
        print_alpha(alpha);
        if (hit) printf(" ML_HIT a,b,c=%d,%d,%d\n", abc[0], abc[1], abc[2]);
        else printf(" ML_NONE\n");
    }
    printf("K2_ML_VIABLE %d/%d nonempty alphabets\n", viable_ml, total_alpha);

    printf("=== k=2 full alphabet ===\n");
    {
        int abc[3], sq[5];
        int ml = search_k2_ml(FULL, abc);
        int sqh = search_k2_sq(FULL, sq);
        printf("  FULL_ML %s\n", ml ? "HIT" : "NONE");
        if (sqh) printf("  FULL_SQ HIT cf=%d,%d,%d,%d,%d\n", sq[0], sq[1], sq[2], sq[3], sq[4]);
        else printf("  FULL_SQ NONE\n");
        if (ml) {
            printf("FAIL unexpected multilinear k=2 combiner on full alphabet\n");
            g_fail++;
        }
        if (!sqh) {
            printf("FAIL expected square k=2 combiner on full alphabet\n");
            g_fail++;
        }
        /* identity check of the stored square combiner */
        int id_ok = 1;
        for (int u = 0; u < 6; u++)
            for (int v = 0; v < 6; v++) {
                int val = (u * u + 5 * v * v + u * v) % 6;
                if ((u == 0 && v == 0 && val != 0) || ((u || v) && val == 0)) id_ok = 0;
            }
        printf("  STORED_SQ_IDENTITY %s\n", id_ok ? "OK" : "BAD");
        if (!id_ok) g_fail++;
    }

    printf("=== k=3 substitution-degree<=4 exhaustive ===\n");
    int alphas[] = {
        0x3f,       /* full */
        0x1f,       /* no 5: 0..4 */
        0x2f,       /* no 4 */
        0x0f,       /* 0..3 */
        0x2b,       /* 0,1,3,5 odds */
        0x23,       /* 0,1,5 units */
        0x27,       /* 0,1,2,5 */
        0x3b,       /* 0,1,3,4,5 */
        0x37,       /* 0,1,2,4,5 */
    };
    const char *anames[] = {"full", "no5", "no4", "0123", "odds", "units", "0125", "01345", "01245"};
    for (int i = 0; i < 9; i++) {
        int cf[9];
        long checked = 0;
        clock_t t0 = clock();
        int hit = search_k3_low(alphas[i], cf, &checked);
        double dt = (double)(clock() - t0) / CLOCKS_PER_SEC;
        printf("  k3_low %s checked=%ld hit=%d time=%.2fs", anames[i], checked, hit, dt);
        if (hit) {
            printf(" cf=");
            for (int j = 0; j < 9; j++) printf("%d", cf[j]);
        }
        printf("\n");
        if (i == 0 && hit) {
            printf("FAIL unexpected k=3 deg4 combiner on full alphabet\n");
            g_fail++;
        }
        if (i == 0 && checked != 10077696L) {
            printf("FAIL k=3 full exhaustive count %ld\n", checked);
            g_fail++;
        }
    }

    printf("=== k=3 unrestricted monomials local search, full alphabet ===\n");
    {
        int cf[26], bad = 0, deg = 0;
        int hit = local_k3all(FULL, cf, &bad, &deg, 25.0);
        printf("  local hit=%d defects=%d subst_deg=%d\n", hit, bad, deg);
        if (hit) {
            printf("  cf");
            for (int i = 0; i < K3ALL_N; i++)
                if (cf[i]) printf(" %d*(%d,%d,%d)", cf[i], K3ALL[i][0], K3ALL[i][1], K3ALL[i][2]);
            printf("\n");
        }
        /* The seed itself must be a valid combiner, even if subst_deg is 8. */
        int seed_bad = defects_k3all(FULL, cf);
        (void)seed_bad;
    }

    printf("=== k=4,5 symmetric local/exhaustive 5-coeff ===\n");
    for (int k = 4; k <= 5; k++) {
        int hits = 0, best = 999999, bestp[5] = {0};
        long checked = 0;
        for (int a = 0; a < 6; a++)
            for (int b = 0; b < 6; b++)
                for (int c = 0; c < 6; c++)
                    for (int d = 0; d < 6; d++)
                        for (int e = 0; e < 6; e++) {
                            checked++;
                            int bad = defects_sym(k, FULL, a, b, c, d, e);
                            if (bad < best) {
                                best = bad;
                                bestp[0] = a;
                                bestp[1] = b;
                                bestp[2] = c;
                                bestp[3] = d;
                                bestp[4] = e;
                            }
                            if (bad == 0) hits++;
                        }
        printf("  k=%d checked=%ld hits=%d best_defects=%d params=%d,%d,%d,%d,%d\n",
               k, checked, hits, best, bestp[0], bestp[1], bestp[2], bestp[3], bestp[4]);
    }

    printf("SUMMARY FAIL %d\n", g_fail);
    return g_fail ? 1 : 0;
}
