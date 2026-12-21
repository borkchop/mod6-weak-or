/* Wave 33C: minimum F3 origin degree and derivative maximin ratios.
   Time-capped.  Writes minod.json. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <time.h>

#define MAXN 12
#define MAXP 4096
#define MAXM 900
#define MAXZ 4096

static int N, NP, Z;
static uint8_t qcof[MAXP], qval[MAXP];
static int zeros[MAXZ];

static int popc(int x) { return __builtin_popcount((unsigned)x); }
static int binom(int n, int k) {
    if (k < 0 || k > n) return 0;
    long long c = 1;
    for (int i = 0; i < k; i++) c = c * (n - i) / (i + 1);
    return (int)c;
}
static int mons_upto(int n, int k) {
    int s = 0; for (int j = 0; j <= k && j <= n; j++) s += binom(n, j); return s;
}
static int mon_eval(int T, int x) { return ((T & x) == T) ? 1 : 0; }

static double now_sec(void) {
    struct timespec ts; clock_gettime(CLOCK_MONOTONIC, &ts);
    return ts.tv_sec + ts.tv_nsec * 1e-9;
}
static double T0, LIMIT = 170.0;
static int timed_out(void) { return now_sec() - T0 > LIMIT; }

static void eval_q(void) {
    for (int x = 0; x < NP; x++) {
        int v = 0;
        for (int t = 1; t < NP; t++) if (qcof[t] && ((t & x) == t)) v ^= 1;
        qval[x] = (uint8_t)v;
    }
    Z = 0;
    for (int x = 0; x < NP; x++) if (!qval[x]) zeros[Z++] = x;
}
static void clear_q(void) { memset(qcof, 0, sizeof qcof); }

static int rank_f3(uint8_t *A, int rows, int cols) {
    int rank = 0;
    for (int col = 0, row = 0; col < cols && row < rows; col++) {
        int sel = -1;
        for (int i = row; i < rows; i++) if (A[i * cols + col]) { sel = i; break; }
        if (sel < 0) continue;
        if (sel != row) for (int j = col; j < cols; j++) {
            uint8_t tmp = A[row * cols + j];
            A[row * cols + j] = A[sel * cols + j];
            A[sel * cols + j] = tmp;
        }
        uint8_t inv = A[row * cols + col] == 1 ? 1 : 2;
        for (int j = col; j < cols; j++) A[row * cols + j] = (uint8_t)((A[row * cols + j] * inv) % 3);
        for (int i = 0; i < rows; i++) if (i != row && A[i * cols + col]) {
            uint8_t f = A[i * cols + col];
            for (int j = col; j < cols; j++) {
                int v = (int)A[i * cols + j] - (int)f * (int)A[row * cols + j];
                v %= 3; if (v < 0) v += 3;
                A[i * cols + j] = (uint8_t)v;
            }
        }
        row++; rank++;
    }
    return rank;
}

static int collect_mons(int n, int k, int *out) {
    int m = 0, lim = 1 << n;
    for (int t = 0; t < lim; t++) if (popc(t) <= k) out[m++] = t;
    return m;
}

static int origin_in_span(const int *S, int ns, int n, int k) {
    int mons[MAXM];
    int m = collect_mons(n, k, mons);
    if (m > MAXM || ns <= 0) return -1;
    uint8_t *A = (uint8_t *)calloc((size_t)ns * (size_t)(m + 1), 1);
    uint8_t *B = (uint8_t *)calloc((size_t)ns * (size_t)m, 1);
    if (!A || !B) { free(A); free(B); return -1; }
    for (int i = 0; i < ns; i++) {
        int x = S[i];
        for (int j = 0; j < m; j++) {
            uint8_t v = (uint8_t)mon_eval(mons[j], x);
            A[i * (m + 1) + j] = v; B[i * m + j] = v;
        }
        A[i * (m + 1) + m] = (x == 0) ? 1 : 0;
    }
    int rB = rank_f3(B, ns, m);
    int rA = rank_f3(A, ns, m + 1);
    free(A); free(B);
    return rA == rB;
}

static int origin_degree_on(const int *S, int ns, int n) {
    int has0 = 0; for (int i = 0; i < ns; i++) if (!S[i]) has0 = 1;
    if (!has0) return -1;
    /* incremental: start from a cheap lower guess */
    for (int k = 0; k <= n; k++) {
        if (mons_upto(n, k) > MAXM) return -2;
        int r = origin_in_span(S, ns, n, k);
        if (r < 0) return -2;
        if (r) return k;
    }
    return n;
}

static int origin_degree_q(void) { return origin_degree_on(zeros, Z, N); }

static uint32_t rng = 1;
static uint32_t rnd(void) {
    rng ^= rng << 13; rng ^= rng >> 17; rng ^= rng << 5; return rng;
}

static void q_random(int n, int d, uint32_t seed) {
    N = n; NP = 1 << n; clear_q(); rng = seed ? seed : 1;
    for (int t = 1; t < NP; t++) {
        int p = popc(t);
        if (p >= 1 && p <= d) qcof[t] = (uint8_t)(rnd() & 1u);
    }
    eval_q();
}

static void q_sym(int n, int d) {
    N = n; NP = 1 << n; clear_q();
    for (int t = 1; t < NP; t++) if (popc(t) <= d) qcof[t] = 1;
    eval_q();
}

static void q_elem(int n, int r) {
    N = n; NP = 1 << n; clear_q();
    for (int t = 1; t < NP; t++) if (popc(t) == r) qcof[t] = 1;
    eval_q();
}

static void q_monomial(int n, int d) {
    N = n; NP = 1 << n; clear_q();
    qcof[(1 << d) - 1] = 1; eval_q();
}

static void q_disjoint(int n, int d) {
    N = n; NP = 1 << n; clear_q();
    for (int i = 0; i + d <= n; i += d) {
        int mask = 0; for (int b = 0; b < d; b++) mask |= 1 << (i + b);
        qcof[mask] = 1;
    }
    eval_q();
}

static void q_prod_linear(int n, int d) {
    /* q = x1 (x2+...+x_d) + x_{d+1}+... roughly a product of two forms plus tail.
       Implemented as ANF of (sum_{i<d} x_i) * x_d, degree 2, plus higher if d>2
       by multiplying an extra variable. */
    N = n; NP = 1 << n; clear_q();
    if (d == 2) {
        /* (x0+x1)*x2 = x0 x2 + x1 x2 */
        if (n >= 3) { qcof[(1<<0)|(1<<2)] = 1; qcof[(1<<1)|(1<<2)] = 1; }
    } else {
        /* x0 * x1 * ... * x_{d-2} * (x_{d-1}+x_d) */
        int base = 0;
        for (int i = 0; i < d - 1 && i < n; i++) base |= 1 << i;
        if (d - 1 < n) {
            qcof[base | (1 << (d - 1))] = 1;
            if (d < n) qcof[base | (1 << d)] = 1;
        }
    }
    eval_q();
}

static void q_two_block(int blocks, int bsz) {
    /* OR of block parities, degree = blocks? Over F2 OR of t bits has degree t.
       For two parities, degree 2. */
    int n = blocks * bsz;
    N = n; NP = 1 << n; clear_q();
    /* recursive OR of parities p0, p1, ... : start with p0, then s = s + p + s*p */
    /* We'll build ANF by evaluating? Easier: q(x)=1 unless some block even? 
       Weak-OR two-block uses q=0 iff both even, i.e. OR of parities = 0 iff both 0.
       Parity 0 means even weight. */
    /* Compute ANF via Möbius over F2 from values. */
    uint8_t *val = (uint8_t *)calloc((size_t)NP, 1);
    for (int x = 0; x < NP; x++) {
        int all_even = 1;
        int any_odd_parity = 0;
        for (int b = 0; b < blocks; b++) {
            int w = 0;
            for (int i = 0; i < bsz; i++) if (x & (1 << (b * bsz + i))) w++;
            if (w & 1) any_odd_parity = 1;
            (void)all_even;
        }
        val[x] = (uint8_t)any_odd_parity; /* OR of parities */
    }
    /* Möbius F2 */
    for (int b = 0; b < n; b++) {
        int bit = 1 << b;
        for (int mask = 0; mask < NP; mask++) if (mask & bit) val[mask] ^= val[mask ^ bit];
    }
    clear_q();
    for (int t = 1; t < NP; t++) qcof[t] = val[t];
    free(val);
    eval_q();
}

/* Find separator values if od known. */
static int find_separator(int k, uint8_t *P) {
    int mons[MAXM];
    int m = collect_mons(N, k, mons);
    if (m > MAXM) return 0;
    int rows = Z, cols = m + 1;
    uint8_t *A = (uint8_t *)calloc((size_t)rows * (size_t)cols, 1);
    if (!A) return 0;
    for (int i = 0; i < rows; i++) {
        int x = zeros[i];
        for (int j = 0; j < m; j++) A[i * cols + j] = (uint8_t)mon_eval(mons[j], x);
        A[i * cols + m] = (x == 0) ? 1 : 0;
    }
    int *where = (int *)malloc((size_t)m * sizeof(int));
    for (int j = 0; j < m; j++) where[j] = -1;
    int row = 0;
    for (int col = 0; col < m && row < rows; col++) {
        int sel = -1;
        for (int i = row; i < rows; i++) if (A[i * cols + col]) { sel = i; break; }
        if (sel < 0) continue;
        if (sel != row) for (int j = col; j < cols; j++) {
            uint8_t tmp = A[row * cols + j];
            A[row * cols + j] = A[sel * cols + j];
            A[sel * cols + j] = tmp;
        }
        uint8_t inv = A[row * cols + col] == 1 ? 1 : 2;
        for (int j = col; j < cols; j++) A[row * cols + j] = (uint8_t)((A[row * cols + j] * inv) % 3);
        for (int i = 0; i < rows; i++) if (i != row && A[i * cols + col]) {
            uint8_t f = A[i * cols + col];
            for (int j = col; j < cols; j++) {
                int v = (int)A[i * cols + j] - (int)f * (int)A[row * cols + j];
                v %= 3; if (v < 0) v += 3;
                A[i * cols + j] = (uint8_t)v;
            }
        }
        where[col] = row; row++;
    }
    for (int i = row; i < rows; i++) {
        int all0 = 1; for (int j = 0; j < m; j++) if (A[i * cols + j]) all0 = 0;
        if (all0 && A[i * cols + m]) { free(A); free(where); return 0; }
    }
    uint8_t *c = (uint8_t *)calloc((size_t)m, 1);
    for (int col = 0; col < m; col++) if (where[col] >= 0) c[col] = A[where[col] * cols + m];
    for (int x = 0; x < NP; x++) {
        int v = 0;
        for (int j = 0; j < m; j++) if (c[j] && mon_eval(mons[j], x)) v = (v + c[j]) % 3;
        P[x] = (uint8_t)v;
    }
    free(A); free(where); free(c);
    return P[0] != 0;
}

static int pick_bit(int v) { for (int i = 0; i < N; i++) if (v & (1 << i)) return i; return 0; }

static int deriv_od(uint8_t *P, int *best, int *worst, int *dirs, int *tight) {
    *best = 100000; *worst = -1; *dirs = 0; *tight = 0;
    int od_unused = 0; (void)od_unused; (void)P;
    return 0;
}

static void analyze_deriv(int od, int *best, int *worst, int *dirs, int *tight, int *sum_ok) {
    uint8_t P[MAXP];
    *best = -1; *worst = -1; *dirs = 0; *tight = 0; *sum_ok = 0;
    if (od <= 0 || !find_separator(od, P)) return;
    int bmin = 100000, bmax = -1;
    for (int v = 1; v < NP; v++) {
        if (N >= 10 && popc(v) > 1) continue;
        if (N >= 8 && N < 10 && popc(v) > 2) continue;
        if (!P[v]) continue;
        int i = pick_bit(v);
        int face[MAXZ], nf = 0, Sred[MAXZ];
        int bit = 1 << i;
        for (int x = 0; x < NP; x++) {
            if (x & bit) continue;
            if (qval[x] != qval[x ^ v]) face[nf++] = x;
        }
        int has0 = 0;
        for (int t = 0; t < nf; t++) {
            int x = face[t];
            if (!x) has0 = 1;
            int y = 0, b = 0;
            for (int k = 0; k < N; k++) if (k != i) {
                if (x & (1 << k)) y |= 1 << b;
                b++;
            }
            Sred[t] = y;
        }
        if (!has0) continue;
        int dod = origin_degree_on(Sred, nf, N - 1);
        (*dirs)++;
        if (dod < 0) continue;
        if (dod < bmin) bmin = dod;
        if (dod > bmax) bmax = dod;
        if (dod >= 2 * od) (*tight)++;
        /* sum isolate check */
        int good = 1;
        uint8_t s0 = (uint8_t)((P[0] + P[v]) % 3);
        if (!s0) good = 0;
        for (int t = 0; t < nf && good; t++) {
            int x = face[t];
            if (!x) continue;
            if (((P[x] + P[x ^ v]) % 3) != 0) good = 0;
        }
        if (good) (*sum_ok)++;
    }
    *best = (bmin == 100000) ? -1 : bmin;
    *worst = bmax;
}

static FILE *JF;
static int first = 1;
static void sep(void) { if (!first) fprintf(JF, ",\n"); first = 0; }

static void record_family(const char *fam, int n, int d, int od) {
    sep();
    fprintf(JF, "    {\"family\":\"%s\",\"N\":%d,\"d\":%d,\"zeros\":%d,\"od\":%d,\"N_over_od_x100\":%d}",
            fam, n, d, Z, od, od > 0 ? (n * 100) / od : -1);
}

int main(int argc, char **argv) {
    T0 = now_sec();
    const char *out = argc > 1 ? argv[1] : "minod.json";
    JF = fopen(out, "w");
    fprintf(JF, "{\n  \"families\":[\n");
    first = 1;

    int global_min_od[13][5];
    int global_min_zeros[13][5];
    char global_min_fam[13][5][32];
    for (int n = 0; n <= 12; n++) for (int d = 0; d <= 4; d++) {
        global_min_od[n][d] = 99;
        global_min_zeros[n][d] = 0;
        global_min_fam[n][d][0] = 0;
    }

    #define CONSIDER(fam, n, d) do { \
        int od_ = origin_degree_q(); \
        record_family(fam, n, d, od_); \
        if (od_ >= 0 && od_ < global_min_od[n][d]) { \
            global_min_od[n][d] = od_; global_min_zeros[n][d] = Z; \
            snprintf(global_min_fam[n][d], 32, "%s", fam); \
        } \
    } while (0)

    for (int d = 2; d <= 4; d++) {
        for (int n = d + 2; n <= 10; n++) {
            if (timed_out()) break;
            if (mons_upto(n, n) > MAXM && n > 9) continue;
            q_sym(n, d); CONSIDER("sym_sum_e", n, d);
            q_elem(n, d); CONSIDER("elem_d", n, d);
            q_monomial(n, d); CONSIDER("monomial", n, d);
            q_disjoint(n, d); CONSIDER("disjoint", n, d);
            q_prod_linear(n, d); CONSIDER("prod_linear", n, d);
        }
    }
    if (!timed_out()) { q_two_block(2, 4); CONSIDER("two_block_b4", 8, 2); }
    if (!timed_out()) { q_two_block(2, 5); CONSIDER("two_block_b5", 10, 2); }
    if (!timed_out()) { q_two_block(3, 3); CONSIDER("three_block_b3", 9, 3); }

    /* Random search for smaller origin degree. */
    fprintf(JF, "\n  ],\n  \"random_min\":[\n");
    first = 1;
    int rconf[][3] = {{6,2,80},{7,2,60},{8,2,40},{9,2,20},{6,3,80},{7,3,50},{8,3,30},{9,3,16},{8,4,24},{9,4,12},{0,0,0}};
    for (int c = 0; rconf[c][0]; c++) {
        if (timed_out()) break;
        int n = rconf[c][0], d = rconf[c][1], samples = rconf[c][2];
        int minod = 99, maxod = -1, seedmin = 0, cnt = 0;
        for (int s = 1; s <= samples; s++) {
            if (timed_out()) break;
            q_random(n, d, 17u * (uint32_t)s + 101u * (uint32_t)n + 13u * (uint32_t)d);
            int od = origin_degree_q();
            if (od < 0) continue;
            cnt++;
            if (od < minod) { minod = od; seedmin = s; }
            if (od > maxod) maxod = od;
            if (od < global_min_od[n][d]) {
                global_min_od[n][d] = od; global_min_zeros[n][d] = Z;
                snprintf(global_min_fam[n][d], 32, "random");
            }
        }
        sep();
        fprintf(JF, "    {\"N\":%d,\"d\":%d,\"samples\":%d,\"min_od\":%d,\"max_od\":%d,\"seed\":%d}",
                n, d, cnt, minod, maxod, seedmin);
    }

    /* Exhaustive d=2, N=5. */
    fprintf(JF, "\n  ],\n  \"exhaust_d2_N5\":");
    {
        int n = 5, d = 2;
        N = n; NP = 1 << n;
        int mons[64], m = 0;
        for (int t = 1; t < NP; t++) if (popc(t) <= d) mons[m++] = t;
        int minod = 99, maxod = -1, cnt = 0, hist[16] = {0};
        uint32_t lim = 1u << m;
        for (uint32_t mask = 1; mask < lim; mask++) {
            if (timed_out()) break;
            clear_q();
            for (int i = 0; i < m; i++) if (mask & (1u << i)) qcof[mons[i]] = 1;
            eval_q();
            int od = origin_degree_q();
            if (od < 0) continue;
            cnt++;
            if (od < minod) minod = od;
            if (od > maxod) maxod = od;
            if (od < 16) hist[od]++;
            if (od < global_min_od[n][d]) {
                global_min_od[n][d] = od; global_min_zeros[n][d] = Z;
                snprintf(global_min_fam[n][d], 32, "exhaust");
            }
        }
        fprintf(JF, "{\"N\":5,\"d\":2,\"checked\":%d,\"min_od\":%d,\"max_od\":%d,\"hist\":[",
                cnt, minod, maxod);
        for (int k = 0; k <= maxod && k < 16; k++) {
            if (k) fprintf(JF, ",");
            fprintf(JF, "%d", hist[k]);
        }
        fprintf(JF, "]}");
    }

    /* Derivative maximin on min-od structured instances and parity. */
    fprintf(JF, ",\n  \"deriv\":[\n");
    first = 1;
    struct { const char *name; int n; int d; int kind; } D[] = {
        {"parity", 5, 1, 0}, {"parity", 7, 1, 0}, {"parity", 9, 1, 0},
        {"sym", 8, 3, 1}, {"sym", 9, 3, 1}, {"sym", 10, 3, 1},
        {"sym", 8, 2, 1}, {"sym", 9, 2, 1},
        {"elem", 8, 3, 2}, {"two_block", 10, 2, 3},
        {"disjoint", 8, 2, 4}, {"monomial", 8, 3, 5},
        {NULL, 0, 0, 0}
    };
    int maximin_x100 = 0;
    int any_all_tight = 0;
    for (int i = 0; D[i].name; i++) {
        if (timed_out()) break;
        int n = D[i].n, d = D[i].d;
        if (D[i].kind == 0) { N = n; NP = 1 << n; clear_q(); for (int b = 0; b < n; b++) qcof[1 << b] = 1; eval_q(); }
        else if (D[i].kind == 1) q_sym(n, d);
        else if (D[i].kind == 2) q_elem(n, d);
        else if (D[i].kind == 3) q_two_block(2, 5);
        else if (D[i].kind == 4) q_disjoint(n, d);
        else q_monomial(n, d);
        int od = origin_degree_q();
        int best, worst, dirs, tight, sum_ok;
        analyze_deriv(od, &best, &worst, &dirs, &tight, &sum_ok);
        int best_ratio = (od > 0 && best >= 0) ? (best * 100) / od : -1;
        int worst_ratio = (od > 0 && worst >= 0) ? (worst * 100) / od : -1;
        if (best_ratio > maximin_x100) maximin_x100 = best_ratio;
        if (dirs > 0 && tight == dirs) any_all_tight++;
        sep();
        fprintf(JF, "    {\"name\":\"%s\",\"N\":%d,\"d\":%d,\"od\":%d,\"best_deriv_od\":%d,\"worst_deriv_od\":%d,\"dirs\":%d,\"tight\":%d,\"sum_ok\":%d,\"best_ratio_x100\":%d,\"worst_ratio_x100\":%d}",
                D[i].name, N, d, od, best, worst, dirs, tight, sum_ok, best_ratio, worst_ratio);
    }

    fprintf(JF, "\n  ],\n  \"min_od_table\":[\n");
    first = 1;
    for (int d = 2; d <= 4; d++) for (int n = d + 2; n <= 10; n++) {
        if (global_min_od[n][d] == 99) continue;
        sep();
        int od = global_min_od[n][d];
        fprintf(JF, "    {\"N\":%d,\"d\":%d,\"min_od\":%d,\"family\":\"%s\",\"zeros\":%d,\"design_floor\":%d,\"quad_floor\":%d}",
                n, d, od, global_min_fam[n][d], global_min_zeros[n][d],
                (n - d) / (1 << d), d == 2 ? n / 3 : -1);
    }

    fprintf(JF, "\n  ],\n  \"maximin_best_ratio_x100\":%d,\n", maximin_x100);
    fprintf(JF, "  \"instances_all_dirs_tight\":%d,\n", any_all_tight);
    fprintf(JF, "  \"elapsed_sec\":%.3f,\n  \"timed_out\":%s\n}\n",
            now_sec() - T0, timed_out() ? "true" : "false");
    fclose(JF);
    fprintf(stderr, "minod done in %.2fs\n", now_sec() - T0);
    return 0;
}
