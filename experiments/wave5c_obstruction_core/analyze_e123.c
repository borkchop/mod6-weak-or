/* Fast dissection of degree-<=4 separators for q = e1+e2+e3.
 * Modes:
 *   n14     enumerate the closed form, print the combinatorial obstruction, shrink cores
 *   n15     enumerate the closed form
 *   core14  check the stored 32-point core against the closed form
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

static int N, L;
static int s_tab[32], f_tab[32];
static int sum_t_zero;

static int wt(int x) { return __builtin_popcount((unsigned)x); }

static int t_dot(const int *t, int x) {
    int s = 0;
    for (int i = 0; i < N; i++) if (x >> i & 1) s += t[i];
    return s % 3;
}

static int P_of(const int *t, int x) {
    int w = wt(x);
    return (s_tab[w] + f_tab[w] * t_dot(t, x)) % 3;
}

static long long n_forms(void) {
    long long total = 1;
    for (int i = 0; i < N; i++) total *= 3;
    return total;
}

static void decode(long long c, int *t) {
    for (int i = 0; i < N; i++) { t[i] = (int)(c % 3); c /= 3; }
}

static int form_admissible(const int *t) {
    if (!sum_t_zero) return 1;
    int sm = 0;
    for (int i = 0; i < N; i++) sm += t[i];
    return sm % 3 == 0;
}

static int hits_two_on_cube(const int *t) {
    /* Check light weights first: they reject almost every linear form. */
    for (int w = 1; w <= N; w++) {
        if (!f_tab[w] && s_tab[w] != 2) continue;
        for (int x = 1; x < L; x++) {
            if (wt(x) != w) continue;
            if (!f_tab[w]) { if (s_tab[w] == 2) return 1; continue; }
            if (P_of(t, x) == 2) return 1;
        }
    }
    return 0;
}

static long long enum_01(void) {
    int t[20];
    long long total = n_forms(), n01 = 0;
    for (long long c = 0; c < total; c++) {
        decode(c, t);
        if (!form_admissible(t)) continue;
        if (!hits_two_on_cube(t)) n01++;
    }
    return n01;
}

static int core_unsat(const int *pts, int m) {
    int t[20];
    long long total = n_forms();
    for (long long c = 0; c < total; c++) {
        decode(c, t);
        if (!form_admissible(t)) continue;
        int hit = 0;
        for (int j = 0; j < m; j++) if (P_of(t, pts[j]) == 2) { hit = 1; break; }
        if (!hit) return 0;
    }
    return 1;
}

static int core_irredundant(const int *pts, int m) {
    int tmp[512];
    for (int drop = 0; drop < m; drop++) {
        int k = 0;
        for (int j = 0; j < m; j++) if (j != drop) tmp[k++] = pts[j];
        if (core_unsat(tmp, k)) return 0;
    }
    return 1;
}

static int shrink_core(int *pts, int m, unsigned seed) {
    unsigned rng = seed ? seed : 1u;
    for (int i = m - 1; i > 0; i--) {
        rng = rng * 1664525u + 1013904223u;
        int j = (int)(rng % (unsigned)(i + 1));
        int tmp = pts[i]; pts[i] = pts[j]; pts[j] = tmp;
    }
    int cur = m;
    for (int i = 0; i < cur; ) {
        int saved = pts[i];
        pts[i] = pts[cur - 1];
        if (core_unsat(pts, cur - 1)) cur--;
        else {
            pts[cur - 1] = pts[i];
            pts[i] = saved;
            i++;
        }
    }
    return cur;
}

static void setup_n14(void) {
    N = 14; L = 1 << N; sum_t_zero = 0;
    int s[] = {1,1,2,0,0,1,2,2,0,1,1,2,0,0,1};
    int f[] = {0,2,1,0,0,2,1,1,0,2,2,1,0,0,2};
    memcpy(s_tab, s, sizeof s); memcpy(f_tab, f, sizeof f);
}

static void setup_n15(void) {
    N = 15; L = 1 << N; sum_t_zero = 0;
    int s[] = {1,1,2,0,0,1,2,2,0,1,1,2,0,0,1,2};
    int f[] = {0,1,2,0,0,1,2,2,0,1,1,2,0,0,1,2};
    memcpy(s_tab, s, sizeof s); memcpy(f_tab, f, sizeof f);
}

static void dump_pts(const char *tag, const int *pts, int m) {
    printf("%s size=%d points", tag, m);
    for (int i = 0; i < m; i++) printf(" %d", pts[i]);
    printf("\n%s_WEIGHTS", tag);
    for (int i = 0; i < m; i++) printf(" %d", wt(pts[i]));
    printf("\n");
}

int main(int argc, char **argv) {
    if (argc < 2) return 1;
    if (!strcmp(argv[1], "n14")) {
        setup_n14();
        long long n01 = enum_01();
        printf("N14_CLOSED_FORM_01 count=%lld checked=%lld\n", n01, n_forms());

        int t[20];
        /* Case: all coefficients 1. */
        for (int i = 0; i < N; i++) t[i] = 1;
        int w6 = -1;
        for (int x = 0; x < L; x++) if (wt(x) == 6 && t_dot(t, x) == 0) { w6 = x; break; }
        printf("CASE_ALL_ONES witness_w6=%d t=%d P=%d\n", w6, t_dot(t, w6), P_of(t, w6));

        /* Case: exactly one zero coefficient. */
        int blocked = 0;
        for (int z = 0; z < N; z++) {
            for (int i = 0; i < N; i++) t[i] = 1;
            t[z] = 0;
            int wit = -1;
            for (int x = 0; x < L; x++) {
                if (wt(x) == 6 && !(x >> z & 1) && t_dot(t, x) == 0) { wit = x; break; }
            }
            if (wit < 0) blocked++;
            if (z == 0) printf("CASE_ONE_ZERO z=0 witness=%d P=%d\n", wit, P_of(t, wit));
        }
        printf("ONE_ZERO_UNBLOCKED %d\n", blocked);

        /* Structured core: all singletons, all pairs, and one weight-6 witness per zero position.
         * Pairs are redundant for the written proof once singletons force t in {0,1}^N and
         * weight-6 kills every assignment with at most one zero; assignments with >=2 zeros
         * are killed by the corresponding pair, or by weight-6 when at least 6 ones remain.
         * We certify the compact singleton + weight-6 core separately below. */
        int core[64], m = 0;
        for (int i = 0; i < N; i++) core[m++] = 1 << i;
        for (int z = 0; z < N; z++) {
            int wit = -1;
            for (int x = 0; x < L; x++) if (wt(x) == 6 && !(x >> z & 1)) { wit = x; break; }
            core[m++] = wit;
        }
        /* The 14+14 set kills every t in {0,1}^N, but a t with some coordinate 2 is killed
         * by the corresponding singleton. So this 28-set is a complete core. */
        printf("CORE28 unsat=%d irredundant=%d\n", core_unsat(core, m), core_irredundant(core, m));
        dump_pts("CORE28", core, m);

        int shr[64];
        memcpy(shr, core, sizeof(int) * m);
        int ms = shrink_core(shr, m, 1);
        printf("CORE28_SHRUNK unsat=%d irredundant=%d\n", core_unsat(shr, ms), core_irredundant(shr, ms));
        dump_pts("CORE28_SHRUNK", shr, ms);

        /* Also shrink the published 32-point core. */
        int pub[] = {15838,882,9606,9073,9539,8309,2064,11270,9545,6266,15112,2363,11514,11200,16289,9365,2263,15009,15483,2893,15930,1022,13007,9470,15299,11781,2552,5510,12927,12956,12902,5678};
        printf("PUB32 unsat=%d irredundant=%d\n", core_unsat(pub, 32), core_irredundant(pub, 32));

        return n01 == 0 ? 0 : 2;
    }
    if (!strcmp(argv[1], "n15")) {
        setup_n15();
        long long n01 = enum_01();
        printf("N15_CLOSED_FORM_01 count=%lld checked=%lld\n", n01, n_forms());
        return 0;
    }
    if (!strcmp(argv[1], "core14")) {
        setup_n14();
        int pts[] = {15838,882,9606,9073,9539,8309,2064,11270,9545,6266,15112,2363,11514,11200,16289,9365,2263,15009,15483,2893,15930,1022,13007,9470,15299,11781,2552,5510,12927,12956,12902,5678};
        printf("STORED_CORE unsat=%d irredundant=%d\n", core_unsat(pts, 32), core_irredundant(pts, 32));
        int occ[14] = {0};
        for (int j = 0; j < 32; j++) {
            int x = pts[j], w = wt(x);
            printf("ROW x=%d w=%d s=%d f=%d K", x, w, s_tab[w], f_tab[w]);
            for (int i = 0; i < N; i++) {
                int ki = (x >> i & 1) ? f_tab[w] : 0;
                if (x >> i & 1) occ[i]++;
                printf(" %d", ki);
            }
            printf("\n");
        }
        printf("OCC");
        for (int i = 0; i < N; i++) printf(" %d", occ[i]);
        printf("\n");
        return 0;
    }
    return 1;
}
