/* Exhaust the affine space of degree-<=D origin separators and decide whether
 * any is {0,1}-valued on the whole cube. Reads affine_sep output on stdin
 * after a header line "N" and the q bitstring supplied separately.
 *
 * Usage:
 *   enum_01 N qbits < affine_stdout
 * affine_stdout format: DIM/RANK/MONS line, PART line, KER line, kernel rows.
 *
 * MITM over the kernel when DIM >= 8, otherwise plain enumeration.
 * Prints SAT and a coefficient vector, or UNSAT and the number of candidates.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

static int N, L, M, KAPPA;
static int *monos;
static char *q;
static int *part;          /* M coefficients */
static int *ker;           /* KAPPA * M */
static int *comp;          /* complement points, q=1 */
static int nC;
static uint8_t *pval;      /* particular values on complement */
static uint8_t *kval;      /* KAPPA * nC kernel values on complement */
static long long checked;

static int wt(int x) { return __builtin_popcount((unsigned)x); }

static int build_monos(int D) {
    int cap = 1;
    for (int d = 1; d <= D; d++) {
        int c = 1;
        for (int i = 1; i <= d; i++) c = c * (N - d + i) / i;
        cap += c;
    }
    monos = malloc((size_t)cap * sizeof(int));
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
    return m;
}

static int eval_coef(const int *c, int x) {
    int s = c[0];
    for (int j = 1; j < M; j++)
        if ((x & monos[j]) == monos[j]) s += c[j];
    s %= 3;
    return s;
}

static int mod3(int x) { x %= 3; return x < 0 ? x + 3 : x; }

/* returns 1 if values on complement avoid 2; vals length nC */
static int avoids_two(const uint8_t *vals) {
    for (int i = 0; i < nC; i++) if (vals[i] == 2) return 0;
    return 1;
}

static void add_scaled(uint8_t *dst, const uint8_t *src, int a) {
    if (!a) return;
    if (a == 1) {
        for (int i = 0; i < nC; i++) {
            int v = dst[i] + src[i];
            dst[i] = (uint8_t)(v >= 3 ? v - 3 : v);
        }
    } else {
        for (int i = 0; i < nC; i++) {
            int v = dst[i] + 2 * src[i];
            dst[i] = (uint8_t)(v % 3);
        }
    }
}

static int found;
static int found_assign[64];

static void dfs_plain(int i, uint8_t *vals, int *asg) {
    if (found) return;
    if (i == KAPPA) {
        checked++;
        if (avoids_two(vals)) {
            found = 1;
            memcpy(found_assign, asg, (size_t)KAPPA * sizeof(int));
        }
        return;
    }
    uint8_t *save = malloc((size_t)nC);
    memcpy(save, vals, (size_t)nC);
    for (int a = 0; a < 3 && !found; a++) {
        memcpy(vals, save, (size_t)nC);
        add_scaled(vals, kval + (size_t)i * nC, a);
        asg[i] = a;
        dfs_plain(i + 1, vals, asg);
    }
    free(save);
}

/* MITM: left half enumerated fully, right half scanned with early abort. */
static void mitm(void) {
    int Lh = KAPPA / 2;
    int Rh = KAPPA - Lh;
    long long nL = 1, nR = 1;
    for (int i = 0; i < Lh; i++) nL *= 3;
    for (int i = 0; i < Rh; i++) nR *= 3;
    uint8_t *left = malloc((size_t)nL * (size_t)nC);
    int *lasg = malloc((size_t)nL * (size_t)Lh * sizeof(int));
    uint8_t *cur = malloc((size_t)nC);
    /* enumerate left by counting in base 3 */
    for (long long t = 0; t < nL; t++) {
        memcpy(cur, pval, (size_t)nC);
        long long u = t;
        for (int i = 0; i < Lh; i++) {
            int a = (int)(u % 3); u /= 3;
            lasg[t * Lh + i] = a;
            add_scaled(cur, kval + (size_t)i * nC, a);
        }
        memcpy(left + (size_t)t * nC, cur, (size_t)nC);
    }
    uint8_t *rvals = malloc((size_t)nR * (size_t)nC);
    int *rasg = malloc((size_t)nR * (size_t)Rh * sizeof(int));
    for (long long t = 0; t < nR; t++) {
        memset(cur, 0, (size_t)nC);
        long long u = t;
        for (int i = 0; i < Rh; i++) {
            int a = (int)(u % 3); u /= 3;
            rasg[t * Rh + i] = a;
            add_scaled(cur, kval + (size_t)(Lh + i) * nC, a);
        }
        memcpy(rvals + (size_t)t * nC, cur, (size_t)nC);
    }
    /* order complement points by how often particular+left varies: use given order,
     * but first try points with many distinct kernel influences — already mixed. */
    for (long long a = 0; a < nL && !found; a++) {
        const uint8_t *lv = left + (size_t)a * nC;
        for (long long b = 0; b < nR; b++) {
            checked++;
            const uint8_t *rv = rvals + (size_t)b * nC;
            int ok = 1;
            for (int i = 0; i < nC; i++) {
                int v = lv[i] + rv[i];
                if (v >= 3) v -= 3;
                if (v == 2) { ok = 0; break; }
            }
            if (ok) {
                found = 1;
                for (int i = 0; i < Lh; i++) found_assign[i] = lasg[a * Lh + i];
                for (int i = 0; i < Rh; i++) found_assign[Lh + i] = rasg[b * Rh + i];
                break;
            }
        }
    }
    free(left); free(lasg); free(cur); free(rvals); free(rasg);
}

int main(int argc, char **argv) {
    if (argc < 3) return 1;
    N = atoi(argv[1]);
    q = argv[2];
    L = 1 << N;
    if ((int)strlen(q) != L) return 1;
    char tag[16];
    int rank, mons_claimed, znz;
    if (scanf("%s", tag) != 1) return 1;
    if (strcmp(tag, "UNSAT_LINEAR") == 0) {
        printf("NO_SEPARATOR\n");
        return 0;
    }
    if (strcmp(tag, "DIM") != 0) return 1;
    if (scanf("%d %s %d %s %d %s %d", &KAPPA, tag, &rank, tag, &mons_claimed, tag, &znz) != 7)
        return 1;
    /* D inferred from MONS is unnecessary: rebuild from PART length via MONS. */
    M = mons_claimed;
    /* recover D: largest weight in a generated list matching M. Build with D=N then trim. */
    int D = 0;
    while (D < N) {
        int cap = 1;
        for (int d = 1; d <= D; d++) {
            int c = 1;
            for (int i = 1; i <= d; i++) c = c * (N - d + i) / i;
            cap += c;
        }
        if (cap == M) break;
        D++;
    }
    if (build_monos(D) != M) return 1;
    if (scanf("%s", tag) != 1 || strcmp(tag, "PART") != 0) return 1;
    part = malloc((size_t)M * sizeof(int));
    for (int j = 0; j < M; j++) if (scanf("%d", &part[j]) != 1) return 1;
    int kclaim;
    if (scanf("%s %d", tag, &kclaim) != 2 || strcmp(tag, "KER") != 0 || kclaim != KAPPA) return 1;
    ker = calloc((size_t)KAPPA * (size_t)M, sizeof(int));
    for (int i = 0; i < KAPPA; i++)
        for (int j = 0; j < M; j++)
            if (scanf("%d", &ker[i * M + j]) != 1) return 1;

    comp = malloc((size_t)L * sizeof(int));
    nC = 0;
    for (int x = 0; x < L; x++) if (q[x] == '1') comp[nC++] = x;
    pval = malloc((size_t)nC);
    kval = malloc((size_t)KAPPA * (size_t)nC);
    for (int i = 0; i < nC; i++) pval[i] = (uint8_t)eval_coef(part, comp[i]);
    for (int k = 0; k < KAPPA; k++)
        for (int i = 0; i < nC; i++)
            kval[(size_t)k * nC + i] = (uint8_t)eval_coef(ker + k * M, comp[i]);

    /* sanity: particular separator really vanishes on Z and is 1 at 0 */
    if (eval_coef(part, 0) != 1) { fprintf(stderr, "part origin\n"); return 2; }
    for (int x = 1; x < L; x++) if (q[x] == '0' && eval_coef(part, x) != 0) {
        fprintf(stderr, "part fails Z at %d\n", x); return 2;
    }

    found = 0; checked = 0;
    if (KAPPA > 16) {
        fprintf(stderr, "DIM %d too large for exhaustive enumeration\n", KAPPA);
        return 3;
    }
    if (KAPPA == 0) {
        checked = 1;
        if (avoids_two(pval)) found = 1;
    } else if (KAPPA < 8) {
        uint8_t *vals = malloc((size_t)nC);
        int *asg = calloc((size_t)KAPPA, sizeof(int));
        memcpy(vals, pval, (size_t)nC);
        dfs_plain(0, vals, asg);
        free(vals); free(asg);
    } else {
        mitm();
    }

    if (!found) {
        printf("UNSAT checked=%lld DIM=%d COMP=%d\n", checked, KAPPA, nC);
        return 0;
    }
    int *coef = malloc((size_t)M * sizeof(int));
    for (int j = 0; j < M; j++) coef[j] = part[j];
    for (int i = 0; i < KAPPA; i++)
        for (int j = 0; j < M; j++)
            coef[j] = mod3(coef[j] + found_assign[i] * ker[i * M + j]);
    printf("SAT checked=%lld DIM=%d COMP=%d\n", checked, KAPPA, nC);
    printf("COEF");
    for (int j = 0; j < M; j++) printf(" %d", coef[j]);
    printf("\n");
    /* emit full value table */
    printf("VALS ");
    for (int x = 0; x < L; x++) printf("%d", eval_coef(coef, x));
    printf("\n");
    return 0;
}
