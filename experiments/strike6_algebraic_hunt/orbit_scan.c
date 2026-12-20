/* Exact orbit scan for class-symmetric weighted-sum pairs.
 * gcc -O3 -o orbit_scan orbit_scan.c
 *
 * stdin, repeated:
 *   d N nclasses mod2 mod3
 *   nclasses lines: size v w
 * Q/B vanish only at residue 0.
 * stdout: FAIL ...   or   OK degq degb N
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define MAXC 4
#define MAXS 128
#define MAXM 81

static int C, mod2, mod3;
static int sz[MAXC], vw[MAXC], ww[MAXC], dim[MAXC], mul[MAXC];
static int Q[MAXM], Bv[MAXM];
static int *qtab, *btab;
static int ntab;
static int fail_cnt[MAXC], has_fail;

static int idx_of(const int *c) {
    int id = 0;
    for (int i = 0; i < C; i++) id += c[i] * mul[i];
    return id;
}

static void fill_rec(int i, int *cnt, int sv, int sw) {
    if (has_fail) return;
    if (i == C) {
        int id = idx_of(cnt);
        int qv = Q[sv % mod2];
        int bv = Bv[sw % mod3];
        qtab[id] = qv;
        btab[id] = bv;
        int tot = 0;
        for (int k = 0; k < C; k++) tot += cnt[k];
        if (tot && qv == 0 && bv == 0) {
            has_fail = 1;
            memcpy(fail_cnt, cnt, sizeof(int) * (size_t)C);
        }
        return;
    }
    for (int c = 0; c <= sz[i]; c++) {
        cnt[i] = c;
        fill_rec(i + 1, cnt, sv + c * vw[i], sw + c * ww[i]);
        if (has_fail) return;
    }
}

static int degree_rec(const int *tab, int axis, const int *mul_a, const int *dims,
                      int naxis, int p) {
    if (naxis == 1) {
        int len = dims[0];
        int prof[MAXS];
        for (int i = 0; i < len; i++) {
            int v = tab[i] % p;
            if (v < 0) v += p;
            prof[i] = v;
        }
        int ans = 0;
        for (int j = 0; j < len; j++) {
            if (prof[0]) ans = j;
            for (int i = 0; i < len - 1 - j; i++) {
                int v = (prof[i + 1] - prof[i]) % p;
                if (v < 0) v += p;
                prof[i] = v;
            }
        }
        return ans;
    }

    int len = dims[axis];
    int nrem = 1;
    for (int i = 0; i < naxis; i++)
        if (i != axis) nrem *= dims[i];

    int *layer = (int *)malloc(sizeof(int) * (size_t)len * (size_t)nrem);
    int coords[MAXC];
    for (int t = 0; t < nrem; t++) {
        int u = t;
        for (int i = naxis - 1; i >= 0; i--) {
            if (i == axis) continue;
            coords[i] = u % dims[i];
            u /= dims[i];
        }
        for (int c = 0; c < len; c++) {
            coords[axis] = c;
            int id = 0;
            for (int i = 0; i < naxis; i++) id += coords[i] * mul_a[i];
            int v = tab[id] % p;
            if (v < 0) v += p;
            layer[c * nrem + t] = v;
        }
    }

    int rem_dims[MAXC], rem_mul[MAXC];
    int rn = 0;
    for (int i = 0; i < naxis; i++)
        if (i != axis) rem_dims[rn++] = dims[i];
    rem_mul[rn - 1] = 1;
    for (int i = rn - 2; i >= 0; i--) rem_mul[i] = rem_mul[i + 1] * rem_dims[i + 1];

    int *diff = (int *)malloc(sizeof(int) * (size_t)nrem);
    int best = 0;
    for (int k = 0; k < len; k++) {
        int nonzero = 0;
        for (int t = 0; t < nrem; t++) {
            diff[t] = layer[k * nrem + t];
            if (diff[t]) nonzero = 1;
        }
        if (nonzero) {
            int sub = degree_rec(diff, 0, rem_mul, rem_dims, rn, p);
            if (k + sub > best) best = k + sub;
        }
        if (k + 1 < len) {
            for (int kk = 0; kk < len - 1 - k; kk++) {
                for (int t = 0; t < nrem; t++) {
                    int v = (layer[(kk + 1) * nrem + t] - layer[kk * nrem + t]) % p;
                    if (v < 0) v += p;
                    layer[kk * nrem + t] = v;
                }
            }
        }
    }
    free(diff);
    free(layer);
    return best;
}

static int table_degree(const int *src, int p) {
    return degree_rec(src, 0, mul, dim, C, p);
}

int main(void) {
    int d, N;
    while (scanf("%d %d %d %d %d", &d, &N, &C, &mod2, &mod3) == 5) {
        if (C < 1 || C > MAXC || mod2 < 1 || mod2 >= MAXM || mod3 < 1 || mod3 >= MAXM) {
            fprintf(stderr, "bad header\n");
            return 2;
        }
        ntab = 1;
        int sumsz = 0;
        for (int i = 0; i < C; i++) {
            if (scanf("%d %d %d", &sz[i], &vw[i], &ww[i]) != 3) return 2;
            if (sz[i] < 0 || sz[i] >= MAXS) return 2;
            dim[i] = sz[i] + 1;
            ntab *= dim[i];
            sumsz += sz[i];
        }
        if (sumsz != N) {
            fprintf(stderr, "size mismatch\n");
            return 2;
        }
        mul[C - 1] = 1;
        for (int i = C - 2; i >= 0; i--) mul[i] = mul[i + 1] * dim[i + 1];
        for (int r = 0; r < mod2; r++) Q[r] = r ? 1 : 0;
        for (int r = 0; r < mod3; r++) Bv[r] = r ? 1 : 0;

        qtab = (int *)calloc((size_t)ntab, sizeof(int));
        btab = (int *)calloc((size_t)ntab, sizeof(int));
        has_fail = 0;
        int cnt[MAXC] = {0};
        fill_rec(0, cnt, 0, 0);
        if (has_fail) {
            printf("FAIL");
            for (int i = 0; i < C; i++) printf(" %d", fail_cnt[i]);
            printf("\n");
        } else {
            int dq = table_degree(qtab, 2);
            int db = table_degree(btab, 3);
            if (dq <= d && db <= d && qtab[0] == 0 && btab[0] == 0)
                printf("OK %d %d %d\n", dq, db, N);
            else
                printf("DEG %d %d %d\n", dq, db, N);
        }
        free(qtab);
        free(btab);
    }
    return 0;
}
