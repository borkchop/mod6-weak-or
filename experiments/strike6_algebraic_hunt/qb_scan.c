/* Search residue maps Q,B for a class-weighted pair.
 * gcc -O3 -o qb_scan qb_scan.c
 *
 * stdin:
 *   d C mod2 mod3 enumB
 *   C lines: size v w
 * stdout:
 *   HIT degq degb Q0 Q1 ... | B0 B1 ...
 *   or MISS
 *
 * Q(0)=B(0)=0. If enumB=1 and 3^{mod3-1} is small, every B is tried;
 * otherwise structured B maps are tried. Every Q with Q(0)=0 is tried
 * when 2^{mod2-1} <= 256; otherwise a short mask list is used.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define MAXC 4
#define MAXS 96
#define MAXM 32
#define MAXT 250000

static int C, mod2, mod3, d, enumB;
static int sz[MAXC], vw[MAXC], ww[MAXC], dim[MAXC], mul[MAXC];
static int ntab;
static int *svtab, *swtab, *tot;
static int Q[MAXM], B[MAXM];
static int *qtab, *btab;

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
    for (int i = 0; i < naxis; i++) if (i != axis) nrem *= dims[i];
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
    int rem_dims[MAXC], rem_mul[MAXC], rn = 0;
    for (int i = 0; i < naxis; i++) if (i != axis) rem_dims[rn++] = dims[i];
    rem_mul[rn - 1] = 1;
    for (int i = rn - 2; i >= 0; i--) rem_mul[i] = rem_mul[i + 1] * rem_dims[i + 1];
    int *diff = (int *)malloc(sizeof(int) * (size_t)nrem);
    int best = 0;
    for (int k = 0; k < len; k++) {
        int nonzero = 0;
        /* After in-place differencing, the current k-th difference sits in slice 0. */
        for (int t = 0; t < nrem; t++) {
            diff[t] = layer[t];
            if (diff[t]) nonzero = 1;
        }
        if (nonzero) {
            int sub = degree_rec(diff, 0, rem_mul, rem_dims, rn, p);
            if (k + sub > best) best = k + sub;
        }
        if (k + 1 < len) {
            int remain = len - 1 - k;
            for (int kk = 0; kk < remain; kk++)
                for (int t = 0; t < nrem; t++) {
                    int v = (layer[(kk + 1) * nrem + t] - layer[kk * nrem + t]) % p;
                    if (v < 0) v += p;
                    layer[kk * nrem + t] = v;
                }
        }
    }
    free(diff);
    free(layer);
    return best;
}

static void fill_sums(void) {
    int cnt[MAXC];
    /* iterative mixed radix */
    for (int id = 0; id < ntab; id++) {
        int u = id, sv = 0, sw = 0, t = 0;
        for (int i = C - 1; i >= 0; i--) {
            cnt[i] = u % dim[i];
            u /= dim[i];
        }
        for (int i = 0; i < C; i++) {
            sv += cnt[i] * vw[i];
            sw += cnt[i] * ww[i];
            t += cnt[i];
        }
        svtab[id] = sv;
        swtab[id] = sw;
        tot[id] = t;
    }
}

static int try_QB(void) {
    for (int id = 0; id < ntab; id++) {
        int qv = Q[svtab[id] % mod2];
        int bv = B[swtab[id] % mod3];
        qtab[id] = qv;
        btab[id] = bv;
        if (tot[id] && qv == 0 && bv == 0) return 0;
    }
    if (qtab[0] || btab[0]) return 0;
    int dq = degree_rec(qtab, 0, mul, dim, C, 2);
    int db = degree_rec(btab, 0, mul, dim, C, 3);
    if (dq <= d && db <= d) {
        printf("HIT %d %d", dq, db);
        for (int r = 0; r < mod2; r++) printf(" %d", Q[r]);
        printf(" |");
        for (int r = 0; r < mod3; r++) printf(" %d", B[r]);
        printf("\n");
        return 1;
    }
    return 0;
}

static int structured_B_and_try(void) {
    /* indicator */
    B[0] = 0;
    for (int r = 1; r < mod3; r++) B[r] = 1;
    if (try_QB()) return 1;
    for (int r = 0; r < mod3; r++) B[r] = r % 3;
    if (try_QB()) return 1;
    for (int r = 0; r < mod3; r++) {
        int t = r % 3;
        B[r] = (t * t) % 3;
    }
    if (try_QB()) return 1;
    return 0;
}

static int enum_B_rec(int r) {
    if (r == mod3) return try_QB();
    for (int v = 0; v < 3; v++) {
        B[r] = v;
        if (enum_B_rec(r + 1)) return 1;
    }
    return 0;
}

static int solve_one(void) {
    if (C < 1 || C > MAXC || mod2 < 2 || mod2 > MAXM || mod3 < 2 || mod3 > MAXM) return 2;
    ntab = 1;
    for (int i = 0; i < C; i++) {
        if (sz[i] < 0 || sz[i] >= MAXS) return 2;
        dim[i] = sz[i] + 1;
        ntab *= dim[i];
    }
    if (ntab > MAXT) {
        printf("MISS\n");
        fflush(stdout);
        return 0;
    }
    mul[C - 1] = 1;
    for (int i = C - 2; i >= 0; i--) mul[i] = mul[i + 1] * dim[i + 1];
    free(svtab); free(swtab); free(tot); free(qtab); free(btab);
    svtab = (int *)malloc(sizeof(int) * (size_t)ntab);
    swtab = (int *)malloc(sizeof(int) * (size_t)ntab);
    tot = (int *)malloc(sizeof(int) * (size_t)ntab);
    qtab = (int *)malloc(sizeof(int) * (size_t)ntab);
    btab = (int *)malloc(sizeof(int) * (size_t)ntab);
    fill_sums();

    int nmasks = 1 << (mod2 - 1);
    int masks_full = nmasks <= 256;
    int mask_list[300];
    int nlist = 0;
    if (masks_full) {
        for (int m = 0; m < nmasks; m++) mask_list[nlist++] = m;
    } else {
        mask_list[nlist++] = 0;
        mask_list[nlist++] = nmasks - 1;
        for (int i = 0; i < mod2 - 1; i++) mask_list[nlist++] = 1 << i;
    }

    long long bcount = 1;
    for (int i = 1; i < mod3; i++) bcount *= 3;
    int do_enum = enumB && bcount <= 7000;

    for (int mi = 0; mi < nlist; mi++) {
        int mask = mask_list[mi];
        Q[0] = 0;
        for (int r = 1; r < mod2; r++)
            Q[r] = ((mask >> (r - 1)) & 1) ? 0 : 1;
        if (structured_B_and_try()) {
            fflush(stdout);
            return 0;
        }
        if (do_enum) {
            B[0] = 0;
            if (enum_B_rec(1)) {
                fflush(stdout);
                return 0;
            }
        }
    }
    printf("MISS\n");
    fflush(stdout);
    return 0;
}

int main(void) {
    svtab = swtab = tot = qtab = btab = NULL;
    while (scanf("%d %d %d %d %d", &d, &C, &mod2, &mod3, &enumB) == 5) {
        for (int i = 0; i < C; i++) {
            if (scanf("%d %d %d", &sz[i], &vw[i], &ww[i]) != 3) return 2;
        }
        if (solve_one() == 2) return 2;
    }
    return 0;
}
