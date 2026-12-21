/* Wave 26A: non-symmetric tree / circulant / nested-gadget searches at
 * d=3 N=28 and structured d=4 families.
 *
 * Build: gcc -O3 -std=c11 -o trees trees.c
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

static int popcnt(unsigned m) { return __builtin_popcount(m); }

static unsigned rng_state = 2601;
static unsigned rnd(void) {
    rng_state = rng_state * 1664525u + 1013904223u;
    return rng_state;
}

static int binom_mod(int n, int k, int mod) {
    if (k < 0 || k > n) return 0;
    if (k == 0) return 1;
    long long r = 1;
    if (k > n - k) k = n - k;
    for (int i = 1; i <= k; i++) r = r * (n - k + i) / i;
    int v = (int)(r % mod);
    return v < 0 ? v + mod : v;
}

/* Evaluate a degree-<=3 pair on N bits given lists of monomials. */
typedef struct {
    int nq, nF;
    uint32_t qmask[512];
    uint8_t qcf[512];
    uint32_t Fmask[512];
    uint8_t Fcf[512];
} Pair;

static void pair_clear(Pair *p) {
    p->nq = p->nF = 0;
}

static void add_q(Pair *p, uint32_t m, int c) {
    c &= 1;
    if (!c || p->nq >= 512) return;
    p->qmask[p->nq] = m;
    p->qcf[p->nq] = (uint8_t)c;
    p->nq++;
}
static void add_F(Pair *p, uint32_t m, int c) {
    c %= 3;
    if (c < 0) c += 3;
    if (!c || p->nF >= 512) return;
    p->Fmask[p->nF] = m;
    p->Fcf[p->nF] = (uint8_t)c;
    p->nF++;
}

static int eval_q(const Pair *p, unsigned x) {
    int s = 0;
    for (int i = 0; i < p->nq; i++)
        if ((x & p->qmask[i]) == p->qmask[i]) s ^= p->qcf[i];
    return s;
}
static int eval_F(const Pair *p, unsigned x) {
    int s = 0;
    for (int i = 0; i < p->nF; i++)
        if ((x & p->Fmask[i]) == p->Fmask[i]) s += p->Fcf[i];
    return s % 3;
}

/* Return first nonempty common zero, or 0 if none. Early abort. */
static unsigned first_common_zero(const Pair *p, int N, long *checked) {
    unsigned size = 1u << N;
    long c = 0;
    for (unsigned m = 1; m < size; m++) {
        c++;
        if (eval_q(p, m) == 0 && eval_F(p, m) == 0) {
            if (checked) *checked = c;
            return m;
        }
    }
    if (checked) *checked = c;
    return 0;
}

static int deg_of_masks(const uint32_t *masks, int n) {
    int d = 0;
    for (int i = 0; i < n; i++) {
        int w = __builtin_popcount(masks[i]);
        if (w > d) d = w;
    }
    return d;
}

static unsigned first_seed27_zero(long *checked) {
    unsigned size = 1u << 27;
    long c = 0;
    for (unsigned m = 1; m < size; m++) {
        c++;
        int w = popcnt(m);
        int q = (binom_mod(w, 1, 2) + binom_mod(w, 2, 2) + binom_mod(w, 3, 2)) & 1;
        int F = (2 * binom_mod(w, 2, 3) + binom_mod(w, 3, 3)) % 3;
        if (q == 0 && F == 0) {
            if (checked) *checked = c;
            return m;
        }
    }
    if (checked) *checked = c;
    return 0;
}

static void build_circulant(Pair *p, int N, int stride_q, int stride_F, int use_lin) {
    pair_clear(p);
    if (use_lin) {
        for (int i = 0; i < N; i++) {
            add_q(p, 1u << i, 1);
            add_F(p, 1u << i, 1);
        }
    }
    for (int i = 0; i < N; i++) {
        int j = (i + stride_q) % N;
        int k = (i + 2 * stride_q) % N;
        uint32_t e2 = (1u << i) | (1u << j);
        add_q(p, e2, 1);
        if (k != i && k != j) add_q(p, e2 | (1u << k), 1);
        int jF = (i + stride_F) % N;
        int kF = (i + 2 * stride_F) % N;
        uint32_t e2F = (1u << i) | (1u << jF);
        add_F(p, e2F, 1);
        if (kF != i && kF != jF) add_F(p, e2F | (1u << kF), 2);
    }
}

static void build_path_tree(Pair *p, int N) {
    /* Path 0-1-...-N-1: linear + path edges + path triples. */
    pair_clear(p);
    for (int i = 0; i < N; i++) {
        add_q(p, 1u << i, 1);
        add_F(p, 1u << i, 1);
    }
    for (int i = 0; i + 1 < N; i++) {
        add_q(p, (1u << i) | (1u << (i + 1)), 1);
        add_F(p, (1u << i) | (1u << (i + 1)), 2);
    }
    for (int i = 0; i + 2 < N; i++) {
        uint32_t m = (1u << i) | (1u << (i + 1)) | (1u << (i + 2));
        add_q(p, m, 1);
        add_F(p, m, 1);
    }
}

static void build_star(Pair *p, int N) {
    pair_clear(p);
    for (int i = 0; i < N; i++) {
        add_q(p, 1u << i, 1);
        add_F(p, 1u << i, 1);
    }
    for (int i = 1; i < N; i++) {
        add_q(p, 1u | (1u << i), 1);
        add_F(p, 1u | (1u << i), 2);
        if (i + 1 < N) {
            uint32_t m = 1u | (1u << i) | (1u << (i + 1));
            add_q(p, m, 1);
            add_F(p, m, 1);
        }
    }
}

static void build_alt_sign_matching(Pair *p, int N) {
    /* Nested matching tree, alternating F signs on even/odd pairs, plus
     * cross triples between neighbouring pairs. */
    pair_clear(p);
    for (int i = 0; i < N; i++) {
        add_q(p, 1u << i, 1);
        add_F(p, 1u << i, 1);
    }
    int pairs = N / 2;
    for (int i = 0; i < pairs; i++) {
        uint32_t e = (1u << (2 * i)) | (1u << (2 * i + 1));
        add_q(p, e, 1);
        add_F(p, e, (i & 1) ? 1 : 2);
        if (i + 1 < pairs) {
            uint32_t t = e | (1u << (2 * (i + 1)));
            add_q(p, t, 1);
            add_F(p, t, 1);
        }
    }
}

static void build_tb_plus_cubic(Pair *p, int N) {
    /* TB quadratic skeleton plus a circulant cubic. Degree 3. */
    pair_clear(p);
    for (int i = 0; i < N; i++) {
        add_q(p, 1u << i, 1);
        add_F(p, 1u << i, 1);
    }
    for (int i = 0; i < N / 2; i++) {
        uint32_t e = (1u << i) | (1u << (N - 1 - i));
        add_q(p, e, 1);     /* 5 mod 6 ≡ 1 mod 2 */
        add_F(p, e, 2);     /* 5 mod 6 ≡ 2 mod 3 */
    }
    for (int i = 0; i < N; i++) {
        uint32_t m = (1u << i) | (1u << ((i + 1) % N)) | (1u << ((i + 2) % N));
        add_q(p, m, 1);
        add_F(p, m, 1);
    }
}

static void build_nested_tb_cubic_link(Pair *p) {
    /* Two TB N=10 blocks (bits 0..9 and 10..19) plus 8 extra bits, with
     * cubic links from extras into both blocks. N=28, degree 3. */
    pair_clear(p);
    for (int blk = 0; blk < 2; blk++) {
        int off = blk * 10;
        for (int i = 0; i < 10; i++) {
            add_q(p, 1u << (off + i), 1);
            add_F(p, 1u << (off + i), 1);
        }
        for (int i = 0; i < 5; i++) {
            uint32_t e = (1u << (off + i)) | (1u << (off + 9 - i));
            add_q(p, e, 1);
            add_F(p, e, 2);
        }
    }
    for (int i = 20; i < 28; i++) {
        add_q(p, 1u << i, 1);
        add_F(p, 1u << i, 1);
        /* link extra bit to a pair of block bits */
        int a = (i - 20) % 10;
        int b = 10 + ((i - 20) % 10);
        uint32_t t1 = (1u << i) | (1u << a) | (1u << ((a + 1) % 10));
        uint32_t t2 = (1u << i) | (1u << b) | (1u << (10 + ((a + 3) % 10)));
        add_q(p, t1, 1);
        add_F(p, t1, 1);
        add_q(p, t2, 1);
        add_F(p, t2, 2);
    }
}

/* Random sparse cubic, early-abort common-zero test. */
static void random_sparse(Pair *p, int N, int nquad, int ncub) {
    pair_clear(p);
    for (int i = 0; i < N; i++) {
        add_q(p, 1u << i, 1);
        add_F(p, 1u << i, (int)(rnd() % 3));
    }
    for (int t = 0; t < nquad; t++) {
        int i = (int)(rnd() % N), j = (int)(rnd() % N);
        if (i == j) continue;
        if (i > j) {
            int tmp = i;
            i = j;
            j = tmp;
        }
        uint32_t m = (1u << i) | (1u << j);
        add_q(p, m, 1);
        add_F(p, m, 1 + (int)(rnd() % 2));
    }
    for (int t = 0; t < ncub; t++) {
        int i = (int)(rnd() % N), j = (int)(rnd() % N), k = (int)(rnd() % N);
        if (i == j || i == k || j == k) continue;
        uint32_t m = (1u << i) | (1u << j) | (1u << k);
        add_q(p, m, 1);
        add_F(p, m, 1 + (int)(rnd() % 2));
    }
}

/* d=4: nested square-combine is degree 4 on N=20; try padding with a
 * disjoint TB gadget of size 10 plus degree-4 cross terms. Structured
 * evaluation on 2^30 is too large, so only N<=24 full cubes here. */
static int tb_H(int N, unsigned mask) {
    int s = popcnt(mask), pairs = 0;
    for (int i = 0; i < N / 2; i++)
        if (((mask >> i) & 1u) && ((mask >> (N - 1 - i)) & 1u)) pairs++;
    return (s + 5 * pairs) % 6;
}

int main(void) {
    clock_t t0 = clock();
    Pair P;
    long checked = 0;
    int captures = 0;

    printf("=== sanity seed27 on N=27 ===\n");
    {
        unsigned z = first_seed27_zero(&checked);
        printf("  seed27 zero=%u checked=%ld degq=3 degF=3\n", z, checked);
        if (z) {
            printf("FAIL seed27\n");
            return 1;
        }
    }

    printf("=== structured d=3 N=28 families ===\n");
    struct {
        const char *name;
        int kind;
        int a, b, c;
    } fam[] = {
        {"path", 1, 0, 0, 0},
        {"star", 2, 0, 0, 0},
        {"alt_matching", 3, 0, 0, 0},
        {"tb_plus_cubic", 4, 0, 0, 0},
        {"nested_tb_link", 5, 0, 0, 0},
        {"circulant", 6, 1, 1, 1},
        {"circulant", 6, 1, 2, 1},
        {"circulant", 6, 1, 3, 1},
        {"circulant", 6, 2, 3, 1},
        {"circulant", 6, 3, 5, 1},
        {"circulant", 6, 1, 1, 0},
        {"circulant", 6, 4, 7, 1},
    };
    int nf = (int)(sizeof fam / sizeof fam[0]);
    for (int i = 0; i < nf; i++) {
        if (fam[i].kind == 1) build_path_tree(&P, 28);
        else if (fam[i].kind == 2) build_star(&P, 28);
        else if (fam[i].kind == 3) build_alt_sign_matching(&P, 28);
        else if (fam[i].kind == 4) build_tb_plus_cubic(&P, 28);
        else if (fam[i].kind == 5) build_nested_tb_cubic_link(&P);
        else build_circulant(&P, 28, fam[i].a, fam[i].b, fam[i].c);
        unsigned z = first_common_zero(&P, 28, &checked);
        int dq = deg_of_masks(P.qmask, P.nq), dF = deg_of_masks(P.Fmask, P.nF);
        printf("  %s a=%d b=%d c=%d zero=%u checked=%ld dq=%d dF=%d nq=%d nF=%d\n",
               fam[i].name, fam[i].a, fam[i].b, fam[i].c, z, checked, dq, dF, P.nq, P.nF);
        if (!z && dq <= 3 && dF <= 3) {
            printf("CAPTURE d=3 N=28 family %s\n", fam[i].name);
            captures++;
        }
        if ((double)(clock() - t0) / CLOCKS_PER_SEC > 150) {
            printf("TIME_CAP structured\n");
            break;
        }
    }

    printf("=== circulant sweep d=3 N=28 ===\n");
    int circ_tried = 0, circ_best_checked = 0;
    for (int sq = 1; sq <= 13; sq++)
        for (int sF = 1; sF <= 13; sF++)
            for (int lin = 0; lin <= 1; lin++) {
                build_circulant(&P, 28, sq, sF, lin);
                unsigned z = first_common_zero(&P, 28, &checked);
                circ_tried++;
                if (checked > circ_best_checked) circ_best_checked = (int)checked;
                if (!z) {
                    printf("CAPTURE circulant sq=%d sF=%d lin=%d\n", sq, sF, lin);
                    captures++;
                }
                if ((double)(clock() - t0) / CLOCKS_PER_SEC > 160) goto after_circ;
            }
after_circ:
    printf("  circulant tried=%d best_checked_before_zero=%d captures_so_far=%d\n",
           circ_tried, circ_best_checked, captures);

    printf("=== random sparse d=3 N=28 ===\n");
    int rnd_tried = 0, rnd_best = 0;
    while ((double)(clock() - t0) / CLOCKS_PER_SEC < 170) {
        random_sparse(&P, 28, 20 + (int)(rnd() % 40), 20 + (int)(rnd() % 40));
        unsigned z = first_common_zero(&P, 28, &checked);
        rnd_tried++;
        if ((int)checked > rnd_best) rnd_best = (int)checked;
        if (!z) {
            printf("CAPTURE random sparse trial=%d\n", rnd_tried);
            captures++;
            break;
        }
        if (rnd_tried >= 400) break;
    }
    printf("  random tried=%d best_checked_before_zero=%d\n", rnd_tried, rnd_best);

    printf("=== d=4 nested pad N=24 full cube ===\n");
    /* Two TB10 blocks square-combined (degree 4, N=20) plus 4 extra bits
     * with linear terms. Full cube 2^24. */
    {
        int N = 24, size = 1 << 24, bad = 0;
        unsigned first = 0;
        for (unsigned m = 1; m < (unsigned)size; m++) {
            int u = tb_H(10, m & 1023u);
            int v = tb_H(10, (m >> 10) & 1023u);
            int C = (u * u + 5 * v * v + u * v) % 6;
            int extra = popcnt(m >> 20) % 6;
            int H = (C + extra) % 6; /* naive pad; expected to fail, recorded */
            if (H == 0) {
                bad++;
                if (!first) first = m;
            }
        }
        printf("  naive_pad N=24 bad=%d first=%u\n", bad, first);
        /* Better pad: extra bits as a third TB-like gadget of size 4, then
         * square-combine with the N=20 value. Size-4 TB is weak-OR. */
        bad = 0;
        first = 0;
        for (unsigned m = 1; m < (unsigned)size; m++) {
            int u = tb_H(10, m & 1023u);
            int v = tb_H(10, (m >> 10) & 1023u);
            int C = (u * u + 5 * v * v + u * v) % 6;
            int w = tb_H(4, m >> 20);
            int H = (C * C + 5 * w * w + C * w) % 6;
            if (H == 0) {
                bad++;
                if (!first) first = m;
            }
        }
        printf("  nested_pad_sq N=24 bad=%d first=%u\n", bad, first);
        if (bad == 0) {
            uint8_t *vals = (uint8_t *)malloc((size_t)size);
            for (unsigned m = 0; m < (unsigned)size; m++) {
                int u = tb_H(10, m & 1023u);
                int v = tb_H(10, (m >> 10) & 1023u);
                int C = (u * u + 5 * v * v + u * v) % 6;
                int w = tb_H(4, m >> 20);
                vals[m] = (uint8_t)((C * C + 5 * w * w + C * w) % 6);
            }
            int *cq = (int *)malloc((size_t)size * sizeof(int));
            int *cF = (int *)malloc((size_t)size * sizeof(int));
            for (int i = 0; i < size; i++) {
                cq[i] = vals[i] & 1;
                cF[i] = vals[i] % 3;
            }
            for (int b = 0; b < 24; b++) {
                int bit = 1 << b;
                for (int mask = 0; mask < size; mask++)
                    if (mask & bit) {
                        cq[mask] ^= cq[mask ^ bit];
                        cF[mask] = (cF[mask] - cF[mask ^ bit]) % 3;
                        if (cF[mask] < 0) cF[mask] += 3;
                    }
            }
            int dq = 0, dF = 0;
            for (int mask = 1; mask < size; mask++) {
                int d = __builtin_popcount((unsigned)mask);
                if (cq[mask] && d > dq) dq = d;
                if (cF[mask] && d > dF) dF = d;
            }
            int deg = dq > dF ? dq : dF;
            printf("  nested_pad_sq N=24 degree dq=%d dF=%d d=%d record_d4=36 beats=no\n", dq, dF, deg);
            free(vals);
            free(cq);
            free(cF);
        }
    }

    printf("=== d=4 N=20 nested already known; compare records ===\n");
    printf("  record d=3 N=27; d=4 N=36; d=6 N=66; d=8 N=84\n");
    printf("CAPTURES %d\n", captures);
    printf("ELAPSED %.2f\n", (double)(clock() - t0) / CLOCKS_PER_SEC);
    return 0;
}
