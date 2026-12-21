/*
 * sym_weakor_search.c -- exhaustive search for symmetric CRT weak-OR pairs on a
 * Johnson-slice distance range.
 *
 * Setting.  For x, y on the slice J(n,w) put s = |x \ y| = w - |x cap y| in [0,w].
 * A matching-vector family on the slice is obtained from g2 : {0..w} -> F_2 and
 * g3 : {0..w} -> F_3 with
 *      g2(0) = g3(0) = 0,   and for every s in [1,w]:  g2(s) != 0 or g3(s) != 0.
 * If g_p(s) = sum_{i<=d_p} c_i * binom(s,i) (mod p) then the matrix
 * G_p(x,y) = g_p(|x\y|) factors through the degree <= d_p monomials
 *     binom(|x\y|, i) = sum_{|T|=i} x^T (1-y)^T,
 * so rank_{F_p}(G_p) <= rank_Q(integer lift) <= binom(n, d_p) (d_p <= min(w,n-w)).
 *
 * This program enumerates EVERY g_p of binomial degree <= D_p with g_p(0)=0 (all
 * coefficient vectors c_1..c_{D_p} in F_p), records its zero set on [1,WMAX], and
 * for every degree pair (d2,d3) computes
 *      W(d2,d3) = max over pairs of (first common zero in [1,WMAX]) - 1,
 * i.e. the largest slice weight w that a degree-(d2,d3) symmetric pair covers.
 * A witness pair (coefficient vectors) is printed for each table entry.
 *
 * Usage: sym_weakor_search D2max D3max WMAX(<=1024)
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

#define MAXW 1024
#define NW (MAXW/64)
typedef struct { uint64_t w[NW]; } m128;
static int nw = NW; /* words in use */

static int binmod[MAXW + 1][64];

static void pascal(int p) {
    memset(binmod, 0, sizeof binmod);
    for (int s = 0; s <= MAXW; s++) {
        binmod[s][0] = 1 % p;
        for (int i = 1; i <= s && i < 64; i++) binmod[s][i] = (binmod[s - 1][i - 1] + binmod[s - 1][i]) % p;
    }
}

typedef struct { m128 z; int deg; uint32_t code; } fn_t; /* code = base-p digits c_1..c_D */

static int first_common(const m128 *a, const m128 *b, int wmax) {
    for (int k = 0; k < nw; k++) {               /* bit j of word k  <->  s = 64k + j + 1 */
        uint64_t x = a->w[k] & b->w[k];
        if (x) { int s = 64 * k + __builtin_ctzll(x) + 1; return s <= wmax ? s : wmax + 1; }
    }
    return wmax + 1;
}

/* enumerate all functions of degree <= D over F_p, return array of (mask, exact degree, code) */
static fn_t *enumerate(int p, int D, int wmax, long *count) {
    long total = 1;
    for (int i = 0; i < D; i++) total *= p;
    fn_t *arr = malloc(sizeof(fn_t) * total);
    pascal(p);
    int c[32];
    for (long code = 0; code < total; code++) {
        long t = code; int deg = 0;
        for (int i = 1; i <= D; i++) { c[i] = t % p; t /= p; if (c[i]) deg = i; }
        m128 z; memset(&z, 0, sizeof z);
        for (int s = 1; s <= wmax; s++) {
            int v = 0;
            for (int i = 1; i <= D && i <= s; i++) v += c[i] * binmod[s][i];
            if (v % p == 0) z.w[(s - 1) / 64] |= 1ULL << ((s - 1) % 64);
        }
        arr[code].z = z; arr[code].deg = deg; arr[code].code = (uint32_t)code;
    }
    *count = total;
    return arr;
}

static int cmp_mask(const void *a, const void *b) {
    const fn_t *x = a, *y = b;
    int c = memcmp(&x->z, &y->z, sizeof(m128));
    if (c) return c;
    return x->deg - y->deg;
}

/* keep, for each distinct mask, only the minimum-degree representative */
static fn_t *dedup(fn_t *a, long n, long *out) {
    qsort(a, n, sizeof(fn_t), cmp_mask);
    long k = 0;
    for (long i = 0; i < n; i++) {
        if (k && memcmp(&a[k - 1].z, &a[i].z, sizeof(m128)) == 0) continue;
        a[k++] = a[i];
    }
    *out = k;
    return a;
}

static void print_code(int p, uint32_t code, int D) {
    printf("[");
    for (int i = 1; i <= D; i++) { printf("%u%s", code % p, i < D ? "," : ""); code /= p; }
    printf("]");
}

int main(int argc, char **argv) {
    if (argc < 4) { fprintf(stderr, "usage: %s D2max D3max WMAX\n", argv[0]); return 1; }
    int D2 = atoi(argv[1]), D3 = atoi(argv[2]), wmax = atoi(argv[3]);
    if (wmax > MAXW) wmax = MAXW;
    nw = (wmax + 63) / 64;
    long n2, n3, u2, u3;
    fn_t *e2 = enumerate(2, D2, wmax, &n2);
    fn_t *f2 = dedup(e2, n2, &u2);
    fn_t *e3 = enumerate(3, D3, wmax, &n3);
    fn_t *f3 = dedup(e3, n3, &u3);
    fprintf(stderr, "F2: %ld functions, %ld distinct zero sets; F3: %ld functions, %ld distinct\n", n2, u2, n3, u3);

    static int best[33][33]; static uint32_t w2[33][33], w3[33][33];
    memset(best, -1, sizeof best);
    for (long i = 0; i < u2; i++) {
        int a = f2[i].deg;
        for (long j = 0; j < u3; j++) {
            int b = f3[j].deg;
            int W = first_common(&f2[i].z, &f3[j].z, wmax) - 1;
            if (W > best[a][b]) { best[a][b] = W; w2[a][b] = f2[i].code; w3[a][b] = f3[j].code; }
        }
    }
    /* prefix maxima: degree <= (d2,d3) */
    for (int a = 0; a <= D2; a++)
        for (int b = 0; b <= D3; b++) {
            int ba = -1, bb = -1, bv = -1;
            for (int x = 0; x <= a; x++) for (int y = 0; y <= b; y++)
                if (best[x][y] > bv) { bv = best[x][y]; ba = x; bb = y; }
            printf("W\t%d\t%d\t%d\t", a, b, bv);
            print_code(2, w2[ba][bb], D2); printf("\t"); print_code(3, w3[ba][bb], D3); printf("\n");
        }
    return 0;
}
