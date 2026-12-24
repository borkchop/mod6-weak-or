/* N=28 cubic / degree-3 probe.
 *
 * Build: gcc -O3 -march=native -o n28 n28.c
 *
 * Modes:
 *   symcheck          verify the symmetric degree-3 pair on weights 0..27 and the weight-28 failure
 *   scan seed         evaluate a structured cubic family and report zero counts and a greedy zero-subspace lower bound
 */
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

static int binom_mod2(int n, int k) {
    /* Lucas: C(n,k) mod 2 is 1 iff k is a subset of the bits of n. */
    return (k & ~n) == 0;
}
static int binom_mod3_small(int n, int k) {
    /* n <= 28, compute C(n,k) mod 3 by multiplicative formula. */
    if (k < 0 || k > n) return 0;
    if (k > n - k) k = n - k;
    int num = 1, den = 1;
    for (int i = 1; i <= k; i++) {
        num = (num * ((n - k + i) % 3)) % 3;
        den = (den * (i % 3)) % 3;
    }
    /* den is 0 only if some i divisible by 3; use full integer for safety */
    long long C = 1;
    for (int i = 1; i <= k; i++) C = C * (n - k + i) / i;
    return (int)(C % 3);
}

static int g_sym(int w) {
    /* g_elem [1,1,1,1]: 1 + C(w,1)+C(w,2)+C(w,3) mod 2 */
    int s = 1;
    for (int k = 1; k <= 3; k++) s ^= binom_mod2(w, k);
    return s;
}
static int F_sym(int w) {
    /* F_elem [0,0,1,2]: C(w,2) + 2 C(w,3) mod 3 */
    return (binom_mod3_small(w, 2) + 2 * binom_mod3_small(w, 3)) % 3;
}

static void symcheck(void) {
    int fail = -1, both = 0;
    for (int w = 1; w <= 28; w++) {
        int g = g_sym(w), F = F_sym(w);
        /* Wave 49 stores g with g(0)=1. Weak-OR in that convention: F=0 => g=0.
           Equivalently h = 1+g vanishes? Check both conventions and print. */
        /* Convention of the stored witness: g(0)=1, and F(w)=0 implies g(w)=0. */
        if (F == 0 && g == 1) { both++; if (fail < 0) fail = w; }
    }
    printf("SYM_FAIL_WEIGHT %d BADCOUNT %d\n", fail, both);
    printf("WEIGHTS");
    for (int w = 0; w <= 28; w++) printf(" %d:%d:%d", w, g_sym(w), F_sym(w));
    printf("\n");
}

/* Structured cubic on 28 bits: e3 on the first 27 coordinates, last coordinate free.
   Also a 4-block product of linear forms. Report |Z| and a greedy subspace lower bound
   restricted to the first 16 coordinates, which is a rigorous lower bound for the full function
   only when the remaining coordinates are set to zero. */
static int pop16(unsigned x) { return __builtin_popcount(x); }

static void scan(void) {
    /* Restrict to first 16 coordinates, others 0. Cubic e3 on 16 bits. */
    int N = 16, P = 1 << N;
    int zeros = 0;
    uint8_t *H = calloc(P, 1);
    for (int x = 0; x < P; x++) {
        int w = pop16(x);
        /* e3(w) mod 2 = C(w,3) mod 2 */
        H[x] = (uint8_t)binom_mod2(w, 3);
        if (!H[x]) zeros++;
    }
    /* greedy lower bound */
    int best = 0;
    for (int trial = 0; trial < 80; trial++) {
        int span[1 << 10];
        int sz = 1, dim = 0;
        span[0] = 0;
        for (int v = 1; v < P && dim < 10; v++) {
            int vv = (v * 1103515245u + trial * 12345u) & (P - 1);
            if (!vv || H[vv]) continue;
            int inside = 0;
            for (int i = 0; i < sz; i++) if (span[i] == vv) { inside = 1; break; }
            if (inside) continue;
            int ok = 1;
            for (int i = 0; i < sz; i++) if (H[span[i] ^ vv]) { ok = 0; break; }
            if (!ok) continue;
            for (int i = 0; i < sz; i++) span[sz + i] = span[i] ^ vv;
            sz *= 2; dim++;
            if (sz > (1 << 10)) break;
        }
        if (dim > best) best = dim;
    }
    printf("E3_N16 zeros %d greedy_zdim %d\n", zeros, best);

    /* Full N=28: cubic = e3 on bits 0..26, independent of bit 27. Count zeros by weight. */
    long long z28 = 0;
    for (int w = 0; w <= 27; w++) {
        if (!binom_mod2(w, 3)) {
            /* C(27,w) points with bit 27 free doubles the count */
            long long c = 1;
            for (int i = 1; i <= w; i++) c = c * (27 - w + i) / i;
            z28 += 2 * c;
        }
    }
    printf("E3_FREEBIT_N28 zeros %lld\n", z28);
}

int main(int argc, char **argv) {
    if (argc < 2) return 2;
    if (!strcmp(argv[1], "symcheck")) { symcheck(); return 0; }
    if (!strcmp(argv[1], "scan")) { scan(); return 0; }
    return 2;
}
