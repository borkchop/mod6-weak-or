/* Wave 25A: recursive gadget composition of verified weak-OR pairs.
 * Measures resulting pair degree by Möbius / ANF over F2 and F3.
 * Compile: gcc -O3 -o /tmp/wave25a_comp compose_gadgets.c
 */
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

static int popcnt(uint32_t x) { return __builtin_popcount(x); }

static int tb_val(int N, uint32_t m) {
    int s = popcnt(m), p = 0, half = N / 2;
    for (int i = 0; i < half; i++)
        if (((m >> i) & 1u) && ((m >> (N - 1 - i)) & 1u)) p++;
    int v = (s + 5 * p) % 6;
    return v;
}

/* Symmetric d=3 N=27: q = e1+e2+e3 mod 2, F = 2 e2 + e3 mod 3.
 * e1 = s, e2 = C(s,2), e3 = C(s,3).
 */
static int binom_int(int n, int k) {
    if (k < 0 || k > n) return 0;
    if (k == 0 || k == n) return 1;
    if (k > n - k) k = n - k;
    long r = 1;
    for (int i = 1; i <= k; i++) r = r * (n - k + i) / i;
    return (int)r;
}
static int d3_q(int s) {
    int e1 = s & 1;
    int e2 = binom_int(s, 2) & 1;
    int e3 = binom_int(s, 3) & 1;
    return e1 ^ e2 ^ e3;
}
static int d3_f(int s) {
    int e2 = binom_int(s, 2) % 3;
    int e3 = binom_int(s, 3) % 3;
    return (2 * e2 + e3) % 3;
}

/* Degree of a function {0,1}^N -> F_p by Möbius inversion, p=2 or 3. */
static int degree_mod(int N, const uint8_t *val, int p) {
    uint32_t lim = 1u << N;
    uint8_t *a = malloc(lim);
    memcpy(a, val, lim);
    for (int i = 0; i < N; i++) {
        for (uint32_t m = 0; m < lim; m++) {
            if (m & (1u << i)) {
                int x = a[m];
                int y = a[m ^ (1u << i)];
                int d = x - y;
                d %= p; if (d < 0) d += p;
                a[m] = (uint8_t)d;
            }
        }
    }
    int deg = 0;
    for (uint32_t m = 0; m < lim; m++) {
        if (a[m]) {
            int w = popcnt(m);
            if (w > deg) deg = w;
        }
    }
    free(a);
    return deg;
}

static int is_weak_or_pair(int N, const uint8_t *q, const uint8_t *f) {
    uint32_t lim = 1u << N;
    if (q[0] || f[0]) return 0; /* constant term / origin must be zero for our polys; origin value of weak-OR can be anything? Wait: polynomials have zero constant term, so eval at empty set is 0. Weak-OR only constrains nonempty. Origin evaluation is 0 for both, which is allowed. */
    for (uint32_t m = 1; m < lim; m++)
        if (q[m] == 0 && f[m] == 0) return 0;
    return 1;
}

static void fill_tb_pair(int N, uint8_t *q, uint8_t *f) {
    uint32_t lim = 1u << N;
    for (uint32_t m = 0; m < lim; m++) {
        int v = tb_val(N, m);
        q[m] = v & 1;
        f[m] = v % 3;
    }
}

/* Composition A: k disjoint TB gadgets of width w. Combined by SUM mod 6 of gadget values.
 * Degree measured on N=k*w bits. */
static void compose_sum(int w, int k) {
    int N = w * k;
    if (N > 20) { printf("compose_sum skip N=%d\n", N); return; }
    uint32_t lim = 1u << N;
    uint8_t *q = calloc(lim, 1), *f = calloc(lim, 1);
    uint32_t maskw = (1u << w) - 1;
    for (uint32_t m = 0; m < lim; m++) {
        int s6 = 0;
        for (int g = 0; g < k; g++) {
            uint32_t block = (m >> (g * w)) & maskw;
            s6 += tb_val(w, block);
        }
        s6 %= 6;
        q[m] = s6 & 1;
        f[m] = s6 % 3;
    }
    int wok = is_weak_or_pair(N, q, f);
    int dq = degree_mod(N, q, 2);
    int df = degree_mod(N, f, 3);
    printf("SUM w=%d k=%d N=%d weakOR=%d degq=%d degF=%d d=%d\n",
           w, k, N, wok, dq, df, dq > df ? dq : df);
    free(q); free(f);
}

/* Composition B: k disjoint gadgets; q = OR of gadget q-bits via XOR of all nonempty
 * products (the F2 OR of k bits) applied to gadget q values? Gadget q is already 0/1.
 * q_out = 1 - prod (1-q_g) over F2, which is OR. Degree multiplies.
 * F_out similarly from a ternary lift of OR: F = sum F_g? We'll set
 * F_out = 1 - prod (1 - F_g^2) since F_g^2 is 1 iff F_g != 0.
 */
static void compose_or_product(int w, int k) {
    int N = w * k;
    if (N > 20) { printf("compose_or skip N=%d\n", N); return; }
    uint32_t lim = 1u << N;
    uint8_t *q = calloc(lim, 1), *f = calloc(lim, 1);
    uint32_t maskw = (1u << w) - 1;
    for (uint32_t m = 0; m < lim; m++) {
        int qor = 0;
        int prod = 1; /* prod (1 - F_g^2) over F3 */
        int anyf = 0;
        for (int g = 0; g < k; g++) {
            uint32_t block = (m >> (g * w)) & maskw;
            int v = tb_val(w, block);
            int qg = v & 1;
            int fg = v % 3;
            qor ^= qg; /* not OR yet */
            if (qg) qor = 1; /* wait this is wrong if I also xor. redo below */
            (void)anyf;
            int f2 = (fg * fg) % 3; /* 0 or 1 */
            prod = (prod * (1 - f2 + 3)) % 3;
        }
        /* recompute q as OR */
        int Q = 0, anyF = 0;
        for (int g = 0; g < k; g++) {
            uint32_t block = (m >> (g * w)) & maskw;
            int v = tb_val(w, block);
            Q |= (v & 1);
            if ((v % 3) != 0) anyF = 1;
        }
        q[m] = Q; /* OR of gadget q bits: NOTE this is NOT a function of the pair
                     (q_total, F_total) coming from a single mod-6 poly, but it is
                     a valid candidate pair if we also set F. */
        /* For weak-OR we need: if input nonempty, Q=1 or F=1.
           If some gadget is nonempty, that gadget has q=1 or F!=0.
           OR of q bits misses the case where every active gadget has q=0 and F!=0.
           So F should detect any F_g != 0. */
        f[m] = anyF ? 1 : 0;
        (void)qor; (void)prod;
    }
    int wok = is_weak_or_pair(N, q, f);
    int dq = degree_mod(N, q, 2);
    int df = degree_mod(N, f, 3);
    printf("ORPROD w=%d k=%d N=%d weakOR=%d degq=%d degF=%d d=%d\n",
           w, k, N, wok, dq, df, dq > df ? dq : df);
    free(q); free(f);
}

/* Composition C: outer TB on k bits, each bit replaced by a gadget?
 * Gadgets don't output bits. Use z_g = 1 iff gadget value != 0 mod 6,
 * then outer TB on the z bits. This is the semantic OR tree; degree is
 * the degree of the composed Boolean functions q(z(x)), F(z(x)).
 */
static void compose_outer_tb_on_indicators(int w, int k) {
    int N = w * k;
    if (N > 20) { printf("compose_ind skip N=%d\n", N); return; }
    uint32_t lim = 1u << N;
    uint8_t *q = calloc(lim, 1), *f = calloc(lim, 1);
    uint32_t maskw = (1u << w) - 1;
    for (uint32_t m = 0; m < lim; m++) {
        uint32_t z = 0;
        for (int g = 0; g < k; g++) {
            uint32_t block = (m >> (g * w)) & maskw;
            if (tb_val(w, block) != 0) z |= 1u << g;
        }
        int v = tb_val(k, z);
        q[m] = v & 1;
        f[m] = v % 3;
    }
    int wok = is_weak_or_pair(N, q, f);
    int dq = degree_mod(N, q, 2);
    int df = degree_mod(N, f, 3);
    printf("INDTREE w=%d k=%d N=%d weakOR=%d degq=%d degF=%d d=%d\n",
           w, k, N, wok, dq, df, dq > df ? dq : df);
    free(q); free(f);
}

/* Composition D: CRT-asymmetric tree.
 * Even gadgets contribute their mod-2 value as a bit; odd contribute mod-3
 * nonzero as a bit. Then outer polynomial mixes them.
 * z2_g = q_g, z3_g = [F_g != 0]. Outer: TB on z2 bits, plus a ternary
 * function of z3 bits.
 */
static void compose_crt_split(int w, int k) {
    int N = w * k;
    if (N > 20) { printf("compose_crt skip N=%d\n", N); return; }
    uint32_t lim = 1u << N;
    uint8_t *q = calloc(lim, 1), *f = calloc(lim, 1);
    uint32_t maskw = (1u << w) - 1;
    for (uint32_t m = 0; m < lim; m++) {
        uint32_t z2 = 0, z3 = 0;
        int any = 0;
        for (int g = 0; g < k; g++) {
            uint32_t block = (m >> (g * w)) & maskw;
            int v = tb_val(w, block);
            if (v & 1) z2 |= 1u << g;
            if (v % 3) z3 |= 1u << g;
            if (v) any = 1;
        }
        /* q sees only mod-2 gadget bits, combined by outer TB binary part */
        int v2 = tb_val(k, z2);
        q[m] = v2 & 1;
        /* F sees mod-3 gadget activity bits, outer TB ternary part */
        int v3 = tb_val(k, z3);
        f[m] = v3 % 3;
        (void)any;
    }
    int wok = is_weak_or_pair(N, q, f);
    int dq = degree_mod(N, q, 2);
    int df = degree_mod(N, f, 3);
    printf("CRTSPLIT w=%d k=%d N=%d weakOR=%d degq=%d degF=%d d=%d\n",
           w, k, N, wok, dq, df, dq > df ? dq : df);
    free(q); free(f);
}

/* Composition E: fiber product / overlapping gadgets.
 * Two TB gadgets of width w share s bits. N = 2w - s.
 * Combined by sum mod 6. */
static void compose_overlap_sum(int w, int s) {
    int N = 2 * w - s;
    if (N > 20) { printf("overlap skip N=%d\n", N); return; }
    uint32_t lim = 1u << N;
    uint8_t *q = calloc(lim, 1), *f = calloc(lim, 1);
    for (uint32_t m = 0; m < lim; m++) {
        uint32_t g1 = m & ((1u << w) - 1);
        uint32_t g2 = (m >> (w - s)) & ((1u << w) - 1);
        int v = (tb_val(w, g1) + tb_val(w, g2)) % 6;
        q[m] = v & 1;
        f[m] = v % 3;
    }
    int wok = is_weak_or_pair(N, q, f);
    int dq = degree_mod(N, q, 2);
    int df = degree_mod(N, f, 3);
    printf("OVERLAP w=%d s=%d N=%d weakOR=%d degq=%d degF=%d d=%d\n",
           w, s, N, wok, dq, df, dq > df ? dq : df);
    free(q); free(f);
}

/* Composition F: d=3 N=27 gadget, two copies, N=54 too big; one copy padded.
 * Instead: restrict composition of width-9? TB only works to 10.
 * Use w=5 (TB works) so 4 copies N=20. */

/* Direct substitution: treat gadget output in 0..5 as a Z/6 value and apply
 * outer P(y) = sum y_g + 5 sum y_g y_{k-1-g} over the integers, then mod 6.
 * y_g in 0..5, not bits, so this is a genuine algebraic composition. */
static void compose_value_subst(int w, int k) {
    int N = w * k;
    if (N > 20) { printf("valsubst skip N=%d\n", N); return; }
    uint32_t lim = 1u << N;
    uint8_t *q = calloc(lim, 1), *f = calloc(lim, 1);
    uint32_t maskw = (1u << w) - 1;
    int half = k / 2;
    for (uint32_t m = 0; m < lim; m++) {
        int y[16];
        for (int g = 0; g < k; g++) {
            uint32_t block = (m >> (g * w)) & maskw;
            y[g] = tb_val(w, block); /* 0..5 */
        }
        int P = 0;
        for (int g = 0; g < k; g++) P += y[g];
        for (int g = 0; g < half; g++) P += 5 * y[g] * y[k - 1 - g];
        P %= 6;
        q[m] = P & 1;
        f[m] = P % 3;
    }
    int wok = is_weak_or_pair(N, q, f);
    int dq = degree_mod(N, q, 2);
    int df = degree_mod(N, f, 3);
    printf("VALSUBST w=%d k=%d N=%d weakOR=%d degq=%d degF=%d d=%d\n",
           w, k, N, wok, dq, df, dq > df ? dq : df);
    free(q); free(f);
}

/* BBR-style recursive weight: split into k blocks of width w, let s_g = wt.
 * Outer BBR on the block weights is just BBR on total weight, same degree.
 * Check: outer on the tuple of weights is unnecessary. */

static void report_base(void) {
    for (int N = 2; N <= 10; N++) {
        uint32_t lim = 1u << N;
        uint8_t *q = calloc(lim, 1), *f = calloc(lim, 1);
        fill_tb_pair(N, q, f);
        int wok = is_weak_or_pair(N, q, f);
        int dq = degree_mod(N, q, 2);
        int df = degree_mod(N, f, 3);
        printf("BASE_TB N=%d weakOR=%d degq=%d degF=%d\n", N, wok, dq, df);
        free(q); free(f);
    }
    /* d=3 symmetric on 16 bits (works, since 16<=27) */
    {
        int N = 16;
        uint32_t lim = 1u << N;
        uint8_t *q = calloc(lim, 1), *f = calloc(lim, 1);
        for (uint32_t m = 0; m < lim; m++) {
            int s = popcnt(m);
            q[m] = d3_q(s);
            f[m] = d3_f(s);
        }
        printf("BASE_D3 N=16 weakOR=%d degq=%d degF=%d\n",
               is_weak_or_pair(N,q,f), degree_mod(N,q,2), degree_mod(N,f,3));
        free(q); free(f);
    }
}

int main(void) {
    report_base();
    printf("\n=== SUM of gadget values ===\n");
    compose_sum(5, 2);
    compose_sum(5, 3);
    compose_sum(5, 4);
    compose_sum(10, 2);
    printf("\n=== OR of indicators via product ===\n");
    compose_or_product(5, 2);
    compose_or_product(5, 3);
    compose_or_product(5, 4);
    compose_or_product(10, 2);
    printf("\n=== outer TB on activity indicators ===\n");
    compose_outer_tb_on_indicators(5, 2);
    compose_outer_tb_on_indicators(5, 4);
    compose_outer_tb_on_indicators(10, 2);
    printf("\n=== CRT split tree ===\n");
    compose_crt_split(5, 2);
    compose_crt_split(5, 4);
    compose_crt_split(10, 2);
    printf("\n=== overlapping fiber sum ===\n");
    for (int s = 0; s <= 5; s++) compose_overlap_sum(10, s);
    printf("\n=== algebraic value substitution ===\n");
    compose_value_subst(5, 2);
    compose_value_subst(5, 3);
    compose_value_subst(5, 4);
    compose_value_subst(10, 2);
    return 0;
}
