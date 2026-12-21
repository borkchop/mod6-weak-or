/* Wave 26A: nested / iterated CRT tensor-composition experiments.
 *
 * Build: gcc -O3 -std=c11 -o compose compose.c
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

static int popcnt(unsigned m) { return __builtin_popcount(m); }

static int tb_pair(int N, unsigned mask) {
    int s = popcnt(mask), pairs = 0, half = N / 2;
    for (int i = 0; i < half; i++)
        if (((mask >> i) & 1u) && ((mask >> (N - 1 - i)) & 1u)) pairs++;
    return (s + 5 * pairs) % 6;
}

static int pair_gadget(int x, int y) { return (x + y + 5 * x * y) % 6; }

static int square_C(int u, int v) { return (u * u + 5 * v * v + u * v) % 6; }

static int degree_of(const uint8_t *vals, int N, int mod) {
    int size = 1 << N;
    int *coeff = (int *)malloc((size_t)size * sizeof(int));
    if (!coeff) exit(1);
    for (int i = 0; i < size; i++) coeff[i] = vals[i] % mod;
    for (int i = 0; i < N; i++) {
        int bit = 1 << i;
        for (int mask = 0; mask < size; mask++)
            if (mask & bit) {
                coeff[mask] = (coeff[mask] - coeff[mask ^ bit]) % mod;
                if (coeff[mask] < 0) coeff[mask] += mod;
            }
    }
    int deg = 0;
    for (int mask = 1; mask < size; mask++)
        if (coeff[mask]) {
            int d = popcnt((unsigned)mask);
            if (d > deg) deg = d;
        }
    free(coeff);
    return deg;
}

static void fill_tb(uint8_t *vals, int N) {
    int size = 1 << N;
    for (int m = 0; m < size; m++) vals[m] = (uint8_t)tb_pair(N, (unsigned)m);
}

static int weak_or_bad(const uint8_t *vals, int N) {
    int size = 1 << N, bad = 0;
    if (vals[0] % 6) bad++;
    for (int m = 1; m < size; m++)
        if ((vals[m] % 6) == 0) bad++;
    return bad;
}

/* Sparse polynomial over Z/6, Boolean monomials as bitmasks. */
#define MAXTERM 400000
typedef struct {
    int n;
    uint32_t *mask;
    uint8_t *cf;
} Poly;

static void poly_init(Poly *p) {
    p->n = 0;
    p->mask = (uint32_t *)malloc(MAXTERM * sizeof(uint32_t));
    p->cf = (uint8_t *)malloc(MAXTERM);
}
static void poly_free(Poly *p) {
    free(p->mask);
    free(p->cf);
}

static int poly_deg(const Poly *p) {
    int d = 0;
    for (int i = 0; i < p->n; i++) {
        int w = __builtin_popcount(p->mask[i]);
        if (w > d) d = w;
    }
    return d;
}

#define HASH 1048576
static int hash_ready = 0;
static int *hslot;
static uint32_t *hkey;
static int *hidx;

static void hash_reset(void) {
    if (!hash_ready) {
        hslot = (int *)malloc(HASH * sizeof(int));
        hkey = (uint32_t *)malloc(HASH * sizeof(uint32_t));
        hidx = (int *)malloc(HASH * sizeof(int));
        hash_ready = 1;
    }
    for (int i = 0; i < HASH; i++) hslot[i] = 0;
}

static int hash_find(uint32_t m, int *idx) {
    uint32_t h = (m * 2654435761u) & (HASH - 1);
    while (hslot[h]) {
        if (hkey[h] == m) {
            *idx = hidx[h];
            return 1;
        }
        h = (h + 1) & (HASH - 1);
    }
    return 0;
}

static void hash_put(uint32_t m, int idx) {
    uint32_t h = (m * 2654435761u) & (HASH - 1);
    while (hslot[h]) h = (h + 1) & (HASH - 1);
    hslot[h] = 1;
    hkey[h] = m;
    hidx[h] = idx;
}

static void poly_rebuild_hash(const Poly *p) {
    hash_reset();
    for (int i = 0; i < p->n; i++) hash_put(p->mask[i], i);
}

static void poly_add_term(Poly *p, uint32_t m, int c) {
    c %= 6;
    if (c < 0) c += 6;
    if (!c) return;
    int idx;
    if (hash_find(m, &idx)) {
        int v = (p->cf[idx] + c) % 6;
        p->cf[idx] = (uint8_t)v;
        return;
    }
    if (p->n >= MAXTERM) {
        fprintf(stderr, "term overflow\n");
        exit(1);
    }
    p->mask[p->n] = m;
    p->cf[p->n] = (uint8_t)c;
    hash_put(m, p->n);
    p->n++;
}

static void poly_compact(Poly *p) {
    int w = 0;
    for (int i = 0; i < p->n; i++)
        if (p->cf[i]) {
            p->mask[w] = p->mask[i];
            p->cf[w] = p->cf[i];
            w++;
        }
    p->n = w;
}

static void poly_tb(Poly *p, int N, int offset) {
    p->n = 0;
    hash_reset();
    for (int i = 0; i < N; i++) poly_add_term(p, 1u << (offset + i), 1);
    for (int i = 0; i < N / 2; i++)
        poly_add_term(p, (1u << (offset + i)) | (1u << (offset + N - 1 - i)), 5);
    poly_compact(p);
}

static void poly_shift(Poly *dst, const Poly *src, int bits) {
    dst->n = src->n;
    for (int i = 0; i < src->n; i++) {
        dst->mask[i] = src->mask[i] << bits;
        dst->cf[i] = src->cf[i];
    }
}

static void poly_mul(Poly *out, const Poly *a, const Poly *b) {
    out->n = 0;
    hash_reset();
    for (int i = 0; i < a->n; i++)
        for (int j = 0; j < b->n; j++)
            poly_add_term(out, a->mask[i] | b->mask[j], (int)a->cf[i] * (int)b->cf[j]);
    poly_compact(out);
}

static void poly_add(Poly *out, const Poly *a, const Poly *b, int scale) {
    out->n = 0;
    hash_reset();
    for (int i = 0; i < a->n; i++) poly_add_term(out, a->mask[i], a->cf[i]);
    for (int i = 0; i < b->n; i++) poly_add_term(out, b->mask[i], scale * b->cf[i]);
    poly_compact(out);
}

static void poly_square_combine(Poly *out, const Poly *u, const Poly *v) {
    Poly u2, v2, uv, t1, t2;
    poly_init(&u2);
    poly_init(&v2);
    poly_init(&uv);
    poly_init(&t1);
    poly_init(&t2);
    poly_mul(&u2, u, u);
    poly_mul(&v2, v, v);
    poly_mul(&uv, u, v);
    poly_add(&t1, &u2, &v2, 5);
    poly_add(out, &t1, &uv, 1);
    poly_free(&u2);
    poly_free(&v2);
    poly_free(&uv);
    poly_free(&t1);
    poly_free(&t2);
}

static int records_N(int d) {
    switch (d) {
        case 1: return 5;
        case 2: return 10;
        case 3: return 27;
        case 4: return 36;
        case 5: return 53;
        case 6: return 66;
        case 7: return 77;
        case 8: return 84;
        default: return -1;
    }
}

int main(void) {
    clock_t tstart = clock();
    printf("=== TB residue alphabets ===\n");
    for (int N = 1; N <= 12; N++) {
        int seen = 0, bad = 0;
        unsigned size = 1u << N;
        for (unsigned m = 0; m < size; m++) {
            int v = tb_pair(N, m);
            seen |= 1 << v;
            if (m && v == 0) bad++;
        }
        printf("  N=%d bad=%d alphabet_mask=0x%x\n", N, bad, seen);
    }

    printf("=== multilinear substitution of TB into TB ===\n");
    for (int k = 2; k <= 5; k++) {
        /* Treat gadget outputs as outer inputs: fails if any nonzero residue tuple maps to 0. */
        int tuples = 1;
        for (int i = 0; i < k; i++) tuples *= 6;
        int bad = 0, first[5] = {0};
        for (int code = 0; code < tuples; code++) {
            int t[5], x = code, zero = 1;
            for (int i = 0; i < k; i++) {
                t[i] = x % 6;
                x /= 6;
                if (t[i]) zero = 0;
            }
            int s = 0, pairs = 0, half = k / 2;
            for (int i = 0; i < k; i++) s += t[i];
            for (int i = 0; i < half; i++) pairs += t[i] * t[k - 1 - i];
            int val = (s + 5 * pairs) % 6;
            if (!zero && val == 0) {
                if (!bad) memcpy(first, t, sizeof first);
                bad++;
            }
        }
        printf("  outerTB k=%d bad_residue_tuples=%d first=", k, bad);
        for (int i = 0; i < k; i++) printf("%d", first[i]);
        printf("\n");
    }

    printf("=== Boolean pair gadgets + outer TB ===\n");
    for (int k = 2; k <= 10; k++) {
        int N = 2 * k;
        if (N > 20) break;
        int size = 1 << N;
        uint8_t *vals = (uint8_t *)malloc((size_t)size);
        int bad = 0, nonbool = 0;
        for (unsigned m = 0; m < (unsigned)size; m++) {
            int z[10];
            for (int i = 0; i < k; i++) {
                int x = (m >> (2 * i)) & 1u;
                int y = (m >> (2 * i + 1)) & 1u;
                z[i] = pair_gadget(x, y);
                if (z[i] != 0 && z[i] != 1) nonbool++;
            }
            int s = 0, pairs = 0, half = k / 2;
            for (int i = 0; i < k; i++) s += z[i];
            for (int i = 0; i < half; i++) pairs += z[i] * z[k - 1 - i];
            int v = (s + 5 * pairs) % 6;
            vals[m] = (uint8_t)v;
            if (m && v == 0) bad++;
        }
        int dq = 0, dF = 0, d = 0;
        if (N <= 20) {
            uint8_t *q = malloc((size_t)size), *F = malloc((size_t)size);
            for (int i = 0; i < size; i++) {
                q[i] = vals[i] & 1;
                F[i] = vals[i] % 3;
            }
            dq = degree_of(q, N, 2);
            dF = degree_of(F, N, 3);
            d = dq > dF ? dq : dF;
            free(q);
            free(F);
        }
        int rec = records_N(d);
        printf("  k=%d N=%d bad=%d nonbool=%d d=%d recordN=%d beats=%s\n",
               k, N, bad, nonbool, d, rec, (rec > 0 && N > rec && bad == 0) ? "YES" : "no");
        free(vals);
    }

    printf("=== square-combiner nested TB, full cube when N<=20 ===\n");
    {
        /* level 0: N=10 */
        int N = 10, size = 1 << N;
        uint8_t *vals = malloc((size_t)size);
        fill_tb(vals, N);
        uint8_t *q = malloc((size_t)size), *F = malloc((size_t)size);
        for (int i = 0; i < size; i++) {
            q[i] = vals[i] & 1;
            F[i] = vals[i] % 3;
        }
        int d = degree_of(q, N, 2);
        int dF = degree_of(F, N, 3);
        if (dF > d) d = dF;
        printf("  level=0 N=%d bad=%d d=%d\n", N, weak_or_bad(vals, N), d);
        free(vals);
        free(q);
        free(F);

        /* level 1: N=20 */
        N = 20;
        size = 1 << N;
        vals = malloc((size_t)size);
        for (unsigned m = 0; m < (unsigned)size; m++) {
            int u = tb_pair(10, m & 1023u);
            int v = tb_pair(10, m >> 10);
            vals[m] = (uint8_t)square_C(u, v);
        }
        q = malloc((size_t)size);
        F = malloc((size_t)size);
        for (int i = 0; i < size; i++) {
            q[i] = vals[i] & 1;
            F[i] = vals[i] % 3;
        }
        d = degree_of(q, N, 2);
        dF = degree_of(F, N, 3);
        if (dF > d) d = dF;
        int rec = records_N(d);
        printf("  level=1 N=%d bad=%d d=%d recordN=%d beats=%s\n",
               N, weak_or_bad(vals, N), d, rec, (rec > 0 && N > rec) ? "YES" : "no");
        free(vals);
        free(q);
        free(F);
    }

    printf("=== iterated square-combiner degrees via sparse polynomials ===\n");
    {
        Poly p, q, out;
        poly_init(&p);
        poly_init(&q);
        poly_init(&out);
        hash_reset();
        poly_tb(&p, 10, 0);
        int N = 10;
        printf("  iter level=0 N=%d terms=%d deg=%d\n", N, p.n, poly_deg(&p));
        for (int level = 1; level <= 2; level++) {
            poly_shift(&q, &p, N);
            poly_square_combine(&out, &p, &q);
            N *= 2;
            int d = poly_deg(&out);
            int rec = records_N(d);
            printf("  iter level=%d N=%d terms=%d deg=%d recordN=%d beats=%s\n",
                   level, N, out.n, d, rec, (rec > 0 && N > rec) ? "YES" : "no");
            /* copy out -> p */
            p.n = out.n;
            memcpy(p.mask, out.mask, (size_t)out.n * sizeof(uint32_t));
            memcpy(p.cf, out.cf, (size_t)out.n);
            if (p.n > 200000) {
                printf("  term cap reached, stop iteration\n");
                break;
            }
        }
        poly_free(&p);
        poly_free(&q);
        poly_free(&out);
    }

    printf("=== alternating mod-2 / mod-3 block trees ===\n");
    /* Construction: split into B blocks. Binary side uses parity of block
     * weights (degree 1) or TB q-component; ternary side uses block weights
     * mod 3. Then CRT-combine. This is a coarse BBR tree, not a new exponent. */
    for (int B = 2; B <= 6; B++) {
        for (int S = 2; S <= 5; S++) {
            int N = B * S;
            if (N > 16) continue;
            int size = 1 << N, bad = 0;
            uint8_t *vals = malloc((size_t)size);
            for (unsigned m = 0; m < (unsigned)size; m++) {
                int q = 0, F = 0;
                for (int b = 0; b < B; b++) {
                    int w = 0;
                    for (int i = 0; i < S; i++) w += (m >> (b * S + i)) & 1u;
                    q ^= (w & 1);          /* parity of block weight, mod 2 */
                    F = (F + (w % 3)) % 3; /* sum of block weights mod 3 */
                }
                /* CRT: H ≡ q mod 2, H ≡ F mod 3 */
                int H = 0;
                for (int h = 0; h < 6; h++)
                    if ((h & 1) == q && h % 3 == F) H = h;
                vals[m] = (uint8_t)H;
                if (m && H == 0) bad++;
            }
            uint8_t *qq = malloc((size_t)size), *FF = malloc((size_t)size);
            for (int i = 0; i < size; i++) {
                qq[i] = vals[i] & 1;
                FF[i] = vals[i] % 3;
            }
            int d = degree_of(qq, N, 2);
            int dF = degree_of(FF, N, 3);
            if (dF > d) d = dF;
            printf("  blocks=%d size=%d N=%d bad=%d d=%d\n", B, S, N, bad, d);
            free(vals);
            free(qq);
            free(FF);
        }
    }

    printf("=== linear N=5 square-combine iterate, N=10 and N=20 ===\n");
    {
        /* P = sum x_i mod 6 is weak-OR for N<=5. */
        for (int level = 0; level <= 2; level++) {
            int N = 5 << level;
            if (N > 20) break;
            int size = 1 << N;
            /* Evaluate recursively. */
            uint8_t *vals = malloc((size_t)size);
            for (unsigned m = 0; m < (unsigned)size; m++) {
                /* compute by folding square combiner over 5-bit chunks? For
                 * level L, N=5*2^L, balanced binary tree of square combiners. */
                /* Evaluate leaves of 5 bits. */
                int nleaf = 1 << level;
                int gout[32];
                int leafN = 5;
                for (int L = 0; L < nleaf; L++) {
                    unsigned chunk = (m >> (L * leafN)) & 31u;
                    gout[L] = popcnt(chunk) % 6;
                }
                int cnt = nleaf;
                while (cnt > 1) {
                    int nc = 0;
                    for (int i = 0; i < cnt; i += 2) gout[nc++] = square_C(gout[i], gout[i + 1]);
                    cnt = nc;
                }
                vals[m] = (uint8_t)gout[0];
            }
            uint8_t *q = malloc((size_t)size), *F = malloc((size_t)size);
            for (int i = 0; i < size; i++) {
                q[i] = vals[i] & 1;
                F[i] = vals[i] % 3;
            }
            int d = degree_of(q, N, 2);
            int dF = degree_of(F, N, 3);
            if (dF > d) d = dF;
            int rec = records_N(d);
            printf("  lin5 level=%d N=%d bad=%d d=%d recordN=%d beats=%s\n",
                   level, N, weak_or_bad(vals, N), d, rec, (rec > 0 && N > rec) ? "YES" : "no");
            free(vals);
            free(q);
            free(F);
        }
    }

    double elapsed = (double)(clock() - tstart) / CLOCKS_PER_SEC;
    printf("ELAPSED %.2f\n", elapsed);
    return 0;
}
