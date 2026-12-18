/* Exact F3 origin-degree search for minimal degree-d boolean polynomials.
 *
 * o_F3(Z(g)) is the least K such that some multilinear P over F3, deg <= K,
 * has P(0) = 1 and P = 0 on Z(g) \ {0}.  A_d({g=1}) is the F2 evaluation
 * matrix of monomials of degree <= d on {g=1}; g is minimal when its kernel
 * has dimension 1 (spanned by 1+g).
 *
 * Build: gcc -O3 -march=native -o extremal_hunt extremal_hunt.c
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <time.h>
#include <assert.h>

enum { MAXC = 8192, MAXM = 20 };

static uint64_t rng_state = 0x9E3779B97F4A7C15ULL;
static uint64_t rnd(void) {
    uint64_t x = rng_state;
    x ^= x >> 12;
    x ^= x << 25;
    x ^= x >> 27;
    rng_state = x;
    return x * 0x2545F4914F6CDD1DULL;
}
static int rnd_int(int n) { return (n <= 0) ? 0 : (int)(rnd() % (uint64_t)n); }

static double now_sec(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return ts.tv_sec + ts.tv_nsec * 1e-9;
}

static int popc(uint32_t x) { return __builtin_popcount(x); }

static void zeta_f2(uint8_t *a, int M) {
    int L = 1 << M;
    for (int i = 0; i < M; i++) {
        int bit = 1 << i;
        for (int m = bit; m < L; m = (m + 1) | bit)
            a[m] ^= a[m ^ bit];
    }
}

static void zeta_f3(uint8_t *a, int M) {
    int L = 1 << M;
    for (int i = 0; i < M; i++) {
        int bit = 1 << i;
        for (int m = bit; m < L; m = (m + 1) | bit) {
            int t = (int)a[m] + (int)a[m ^ bit];
            if (t >= 3) t -= 3;
            a[m] = (uint8_t)t;
        }
    }
}

/* ---------- bit-packed F3 row space (planes a=1, b=2) ---------- */

typedef struct {
    int C, W, M;
    uint64_t *A; /* rank slot per pivot column, length C*W; unused rows empty */
    uint64_t *B;
    uint8_t *is_piv;
    int rank;
    int hit_const;
    uint32_t *mons;
    uint64_t *miss; /* M * W */
} F3;

static int words_for(int C) { return (C + 63) >> 6; }

static void f3_clear(uint64_t *a, uint64_t *b, int W) {
    memset(a, 0, (size_t)W * sizeof(uint64_t));
    memset(b, 0, (size_t)W * sizeof(uint64_t));
}

static void f3_set_all_cols(uint64_t *a, uint64_t *b, int C, int W) {
    f3_clear(a, b, W);
    int full = C >> 6, rem = C & 63;
    for (int i = 0; i < full; i++) a[i] = ~0ULL;
    if (rem) a[full] = (1ULL << rem) - 1;
}

static int f3_highest(const uint64_t *a, const uint64_t *b, int C) {
    int top = (C + 63) >> 6;
    for (int i = top - 1; i >= 0; --i) {
        uint64_t z = a[i] | b[i];
        if (i == top - 1 && (C & 63)) z &= (1ULL << (C & 63)) - 1;
        if (z) return (i << 6) + 63 - __builtin_clzll(z);
    }
    return -1;
}

static int f3_get(const uint64_t *a, const uint64_t *b, int p) {
    uint64_t m = 1ULL << (p & 63);
    int w = p >> 6;
    if (a[w] & m) return 1;
    if (b[w] & m) return 2;
    return 0;
}

/* (a,b) += (c,d) */
static void f3_add(uint64_t *a, uint64_t *b, const uint64_t *c, const uint64_t *d, int W) {
    for (int i = 0; i < W; i++) {
        uint64_t x = a[i], y = b[i], u = c[i], v = d[i];
        a[i] = (x & ~(u | v)) | (u & ~(x | y)) | (y & v);
        b[i] = (y & ~(u | v)) | (v & ~(x | y)) | (x & u);
    }
}

/* dst -= factor * src, factor in {1,2}. -1 ≡ 2, -2 ≡ 1. */
static void f3_submul(uint64_t *da, uint64_t *db, const uint64_t *sa, const uint64_t *sb,
                      int factor, int W) {
    if (factor == 1) f3_add(da, db, sb, sa, W); /* + 2*src */
    else f3_add(da, db, sa, sb, W);             /* + 1*src */
}

static void f3_swap_planes(uint64_t *a, uint64_t *b, int W) {
    for (int i = 0; i < W; i++) {
        uint64_t t = a[i];
        a[i] = b[i];
        b[i] = t;
    }
}

static void f3_and_mask(uint64_t *a, uint64_t *b, const uint64_t *mask, int W) {
    for (int i = 0; i < W; i++) {
        a[i] &= mask[i];
        b[i] &= mask[i];
    }
}

static void f3_init(F3 *S, int M, int K) {
    memset(S, 0, sizeof(*S));
    S->M = M;
    int L = 1 << M;
    uint32_t *mons = malloc((size_t)L * sizeof(uint32_t));
    int C = 0;
    for (uint32_t s = 0; s < (uint32_t)L; s++)
        if (popc(s) <= K) mons[C++] = s;
    if (C > MAXC) {
        fprintf(stderr, "C=%d exceeds MAXC for M=%d K=%d\n", C, M, K);
        exit(1);
    }
    S->C = C;
    S->W = words_for(C);
    S->mons = mons;
    S->A = calloc((size_t)C * (size_t)S->W, sizeof(uint64_t));
    S->B = calloc((size_t)C * (size_t)S->W, sizeof(uint64_t));
    S->is_piv = calloc((size_t)C, 1);
    S->miss = calloc((size_t)M * (size_t)S->W, sizeof(uint64_t));
    for (int j = 0; j < C; j++) {
        uint32_t s = mons[j];
        for (int i = 0; i < M; i++) if (((s >> i) & 1) == 0)
            S->miss[(size_t)i * S->W + (j >> 6)] |= 1ULL << (j & 63);
    }
}

static void f3_reset(F3 *S) {
    memset(S->A, 0, (size_t)S->C * (size_t)S->W * sizeof(uint64_t));
    memset(S->B, 0, (size_t)S->C * (size_t)S->W * sizeof(uint64_t));
    memset(S->is_piv, 0, (size_t)S->C);
    S->rank = 0;
    S->hit_const = 0;
}

static void f3_free(F3 *S) {
    free(S->A); free(S->B); free(S->is_piv); free(S->mons); free(S->miss);
    memset(S, 0, sizeof(*S));
}

/* Insert one evaluation row. Returns 1 if this produced a constant pivot.
 * The new row is reduced against every existing pivot, not only its leading
 * bit: a fresh high bit can sit above older pivots. */
static int f3_insert(F3 *S, uint64_t *a, uint64_t *b) {
    int W = S->W, C = S->C;
    for (int q = 0; q < C; q++) if (S->is_piv[q]) {
        int factor = f3_get(a, b, q);
        if (!factor) continue;
        f3_submul(a, b, S->A + (size_t)q * W, S->B + (size_t)q * W, factor, W);
    }
    int p = f3_highest(a, b, C);
    if (p < 0) return 0;
    if (p == 0) {
        S->hit_const = 1;
        return 1;
    }
    if (f3_get(a, b, p) == 2) f3_swap_planes(a, b, W);
    for (int q = 0; q < C; q++) if (S->is_piv[q]) {
        uint64_t *qa = S->A + (size_t)q * W;
        uint64_t *qb = S->B + (size_t)q * W;
        int factor = f3_get(qa, qb, p);
        if (factor) f3_submul(qa, qb, a, b, factor, W);
    }
    memcpy(S->A + (size_t)p * W, a, (size_t)W * sizeof(uint64_t));
    memcpy(S->B + (size_t)p * W, b, (size_t)W * sizeof(uint64_t));
    S->is_piv[p] = 1;
    S->rank++;
    return 0;
}

static void f3_row_of(const F3 *S, uint32_t x, uint64_t *a, uint64_t *b) {
    f3_set_all_cols(a, b, S->C, S->W);
    uint32_t missing = ((1u << S->M) - 1u) ^ x;
    while (missing) {
        int i = __builtin_ctz(missing);
        f3_and_mask(a, b, S->miss + (size_t)i * S->W, S->W);
        missing &= missing - 1;
    }
}

/* Particular solution of row·c = 0 with c_0 = 1 and other free variables 0.
 * Returns 0 if c_0 is forced to 0. */
static int f3_extract(const F3 *S, uint8_t *c) {
    int C = S->C;
    memset(c, 0, (size_t)C);
    if (S->is_piv[0] || S->hit_const) return 0;
    c[0] = 1;
    for (int p = 1; p < C; p++) if (S->is_piv[p]) {
        int b0 = f3_get(S->A + (size_t)p * S->W, S->B + (size_t)p * S->W, 0);
        /* c[p] + b0 * c[0] + (other free which are 0) = 0 */
        c[p] = (uint8_t)((3 - b0) % 3); /* -b0, and c[0]=1. If b0=0, c[p]=0. */
        if (b0 == 0) c[p] = 0;
    }
    return 1;
}

static int verify_sep(const uint8_t *tt, int M, const uint32_t *mons, const uint8_t *c, int C) {
    int L = 1 << M;
    uint8_t *a = calloc((size_t)L, 1);
    for (int j = 0; j < C; j++) a[mons[j]] = c[j];
    zeta_f3(a, M);
    int ok = (a[0] == 1);
    if (ok) {
        for (int x = 1; x < L; x++) if (tt[x] == 0 && a[x] != 0) { ok = 0; break; }
    }
    free(a);
    return ok;
}

/* 1 if o <= K, 0 otherwise. If sep != NULL and success, write coeffs (length C, caller frees via *sep_c). */
static int origin_le(const uint8_t *tt, int M, F3 *S, uint8_t **sep_c) {
    f3_reset(S);
    if (sep_c) *sep_c = NULL;
    int L = 1 << M;
    int W = S->W;
    uint64_t *a = calloc((size_t)W, sizeof(uint64_t));
    uint64_t *b = calloc((size_t)W, sizeof(uint64_t));
    uint8_t *c = malloc((size_t)S->C);
    /* Low weight zeros first: small supports create dependencies sooner. */
    for (int w = 1; w <= M && !S->hit_const; w++) {
        for (int x = 1; x < L; x++) if (tt[x] == 0 && popc((uint32_t)x) == w) {
            f3_row_of(S, (uint32_t)x, a, b);
            if (f3_insert(S, a, b)) goto done;
            if (S->rank == S->C - 1) {
                if (!f3_extract(S, c)) { S->hit_const = 1; goto done; }
                if (verify_sep(tt, M, S->mons, c, S->C)) goto done;
                /* Unique candidate failed: keep inserting. Rank may still grow
                 * only by pivoting the constant. */
            }
        }
    }
done:
    ;
    int yes = 0;
    if (!S->hit_const && f3_extract(S, c) && verify_sep(tt, M, S->mons, c, S->C)) {
        yes = 1;
        if (sep_c) {
            *sep_c = c;
            c = NULL;
        }
    }
    free(a); free(b); free(c);
    return yes;
}

static int origin_o(const uint8_t *tt, int M, int cap, F3 **cache, uint8_t **sep_c, int *sep_k) {
    for (int k = 0; k <= cap; k++) {
        if (!cache[k]) {
            cache[k] = calloc(1, sizeof(F3));
            f3_init(cache[k], M, k);
        }
        uint8_t *sep = NULL;
        int yes = origin_le(tt, M, cache[k], sep_c ? &sep : NULL);
        if (yes) {
            if (sep_c) { *sep_c = sep; *sep_k = k; }
            else free(sep);
            return k;
        }
        free(sep);
    }
    return cap + 1;
}

/* ---------- F2 kernel on {g=1} and affine fit ---------- */

typedef struct {
    int C, W;
    uint64_t *rows; /* C slots of W words, indexed by pivot */
    uint8_t *rhs;   /* per pivot */
    uint8_t *is_piv;
    int rank;
    int bad; /* 0 = 1 inconsistency */
} F2;

static void f2_init(F2 *S, int C) {
    memset(S, 0, sizeof(*S));
    S->C = C;
    S->W = words_for(C);
    S->rows = calloc((size_t)C * (size_t)S->W, sizeof(uint64_t));
    S->rhs = calloc((size_t)C, 1);
    S->is_piv = calloc((size_t)C, 1);
}

static void f2_reset(F2 *S) {
    memset(S->rows, 0, (size_t)S->C * (size_t)S->W * sizeof(uint64_t));
    memset(S->rhs, 0, (size_t)S->C);
    memset(S->is_piv, 0, (size_t)S->C);
    S->rank = 0;
    S->bad = 0;
}

static void f2_free(F2 *S) {
    free(S->rows); free(S->rhs); free(S->is_piv);
    memset(S, 0, sizeof(*S));
}

static int f2_highest(const uint64_t *row, int C) {
    int top = (C + 63) >> 6;
    for (int i = top - 1; i >= 0; --i) {
        uint64_t z = row[i];
        if (i == top - 1 && (C & 63)) z &= (1ULL << (C & 63)) - 1;
        if (z) return (i << 6) + 63 - __builtin_clzll(z);
    }
    return -1;
}

static void f2_xor(uint64_t *d, const uint64_t *s, int W) {
    for (int i = 0; i < W; i++) d[i] ^= s[i];
}

static int f2_bit(const uint64_t *row, int p) {
    return (row[p >> 6] >> (p & 63)) & 1;
}

/* Returns 1 on fresh pivot, 0 on dependent, -1 on inconsistency. */
static int f2_insert(F2 *S, uint64_t *row, int rhs) {
    int W = S->W, C = S->C;
    for (int q = 0; q < C; q++) if (S->is_piv[q] && f2_bit(row, q)) {
        f2_xor(row, S->rows + (size_t)q * W, W);
        rhs ^= S->rhs[q];
    }
    int p = f2_highest(row, C);
    if (p < 0) {
        if (rhs) { S->bad = 1; return -1; }
        return 0;
    }
    for (int q = 0; q < C; q++) if (S->is_piv[q] && f2_bit(S->rows + (size_t)q * W, p)) {
        f2_xor(S->rows + (size_t)q * W, row, W);
        S->rhs[q] ^= (uint8_t)rhs;
    }
    memcpy(S->rows + (size_t)p * W, row, (size_t)W * sizeof(uint64_t));
    S->rhs[p] = (uint8_t)rhs;
    S->is_piv[p] = 1;
    S->rank++;
    return 1;
}

static void row_monoms(const uint32_t *mons, int C, uint32_t x, uint64_t *row, int W) {
    memset(row, 0, (size_t)W * sizeof(uint64_t));
    for (int j = 0; j < C; j++) if ((mons[j] & x) == mons[j])
        row[j >> 6] |= 1ULL << (j & 63);
}

/* Nullity of degree<=d evaluation on {g=1}. Stops at rank C-1 (nullity 1). */
static int kernel_nullity(const uint8_t *tt, int M, int d) {
    int L = 1 << M;
    uint32_t *mons = malloc((size_t)L * sizeof(uint32_t));
    int C = 0;
    for (uint32_t s = 0; s < (uint32_t)L; s++)
        if (popc(s) <= d) mons[C++] = s;
    F2 S;
    f2_init(&S, C);
    int W = S.W;
    uint64_t *row = calloc((size_t)W, sizeof(uint64_t));
    for (int x = 0; x < L && S.rank < C - 1; x++) if (tt[x]) {
        row_monoms(mons, C, (uint32_t)x, row, W);
        f2_insert(&S, row, 0);
    }
    int nul = C - S.rank;
    free(row); free(mons); f2_free(&S);
    return nul;
}

static int anf_degree(const uint8_t *anf, int M) {
    int L = 1 << M, deg = 0;
    for (int s = 0; s < L; s++) if (anf[s] && popc((uint32_t)s) > deg) deg = popc((uint32_t)s);
    return deg;
}

static int is_symmetric(const uint8_t *tt, int M) {
    int L = 1 << M;
    int seen[MAXM + 1];
    memset(seen, -1, sizeof(seen));
    for (int x = 0; x < L; x++) {
        int w = popc((uint32_t)x);
        if (seen[w] < 0) seen[w] = tt[x];
        else if (seen[w] != tt[x]) return 0;
    }
    return 1;
}

static void tt_from_anf(const uint8_t *anf, uint8_t *tt, int M) {
    int L = 1 << M;
    memcpy(tt, anf, (size_t)L);
    zeta_f2(tt, M);
}

static void anf_from_tt(const uint8_t *tt, uint8_t *anf, int M) {
    int L = 1 << M;
    memcpy(anf, tt, (size_t)L);
    zeta_f2(anf, M); /* involution over F2 */
}

static int count_zeros(const uint8_t *tt, int M) {
    int L = 1 << M, z = 0;
    for (int i = 0; i < L; i++) z += (tt[i] == 0);
    return z;
}

/* ---------- families ---------- */

static void set_symmetric(uint8_t *anf, int M, int d, uint32_t degmask) {
    /* bit k of degmask (k>=1) selects all k-subsets. */
    int L = 1 << M;
    memset(anf, 0, (size_t)L);
    for (int s = 1; s < L; s++) {
        int k = popc((uint32_t)s);
        if (k <= d && ((degmask >> k) & 1)) anf[s] = 1;
    }
}

static void stats_line(const char *name, int M, int d, const uint8_t *anf, const uint8_t *tt,
                       int cap, F3 **cache) {
    int o = origin_o(tt, M, cap, cache, NULL, NULL);
    int ker = kernel_nullity(tt, M, d);
    int Z = count_zeros(tt, M);
    int ones = (1 << M) - Z;
    int sym = is_symmetric(tt, M);
    int deg = anf_degree(anf, M);
    int fl = M / (d + 1);
    printf("%s\tM=%d\td=%d\tdeg=%d\to=%d\tfloor=%d\tZ=%d\tones=%d\tker=%d\tsym=%d\t%s\n",
           (ker == 1 && deg == d && o < fl) ? "COUNTEREXAMPLE" :
           (ker == 1 && deg == d && o <= fl + 1) ? "EXTREMAL" : "SAMPLE",
           M, d, deg, o, fl, Z, ones, ker, sym, name);
    fflush(stdout);
}

/* ---------- exhaustive obstruction to o <= 1 ---------- */

/* Fit a degree <= d, zero-constant g that is 1 wherever P != 0.
 * P(x) = (1 + sum_{i in B1} x_i + 2 sum_{i in B2} x_i) mod 3.
 * Returns 1 if such a g exists (then o <= 1), and writes one ANF. */
static int fit_linear_container(int M, int d, int n0, int n1, int n2, uint8_t *anf_out) {
    int L = 1 << M;
    uint32_t *mons = malloc((size_t)L * sizeof(uint32_t));
    int C = 0;
    for (uint32_t s = 1; s < (uint32_t)L; s++)
        if (popc(s) <= d) mons[C++] = s;
    F2 S;
    f2_init(&S, C);
    int W = S.W;
    uint64_t *row = calloc((size_t)W, sizeof(uint64_t));
    for (int x = 1; x < L && !S.bad; x++) {
        int cpop1 = 0, cpop2 = 0;
        for (int i = n0; i < n0 + n1; i++) if ((x >> i) & 1) cpop1++;
        for (int i = n0 + n1; i < M; i++) if ((x >> i) & 1) cpop2++;
        int P = (1 + cpop1 + 2 * cpop2) % 3;
        if (P == 0) continue;
        row_monoms(mons, C, (uint32_t)x, row, W);
        f2_insert(&S, row, 1);
    }
    int yes = !S.bad;
    if (yes && anf_out) {
        memset(anf_out, 0, (size_t)L);
        uint8_t *sol = calloc((size_t)C, 1);
        for (int j = 0; j < C; j++) if (!S.is_piv[j]) sol[j] = 0;
        for (int p = C - 1; p >= 0; p--) if (S.is_piv[p]) {
            int rhs = S.rhs[p];
            const uint64_t *r = S.rows + (size_t)p * W;
            for (int j = p + 1; j < C; j++) if (f2_bit(r, j) && sol[j]) rhs ^= 1;
            sol[p] = (uint8_t)rhs;
        }
        for (int j = 0; j < C; j++) if (sol[j]) anf_out[mons[j]] = 1;
        free(sol);
    }
    free(row); free(mons); f2_free(&S);
    return yes;
}

static void phase_exhaustive_o1(int d, int Mlo, int Mhi) {
    printf("# exhaustive o<=1 via linear F3 containers, degree <= %d\n", d);
    for (int M = Mlo; M <= Mhi; M++) {
        double t0 = now_sec();
        int hits = 0, parts = 0;
        int best_n0 = -1, best_n1 = -1, best_n2 = -1;
        uint8_t *anf = calloc((size_t)(1 << M), 1);
        uint8_t *tt = calloc((size_t)(1 << M), 1);
        for (int n0 = 0; n0 <= M; n0++) {
            for (int n1 = 0; n1 <= M - n0; n1++) {
                int n2 = M - n0 - n1;
                parts++;
                memset(anf, 0, (size_t)(1 << M));
                if (fit_linear_container(M, d, n0, n1, n2, anf)) {
                    hits++;
                    best_n0 = n0; best_n1 = n1; best_n2 = n2;
                    tt_from_anf(anf, tt, M);
                    /* Confirm with the origin engine, capped at 1. */
                    F3 *cache[8] = {0};
                    int o = origin_o(tt, M, 1, cache, NULL, NULL);
                    int ker = kernel_nullity(tt, M, d);
                    int deg = anf_degree(anf, M);
                    printf("O1_HIT\tM=%d\td=%d\tn0=%d\tn1=%d\tn2=%d\tdeg=%d\to=%d\tker=%d\tZ=%d\n",
                           M, d, n0, n1, n2, deg, o, ker, count_zeros(tt, M));
                    fflush(stdout);
                    for (int k = 0; k < 8; k++) if (cache[k]) { f3_free(cache[k]); free(cache[k]); }
                    goto found_one; /* one witness per M is enough to record; keep scanning? */
                }
            }
        }
found_one:
        /* If we jumped out on first hit, finish the scan so the exhaustive
         * negative result is real when hits stays 0. On a hit, resume. */
        if (hits) {
            /* continue the remaining partitions for a full census */
            int resume = 0;
            for (int n0 = 0; n0 <= M; n0++) {
                for (int n1 = 0; n1 <= M - n0; n1++) {
                    int n2 = M - n0 - n1;
                    if (!resume) {
                        if (n0 == best_n0 && n1 == best_n1 && n2 == best_n2) resume = 1;
                        continue;
                    }
                    memset(anf, 0, (size_t)(1 << M));
                    if (fit_linear_container(M, d, n0, n1, n2, anf)) {
                        hits++;
                        tt_from_anf(anf, tt, M);
                        F3 *cache[8] = {0};
                        int o = origin_o(tt, M, 1, cache, NULL, NULL);
                        int ker = kernel_nullity(tt, M, d);
                        printf("O1_HIT\tM=%d\td=%d\tn0=%d\tn1=%d\tn2=%d\tdeg=%d\to=%d\tker=%d\tZ=%d\n",
                               M, d, n0, n1, n2, anf_degree(anf, M), o, ker, count_zeros(tt, M));
                        fflush(stdout);
                        for (int k = 0; k < 8; k++) if (cache[k]) { f3_free(cache[k]); free(cache[k]); }
                    }
                }
            }
        }
        printf("O1_CENSUS\tM=%d\td=%d\tparts=%d\thits=%d\tsec=%.2f\t%s\n",
               M, d, parts, hits, now_sec() - t0,
               hits ? "o=1_EXISTS" : "o_ge_2_ALL");
        fflush(stdout);
        free(anf); free(tt);
    }
}

/* ---------- trace / RM / blocks / annealing ---------- */

static int gf_mul(uint32_t a, uint32_t b, uint32_t red, int M) {
    uint32_t r = 0;
    uint32_t mask = (1u << M) - 1u;
    for (int i = 0; i < M; i++) {
        if (b & 1u) r ^= a;
        b >>= 1;
        uint32_t hi = (a >> (M - 1)) & 1u;
        a = (a << 1) & mask;
        if (hi) a ^= red;
    }
    return (int)r;
}

static uint32_t gf_pow(uint32_t a, uint32_t e, uint32_t red, int M) {
    uint32_t r = 1;
    while (e) {
        if (e & 1u) r = (uint32_t)gf_mul(r, a, red, M);
        a = (uint32_t)gf_mul(a, a, red, M);
        e >>= 1;
    }
    return r;
}

/* Reduction polynomial without the x^M term. Irreducible of degree M. */
static uint32_t irred_for(int M) {
    /* Primitive polynomials: bit i set iff the coefficient of x^i is 1. */
    static const uint32_t p[21] = {
        0, 0,
        0x3,    /* x^2 + x + 1 */
        0x3,    /* x^3 + x + 1 */
        0x3,    /* x^4 + x + 1 */
        0x5,    /* x^5 + x^2 + 1 */
        0x3,    /* x^6 + x + 1 */
        0x3,    /* x^7 + x + 1 */
        0x1D,   /* x^8 + x^4 + x^3 + x^2 + 1 */
        0x11,   /* x^9 + x^4 + 1 */
        0x9,    /* x^10 + x^3 + 1 */
        0x5,    /* x^11 + x^2 + 1 */
        0x53,   /* x^12 + x^6 + x^4 + x + 1 */
        0x1B,   /* x^13 + x^4 + x^3 + x + 1 */
        0x2B,   /* x^14 + x^5 + x^3 + x + 1 ? checked at runtime */
        0x3,    /* x^15 + x + 1 */
        0x2D,   /* x^16 + x^5 + x^3 + x^2 + 1 ? checked at runtime */
        0x9,    /* x^17 + x^3 + 1 */
        0x3,    /* placeholder */
        0x27,
        0x9
    };
    return p[M];
}

/* p is irreducible of degree M iff x^{2^M} ≡ x and x^{2^d} ≢ x for proper divisors d of M. */
static int gf_ok(int M) {
    uint32_t red = irred_for(M);
    if (!red || M < 2) return 0;
    uint32_t x = 2;
    uint32_t pwr = x;
    for (int i = 1; i <= M; i++) {
        pwr = (uint32_t)gf_mul(pwr, pwr, red, M);
        if (M % i == 0) {
            if (i < M && pwr == x) return 0;
            if (i == M && pwr != x) return 0;
        }
    }
    return 1;
}

static uint8_t gf_tr(uint32_t a, uint32_t red, int M) {
    uint8_t t = 0;
    for (int i = 0; i < M; i++) {
        t ^= (uint8_t)(a & 1u);
        a = (uint32_t)gf_mul(a, a, red, M); /* square = Frobenius */
    }
    return t;
}

static void set_trace_power(uint8_t *anf, uint8_t *tt, int M, uint32_t exp) {
    uint32_t red = irred_for(M);
    int L = 1 << M;
    for (int a = 0; a < L; a++) {
        uint32_t v = gf_pow((uint32_t)a, exp, red, M);
        tt[a] = gf_tr(v, red, M);
    }
    anf_from_tt(tt, anf, M);
    /* Force the recorded ANF degree by zeroing nothing: trace may have any degree.
     * Constant term: tt[0] should be 0 for exp>0. */
}

static void set_product_linears(uint8_t *anf, uint8_t *tt, int M, int nlin, const uint32_t *normals) {
    /* g(x) = prod_{j<nlin} (<normals[j], x> + b_j) with b packed in the high bit of normals? 
     * normals[j] is a bitmask of the linear form, plus 0 constant (so g(0)=0). */
    int L = 1 << M;
    for (int x = 0; x < L; x++) {
        int y = 1;
        for (int j = 0; j < nlin; j++) {
            int dot = popc((uint32_t)x & normals[j]) & 1;
            y &= dot;
        }
        tt[x] = (uint8_t)y;
    }
    anf_from_tt(tt, anf, M);
}

static void set_block_sum(uint8_t *anf, int M, int block, int d, uint32_t degmask) {
    int L = 1 << M;
    memset(anf, 0, (size_t)L);
    for (int base = 0; base + block <= M; base += block) {
        for (int s = 1; s < (1 << block); s++) {
            int k = popc((uint32_t)s);
            if (k <= d && ((degmask >> k) & 1)) anf[s << base] ^= 1;
        }
    }
}

static void random_anf(uint8_t *anf, int M, int d, int nterms) {
    int L = 1 << M;
    memset(anf, 0, (size_t)L);
    int guard = 0;
    while (nterms > 0 && guard < nterms * 20) {
        uint32_t s = (uint32_t)rnd() & ((1u << M) - 1u);
        int k = popc(s);
        guard++;
        if (k < 1 || k > d) continue;
        if (anf[s]) continue;
        anf[s] = 1;
        nterms--;
    }
}

static void flip_monomial(uint8_t *anf, int M, int d) {
    for (int tries = 0; tries < 100; tries++) {
        uint32_t s = (uint32_t)rnd() & ((1u << M) - 1u);
        int k = popc(s);
        if (k >= 1 && k <= d) { anf[s] ^= 1; return; }
    }
}

typedef struct {
    int M, d, o, Z, ones, ker, sym, deg, fl;
    char name[80];
    uint8_t *anf;
} Wit;

enum { MAXWIT = 80 };
static Wit wits[MAXWIT];
static int nwit = 0;

static void consider(const char *name, int M, int d, const uint8_t *anf, const uint8_t *tt, int o, int ker) {
    int deg = anf_degree(anf, M);
    int Z = count_zeros(tt, M);
    int ones = (1 << M) - Z;
    int sym = is_symmetric(tt, M);
    int fl = M / (d + 1);
    int interesting = (deg == d && ker == 1 && o <= fl + 1) || (deg == d && o < fl);
    printf("%s\tM=%d\td=%d\tdeg=%d\to=%d\tfloor=%d\tZ=%d\tones=%d\tker=%d\tsym=%d\t%s\n",
           (deg == d && o < fl && ker == 1) ? "COUNTEREXAMPLE" :
           (deg == d && o < fl) ? "BEAT_NONMIN" :
           interesting ? "EXTREMAL" : "SAMPLE",
           M, d, deg, o, fl, Z, ones, ker, sym, name);
    fflush(stdout);
    if (!interesting && !(deg == d && o < fl)) return;
    /* Keep the best few: prefer smaller o, then ker==1, then non-symmetric. */
    if (nwit >= MAXWIT) return;
    Wit *w = &wits[nwit++];
    w->M = M; w->d = d; w->o = o; w->Z = Z; w->ones = ones; w->ker = ker;
    w->sym = sym; w->deg = deg; w->fl = fl;
    snprintf(w->name, sizeof(w->name), "%s", name);
    w->anf = malloc((size_t)(1 << M));
    memcpy(w->anf, anf, (size_t)(1 << M));
}

static void eval_named(const char *name, int M, int d, uint8_t *anf, int cap) {
    int L = 1 << M;
    uint8_t *tt = malloc((size_t)L);
    tt_from_anf(anf, tt, M);
    if (anf[0]) { /* constant term must be 0 for 0 in Z; drop it */
        anf[0] = 0;
        tt_from_anf(anf, tt, M);
    }
    F3 *cache[12] = {0};
    int o = origin_o(tt, M, cap, cache, NULL, NULL);
    int ker = -1;
    int fl = M / (d + 1);
    if (o <= fl + 1 || o < fl)
        ker = kernel_nullity(tt, M, d);
    consider(name, M, d, anf, tt, o, ker < 0 ? 99 : ker);
    for (int k = 0; k < 12; k++) if (cache[k]) { f3_free(cache[k]); free(cache[k]); }
    free(tt);
}

static void phase_families(void) {
    printf("# structured families\n");
    for (int d = 3; d <= 4; d++) {
        int Mlo = (d == 3) ? 8 : 10;
        for (int M = Mlo; M <= 16; M++) {
            int fl = M / (d + 1);
            int cap = fl; /* distinguishing o<=fl-1 (beat) from o==fl; cap fl means o=fl+1 reported as fl+1 */
            /* cap = fl records exact o if o<=fl, else fl+1 meaning "at least fl+1". */
            uint8_t *anf = calloc((size_t)(1 << M), 1);
            /* all symmetric degree-exact masks */
            int nsym = 1 << d;
            for (uint32_t mask = 1; mask < (uint32_t)nsym; mask++) {
                if (((mask >> d) & 1) == 0 && d > 0) {
                    /* require the degree-d bit so deg can be d; masks are bits 1..d stored at positions 1..d */
                }
                if (((mask >> d) & 1) == 0) continue;
                set_symmetric(anf, M, d, mask);
                char buf[64];
                snprintf(buf, sizeof(buf), "sym_mask_%u", mask);
                eval_named(buf, M, d, anf, cap);
            }
            /* full 1..d symmetric, the classical one, even if already included */
            set_symmetric(anf, M, d, (1u << (d + 1)) - 2u);
            eval_named("sym_full", M, d, anf, cap);
            /* block sums of the classical symmetric polynomial on blocks of d+1 */
            if (M >= d + 1) {
                set_block_sum(anf, M, d + 1, d, (1u << (d + 1)) - 2u);
                eval_named("block_sum", M, d, anf, cap);
            }
            /* one block plus a disjoint linear perturbation on the rest: already in block_sum */
            /* products of d independent linears: several random */
            for (int trial = 0; trial < 8; trial++) {
                uint32_t normals[6];
                int ok = 1;
                for (int j = 0; j < d; j++) {
                    normals[j] = (uint32_t)(rnd() & ((1u << M) - 1u));
                    if (normals[j] == 0) ok = 0;
                }
                if (!ok) continue;
                uint8_t *tt = calloc((size_t)(1 << M), 1);
                set_product_linears(anf, tt, M, d, normals);
                free(tt);
                char buf[64];
                snprintf(buf, sizeof(buf), "rm_prod_%d", trial);
                eval_named(buf, M, d, anf, cap);
            }
            /* sum of two products */
            for (int trial = 0; trial < 6; trial++) {
                uint32_t n1[6], n2[6];
                for (int j = 0; j < d; j++) {
                    n1[j] = (uint32_t)(rnd() & ((1u << M) - 1u));
                    n2[j] = (uint32_t)(rnd() & ((1u << M) - 1u));
                }
                int L = 1 << M;
                uint8_t *tt = calloc((size_t)L, 1);
                uint8_t *t2 = calloc((size_t)L, 1);
                set_product_linears(anf, tt, M, d, n1);
                set_product_linears(t2, tt, M, d, n2); /* clobbers tt, anf is second */
                /* rebuild sum properly */
                uint8_t *a1 = calloc((size_t)L, 1);
                uint8_t *tt1 = calloc((size_t)L, 1);
                set_product_linears(a1, tt1, M, d, n1);
                for (int x = 0; x < L; x++) tt1[x] ^= tt[x];
                anf_from_tt(tt1, anf, M);
                free(t2); free(tt); free(a1); free(tt1);
                char buf[64];
                snprintf(buf, sizeof(buf), "rm_sum2_%d", trial);
                eval_named(buf, M, d, anf, cap);
            }
            /* trace powers of binary weight d, M small enough that the field poly is primitive */
            if (gf_ok(M)) {
                int produced = 0;
                for (uint32_t e = 1; e < (1u << M) && produced < 12; e += 2) {
                    if (popc(e) != (unsigned)d) continue;
                    uint8_t *tt = calloc((size_t)(1 << M), 1);
                    set_trace_power(anf, tt, M, e);
                    free(tt);
                    /* keep only if degree is exactly d (Frobenius can drop it) */
                    if (anf_degree(anf, M) == d) {
                        char buf[64];
                        snprintf(buf, sizeof(buf), "tr_x%u", e);
                        eval_named(buf, M, d, anf, cap);
                        produced++;
                    }
                }
            }
            /* direct sum of a tight symmetric cubic on 4 coords and a symmetric poly on the rest */
            if (d == 3 && M >= 8) {
                memset(anf, 0, (size_t)(1 << M));
                set_block_sum(anf, 4, 4, 3, (1u << 4) - 2u); /* writes low 4 */
                /* add symmetric cubic on coordinates 4..M-1 by hand */
                for (int s = 1; s < (1 << (M - 4)); s++) {
                    int k = popc((uint32_t)s);
                    if (1 <= k && k <= 3) anf[s << 4] ^= 1;
                }
                eval_named("sum_two_sym_cubics", M, d, anf, cap);
            }
            if (d == 4 && M >= 10) {
                memset(anf, 0, (size_t)(1 << M));
                /* symmetric quartic on first 5, symmetric quartic on the rest if it fits */
                for (int s = 1; s < (1 << 5); s++) {
                    int k = popc((uint32_t)s);
                    if (1 <= k && k <= 4) anf[s] = 1;
                }
                int rest = M - 5;
                for (int s = 1; s < (1 << rest); s++) {
                    int k = popc((uint32_t)s);
                    if (1 <= k && k <= 4) anf[s << 5] ^= 1;
                }
                eval_named("sum_two_sym_quartics", M, d, anf, cap);
            }
            free(anf);
        }
    }
}

static void phase_anneal(void) {
    printf("# simulated annealing\n");
    for (int d = 3; d <= 4; d++) {
        int Mlo = (d == 3) ? 8 : 10;
        int Mhi = (d == 3) ? 16 : 14;
        for (int M = Mlo; M <= Mhi; M++) {
            int fl = M / (d + 1);
            int cap = fl;
            int steps = (M <= 12) ? 400 : (M <= 14) ? 200 : 80;
            int nstarts = (M <= 12) ? 6 : 3;
            int L = 1 << M;
            uint8_t *anf = calloc((size_t)L, 1);
            uint8_t *best = calloc((size_t)L, 1);
            uint8_t *tt = calloc((size_t)L, 1);
            F3 *cache[12] = {0};
            for (int start = 0; start < nstarts; start++) {
                if (start == 0) set_symmetric(anf, M, d, (1u << (d + 1)) - 2u);
                else if (start == 1 && M >= d + 1) set_block_sum(anf, M, d + 1, d, (1u << (d + 1)) - 2u);
                else random_anf(anf, M, d, 10 + rnd_int(30));
                tt_from_anf(anf, tt, M);
                int cur = origin_o(tt, M, cap, cache, NULL, NULL);
                memcpy(best, anf, (size_t)L);
                int besto = cur;
                double temp = 1.5;
                for (int step = 0; step < steps; step++) {
                    uint32_t touched[3];
                    int nflip = 1 + (rnd() % 3);
                    for (int f = 0; f < nflip; f++) {
                        flip_monomial(anf, M, d);
                        /* record is unnecessary; we reflip on reject by storing best snapshot of changed? 
                         * cheaper: copy best only on accept of improvement, and keep a rollback copy. */
                    }
                    (void)touched;
                    tt_from_anf(anf, tt, M);
                    int o = origin_o(tt, M, cap, cache, NULL, NULL);
                    int accept = 0;
                    if (o < cur) accept = 1;
                    else if (o == cur) accept = 1;
                    else {
                        /* worse by at least 1 (capped). accept rarely */
                        if ((rnd() % 1000) < (unsigned)(80.0 / temp)) accept = 0;
                        else accept = (rnd() % 100) < 5;
                    }
                    if (o > cur && temp < 0.3) accept = 0;
                    if (!accept) {
                        /* rollback is hard without storing flips. Restore from best if we only
                         * accept improvements into best, but cur state is lost.
                         * Fix: keep a working copy. */
                    }
                    if (accept) {
                        cur = o;
                        if (o < besto) {
                            besto = o;
                            memcpy(best, anf, (size_t)L);
                        }
                    } else {
                        memcpy(anf, best, (size_t)L);
                        cur = besto;
                    }
                    temp *= 0.997;
                }
                char buf[64];
                snprintf(buf, sizeof(buf), "anneal_s%d", start);
                eval_named(buf, M, d, best, cap);
            }
            for (int k = 0; k < 12; k++) if (cache[k]) { f3_free(cache[k]); free(cache[k]); }
            free(anf); free(best); free(tt);
            printf("ANNEAL_DONE\tM=%d\td=%d\n", M, d);
            fflush(stdout);
        }
    }
}

/* Fit g inside a random degree-k container. A success with k < floor is a beat. */
static int fit_random_poly(int M, int d, int K, uint8_t *anf_out) {
    int L = 1 << M;
    uint8_t *Pc = calloc((size_t)L, 1);
    Pc[0] = 1;
    for (int s = 1; s < L; s++) if (popc((uint32_t)s) <= K)
        Pc[s] = (uint8_t)(rnd() % 3);
    zeta_f3(Pc, M);
    uint32_t *mons = malloc((size_t)L * sizeof(uint32_t));
    int C = 0;
    for (uint32_t s = 1; s < (uint32_t)L; s++) if (popc(s) <= d) mons[C++] = s;
    F2 S;
    f2_init(&S, C);
    uint64_t *row = calloc((size_t)S.W, sizeof(uint64_t));
    /* Insert a random sample first for early inconsistency, then the rest. */
    int *order = malloc((size_t)L * sizeof(int));
    int n = 0;
    for (int x = 1; x < L; x++) if (Pc[x] != 0) order[n++] = x;
    for (int i = n - 1; i > 0; i--) {
        int j = rnd_int(i + 1);
        int tmp = order[i]; order[i] = order[j]; order[j] = tmp;
    }
    int limit = C + 8;
    if (limit > n) limit = n;
    for (int i = 0; i < limit && !S.bad; i++) {
        row_monoms(mons, C, (uint32_t)order[i], row, S.W);
        f2_insert(&S, row, 1);
    }
    if (!S.bad) {
        uint8_t *sol = calloc((size_t)C, 1);
        for (int p = C - 1; p >= 0; p--) if (S.is_piv[p]) {
            int rhs = S.rhs[p];
            const uint64_t *r = S.rows + (size_t)p * S.W;
            for (int j = p + 1; j < C; j++) if (f2_bit(r, j) && sol[j]) rhs ^= 1;
            sol[p] = (uint8_t)rhs;
        }
        memset(anf_out, 0, (size_t)L);
        for (int j = 0; j < C; j++) if (sol[j]) anf_out[mons[j]] = 1;
        free(sol);
        /* Verify g is 1 on every P!=0 point. Early sample can miss constraints. */
        uint8_t *tt = malloc((size_t)L);
        tt_from_anf(anf_out, tt, M);
        int ok = 1;
        for (int x = 1; x < L; x++) if (Pc[x] != 0 && tt[x] != 1) { ok = 0; break; }
        if (!ok) {
            /* add violators */
            for (int x = 1; x < L && !S.bad; x++) if (Pc[x] != 0 && tt[x] != 1) {
                row_monoms(mons, C, (uint32_t)x, row, S.W);
                f2_insert(&S, row, 1);
            }
            if (!S.bad) {
                uint8_t *sol2 = calloc((size_t)C, 1);
                for (int p = C - 1; p >= 0; p--) if (S.is_piv[p]) {
                    int rhs = S.rhs[p];
                    const uint64_t *r = S.rows + (size_t)p * S.W;
                    for (int j = p + 1; j < C; j++) if (f2_bit(r, j) && sol2[j]) rhs ^= 1;
                    sol2[p] = (uint8_t)rhs;
                }
                memset(anf_out, 0, (size_t)L);
                for (int j = 0; j < C; j++) if (sol2[j]) anf_out[mons[j]] = 1;
                free(sol2);
                tt_from_anf(anf_out, tt, M);
                ok = 1;
                for (int x = 1; x < L; x++) if (Pc[x] != 0 && tt[x] != 1) { ok = 0; break; }
            } else ok = 0;
        }
        free(tt);
        if (!ok) S.bad = 1;
    }
    int yes = !S.bad;
    free(order); free(row); free(mons); f2_free(&S); free(Pc);
    return yes;
}

static void phase_fit(void) {
    printf("# random degree-(floor-1) containers\n");
    for (int d = 3; d <= 4; d++) {
        int Mlo = (d == 3) ? 8 : 10;
        int Mhi = (d == 3) ? 14 : 12;
        for (int M = Mlo; M <= Mhi; M++) {
            int fl = M / (d + 1);
            int K = fl - 1;
            if (K < 1) continue; /* K=0 is the o<=0 case, impossible for deg < M */
            int trials = (M <= 10) ? 200 : (M <= 12) ? 60 : 20;
            int hits = 0;
            double t0 = now_sec();
            uint8_t *anf = calloc((size_t)(1 << M), 1);
            for (int t = 0; t < trials; t++) {
                if (fit_random_poly(M, d, K, anf)) {
                    hits++;
                    char buf[64];
                    snprintf(buf, sizeof(buf), "fit_k%d_%d", K, t);
                    eval_named(buf, M, d, anf, fl);
                    if (hits >= 3) break;
                }
            }
            printf("FIT_CENSUS\tM=%d\td=%d\tK=%d\ttrials=%d\thits=%d\tsec=%.2f\n",
                   M, d, K, trials, hits, now_sec() - t0);
            fflush(stdout);
            free(anf);
        }
    }
}

/* ---------- shift polar ---------- */

static int anf_weight(const uint8_t *anf, int M) {
    int L = 1 << M, w = 0;
    for (int i = 0; i < L; i++) w += anf[i] ? 1 : 0;
    return w;
}

static int var_support(const uint8_t *anf, int M) {
    int L = 1 << M;
    uint32_t u = 0;
    for (int s = 0; s < L; s++) if (anf[s]) u |= (uint32_t)s;
    return popc(u);
}

static void derivative_tt(const uint8_t *tt, uint8_t *out, int M, uint32_t a) {
    int L = 1 << M;
    for (int x = 0; x < L; x++) out[x] = (uint8_t)(tt[x] ^ tt[x ^ (int)a]);
}

static void phase_polar(void) {
    printf("# shift-polar structure of saved extremals\n");
    for (int i = 0; i < nwit; i++) {
        Wit *w = &wits[i];
        if (w->M > 12) continue;
        int M = w->M, L = 1 << M;
        uint8_t *tt = malloc((size_t)L);
        uint8_t *der = malloc((size_t)L);
        uint8_t *anf = malloc((size_t)L);
        uint8_t *hn = malloc((size_t)L);
        tt_from_anf(w->anf, tt, M);
        int min1 = 1 << 30, max1 = 0, minv = 1 << 30, maxv = 0;
        int mino = 1 << 30, maxo = 0, npos = 0;
        int cap = M; /* exact o of derivatives, but cap at 6 for speed */
        if (cap > 6) cap = 6;
        F3 *cache[8] = {0};
        int alim = (M <= 10) ? L : 64;
        for (int a = 1; a < alim; a++) {
            if (M > 10 && a >= M && (a & (a - 1))) continue; /* coords + a few */
            if (M > 10 && a >= M) {
                /* random directions: use a itself only if power of two already handled */
            }
            derivative_tt(tt, der, M, (uint32_t)a);
            anf_from_tt(der, anf, M);
            int sw = anf_weight(anf, M);
            int vs = var_support(anf, M);
            if (sw < min1) min1 = sw;
            if (sw > max1) max1 = sw;
            if (vs < minv) minv = vs;
            if (vs > maxv) maxv = vs;
            /* normalized h(x) = D_a g(x) + D_a g(0), vanishes at 0 */
            uint8_t d0 = der[0];
            for (int x = 0; x < L; x++) hn[x] = der[x] ^ d0;
            if (M <= 9) {
                int o = origin_o(hn, M, cap, cache, NULL, NULL);
                if (o < mino) mino = o;
                if (o > maxo) maxo = o;
                npos++;
            }
        }
        if (M > 10) { mino = -1; maxo = -1; }
        /* second-derivative linear supports on 2-flats */
        int min2 = 1 << 30, max2 = 0, heavy = 0, triples = 0, zero2 = 0, npair = 0;
        int pair_lim = (M <= 9) ? L : 40;
        for (int a = 1; a < pair_lim; a++) {
            for (int b = a + 1; b < pair_lim; b++) {
                if ((a & b) == 0 && M > 9) {
                    /* still take them */
                }
                /* D_a D_b g (e_i) + D_a D_b g(0) */
                int supp = 0;
                for (int i = 0; i < M; i++) {
                    int ei = 1 << i;
                    int v0 = tt[0] ^ tt[a] ^ tt[b] ^ tt[a ^ b];
                    int vi = tt[ei] ^ tt[ei ^ a] ^ tt[ei ^ b] ^ tt[ei ^ a ^ b];
                    if (v0 ^ vi) supp++;
                }
                if (supp < min2) min2 = supp;
                if (supp > max2) max2 = supp;
                if (supp == 0) zero2++;
                npair++;
                /* triple a, b, a^b : all three linear supports > 2M/3 ? */
                int s1 = supp;
                int s2 = 0, s3 = 0;
                int c = a ^ b;
                for (int i = 0; i < M; i++) {
                    int ei = 1 << i;
                    int v0 = tt[0] ^ tt[a] ^ tt[c] ^ tt[a ^ c];
                    int vi = tt[ei] ^ tt[ei ^ a] ^ tt[ei ^ c] ^ tt[ei ^ a ^ c];
                    if (v0 ^ vi) s2++;
                    v0 = tt[0] ^ tt[b] ^ tt[c] ^ tt[b ^ c];
                    vi = tt[ei] ^ tt[ei ^ b] ^ tt[ei ^ c] ^ tt[ei ^ b ^ c];
                    if (v0 ^ vi) s3++;
                }
                triples++;
                if (s1 * 3 > 2 * M && s2 * 3 > 2 * M && s3 * 3 > 2 * M) heavy++;
            }
        }
        /* third derivative nonzero fraction on coordinate 3-flats and random */
        int nz3 = 0, n3 = 0;
        int tlim = (M <= 8) ? L : 30;
        for (int a = 1; a < tlim; a++) {
            for (int b = a + 1; b < tlim; b++) {
                int c = a ^ b;
                if (c == 0 || c == a || c == b) continue;
                for (int u = 1; u < tlim; u++) {
                    if (u == a || u == b || u == c) continue;
                    /* only one u per pair to limit; take u = lowest bit not in span if small */
                    /* value of third derivative, constant for deg<=3: sum over the parallelepiped */
                    int acc = 0;
                    for (int m = 0; m < 8; m++) {
                        int x = ((m & 1) ? a : 0) ^ ((m & 2) ? b : 0) ^ ((m & 4) ? u : 0);
                        acc ^= tt[x];
                    }
                    n3++;
                    nz3 += acc;
                    break;
                }
            }
        }
        printf("POLAR\tM=%d\td=%d\to=%d\tfloor=%d\tker=%d\tsym=%d\tZ=%d\tones=%d\t"
               "D1anf=[%d,%d]\tD1vars=[%d,%d]\toD=[%d,%d]\tnDir=%d\t"
               "D2lin=[%d,%d]\tD2zero=%d/%d\theavyTriples=%d/%d\tD3nz=%d/%d\t%s\n",
               M, w->d, w->o, w->fl, w->ker, w->sym, w->Z, w->ones,
               min1, max1, minv, maxv, mino, maxo, npos,
               min2 == (1 << 30) ? -1 : min2, max2, zero2, npair, heavy, triples, nz3, n3, w->name);
        fflush(stdout);
        for (int k = 0; k < 8; k++) if (cache[k]) { f3_free(cache[k]); free(cache[k]); }
        free(tt); free(der); free(anf); free(hn);
    }
}

static void dump_wits(void) {
    printf("# witness monomials (hex masks with coeff 1)\n");
    for (int i = 0; i < nwit; i++) {
        Wit *w = &wits[i];
        if (!(w->ker == 1 && w->deg == w->d && w->o <= w->fl + 1)) continue;
        printf("WIT\tM=%d\td=%d\to=%d\tfloor=%d\tZ=%d\tones=%d\tker=%d\tsym=%d\t%s\t",
               w->M, w->d, w->o, w->fl, w->Z, w->ones, w->ker, w->sym, w->name);
        int L = 1 << w->M;
        int first = 1;
        for (int s = 1; s < L; s++) if (w->anf[s]) {
            if (!first) printf(",");
            first = 0;
            printf("%x", s);
        }
        printf("\n");
        fflush(stdout);
    }
}

/* ---------- self test ---------- */

static void brute_check_small(void) {
    /* M=4, all degree <= 3 functions with zero constant: compare GE o against
     * brute force for K=0 and K=1. */
    int M = 4, L = 1 << M;
    int bad = 0, total = 0;
    uint8_t anf[16], tt[16];
    F3 *cache[4] = {0};
    int nvar = 0;
    uint32_t vars[16];
    for (int s = 1; s < L; s++) if (popc((uint32_t)s) <= 3) vars[nvar++] = (uint32_t)s;
    assert(nvar == 14);
    for (uint32_t mask = 0; mask < (1u << nvar); mask++) {
        memset(anf, 0, sizeof(anf));
        for (int j = 0; j < nvar; j++) if ((mask >> j) & 1) anf[vars[j]] = 1;
        tt_from_anf(anf, tt, M);
        int o = origin_o(tt, M, 2, cache, NULL, NULL);
        /* brute o */
        int bo = 3;
        for (int K = 0; K <= 2 && bo == 3; K++) {
            int nc = 0;
            uint32_t cm[16];
            for (int s = 0; s < L; s++) if (popc((uint32_t)s) <= K) cm[nc++] = (uint32_t)s;
            int nfree = nc - 1;
            int found = 0;
            int limit = 1;
            for (int i = 0; i < nfree; i++) limit *= 3;
            for (int t = 0; t < limit && !found; t++) {
                uint8_t c[16];
                memset(c, 0, sizeof(c));
                c[0] = 1;
                int x = t;
                for (int j = 1; j < nc; j++) { c[cm[j] == 0 ? 0 : j] = 0; }
                for (int j = 1; j < nc; j++) { c[j] = (uint8_t)(x % 3); x /= 3; }
                uint8_t ev[16];
                memset(ev, 0, sizeof(ev));
                for (int j = 0; j < nc; j++) ev[cm[j]] = c[j];
                zeta_f3(ev, M);
                int ok = ev[0] == 1;
                for (int p = 1; p < L && ok; p++) if (tt[p] == 0 && ev[p] != 0) ok = 0;
                if (ok) found = 1;
            }
            if (found) bo = K;
        }
        if (o != bo) {
            bad++;
            if (bad < 8) {
                fprintf(stderr, "MISMATCH mask=%u ge=%d brute=%d tt=", mask, o, bo);
                for (int i = 0; i < L; i++) fprintf(stderr, "%d", tt[i]);
                fprintf(stderr, "\n");
            }
        }
        total++;
    }
    printf("SELFTEST_M4\ttotal=%d\tmismatches=%d\n", total, bad);
    assert(bad == 0);
    for (int k = 0; k < 4; k++) if (cache[k]) { f3_free(cache[k]); free(cache[k]); }
}

static void selftest(void) {
    printf("# selftest\n");
    assert(gf_ok(8) && gf_ok(9) && gf_ok(10) && gf_ok(12) && gf_ok(16));
    brute_check_small();
    for (int M = 4; M <= 12; M++) {
        uint8_t *anf = calloc((size_t)(1 << M), 1);
        uint8_t *tt = calloc((size_t)(1 << M), 1);
        set_symmetric(anf, M, 3, (1u << 4) - 2u); /* degrees 1,2,3 */
        tt_from_anf(anf, tt, M);
        int Z = count_zeros(tt, M);
        int expectZ = 0;
        for (int w = 0; w <= M; w += 4) {
            /* C(M,w) */
            int c = 1;
            for (int i = 0; i < w; i++) c = c * (M - i) / (i + 1);
            expectZ += c;
        }
        F3 *cache[8] = {0};
        int o = origin_o(tt, M, M / 4, cache, NULL, NULL);
        int ker = kernel_nullity(tt, M, 3);
        printf("SYM3\tM=%d\tZ=%d\texpectZ=%d\to=%d\texpectO=%d\tker=%d\n",
               M, Z, expectZ, o, M / 4, ker);
        assert(Z == expectZ);
        assert(o == M / 4);
        assert(ker == 1);
        for (int k = 0; k < 8; k++) if (cache[k]) { f3_free(cache[k]); free(cache[k]); }
        free(anf); free(tt);
    }
    /* M=8, a=e0 derivative origin degree, from the note: o(h)=5, |Z(h)|=144? 
     * h = D_a g + g(a), on the whole cube. The note says |Z(h)|=144 and o(h)=5. */
    {
        int M = 8, L = 1 << M;
        uint8_t *anf = calloc((size_t)L, 1);
        uint8_t *tt = calloc((size_t)L, 1);
        uint8_t *der = calloc((size_t)L, 1);
        set_symmetric(anf, M, 3, (1u << 4) - 2u);
        tt_from_anf(anf, tt, M);
        derivative_tt(tt, der, M, 1u);
        uint8_t d0 = der[0];
        for (int x = 0; x < L; x++) der[x] ^= d0;
        int Z = count_zeros(der, M);
        F3 *cache[8] = {0};
        int o = origin_o(der, M, 6, cache, NULL, NULL);
        printf("SYM3_DERIV_M8\tZ=%d\to=%d\n", Z, o);
        assert(Z == 144);
        assert(o == 5);
        for (int k = 0; k < 8; k++) if (cache[k]) { f3_free(cache[k]); free(cache[k]); }
        free(anf); free(tt); free(der);
    }
    printf("# selftest ok\n");
    fflush(stdout);
}

static void phase_larger(void) {
    /* M=17..20 is expensive. Do symmetric, one block sum, one trace, a few random,
     * and only test o <= floor-1 (a beat) plus, for symmetric, o <= floor. */
    printf("# large M beat checks\n");
    for (int d = 3; d <= 4; d++) {
        int Mlo = (d == 3) ? 17 : 15;
        for (int M = Mlo; M <= 18; M++) {
            int fl = M / (d + 1);
            int L = 1 << M;
            uint8_t *anf = calloc((size_t)L, 1);
            uint8_t *tt = calloc((size_t)L, 1);
            F3 *cache[8] = {0};
            set_symmetric(anf, M, d, (1u << (d + 1)) - 2u);
            tt_from_anf(anf, tt, M);
            int o_le_beat = 0;
            if (fl >= 1) {
                if (!cache[fl - 1]) { cache[fl - 1] = calloc(1, sizeof(F3)); f3_init(cache[fl - 1], M, fl - 1); }
                o_le_beat = origin_le(tt, M, cache[fl - 1], NULL);
            }
            int o_le_fl = 0;
            if (!cache[fl]) { cache[fl] = calloc(1, sizeof(F3)); f3_init(cache[fl], M, fl); }
            o_le_fl = origin_le(tt, M, cache[fl], NULL);
            int ker = kernel_nullity(tt, M, d);
            printf("LARGE_SYM\tM=%d\td=%d\tZ=%d\tbeat_o_le_%d=%d\ttight_o_le_%d=%d\tker=%d\n",
                   M, d, count_zeros(tt, M), fl - 1, o_le_beat, fl, o_le_fl, ker);
            fflush(stdout);
            for (int k = 0; k < 8; k++) if (cache[k]) { f3_free(cache[k]); free(cache[k]); }
            free(anf); free(tt);
        }
    }
}

int main(int argc, char **argv) {
    const char *mode = argc > 1 ? argv[1] : "all";
    selftest();
    if (strcmp(mode, "self") == 0) return 0;
    if (strcmp(mode, "all") == 0 || strcmp(mode, "o1") == 0) {
        phase_exhaustive_o1(3, 8, 12);
        phase_exhaustive_o1(4, 10, 12);
    }
    if (strcmp(mode, "all") == 0 || strcmp(mode, "fam") == 0) phase_families();
    if (strcmp(mode, "all") == 0 || strcmp(mode, "fit") == 0) phase_fit();
    if (strcmp(mode, "all") == 0 || strcmp(mode, "ann") == 0) phase_anneal();
    if (strcmp(mode, "all") == 0 || strcmp(mode, "big") == 0) phase_larger();
    if (strcmp(mode, "all") == 0 || strcmp(mode, "fam") == 0 || strcmp(mode, "ann") == 0)
        phase_polar();
    dump_wits();
    return 0;
}
