/* Exact ternary origin degree of binary zero sets, derivative descent
 * statistics, and an adversarial search over binary polynomials.
 *
 * o(S) for S ⊆ {0,1}^N with 0 ∈ S is the least k such that a multilinear
 * P over F_3 of degree <= k has P(0) = 1 and P = 0 on S \ {0}.  Equivalently
 * the constant unit vector is NOT in the F_3 row span of the degree-<=k
 * monomial evaluations of the nonzero points of S.
 *
 * Engine: bit-sliced F_3 rows (planes a = "1", b = "2"), reduced row echelon
 * form with pivot = highest monomial column, and a cutting-plane loop: extract
 * the particular separator (free columns 0, constant column 1), evaluate it on
 * the whole cube by a zeta transform, and insert only violated zeros.  Every
 * "o <= k" answer is therefore certified by an explicit separator that was
 * checked on every point of the cube.  Every "o > k" answer is a constant pivot,
 * i.e. the origin row in the span of nonzero zero rows.
 *
 * Build: gcc -O3 -march=native -o o3 o3.c
 * Modes:
 *   o3 self                         self-test against dense elimination / brute force
 *   o3 eval N d MONOMIALS [--full]  analyse one q (monomials as hex masks, comma separated)
 *   o3 search N d SECONDS SEED [MODE]  adversarial search; MODE = min (default) | alpha
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <math.h>
#include <time.h>

enum { MAXN = 20, MAXK = 12 };

static int N;
static uint32_t L;

static inline int popc(uint32_t x) { return __builtin_popcount(x); }
static double now(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return t.tv_sec + 1e-9 * t.tv_nsec;
}

static uint64_t rs = 0x9E3779B97F4A7C15ULL;
static uint64_t rnd(void) {
    rs ^= rs >> 12; rs ^= rs << 25; rs ^= rs >> 27;
    return rs * 0x2545F4914F6CDD1DULL;
}
static double rnd01(void) { return (rnd() >> 11) * (1.0 / 9007199254740992.0); }

static void zeta2(uint8_t *a) {
    for (int i = 0; i < N; i++) {
        uint32_t bit = 1u << i;
        for (uint32_t m = 0; m < L; m++) if (m & bit) a[m] ^= a[m ^ bit];
    }
}
static void zeta3(uint8_t *a) {
    for (int i = 0; i < N; i++) {
        uint32_t bit = 1u << i;
        for (uint32_t m = 0; m < L; m++) if (m & bit) {
            int t = a[m] + a[m ^ bit];
            a[m] = (uint8_t)(t >= 3 ? t - 3 : t);
        }
    }
}

/* ---------------- F_3 bit-sliced RREF engine ---------------- */

typedef struct {
    int k, C, W, rank, hitc;
    uint32_t *mons;
    uint64_t *miss, *RA, *RB, *pivmask, *ta, *tb;
    int *plist;
    uint8_t *c, *val;
    long inserts, rounds;
} Eng;

static Eng *eng[MAXK + 1];

static inline int getv(const uint64_t *a, const uint64_t *b, int p) {
    uint64_t m = 1ULL << (p & 63);
    int w = p >> 6;
    return (a[w] & m) ? 1 : (b[w] & m) ? 2 : 0;
}
static inline void add3(uint64_t *a, uint64_t *b, const uint64_t *c, const uint64_t *d, int W) {
    for (int i = 0; i < W; i++) {
        uint64_t x = a[i], y = b[i], u = c[i], v = d[i];
        a[i] = (x & ~(u | v)) | (u & ~(x | y)) | (y & v);
        b[i] = (y & ~(u | v)) | (v & ~(x | y)) | (x & u);
    }
}
/* dst -= f * src on the first W words */
static inline void submul(uint64_t *da, uint64_t *db, const uint64_t *sa, const uint64_t *sb, int f, int W) {
    if (f == 1) add3(da, db, sb, sa, W);
    else add3(da, db, sa, sb, W);
}
static int highest(const uint64_t *a, const uint64_t *b, int W) {
    for (int i = W - 1; i >= 0; --i) {
        uint64_t z = a[i] | b[i];
        if (z) return (i << 6) + 63 - __builtin_clzll(z);
    }
    return -1;
}

static Eng *eng_get(int k) {
    if (eng[k]) return eng[k];
    Eng *E = calloc(1, sizeof(Eng));
    E->k = k;
    int C = 0;
    for (int deg = 0; deg <= k; deg++)
        for (uint32_t s = 0; s < L; s++) if (popc(s) == deg) C++;
    E->C = C;
    E->W = (C + 63) >> 6;
    E->mons = malloc(C * sizeof(uint32_t));
    C = 0;
    for (int deg = 0; deg <= k; deg++)
        for (uint32_t s = 0; s < L; s++) if (popc(s) == deg) E->mons[C++] = s;
    int W = E->W;
    E->miss = calloc((size_t)N * W, 8);
    for (int j = 0; j < E->C; j++)
        for (int i = 0; i < N; i++) if (!((E->mons[j] >> i) & 1))
            E->miss[(size_t)i * W + (j >> 6)] |= 1ULL << (j & 63);
    E->RA = calloc((size_t)E->C * W, 8);
    E->RB = calloc((size_t)E->C * W, 8);
    E->pivmask = calloc(W, 8);
    E->ta = calloc(W, 8);
    E->tb = calloc(W, 8);
    E->plist = malloc(E->C * sizeof(int));
    E->c = calloc(E->C, 1);
    E->val = calloc(L, 1);
    eng[k] = E;
    return E;
}

static void eng_reset(Eng *E) {
    int W = E->W;
    for (int i = 0; i < E->rank; i++) {
        int p = E->plist[i];
        memset(E->RA + (size_t)p * W, 0, W * 8);
        memset(E->RB + (size_t)p * W, 0, W * 8);
    }
    memset(E->pivmask, 0, W * 8);
    E->rank = 0;
    E->hitc = 0;
}

static void row_of(const Eng *E, uint32_t x, uint64_t *a, uint64_t *b) {
    int W = E->W, C = E->C;
    for (int i = 0; i < W; i++) a[i] = ~0ULL, b[i] = 0;
    if (C & 63) a[W - 1] = (1ULL << (C & 63)) - 1;
    uint32_t m = (L - 1) ^ x;
    while (m) {
        const uint64_t *mk = E->miss + (size_t)__builtin_ctz(m) * W;
        for (int i = 0; i < W; i++) a[i] &= mk[i];
        m &= m - 1;
    }
}

/* Reduce (a,b) by the current pivots, in place. */
static void reduce(const Eng *E, uint64_t *a, uint64_t *b) {
    int W = E->W;
    for (int w = 0; w < W; w++) {
        uint64_t m = (a[w] | b[w]) & E->pivmask[w];
        while (m) {
            int p = (w << 6) + __builtin_ctzll(m);
            int f = getv(a, b, p);
            submul(a, b, E->RA + (size_t)p * W, E->RB + (size_t)p * W, f, w + 1);
            m &= m - 1;
        }
    }
}

/* 0: new pivot, 1: dependent, 2: constant pivot (origin row in span). */
static int insert(Eng *E, uint64_t *a, uint64_t *b) {
    int W = E->W;
    E->inserts++;
    reduce(E, a, b);
    int h = highest(a, b, W);
    if (h < 0) return 1;
    if (h == 0) { E->hitc = 1; return 2; }
    if (getv(a, b, h) == 2) for (int i = 0; i < W; i++) { uint64_t t = a[i]; a[i] = b[i]; b[i] = t; }
    int hw = (h >> 6) + 1;
    for (int i = 0; i < E->rank; i++) {
        int r = E->plist[i];
        if (r < h) continue;
        uint64_t *ra = E->RA + (size_t)r * W, *rb = E->RB + (size_t)r * W;
        int f = getv(ra, rb, h);
        if (f) submul(ra, rb, a, b, f, hw);
    }
    memcpy(E->RA + (size_t)h * W, a, hw * 8);
    memcpy(E->RB + (size_t)h * W, b, hw * 8);
    E->pivmask[h >> 6] |= 1ULL << (h & 63);
    E->plist[E->rank++] = h;
    return 0;
}

/* Particular separator: constant 1, free columns 0. Evaluate on the cube into E->val. */
static void extract_eval(Eng *E) {
    int W = E->W;
    memset(E->c, 0, E->C);
    E->c[0] = 1;
    for (int i = 0; i < E->rank; i++) {
        int p = E->plist[i];
        int b0 = getv(E->RA + (size_t)p * W, E->RB + (size_t)p * W, 0);
        E->c[p] = (uint8_t)(b0 ? 3 - b0 : 0);
    }
    memset(E->val, 0, L);
    for (int j = 0; j < E->C; j++) E->val[E->mons[j]] = E->c[j];
    zeta3(E->val);
}

/* Zero list: nonzero points of S in increasing weight. */
static uint32_t *zl;
static int nz;
static void build_zl(const uint8_t *tt) {
    if (!zl) zl = malloc(L * sizeof(uint32_t));
    nz = 0;
    for (int w = 1; w <= N; w++)
        for (uint32_t x = 1; x < L; x++) if (!tt[x] && popc(x) == w) zl[nz++] = x;
}

/* 1 iff o(S) <= k, where S is given by zl. On success E->val holds a verified separator. */
static int o_le(int k) {
    Eng *E = eng_get(k);
    eng_reset(E);
    if (nz == 0) { extract_eval(E); return 1; }
    if (k == 0) return 0;
    for (;;) {
        E->rounds++;
        extract_eval(E);
        int tried = 0, bad = 0;
        for (int i = 0; i < nz && tried < 64; i++) {
            uint32_t x = zl[i];
            if (!E->val[x]) continue;
            bad = 1;
            tried++;
            row_of(E, x, E->ta, E->tb);
            if (insert(E, E->ta, E->tb) == 2) return 0;
        }
        if (!bad) return 1;
    }
}

static int o3(const uint8_t *tt, int cap) {
    build_zl(tt);
    for (int k = 0; k <= cap && k <= MAXK; k++) if (o_le(k)) return k;
    return cap + 1;
}

/* After o_le(k) succeeded, complete the span with every zero so that reducing-shift
 * tests are exact: a is reducing iff its row is not in the span of all zero rows. */
static void complete_span(int k) {
    Eng *E = eng_get(k);
    for (int i = 0; i < nz; i++) {
        row_of(E, zl[i], E->ta, E->tb);
        if (insert(E, E->ta, E->tb) == 2) { fprintf(stderr, "complete_span: constant pivot?\n"); exit(2); }
    }
}
static int is_reducing(int k, uint32_t a) {
    Eng *E = eng_get(k);
    row_of(E, a, E->ta, E->tb);
    reduce(E, E->ta, E->tb);
    return highest(E->ta, E->tb, E->W) >= 0;
}


/* ---------------- F_2 engine: binary origin degree o2(T) ----------------
 * o2(T), 0 ∈ T: least d such that a binary g of degree <= d has g(0)=1 and g=0 on T\{0}.
 * A ternary P with P(0)=1 and o2(supp P) <= d gives q = 1+g of degree <= d with
 * Z(q)\{0} ⊆ zeros of P, hence o3(Z(q)) <= deg P. */
typedef struct {
    int k, C, W, rank, hitc;
    uint32_t *mons;
    uint64_t *miss, *R, *pivmask, *t;
    int *plist;
    uint8_t *c, *val;
} Eng2;
static Eng2 *eng2[MAXN + 1];
static Eng2 *eng2_get(int k) {
    if (eng2[k]) return eng2[k];
    Eng2 *E = calloc(1, sizeof(Eng2));
    E->k = k;
    int C = 0;
    for (uint32_t s = 0; s < L; s++) if (popc(s) <= k) C++;
    E->C = C; E->W = (C + 63) >> 6;
    E->mons = malloc(C * sizeof(uint32_t));
    C = 0;
    for (int deg = 0; deg <= k; deg++) for (uint32_t s = 0; s < L; s++) if (popc(s) == deg) E->mons[C++] = s;
    int W = E->W;
    E->miss = calloc((size_t)N * W, 8);
    for (int j = 0; j < E->C; j++) for (int i = 0; i < N; i++) if (!((E->mons[j] >> i) & 1))
        E->miss[(size_t)i * W + (j >> 6)] |= 1ULL << (j & 63);
    E->R = calloc((size_t)E->C * W, 8);
    E->pivmask = calloc(W, 8); E->t = calloc(W, 8);
    E->plist = malloc(E->C * sizeof(int));
    E->c = calloc(E->C, 1); E->val = calloc(L, 1);
    eng2[k] = E;
    return E;
}
static void eng2_reset(Eng2 *E) {
    for (int i = 0; i < E->rank; i++) memset(E->R + (size_t)E->plist[i] * E->W, 0, E->W * 8);
    memset(E->pivmask, 0, E->W * 8);
    E->rank = 0; E->hitc = 0;
}
static void row2_of(const Eng2 *E, uint32_t x, uint64_t *a) {
    int W = E->W, C = E->C;
    for (int i = 0; i < W; i++) a[i] = ~0ULL;
    if (C & 63) a[W - 1] = (1ULL << (C & 63)) - 1;
    uint32_t m = (L - 1) ^ x;
    while (m) {
        const uint64_t *mk = E->miss + (size_t)__builtin_ctz(m) * W;
        for (int i = 0; i < W; i++) a[i] &= mk[i];
        m &= m - 1;
    }
}
static int insert2(Eng2 *E, uint64_t *a) {
    int W = E->W;
    for (int w = 0; w < W; w++) {
        uint64_t m = a[w] & E->pivmask[w];
        while (m) {
            int p = (w << 6) + __builtin_ctzll(m);
            const uint64_t *r = E->R + (size_t)p * W;
            for (int i = 0; i <= w; i++) a[i] ^= r[i];
            m &= m - 1;
        }
    }
    int h = -1;
    for (int i = W - 1; i >= 0; i--) if (a[i]) { h = (i << 6) + 63 - __builtin_clzll(a[i]); break; }
    if (h < 0) return 1;
    if (h == 0) { E->hitc = 1; return 2; }
    int hw = (h >> 6) + 1;
    for (int i = 0; i < E->rank; i++) {
        int r = E->plist[i];
        if (r < h) continue;
        uint64_t *rr = E->R + (size_t)r * W;
        if ((rr[h >> 6] >> (h & 63)) & 1) for (int j = 0; j < hw; j++) rr[j] ^= a[j];
    }
    memcpy(E->R + (size_t)h * W, a, hw * 8);
    E->pivmask[h >> 6] |= 1ULL << (h & 63);
    E->plist[E->rank++] = h;
    return 0;
}
static void extract2(Eng2 *E) {
    memset(E->c, 0, E->C);
    E->c[0] = 1;
    for (int i = 0; i < E->rank; i++) { int p = E->plist[i]; E->c[p] = (uint8_t)(E->R[(size_t)p * E->W] & 1); }
    memset(E->val, 0, L);
    for (int j = 0; j < E->C; j++) E->val[E->mons[j]] = E->c[j];
    zeta2(E->val);
}
/* T given as list tl[0..nt) of nonzero points that g must vanish on */
static uint32_t *tl2; static int nt2;
static int o2_le(int k) {
    Eng2 *E = eng2_get(k);
    eng2_reset(E);
    if (nt2 == 0) { extract2(E); return 1; }
    if (k == 0) return 0;
    for (;;) {
        extract2(E);
        int tried = 0, bad = 0;
        for (int i = 0; i < nt2 && tried < 64; i++) {
            uint32_t x = tl2[i];
            if (!E->val[x]) continue;
            bad = 1; tried++;
            row2_of(E, x, E->t);
            if (insert2(E, E->t) == 2) return 0;
        }
        if (!bad) return 1;
    }
}
/* mark[x]=1 for points g must vanish on (x != 0). Returns o2, capped. */
static int o2_of(const uint8_t *mark, int cap) {
    if (!tl2) tl2 = malloc(L * sizeof(uint32_t));
    nt2 = 0;
    for (int w = 1; w <= N; w++) for (uint32_t x = 1; x < L; x++) if (mark[x] && popc(x) == w) tl2[nt2++] = x;
    for (int k = 0; k <= cap; k++) if (o2_le(k)) return k;
    return cap + 1;
}


static int o2_le_marks(const uint8_t *mark, int k) {
    if (!tl2) tl2 = malloc(L * sizeof(uint32_t));
    nt2 = 0;
    for (int w = 1; w <= N; w++) for (uint32_t x = 1; x < L; x++) if (mark[x] && popc(x) == w) tl2[nt2++] = x;
    return o2_le(k);
}

/* ---------------- polynomials ---------------- */

static void tt_of(const uint8_t *anf, uint8_t *tt) { memcpy(tt, anf, L); zeta2(tt); }
static int degree_of(const uint8_t *anf) {
    int d = 0;
    for (uint32_t m = 0; m < L; m++) if (anf[m] && popc(m) > d) d = popc(m);
    return d;
}
static int count_zeros(const uint8_t *tt) { int z = 0; for (uint32_t x = 0; x < L; x++) z += !tt[x]; return z; }

/* Derivative zero set as a truth table with zeros = Z(Q_a), Q_a(x) = q(x+a)+q(x)+q(a). */
static void deriv_tt(const uint8_t *tt, uint32_t a, uint8_t *out) {
    for (uint32_t x = 0; x < L; x++) out[x] = tt[x ^ a] ^ tt[x] ^ tt[a];
}
/* Complement set {Q=1} ∪ {0} as truth table with those as zeros. */
static void compl_tt(const uint8_t *dq, uint8_t *out) {
    for (uint32_t x = 0; x < L; x++) out[x] = (uint8_t)(1 - dq[x]);
    out[0] = 0;
}

static void print_anf(FILE *f, const uint8_t *anf) {
    int first = 1;
    for (int deg = 1; deg <= N; deg++)
        for (uint32_t m = 1; m < L; m++) if (anf[m] && popc(m) == deg) {
            fprintf(f, first ? "%x" : ",%x", m);
            first = 0;
        }
    if (first) fprintf(f, "-");
}

/* ---------------- self test ---------------- */

static int dense_o(const uint8_t *tt) {
    /* independent dense elimination over ints mod 3 */
    for (int k = 0; k <= N; k++) {
        int C = 0;
        uint32_t mons[1 << 10];
        for (uint32_t s = 0; s < L; s++) if (popc(s) <= k) mons[C++] = s;
        /* columns ordered by mask; constant column is mons[0]=0 */
        int rows = 0;
        static int Mx[1 << 10][1 << 10];
        for (uint32_t x = 1; x < L; x++) if (!tt[x]) {
            for (int j = 0; j < C; j++) Mx[rows][j] = ((mons[j] & x) == mons[j]);
            rows++;
        }
        /* origin row e_0 in span? solve: eliminate columns 1..C-1 then see whether a row is c*e_0 */
        int r = 0;
        for (int col = C - 1; col >= 1 && r < rows; col--) {
            int piv = -1;
            for (int i = r; i < rows; i++) if (Mx[i][col]) { piv = i; break; }
            if (piv < 0) continue;
            for (int j = 0; j < C; j++) { int t = Mx[r][j]; Mx[r][j] = Mx[piv][j]; Mx[piv][j] = t; }
            int inv = Mx[r][col]; /* 1 or 2, self-inverse */
            for (int j = 0; j < C; j++) Mx[r][j] = (Mx[r][j] * inv) % 3;
            for (int i = 0; i < rows; i++) if (i != r && Mx[i][col]) {
                int f = Mx[i][col];
                for (int j = 0; j < C; j++) Mx[i][j] = ((Mx[i][j] - f * Mx[r][j]) % 3 + 3) % 3;
            }
            r++;
        }
        int inspan = 0;
        for (int i = r; i < rows; i++) if (Mx[i][0]) inspan = 1;
        if (!inspan) return k;
    }
    return N + 1;
}

static int brute_o(const uint8_t *tt, int kmax) {
    /* enumerate every polynomial of degree <= k; returns kmax+1 if none up to kmax */
    for (int k = 0; k <= kmax; k++) {
        int C = 0;
        uint32_t mons[16];
        for (uint32_t s = 0; s < L; s++) if (popc(s) <= k) mons[C++] = s;
        long tot = 1;
        for (int j = 0; j < C; j++) tot *= 3;
        for (long code = 0; code < tot; code++) {
            int coef[16];
            long t = code;
            for (int j = 0; j < C; j++) { coef[j] = t % 3; t /= 3; }
            int ok = 1;
            for (uint32_t x = 0; x < L && ok; x++) {
                int v = 0;
                for (int j = 0; j < C; j++) if ((mons[j] & x) == mons[j]) v += coef[j];
                v %= 3;
                if (x == 0) ok = (v == 1);
                else if (!tt[x]) ok = (v == 0);
            }
            if (ok) return k;
        }
    }
    return kmax + 1;
}

static void reset_engines(void) {
    for (int k = 0; k <= MAXK; k++) if (eng[k]) {
        Eng *E = eng[k];
        free(E->mons); free(E->miss); free(E->RA); free(E->RB); free(E->pivmask);
        free(E->ta); free(E->tb); free(E->plist); free(E->c); free(E->val); free(E);
        eng[k] = NULL;
    }
    free(zl); zl = NULL;
    for (int k = 0; k <= MAXN; k++) if (eng2[k]) {
        Eng2 *E = eng2[k];
        free(E->mons); free(E->miss); free(E->R); free(E->pivmask); free(E->t); free(E->plist); free(E->c); free(E->val); free(E);
        eng2[k] = NULL;
    }
    free(tl2); tl2 = NULL;
}
static void set_n(int n) { reset_engines(); N = n; L = 1u << n; }

static int selftest(void) {
    int fails = 0, checks = 0;
    for (int n = 1; n <= 4; n++) {
        set_n(n);
        uint8_t tt[16];
        for (uint32_t code = 0; code < (1u << (L - 1)); code++) {
            tt[0] = 0;
            for (uint32_t x = 1; x < L; x++) tt[x] = (code >> (x - 1)) & 1;
            int kb = n <= 3 ? n : 2;
            int a = o3(tt, N), b = brute_o(tt, kb), c = dense_o(tt);
            checks++;
            if ((a <= kb ? a : kb + 1) != b || a != c) { fails++; if (fails < 5) printf("FAIL n=%d code=%u o3=%d brute=%d dense=%d\n", n, code, a, b, c); }
        }
    }
    for (int n = 5; n <= 9; n++) {
        set_n(n);
        uint8_t *tt = malloc(L);
        for (int t = 0; t < 300; t++) {
            double p = 0.2 + 0.7 * rnd01();
            tt[0] = 0;
            for (uint32_t x = 1; x < L; x++) tt[x] = rnd01() < p;
            int a = o3(tt, N), c = dense_o(tt);
            checks++;
            if (a != c) { fails++; if (fails < 5) printf("FAIL n=%d o3=%d dense=%d\n", n, a, c); }
        }
        free(tt);
    }
    printf("SELFTEST checks=%d fails=%d %s\n", checks, fails, fails ? "BAD" : "OK");
    return fails != 0;
}

/* ---------------- analysis of one q ---------------- */

typedef struct {
    int K, Z, R, suppP;
    int dmin, dmax, dmin_supp;        /* derivative origin degrees over R, over supp(P) */
    int cmin, cmax;                    /* complement origin degrees over R */
    int tri_count, tri_min_sum_c, tri_min_max_d, tri_min_sum_d;
    double alpha, alpha_supp;
    int sampled;
} Stats;

static int cap_for_deriv(int K) { int c = 2 * K + 2; return c > MAXK ? MAXK : c; }

static uint32_t *g_reps;
static int g_nreps;

static void analyse(const uint8_t *tt, Stats *st, int full, int maxshifts, int verbose) {
    memset(st, 0, sizeof(*st));
    st->Z = count_zeros(tt);
    int K = o3(tt, MAXK);
    st->K = K;
    if (K > MAXK) return;
    /* keep separator support before the engine is reused */
    Eng *E = eng_get(K);
    uint8_t *P = malloc(L);
    memcpy(P, E->val, L);
    complete_span(K);
    uint32_t *R = malloc(L * sizeof(uint32_t));
    int nr = 0;
    if (g_nreps) {
        for (int i = 0; i < g_nreps; i++) { uint32_t a = g_reps[i]; if (a && tt[a] && is_reducing(K, a)) R[nr++] = a; }
    } else {
        for (uint32_t a = 1; a < L; a++) if (tt[a] && is_reducing(K, a)) R[nr++] = a;
    }
    st->R = nr;
    for (uint32_t a = 1; a < L; a++) if (P[a]) st->suppP++;
    /* sample shifts if needed (supp(P) shifts always kept first) */
    uint32_t *S = malloc(L * sizeof(uint32_t));
    int ns = 0;
    for (int i = 0; i < nr; i++) if (P[R[i]]) S[ns++] = R[i];
    int nsupp = ns;
    for (int i = 0; i < nr; i++) if (!P[R[i]]) S[ns++] = R[i];
    if (maxshifts > 0 && ns > maxshifts) {
        for (int i = nsupp; i < ns; i++) { int j = i + (int)(rnd() % (uint64_t)(ns - i)); uint32_t t = S[i]; S[i] = S[j]; S[j] = t; }
        if (nsupp > maxshifts) {
            for (int i = 0; i < nsupp; i++) { int j = i + (int)(rnd() % (uint64_t)(nsupp - i)); uint32_t t = S[i]; S[i] = S[j]; S[j] = t; }
            nsupp = maxshifts;
        }
        ns = maxshifts;
        st->sampled = 1;
    }
    uint8_t *dq = malloc(L), *ct = malloc(L);
    int16_t *dval = malloc(L * sizeof(int16_t)), *cval = malloc(L * sizeof(int16_t));
    for (uint32_t x = 0; x < L; x++) dval[x] = cval[x] = -1;
    st->dmin = st->dmin_supp = st->cmin = 1 << 20;
    int cap = cap_for_deriv(K);
    for (int i = 0; i < ns; i++) {
        uint32_t a = S[i];
        deriv_tt(tt, a, dq);
        int od = o3(dq, cap);
        dval[a] = (int16_t)od;
        if (od < st->dmin) st->dmin = od;
        if (od > st->dmax) st->dmax = od;
        if (i < nsupp && od < st->dmin_supp) st->dmin_supp = od;
        if (full) {
            compl_tt(dq, ct);
            int oc = o3(ct, MAXK);
            cval[a] = (int16_t)oc;
            if (oc < st->cmin) st->cmin = oc;
            if (oc > st->cmax) st->cmax = oc;
        }
    }
    st->alpha = K ? (double)st->dmin / K : 0;
    st->alpha_supp = (K && nsupp) ? (double)st->dmin_supp / K : 0;
    if (full) {
        st->tri_min_sum_c = st->tri_min_max_d = st->tri_min_sum_d = 1 << 20;
        for (int i = 0; i < ns; i++) for (int j = i + 1; j < ns; j++) {
            uint32_t a = S[i], b = S[j], c = a ^ b;
            if (c <= b || dval[c] < 0) continue;
            st->tri_count++;
            int sc = cval[a] + cval[b] + cval[c];
            int sd = dval[a] + dval[b] + dval[c];
            int md = dval[a]; if (dval[b] > md) md = dval[b]; if (dval[c] > md) md = dval[c];
            if (sc < st->tri_min_sum_c) st->tri_min_sum_c = sc;
            if (sd < st->tri_min_sum_d) st->tri_min_sum_d = sd;
            if (md < st->tri_min_max_d) st->tri_min_max_d = md;
        }
    }
    if (verbose) {
        printf("q: N=%d K=%d |Z|=%d |R|=%d |supp P*|=%d shifts=%d%s\n", N, K, st->Z, st->R, st->suppP, ns, st->sampled ? " (sampled)" : "");
        printf("  deriv origin degree over R: min %d max %d ; over supp(P*): min %d ; 2K+1=%d\n",
               st->dmin, st->dmax, st->dmin_supp, 2 * K + 1);
        printf("  alpha(q)=min_R o(Z(Q_a))/K = %.4f ; alpha_supp = %.4f\n", st->alpha, st->alpha_supp);
        if (full) {
            printf("  complement o({Q_a=1}+0) over R: min %d max %d ; erased-face bound needs >= N-1-2K = %d\n",
                   st->cmin, st->cmax, N - 1 - 2 * K);
            printf("  triangles a,b,a+b in shifts: %d ; min sum compl %d ; min sum deriv %d ; min max deriv %d\n",
                   st->tri_count, st->tri_count ? st->tri_min_sum_c : -1,
                   st->tri_count ? st->tri_min_sum_d : -1, st->tri_count ? st->tri_min_max_d : -1);
        }
    }
    free(P); free(R); free(S); free(dq); free(ct); free(dval); free(cval);
}

/* ---------------- search ---------------- */

static uint32_t *monlist;
static int nmon;
static int *mon_by_deg_start, *mon_by_deg_cnt;

static void build_monlist(int d) {
    free(monlist);
    monlist = malloc(L * sizeof(uint32_t));
    free(mon_by_deg_start); free(mon_by_deg_cnt);
    mon_by_deg_start = calloc(d + 2, sizeof(int));
    mon_by_deg_cnt = calloc(d + 2, sizeof(int));
    nmon = 0;
    for (int deg = 1; deg <= d; deg++) {
        mon_by_deg_start[deg] = nmon;
        for (uint32_t m = 1; m < L; m++) if (popc(m) == deg) monlist[nmon++] = m;
        mon_by_deg_cnt[deg] = nmon - mon_by_deg_start[deg];
    }
}
static uint32_t random_mon(int d) {
    int deg = 1 + (int)(rnd() % (uint64_t)d);
    return monlist[mon_by_deg_start[deg] + (int)(rnd() % (uint64_t)mon_by_deg_cnt[deg])];
}

static void seed_poly(uint8_t *anf, int d, int kind) {
    memset(anf, 0, L);
    if (kind == 0) { /* random symmetric: sum of chosen e_j */
        int any = 0;
        for (int j = 1; j <= d; j++) if (j == d || (rnd() & 1)) {
            any = 1;
            for (uint32_t m = 1; m < L; m++) if (popc(m) == j) anf[m] ^= 1;
        }
        (void)any;
    } else if (kind == 1) { /* sparse random */
        int t = 3 + (int)(rnd() % 20);
        for (int i = 0; i < t; i++) anf[random_mon(d)] ^= 1;
        anf[monlist[mon_by_deg_start[d] + (int)(rnd() % (uint64_t)mon_by_deg_cnt[d])]] ^= 1;
    } else { /* dense random */
        for (int i = 0; i < nmon; i++) anf[monlist[i]] = rnd() & 1;
    }
}

static void search(int d, double secs, int mode) {
    build_monlist(d);
    uint8_t *anf = malloc(L), *cur = malloc(L), *best = malloc(L), *tt = malloc(L);
    double t0 = now();
    int bestK = 1 << 20, bestZ = 1 << 30;
    double bestA = -1;
    long evals = 0;
    int restart = 0;
    while (now() - t0 < secs) {
        seed_poly(cur, d, restart % 3);
        restart++;
        if (degree_of(cur) != d) continue;
        tt_of(cur, tt);
        int curK = o3(tt, MAXK), curZ = count_zeros(tt);
        double curA = 0;
        Stats st;
        if (mode == 1) { analyse(tt, &st, 0, 4096, 0); curA = st.alpha; }
        double T = 2.0;
        int stall = 0;
        while (now() - t0 < secs && stall < 4000) {
            memcpy(anf, cur, L);
            int nf = 1 + (int)(rnd() % 2);
            for (int f = 0; f < nf; f++) anf[random_mon(d)] ^= 1;
            if (degree_of(anf) != d) continue;
            tt_of(anf, tt);
            evals++;
            int acc = 0, K, Z = count_zeros(tt);
            double A = 0;
            if (mode == 0) {
                /* minimise (K, |Z|) */
                build_zl(tt);
                if (!o_le(curK)) { stall++; continue; }
                K = (curK > 0 && o_le(curK - 1)) ? o3(tt, curK - 1) : curK;
                if (K < curK) acc = 1;
                else if (Z <= curZ || rnd01() < exp(-(Z - curZ) / (T * 0.02 * curZ + 1e-9))) acc = 1;
            } else {
                /* maximise alpha(q) */
                analyse(tt, &st, 0, 4096, 0);
                K = st.K; A = st.alpha;
                if (A >= curA || rnd01() < exp((A - curA) / (0.05 * T))) acc = 1;
            }
            if (acc) {
                int improved = (mode == 0) ? (K < curK || Z < curZ) : (A > curA);
                memcpy(cur, anf, L); curK = K; curZ = Z; curA = A;
                stall = improved ? 0 : stall + 1;
            } else stall++;
            T *= 0.9995;
            int better = (mode == 0) ? (curK < bestK || (curK == bestK && curZ < bestZ)) : (curA > bestA);
            if (better) {
                bestK = curK; bestZ = curZ; bestA = curA;
                memcpy(best, cur, L);
                printf("BEST\tN=%d\td=%d\tK=%d\tZ=%d\talpha=%.4f\tt=%.1f\tevals=%ld\tanf=", N, d, bestK, bestZ, bestA, now() - t0, evals);
                print_anf(stdout, best);
                printf("\n");
                fflush(stdout);
            }
        }
    }
    printf("DONE\tN=%d\td=%d\tK=%d\tZ=%d\talpha=%.4f\tevals=%ld\trestarts=%d\tanf=", N, d, bestK, bestZ, bestA, evals, restart);
    print_anf(stdout, best);
    printf("\n");
    free(anf); free(cur); free(best); free(tt);
}


/* ---------------- ternary-side search ---------------- */

static void p_eval(const uint8_t *pc, uint8_t *pv, uint8_t *mark) {
    memcpy(pv, pc, L);
    zeta3(pv);
    for (uint32_t x = 0; x < L; x++) mark[x] = (x != 0) && pv[x];
}

/* After o2_le(D) succeeded the engine holds g; build q = 1+g as a truth table and its ANF. */
static void q_from_g(int D, uint8_t *tt, uint8_t *anf) {
    Eng2 *E = eng2_get(D);
    for (uint32_t x = 0; x < L; x++) tt[x] = (uint8_t)(1 ^ E->val[x]);
    memcpy(anf, tt, L);
    zeta2(anf); /* Möbius = zeta over F2 */
}

static void report_q(const char *tag, int k, int D, const uint8_t *pc) {
    uint8_t *tt = malloc(L), *anf = malloc(L), *pv = malloc(L), *mark = malloc(L);
    p_eval(pc, pv, mark);
    int D2 = o2_of(mark, N);
    if (D2 != D) { fprintf(stderr, "report_q: D mismatch %d %d\n", D, D2); exit(3); }
    q_from_g(D, tt, anf);
    int K = o3(tt, k);
    int degq = degree_of(anf);
    int sp = 0;
    for (uint32_t x = 1; x < L; x++) sp += mark[x];
    printf("%s\tN=%d\tk=%d\tD=%d\tdeg(q)=%d\to3(Z(q))=%d\t|supp P|=%d\t|Z(q)|=%d\tP=", tag, N, k, D, degq, K,
           sp, count_zeros(tt));
    int first = 1;
    for (uint32_t m = 0; m < L; m++) if (pc[m]) { printf(first ? "%x:%d" : ",%x:%d", m, pc[m]); first = 0; }
    printf("\n");
    fflush(stdout);
    const char *dir = getenv("O3_WITDIR");
    if (dir) {
        char path[512];
        snprintf(path, sizeof(path), "%s/q_N%d_k%d_D%d.txt", dir, N, k, D);
        FILE *f = fopen(path, "w");
        if (f) { fprintf(f, "%d %d ", N, degq); print_anf(f, anf); fprintf(f, "\n"); fclose(f); }
    }
    free(tt); free(anf); free(pv); free(mark);
}

static void p1_census(void) {
    uint8_t *pc = calloc(L, 1), *pv = malloc(L), *mark = malloc(L);
    int best = 1 << 20, bn0 = 0, bn1 = 0;
    for (int n0 = 0; n0 <= N; n0++) for (int n1 = 0; n0 + n1 <= N; n1++) {
        memset(pc, 0, L);
        pc[0] = 1;
        for (int i = n0; i < N; i++) pc[1u << i] = (i < n0 + n1) ? 1 : 2;
        p_eval(pc, pv, mark);
        int D = o2_of(mark, best);
        printf("P1\tN=%d\tn0=%d\tn1=%d\tn2=%d\tD=%s%d\n", N, n0, n1, N - n0 - n1, D > best ? ">" : "", D > best ? best : D);
        if (D < best) { best = D; bn0 = n0; bn1 = n1; }
    }
    memset(pc, 0, L);
    pc[0] = 1;
    for (int i = bn0; i < N; i++) pc[1u << i] = (i < bn0 + bn1) ? 1 : 2;
    printf("P1MIN\tN=%d\tD=%d\tn0=%d\tn1=%d\tn2=%d\n", N, best, bn0, bn1, N - bn0 - bn1);
    report_q("P1WIT", 1, best, pc);
    free(pc); free(pv); free(mark);
}

static void psearch(int k, double secs) {
    uint32_t *ml = malloc(L * sizeof(uint32_t));
    int nm = 0;
    for (int deg = 1; deg <= k; deg++) for (uint32_t m = 1; m < L; m++) if (popc(m) == deg) ml[nm++] = m;
    uint8_t *pc = calloc(L, 1), *cur = calloc(L, 1), *best = calloc(L, 1), *pv = malloc(L), *mark = malloc(L);
    double t0 = now();
    int bestD = 1 << 20, bestS = 1 << 30;
    long evals = 0;
    int restart = 0;
    while (now() - t0 < secs) {
        memset(cur, 0, L);
        cur[0] = 1;
        int kind = restart++ % 3;
        if (kind == 0) { /* symmetric in weight: random coefficient per degree */
            for (int deg = 1; deg <= k; deg++) { int v = (int)(rnd() % 3); for (uint32_t m = 1; m < L; m++) if (popc(m) == deg) cur[m] = (uint8_t)v; }
        } else if (kind == 1) { /* two-block symmetric */
            int cut = 1 + (int)(rnd() % (uint64_t)(N - 1));
            uint32_t lo = (1u << cut) - 1;
            int v[MAXK + 1][MAXK + 1];
            for (int i = 0; i <= k; i++) for (int j = 0; i + j <= k; j++) v[i][j] = (int)(rnd() % 3);
            for (uint32_t m = 1; m < L; m++) if (popc(m) <= k) cur[m] = (uint8_t)v[popc(m & lo)][popc(m & ~lo)];
        } else {
            int t = 2 + (int)(rnd() % 30);
            for (int i = 0; i < t; i++) cur[ml[rnd() % (uint64_t)nm]] = (uint8_t)(1 + rnd() % 2);
        }
        p_eval(cur, pv, mark);
        int curD = o2_of(mark, N), curS = 0;
        for (uint32_t x = 1; x < L; x++) curS += mark[x];
        double T = 1.0;
        int stall = 0;
        while (now() - t0 < secs && stall < 3000) {
            memcpy(pc, cur, L);
            int nf = 1 + (int)(rnd() % 3);
            for (int f = 0; f < nf; f++) { uint32_t m = ml[rnd() % (uint64_t)nm]; pc[m] = (uint8_t)((pc[m] + 1 + rnd() % 2) % 3); }
            p_eval(pc, pv, mark);
            evals++;
            int S = 0;
            for (uint32_t x = 1; x < L; x++) S += mark[x];
            /* accept iff D does not increase; prefer smaller support */
            if (!o2_le_marks(mark, curD)) { stall++; continue; }
            int D = (curD > 0 && o2_le_marks(mark, curD - 1)) ? o2_of(mark, curD - 1) : curD;
            int acc = (D < curD) || S <= curS || rnd01() < exp(-(double)(S - curS) / (T * 0.01 * curS + 1e-9));
            if (acc) {
                stall = (D < curD || S < curS) ? 0 : stall + 1;
                memcpy(cur, pc, L); curD = D; curS = S;
            } else stall++;
            T *= 0.9995;
            if (curD < bestD || (curD == bestD && curS < bestS)) {
                int newD = curD < bestD;
                bestD = curD; bestS = curS;
                memcpy(best, cur, L);
                printf("BEST\tN=%d\tk=%d\tD=%d\t|suppP|=%d\tt=%.1f\tevals=%ld\n", N, k, bestD, bestS, now() - t0, evals);
                if (newD) report_q("WIT", k, bestD, best);
                fflush(stdout);
            }
        }
    }
    printf("DONE\tN=%d\tk=%d\tD=%d\t|suppP|=%d\tevals=%ld\trestarts=%d\n", N, k, bestD, bestS, evals, restart);
    report_q("FINAL", k, bestD, best);
    free(ml); free(pc); free(cur); free(best); free(pv); free(mark);
}

static void parse_anf(const char *s, uint8_t *anf) {
    memset(anf, 0, L);
    char *buf = strdup(s), *tok = strtok(buf, ",");
    while (tok) {
        if (strcmp(tok, "-")) {
            uint32_t m = (uint32_t)strtoul(tok, NULL, 16);
            if (m >= L) { fprintf(stderr, "monomial %s out of range\n", tok); exit(1); }
            anf[m] ^= 1;
        }
        tok = strtok(NULL, ",");
    }
    free(buf);
}

int main(int argc, char **argv) {
    if (argc < 2) { fprintf(stderr, "usage: see header\n"); return 1; }
    if (!strcmp(argv[1], "self")) return selftest();
    if (!strcmp(argv[1], "eval") && argc >= 5) {
        set_n(atoi(argv[2]));
        uint8_t *anf = malloc(L), *tt = malloc(L);
        parse_anf(argv[4], anf);
        tt_of(anf, tt);
        if (tt[0]) { fprintf(stderr, "q(0) != 0\n"); return 1; }
        int full = 0;
        for (int i = 5; i < argc; i++) {
            if (!strcmp(argv[i], "--full")) full = 1;
            if (!strcmp(argv[i], "--blocks") && i + 1 < argc) {
                /* one shift per weight vector: a = first w_j bits of each block */
                int bs[MAXN], nb = 0;
                char *buf = strdup(argv[i + 1]);
                for (char *t = strtok(buf, ","); t; t = strtok(NULL, ",")) bs[nb++] = atoi(t);
                int tot = 1;
                for (int j = 0; j < nb; j++) tot *= bs[j] + 1;
                g_reps = malloc(tot * sizeof(uint32_t));
                g_nreps = 0;
                for (int code = 0; code < tot; code++) {
                    int c = code, off = 0;
                    uint32_t a = 0;
                    for (int j = 0; j < nb; j++) { int w = c % (bs[j] + 1); c /= bs[j] + 1; a |= ((1u << w) - 1) << off; off += bs[j]; }
                    g_reps[g_nreps++] = a;
                }
                printf("shift representatives: %d weight vectors (exact only if q is invariant under the block permutations)\n", g_nreps);
            }
        }
        Stats st;
        printf("deg(q)=%d\n", degree_of(anf));
        analyse(tt, &st, full, full ? 0 : 0, 1);
        return 0;
    }
    if (!strcmp(argv[1], "deriv") && argc >= 5) {
        /* o3 deriv N MONOMIALS a1,a2,...  : origin degree of Z(q) and of Z(Q_a) for listed shifts */
        set_n(atoi(argv[2]));
        uint8_t *anf = malloc(L), *tt = malloc(L), *dq = malloc(L), *ct = malloc(L);
        parse_anf(argv[3], anf);
        tt_of(anf, tt);
        printf("K=%d\n", o3(tt, MAXK));
        char *buf = strdup(argv[4]);
        for (char *tok = strtok(buf, ","); tok; tok = strtok(NULL, ",")) {
            uint32_t a = (uint32_t)strtoul(tok, NULL, 16);
            deriv_tt(tt, a, dq);
            compl_tt(dq, ct);
            int od = o3(dq, MAXK), oc = o3(ct, MAXK);
            printf("a=%x q(a)=%d o(Z(Q_a))=%d o({Q_a=1}+0)=%d\n", a, tt[a], od, oc);
        }
        return 0;
    }
    if (!strcmp(argv[1], "p1") && argc >= 3) { set_n(atoi(argv[2])); p1_census(); return 0; }
    if (!strcmp(argv[1], "psearch") && argc >= 6) {
        set_n(atoi(argv[2]));
        rs ^= (uint64_t)atoll(argv[5]) * 0x9E3779B97F4A7C15ULL;
        for (int i = 0; i < 10; i++) rnd();
        psearch(atoi(argv[3]), atof(argv[4]));
        return 0;
    }
    if (!strcmp(argv[1], "search") && argc >= 6) {
        set_n(atoi(argv[2]));
        int d = atoi(argv[3]);
        rs ^= (uint64_t)atoll(argv[5]) * 0x9E3779B97F4A7C15ULL;
        for (int i = 0; i < 10; i++) rnd();
        int mode = (argc > 6 && !strcmp(argv[6], "alpha")) ? 1 : 0;
        search(d, atof(argv[4]), mode);
        return 0;
    }
    fprintf(stderr, "bad arguments\n");
    return 1;
}
