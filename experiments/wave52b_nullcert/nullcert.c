/* Exact F_3 null-certificate checker for binary zero sets.
 *
 * Z subset {0,1}^N containing 0 admits an F_3 null certificate through
 * degree k iff there is mu : Z -> F_3 with mu(0) != 0 and
 *     sum_{x in Z} mu(x) x^T  ==  0  (mod 3)    for every monomial |T| <= k.
 * Equivalently the origin evaluation row lies in the F_3-span of the
 * evaluation rows of Z \ {0} on monomials of degree <= k, iff the ternary
 * origin degree o3(Z) is strictly greater than k.
 *
 * Arithmetic is exact mod 3, bit-sliced (plane 0 = value 1, plane 1 = value 2).
 * A claimed certificate is re-checked by an independent zeta transform on
 * the full cube.
 *
 * Build:
 *   gcc -O3 -march=native -o nullcert nullcert.c
 * Modes:
 *   nullcert self
 *   nullcert check N k ANF          ANF = comma-separated hex monomial masks
 *   nullcert o3 N ANF
 *   nullcert cert N k ANF           print mu on Z if a certificate exists
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <time.h>

enum { MAXN = 22, MAXC = 130000 };

static int N;
static uint32_t L;

static int popc(uint32_t x) { return __builtin_popcount(x); }

static void die(const char *m) { fprintf(stderr, "%s\n", m); exit(1); }

/* ---------------- F_3 bit-sliced rows ---------------- */

static inline int getv(const uint64_t *a, const uint64_t *b, int p) {
    uint64_t m = 1ULL << (p & 63);
    int w = p >> 6;
    return (a[w] & m) ? 1 : (b[w] & m) ? 2 : 0;
}
static void setv(uint64_t *a, uint64_t *b, int p, int v) {
    uint64_t m = 1ULL << (p & 63);
    int w = p >> 6;
    a[w] &= ~m; b[w] &= ~m;
    if (v == 1) a[w] |= m;
    else if (v == 2) b[w] |= m;
}
static void add3(uint64_t *a, uint64_t *b, const uint64_t *c, const uint64_t *d, int W) {
    for (int i = 0; i < W; i++) {
        uint64_t x = a[i], y = b[i], u = c[i], v = d[i];
        a[i] = (x & ~(u | v)) | (u & ~(x | y)) | (y & v);
        b[i] = (y & ~(u | v)) | (v & ~(x | y)) | (x & u);
    }
}
/* dst -= f * src */
static void submul(uint64_t *da, uint64_t *db, const uint64_t *sa, const uint64_t *sb, int f, int W) {
    if (f == 1) add3(da, db, sb, sa, W);
    else if (f == 2) add3(da, db, sa, sb, W);
}
static int highest(const uint64_t *a, const uint64_t *b, int W) {
    for (int i = W - 1; i >= 0; --i) {
        uint64_t z = a[i] | b[i];
        if (z) return (i << 6) + 63 - __builtin_clzll(z);
    }
    return -1;
}

typedef struct {
    int k, C, W, rank, hit;
    uint32_t *mons;
    uint64_t *miss, *RA, *RB, *pivmask, *ta, *tb;
    int *plist;
} Eng;

static int binom_small(int n, int r) {
    if (r < 0 || r > n) return 0;
    long v = 1;
    for (int i = 1; i <= r; i++) v = v * (n - r + i) / i;
    return (int)v;
}

static Eng *eng_new(int k) {
    Eng *E = calloc(1, sizeof(Eng));
    E->k = k;
    int C = 0;
    for (int d = 0; d <= k; d++) C += binom_small(N, d);
    if (C > MAXC) die("too many monomials");
    E->C = C;
    E->W = (C + 63) >> 6;
    E->mons = malloc((size_t)C * sizeof(uint32_t));
    C = 0;
    for (int d = 0; d <= k; d++)
        for (uint32_t s = 0; s < L; s++)
            if (popc(s) == d) E->mons[C++] = s;
    int W = E->W;
    E->miss = calloc((size_t)N * W, 8);
    for (int j = 0; j < E->C; j++)
        for (int i = 0; i < N; i++)
            if (!((E->mons[j] >> i) & 1))
                E->miss[(size_t)i * W + (j >> 6)] |= 1ULL << (j & 63);
    E->RA = calloc((size_t)E->C * W, 8);
    E->RB = calloc((size_t)E->C * W, 8);
    E->pivmask = calloc(W, 8);
    E->ta = calloc(W, 8);
    E->tb = calloc(W, 8);
    E->plist = malloc((size_t)E->C * sizeof(int));
    return E;
}
static void eng_free(Eng *E) {
    free(E->mons); free(E->miss); free(E->RA); free(E->RB);
    free(E->pivmask); free(E->ta); free(E->tb); free(E->plist); free(E);
}

static void row_of(const Eng *E, uint32_t x, uint64_t *a, uint64_t *b) {
    int W = E->W, C = E->C;
    for (int i = 0; i < W; i++) { a[i] = ~0ULL; b[i] = 0; }
    if (C & 63) a[W - 1] = (1ULL << (C & 63)) - 1;
    uint32_t m = (L - 1) ^ x;
    while (m) {
        const uint64_t *mk = E->miss + (size_t)__builtin_ctz(m) * W;
        for (int i = 0; i < W; i++) a[i] &= mk[i];
        m &= m - 1;
    }
}
static void reduce_row(const Eng *E, uint64_t *a, uint64_t *b) {
    int W = E->W;
    for (int w = 0; w < W; w++) {
        uint64_t m = (a[w] | b[w]) & E->pivmask[w];
        while (m) {
            int p = (w << 6) + __builtin_ctzll(m);
            int f = getv(a, b, p);
            submul(a, b, E->RA + (size_t)p * W, E->RB + (size_t)p * W, f, W);
            m &= m - 1;
        }
    }
}
/* Insert a row of a nonzero zero. Returns 1 if the origin row is now in the span. */
static int insert_zero(Eng *E, uint32_t x) {
    int W = E->W;
    row_of(E, x, E->ta, E->tb);
    reduce_row(E, E->ta, E->tb);
    int h = highest(E->ta, E->tb, W);
    if (h < 0) return E->hit;
    if (h == 0) { E->hit = 1; return 1; }
    if (getv(E->ta, E->tb, h) == 2)
        for (int i = 0; i < W; i++) { uint64_t t = E->ta[i]; E->ta[i] = E->tb[i]; E->tb[i] = t; }
    for (int i = 0; i < E->rank; i++) {
        int r = E->plist[i];
        if (r < h) continue;
        uint64_t *ra = E->RA + (size_t)r * W, *rb = E->RB + (size_t)r * W;
        int f = getv(ra, rb, h);
        if (f) submul(ra, rb, E->ta, E->tb, f, W);
    }
    memcpy(E->RA + (size_t)h * W, E->ta, (size_t)W * 8);
    memcpy(E->RB + (size_t)h * W, E->tb, (size_t)W * 8);
    E->pivmask[h >> 6] |= 1ULL << (h & 63);
    E->plist[E->rank++] = h;
    /* Full row rank: every functional, including the origin row, is in the span. */
    if (E->rank == E->C) { E->hit = 1; return 1; }
    return 0;
}

/* After the nonzero zeros are inserted, test the origin row (constant 1, rest 0). */
static int origin_in_span(Eng *E) {
    if (E->hit) return 1;
    int W = E->W;
    memset(E->ta, 0, (size_t)W * 8);
    memset(E->tb, 0, (size_t)W * 8);
    setv(E->ta, E->tb, 0, 1);
    reduce_row(E, E->ta, E->tb);
    return highest(E->ta, E->tb, W) < 0;
}

/* ---------------- ANF / truth table ---------------- */

static void parse_anf(const char *s, uint8_t *anf) {
    memset(anf, 0, L);
    char *buf = strdup(s), *tok = strtok(buf, ",");
    while (tok) {
        if (strcmp(tok, "-") && strcmp(tok, "")) {
            uint32_t m = (uint32_t)strtoul(tok, NULL, 16);
            if (m >= L) die("monomial out of range");
            anf[m] ^= 1;
        }
        tok = strtok(NULL, ",");
    }
    free(buf);
}
static void tt_of(const uint8_t *anf, uint8_t *tt) {
    memcpy(tt, anf, L);
    for (int i = 0; i < N; i++) {
        uint32_t bit = 1u << i;
        for (uint32_t m = 0; m < L; m++) if (m & bit) tt[m] ^= tt[m ^ bit];
    }
}

/* 1 if a null certificate through degree k exists. */
static int has_cert(const uint8_t *tt, int k) {
    if (tt[0]) die("h(0) != 0");
    Eng *E = eng_new(k);
    int hit = 0;
    for (uint32_t x = 1; x < L; x++) if (!tt[x]) {
        if (insert_zero(E, x)) { hit = 1; break; }
    }
    if (!hit) hit = origin_in_span(E);
    eng_free(E);
    return hit;
}

static int origin_degree(const uint8_t *tt, int kmax) {
    for (int k = 0; k <= kmax; k++) if (!has_cert(tt, k)) return k;
    return kmax + 1;
}

/* Extract mu by dense elimination: columns = points of Z, rows = monomials.
 * Solve M mu = 0 with mu(0) = 1. Returns length |Z| or -1. Caller frees *pts, *mu. */
static int extract_cert(const uint8_t *tt, int k, uint32_t **pts_out, uint8_t **mu_out) {
    int Z = 0;
    for (uint32_t x = 0; x < L; x++) if (!tt[x]) Z++;
    uint32_t *pts = malloc((size_t)Z * sizeof(uint32_t));
    int n = 0;
    pts[n++] = 0;
    for (uint32_t x = 1; x < L; x++) if (!tt[x]) pts[n++] = x;
    int C = 0;
    for (int d = 0; d <= k; d++) C += binom_small(N, d);
    uint32_t *mons = malloc((size_t)C * sizeof(uint32_t));
    C = 0;
    for (int d = 0; d <= k; d++)
        for (uint32_t s = 0; s < L; s++) if (popc(s) == d) mons[C++] = s;

    /* Augmented matrix A[C][Z+?]: we solve sum_{j>=1} mu_j row(pts[j]) = -row(0), mu_0 = 1.
     * Work with unknowns mu_1..mu_{Z-1} and rhs. */
    int U = Z - 1;
    int cols = U + 1;
    uint8_t *A = calloc((size_t)C * cols, 1);
    if (!A) die("oom");
    for (int r = 0; r < C; r++) {
        uint32_t m = mons[r];
        /* origin row contribution moved to rhs: row(0) is 1 only for the constant monomial */
        int rhs = (m == 0) ? 1 : 0; /* want sum_{j>=1} mu_j * pts[j]^m  ==  -mu_0 * 0^m, mu_0=1
                                       0^m is 1 only for m=0, so rhs = -1 = 2 for constant, else 0.
                                       We store the equation sum mu_j row_j + ... wait. */
        (void)rhs;
        for (int j = 0; j < U; j++) {
            uint32_t x = pts[j + 1];
            A[(size_t)r * cols + j] = ((x & m) == m) ? 1 : 0;
        }
        /* sum_{x in Z} mu(x) x^m = 0, mu(0)=1:
         * sum_{j>=1} mu_j * pts[j]^m = - (m==0) = 2 if m==0 else 0. */
        A[(size_t)r * cols + U] = (m == 0) ? 2 : 0;
    }
    /* RREF over F_3 */
    int rank = 0;
    int *pivcol = malloc((size_t)C * sizeof(int));
    for (int c = 0; c < U; c++) {
        int piv = -1;
        for (int r = rank; r < C; r++) if (A[(size_t)r * cols + c]) { piv = r; break; }
        if (piv < 0) continue;
        if (piv != rank) {
            for (int j = 0; j < cols; j++) {
                uint8_t t = A[(size_t)rank * cols + j];
                A[(size_t)rank * cols + j] = A[(size_t)piv * cols + j];
                A[(size_t)piv * cols + j] = t;
            }
        }
        int inv = A[(size_t)rank * cols + c]; /* 1 or 2, both self-inverse */
        if (inv == 2) for (int j = 0; j < cols; j++)
            A[(size_t)rank * cols + j] = (uint8_t)((2 * A[(size_t)rank * cols + j]) % 3);
        for (int r = 0; r < C; r++) if (r != rank && A[(size_t)r * cols + c]) {
            int f = A[(size_t)r * cols + c];
            for (int j = 0; j < cols; j++) {
                int v = A[(size_t)r * cols + j] - f * A[(size_t)rank * cols + j];
                v %= 3; if (v < 0) v += 3;
                A[(size_t)r * cols + j] = (uint8_t)v;
            }
        }
        pivcol[rank++] = c;
    }
    for (int r = rank; r < C; r++) if (A[(size_t)r * cols + U]) {
        free(A); free(pivcol); free(mons); free(pts);
        return -1;
    }
    uint8_t *mu = calloc((size_t)Z, 1);
    mu[0] = 1;
    for (int i = 0; i < rank; i++) mu[pivcol[i] + 1] = A[(size_t)i * cols + U];
    free(A); free(pivcol); free(mons);
    *pts_out = pts; *mu_out = mu;
    return Z;
}

/* Independent check: mu supported on Z, mu(0) != 0, all degree-<=k moments vanish. */
static int verify_cert(const uint8_t *tt, int k, const uint32_t *pts, const uint8_t *mu, int Z) {
    uint8_t *v = calloc(L, 1);
    int seen0 = 0;
    for (int i = 0; i < Z; i++) {
        uint32_t x = pts[i];
        if (x >= L || tt[x]) { free(v); return 0; }
        if (mu[i] > 2) { free(v); return 0; }
        v[x] = (uint8_t)((v[x] + mu[i]) % 3);
        if (x == 0) seen0 = 1;
    }
    if (!seen0 || v[0] == 0) { free(v); return 0; }
    /* superset zeta over F_3: after this, v[m] = sum_{x >= m} mu(x) */
    for (int i = 0; i < N; i++) {
        uint32_t bit = 1u << i;
        for (uint32_t m = 0; m < L; m++) if (!(m & bit)) {
            int t = v[m] + v[m | bit];
            v[m] = (uint8_t)(t >= 3 ? t - 3 : t);
        }
    }
    int ok = 1;
    for (uint32_t m = 0; m < L; m++) if (popc(m) <= k && v[m] != 0) ok = 0;
    free(v);
    return ok;
}

static void set_n(int n) {
    if (n < 1 || n > MAXN) die("N out of range");
    N = n; L = 1u << N;
}

/* ---------------- self test ---------------- */

static uint64_t rs = 0x9E3779B97F4A7C15ULL;
static uint64_t rnd(void) {
    rs ^= rs >> 12; rs ^= rs << 25; rs ^= rs >> 27;
    return rs * 0x2545F4914F6CDD1DULL;
}

static int selftest(void) {
    int fails = 0, checks = 0;
    /* Z = {0}: constant separator, no certificate at k = 0. */
    for (int n = 1; n <= 6; n++) {
        set_n(n);
        uint8_t *tt = malloc(L);
        memset(tt, 1, L); tt[0] = 0;
        checks++;
        if (has_cert(tt, 0)) { fprintf(stderr, "fail singleton n=%d\n", n); fails++; }
        free(tt);
    }
    /* Full cube: o3 = N. Certificate exists for k < N, not for k = N. */
    for (int n = 1; n <= 6; n++) {
        set_n(n);
        uint8_t *tt = calloc(L, 1);
        int od = origin_degree(tt, n);
        checks++;
        if (od != n) { fprintf(stderr, "fail full cube n=%d o3=%d\n", n, od); fails++; }
        uint32_t *pts; uint8_t *mu;
        int Z = extract_cert(tt, n - 1, &pts, &mu);
        checks++;
        if (Z < 0 || !verify_cert(tt, n - 1, pts, mu, Z)) {
            fprintf(stderr, "fail full cube cert n=%d\n", n); fails++;
        }
        /* negative control: tamper mu(0) */
        if (Z > 0) {
            mu[0] = 0;
            checks++;
            if (verify_cert(tt, n - 1, pts, mu, Z)) {
                fprintf(stderr, "fail tamper accepted n=%d\n", n); fails++;
            }
            free(pts); free(mu);
        }
        free(tt);
    }
    /* Coordinate hyperplane x_0 = 0: o3 = N-1. */
    for (int n = 2; n <= 7; n++) {
        set_n(n);
        uint8_t *tt = malloc(L);
        for (uint32_t x = 0; x < L; x++) tt[x] = (x & 1) ? 1 : 0;
        int od = origin_degree(tt, n);
        checks++;
        if (od != n - 1) { fprintf(stderr, "fail hyperplane n=%d o3=%d\n", n, od); fails++; }
        free(tt);
    }
    /* Random sets containing 0, N <= 5: decision matches exhaustive origin degree
     * via the same engine's complementary separator search on the full cube is
     * circular, so compare k-certificate against a direct dense re-solve. */
    for (int n = 1; n <= 5; n++) {
        set_n(n);
        for (int trial = 0; trial < 40; trial++) {
            uint8_t *tt = malloc(L);
            tt[0] = 0;
            for (uint32_t x = 1; x < L; x++) tt[x] = (uint8_t)(rnd() & 1);
            for (int k = 0; k <= n; k++) {
                int bit = has_cert(tt, k);
                uint32_t *pts = NULL; uint8_t *mu = NULL;
                int Z = extract_cert(tt, k, &pts, &mu);
                int dense = (Z >= 0);
                checks++;
                if (bit != dense) {
                    fprintf(stderr, "fail dense mismatch n=%d k=%d bit=%d dense=%d\n", n, k, bit, dense);
                    fails++;
                }
                if (dense) {
                    checks++;
                    if (!verify_cert(tt, k, pts, mu, Z)) {
                        fprintf(stderr, "fail extracted cert n=%d k=%d\n", n, k); fails++;
                    }
                    free(pts); free(mu);
                }
            }
            free(tt);
        }
    }
    /* Known pair zero set is a negative control only after the caller supplies it.
     * Here: the even-weight cube in 4 bits has o3 = 2. */
    {
        set_n(4);
        uint8_t *tt = malloc(L);
        for (uint32_t x = 0; x < L; x++) tt[x] = (popc(x) & 1) ? 1 : 0;
        int od = origin_degree(tt, 4);
        checks++;
        if (od != 2) { fprintf(stderr, "fail even cube o3=%d\n", od); fails++; }
        free(tt);
    }
    printf("SELFTEST checks=%d fails=%d %s\n", checks, fails, fails ? "FAIL" : "OK");
    return fails ? 1 : 0;
}

static void load_anf(const char *anf_s, uint8_t **tt_out) {
    uint8_t *anf = malloc(L), *tt = malloc(L);
    parse_anf(anf_s, anf);
    tt_of(anf, tt);
    if (tt[0]) die("h(0) != 0");
    free(anf);
    *tt_out = tt;
}

/* Truth table of the codimension-k subspace cut out by `forms`. */
static void subspace_tt(const uint32_t *forms, int k, uint8_t *tt) {
    for (uint32_t x = 0; x < L; x++) {
        int inside = 1;
        for (int i = 0; i < k; i++) if (__builtin_parity(x & forms[i])) { inside = 0; break; }
        tt[x] = inside ? 0 : 1; /* h = 0 on the subspace */
    }
}

static int independent(const uint32_t *forms, int k) {
    uint32_t basis[22];
    int r = 0;
    for (int i = 0; i < k; i++) {
        uint32_t v = forms[i];
        for (int j = 0; j < r; j++) {
            int p = 31 - __builtin_clz(basis[j]);
            if (v & (1u << p)) v ^= basis[j];
        }
        if (!v) return 0;
        basis[r++] = v;
    }
    return 1;
}

/* Check the conjectured minimum: every codimension-k linear zero subspace
 * admits a null certificate through degree floor((N-k+1)/2) - 1, i.e.
 * o3 >= floor((N-k+1)/2). One subspace attaining that degree is recorded
 * by the matching even-cube embedding, checked separately.
 * k = 2 uses a canonical RREF representative of each annihilator.
 * k = 3 enumerates independent triples and therefore overcounts subspaces;
 * the minimum test is unaffected. */
static void codim_scan(int k) {
    uint8_t *tt = malloc(L);
    int floor = (N - k + 1) / 2;
    int need = floor - 1; /* certificate through this degree iff o3 >= floor */
    long count = 0, fail = 0;
    uint32_t forms[4], witness = 0;
    if (k < 1 || k > 3) die("codim scan supports k=1..3");
    if (need < 0) need = 0;
    uint32_t lim = L;
    if (k == 1) {
        for (uint32_t a = 1; a < lim; a++) {
            forms[0] = a;
            subspace_tt(forms, 1, tt);
            count++;
            if (need >= 0 && !has_cert(tt, need)) { fail++; if (!witness) witness = a; }
        }
    } else if (k == 2) {
        for (uint32_t a = 1; a < lim; a++) for (uint32_t b = a + 1; b < lim; b++) {
            forms[0] = a; forms[1] = b;
            if (!independent(forms, 2)) continue;
            uint32_t r0 = a, r1 = b;
            int p0 = 31 - __builtin_clz(r0), p1 = 31 - __builtin_clz(r1);
            if (p0 < p1) { uint32_t t = r0; r0 = r1; r1 = t; int tp = p0; p0 = p1; p1 = tp; }
            if (r1 & (1u << p0)) r1 ^= r0;
            if (r0 & (1u << p1)) r0 ^= r1;
            if (p0 < p1) { uint32_t t = r0; r0 = r1; r1 = t; }
            if (!(a == r0 && b == r1) && !(a == r1 && b == r0)) continue;
            subspace_tt(forms, 2, tt);
            count++;
            if (!has_cert(tt, need)) { fail++; if (!witness) witness = a; }
        }
    } else {
        for (uint32_t a = 1; a < lim; a++) for (uint32_t b = a + 1; b < lim; b++) for (uint32_t c = b + 1; c < lim; c++) {
            forms[0] = a; forms[1] = b; forms[2] = c;
            if (!independent(forms, 3)) continue;
            subspace_tt(forms, 3, tt);
            count++;
            if (!has_cert(tt, need)) { fail++; if (!witness) witness = a; }
        }
    }
    printf("CODIM N=%d k=%d subspaces=%ld floor=%d cert_through_%d fail=%ld witness_form=%x\n",
           N, k, count, floor, need, fail, witness);
    free(tt);
}

static int f2_rank_polar(const uint8_t *quad, int n) {
    /* quad[i*n+j] = quad[j*n+i] = coefficient of x_i x_j, diagonal unused. */
    uint32_t row[22];
    for (int i = 0; i < n; i++) {
        uint32_t r = 0;
        for (int j = 0; j < n; j++) if (i != j && quad[i * n + j]) r |= 1u << j;
        row[i] = r;
    }
    int rank = 0;
    for (int col = 0; col < n; col++) {
        int piv = -1;
        for (int i = rank; i < n; i++) if (row[i] & (1u << col)) { piv = i; break; }
        if (piv < 0) continue;
        uint32_t t = row[rank]; row[rank] = row[piv]; row[piv] = t;
        for (int i = 0; i < n; i++) if (i != rank && (row[i] & (1u << col))) row[i] ^= row[rank];
        rank++;
    }
    return rank;
}

static void quad_tt(uint32_t lin, const uint8_t *quad, uint8_t *tt) {
    for (uint32_t x = 0; x < L; x++) {
        int v = __builtin_parity(x & lin);
        for (int i = 0; i < N; i++) if (x & (1u << i))
            for (int j = i + 1; j < N; j++) if ((x & (1u << j)) && quad[i * N + j]) v ^= 1;
        tt[x] = (uint8_t)v;
    }
}

/* Exhaustive rank-2 quadratics up to coordinate permutation.
 * A rank-2 polar form is (u·x)(v·x) for independent linear forms.
 * Coordinates split into u-only, v-only, both, neither. Every assignment of
 * linear coefficients is tested on one representative of each split. */
static void rank2_scan(int k) {
    uint8_t *tt = malloc(L);
    uint8_t quad[22 * 22];
    long total = 0, cert = 0, nocert = 0;
    int types = 0;
    for (int both = 0; both <= N; both++)
    for (int uonly = 0; uonly <= N - both; uonly++)
    for (int vonly = 0; vonly <= N - both - uonly; vonly++) {
        int neither = N - both - uonly - vonly;
        (void)neither;
        /* supports: both = [0, both), uonly next, vonly next */
        uint32_t us = 0, vs = 0;
        for (int i = 0; i < both; i++) { us |= 1u << i; vs |= 1u << i; }
        for (int i = 0; i < uonly; i++) us |= 1u << (both + i);
        for (int i = 0; i < vonly; i++) vs |= 1u << (both + uonly + i);
        if (!us || !vs || us == vs) continue;
        types++;
        memset(quad, 0, sizeof quad);
        for (int i = 0; i < N; i++) for (int j = i + 1; j < N; j++) {
            int cij = 0;
            if ((us & (1u << i)) && (vs & (1u << j))) cij ^= 1;
            if ((us & (1u << j)) && (vs & (1u << i))) cij ^= 1;
            quad[i * N + j] = quad[j * N + i] = (uint8_t)cij;
        }
        if (f2_rank_polar(quad, N) != 2) die("rank2 type is not rank 2");
        for (uint32_t lin = 0; lin < L; lin++) {
            /* fold the diagonal contribution of u_i v_i = x_i into the linear term */
            uint32_t lin2 = lin;
            for (int i = 0; i < N; i++) if ((us & (1u << i)) && (vs & (1u << i))) lin2 ^= 1u << i;
            quad_tt(lin2, quad, tt);
            total++;
            if (has_cert(tt, k)) cert++;
            else {
                nocert++;
                if (nocert <= 8) {
                    printf("NOCERT_RANK2 both=%d uonly=%d vonly=%d lin=%x\n", both, uonly, vonly, lin);
                }
            }
        }
    }
    printf("RANK2 N=%d k=%d types=%d total=%ld cert=%ld nocert=%ld\n", N, k, types, total, cert, nocert);
    free(tt);
}

static uint64_t qrs = 0xD1B54A32D192ED03ULL;
static uint64_t qrnd(void) {
    qrs ^= qrs >> 12; qrs ^= qrs << 25; qrs ^= qrs >> 27;
    return qrs * 0x2545F4914F6CDD1DULL;
}

/* Construct a quadratic of polar rank exactly `want_rank` (even) as a sum of
 * want_rank/2 hyperbolic products of random independent linear forms, plus a
 * random linear part. Falls back to rejection if the rank drops. */
static void construct_rank_scan(int k, int want_rank, int samples, uint64_t seed) {
    if (want_rank < 0 || want_rank > N || (want_rank & 1)) die("rank must be even and <= N");
    qrs ^= seed * 0x9E3779B97F4A7C15ULL + 91;
    uint8_t *tt = malloc(L);
    uint8_t quad[22 * 22];
    long cert = 0, nocert = 0, tries = 0;
    int mino = N + 1, maxo = -1;
    int pairs = want_rank / 2;
    while (cert + nocert < samples && tries < (long)samples * 50 + 100) {
        tries++;
        uint32_t forms[22];
        int nf = 0;
        for (int p = 0; p < 2 * pairs; p++) forms[nf++] = (uint32_t)(qrnd() & (L - 1));
        if (!independent(forms, nf) && want_rank > 0) continue;
        memset(quad, 0, sizeof quad);
        uint32_t lin = (uint32_t)(qrnd() & (L - 1));
        for (int p = 0; p < pairs; p++) {
            uint32_t u = forms[2 * p], v = forms[2 * p + 1];
            for (int i = 0; i < N; i++) for (int j = i + 1; j < N; j++) {
                int cij = 0;
                if ((u & (1u << i)) && (v & (1u << j))) cij ^= 1;
                if ((u & (1u << j)) && (v & (1u << i))) cij ^= 1;
                quad[i * N + j] ^= (uint8_t)cij;
                quad[j * N + i] = quad[i * N + j];
            }
            for (int i = 0; i < N; i++) if ((u & (1u << i)) && (v & (1u << i))) lin ^= 1u << i;
        }
        if (f2_rank_polar(quad, N) != want_rank) continue;
        quad_tt(lin, quad, tt);
        int od = origin_degree(tt, N);
        if (od < mino) mino = od;
        if (od > maxo) maxo = od;
        if (has_cert(tt, k)) cert++;
        else {
            nocert++;
            if (nocert <= 6) printf("NOCERT_CONSTR rank=%d lin=%x o3=%d\n", want_rank, lin, od);
        }
    }
    printf("CONSTRRANK N=%d k=%d rank=%d samples=%ld tries=%ld cert=%ld nocert=%ld min_o3=%d max_o3=%d\n",
           N, k, want_rank, cert + nocert, tries, cert, nocert, mino, maxo);
    free(tt);
}

static void rand_rank_scan(int k, int want_rank, int samples, uint64_t seed) {
    qrs ^= seed * 0x9E3779B97F4A7C15ULL;
    uint8_t *tt = malloc(L);
    uint8_t quad[22 * 22];
    long cert = 0, nocert = 0, tries = 0;
    int mino = N + 1, maxo = -1;
    while (cert + nocert < samples && tries < (long)samples * 200 + 1000) {
        tries++;
        memset(quad, 0, sizeof quad);
        for (int i = 0; i < N; i++) for (int j = i + 1; j < N; j++) {
            uint8_t b = (uint8_t)(qrnd() & 1);
            quad[i * N + j] = quad[j * N + i] = b;
        }
        if (f2_rank_polar(quad, N) != want_rank) continue;
        uint32_t lin = (uint32_t)(qrnd() & (L - 1));
        quad_tt(lin, quad, tt);
        int od = origin_degree(tt, N);
        if (od < mino) mino = od;
        if (od > maxo) maxo = od;
        if (has_cert(tt, k)) cert++;
        else {
            nocert++;
            if (nocert <= 6) printf("NOCERT_RAND rank=%d lin=%x o3=%d\n", want_rank, lin, od);
        }
    }
    printf("RANDRANK N=%d k=%d rank=%d samples=%ld tries=%ld cert=%ld nocert=%ld min_o3=%d max_o3=%d\n",
           N, k, want_rank, cert + nocert, tries, cert, nocert, mino, maxo);
    free(tt);
}

/* Adversarial search: minimise origin degree of a quadratic, optionally
 * with a polar-rank floor. Reports the best ANF. */
static void anf_of_tt(const uint8_t *tt, uint8_t *anf) {
    memcpy(anf, tt, L);
    for (int i = 0; i < N; i++) {
        uint32_t bit = 1u << i;
        for (uint32_t m = 0; m < L; m++) if (m & bit) anf[m] ^= anf[m ^ bit];
    }
}
static void print_anf_line(const uint8_t *anf) {
    int first = 1;
    for (uint32_t m = 1; m < L; m++) if (anf[m]) {
        printf(first ? "%x" : ",%x", m);
        first = 0;
    }
    if (first) printf("-");
}
static void quad_search(int rank_floor, int seconds, uint64_t seed) {
    qrs ^= seed * 0x9E3779B97F4A7C15ULL + 17;
    uint8_t *tt = malloc(L), *anf = malloc(L);
    uint8_t quad[22 * 22], bestq[22 * 22];
    uint32_t lin = 0, bestlin = 0;
    int best = N + 1;
    long evals = 0;
    double t0 = 0;
    /* crude timer via eval count if clock unavailable: use time() */
    t0 = (double)time(NULL);
    /* start from a random rank-feasible quadratic */
    for (;;) {
        memset(quad, 0, sizeof quad);
        for (int i = 0; i < N; i++) for (int j = i + 1; j < N; j++) {
            uint8_t b = (uint8_t)(qrnd() & 1);
            quad[i * N + j] = quad[j * N + i] = b;
        }
        lin = (uint32_t)(qrnd() & (L - 1));
        if (f2_rank_polar(quad, N) >= rank_floor) break;
    }
    quad_tt(lin, quad, tt);
    best = origin_degree(tt, N);
    memcpy(bestq, quad, sizeof quad); bestlin = lin;
    while ((double)time(NULL) - t0 < seconds) {
        uint8_t nq[22 * 22];
        memcpy(nq, quad, sizeof quad);
        uint32_t nlin = lin;
        if (qrnd() & 1) {
            int i = (int)(qrnd() % N), j = (int)(qrnd() % N);
            if (i == j) nlin ^= 1u << i;
            else {
                nq[i * N + j] ^= 1; nq[j * N + i] ^= 1;
            }
        } else {
            int i = (int)(qrnd() % N);
            nlin ^= 1u << i;
        }
        if (f2_rank_polar(nq, N) < rank_floor) continue;
        quad_tt(nlin, nq, tt);
        int od = origin_degree(tt, N);
        evals++;
        if (od < best || (od == best && (qrnd() & 7) == 0)) {
            if (od < best) {
                best = od;
                printf("BEST N=%d rank_floor=%d o3=%d evals=%ld lin=%x\n", N, rank_floor, best, evals, nlin);
                fflush(stdout);
            }
            memcpy(quad, nq, sizeof quad); lin = nlin;
            if (od <= best) { memcpy(bestq, nq, sizeof bestq); bestlin = nlin; }
        } else if ((qrnd() % 100) < 3) {
            memcpy(quad, nq, sizeof quad); lin = nlin;
        }
        if (best <= 4 && rank_floor >= 0 && N == 11) break;
    }
    quad_tt(bestlin, bestq, tt);
    anf_of_tt(tt, anf);
    printf("QSEARCH N=%d rank_floor=%d best_o3=%d evals=%ld anf=", N, rank_floor, best, evals);
    print_anf_line(anf);
    printf("\n");
    free(tt); free(anf);
}

/* Hunt for a quadratic whose origin degree is at most `target`.
 * Decision uses only the degree-`target` certificate test. */
static void quad_hunt(int target, int seconds, uint64_t seed) {
    qrs ^= seed * 0xBF58476D1CE4E5B9ULL;
    uint8_t *tt = malloc(L), *anf = malloc(L);
    uint8_t quad[22 * 22];
    uint32_t lin = 0;
    long evals = 0, hits = 0;
    double t0 = (double)time(NULL);
    memset(quad, 0, sizeof quad);
    int seeded = 0;
    while ((double)time(NULL) - t0 < seconds) {
        memset(quad, 0, sizeof quad);
        if (!seeded) {
            /* Control start: the complete quadratic e_2, known to be near-extremal. */
            for (int i = 0; i < N; i++) for (int j = i + 1; j < N; j++)
                quad[i * N + j] = quad[j * N + i] = 1;
            lin = 0;
            seeded = 1;
        } else {
            for (int i = 0; i < N; i++) for (int j = i + 1; j < N; j++) {
                uint8_t b = (uint8_t)(qrnd() & 1);
                quad[i * N + j] = quad[j * N + i] = b;
            }
            lin = (uint32_t)(qrnd() & (L - 1));
        }
        /* short descent */
        quad_tt(lin, quad, tt);
        int good = !has_cert(tt, target);
        evals++;
        for (int step = 0; step < 40 && !good; step++) {
            uint8_t nq[22 * 22];
            memcpy(nq, quad, sizeof quad);
            uint32_t nlin = lin;
            int i = (int)(qrnd() % N), j = (int)(qrnd() % N);
            if (i == j) nlin ^= 1u << i;
            else { nq[i * N + j] ^= 1; nq[j * N + i] ^= 1; }
            quad_tt(nlin, nq, tt);
            evals++;
            if (!has_cert(tt, target)) {
                good = 1; memcpy(quad, nq, sizeof quad); lin = nlin;
            } else if ((qrnd() & 3) == 0) {
                memcpy(quad, nq, sizeof quad); lin = nlin;
            }
        }
        if (good) {
            hits++;
            quad_tt(lin, quad, tt);
            anf_of_tt(tt, anf);
            printf("HUNT_HIT N=%d target=%d lin=%x anf=", N, target, lin);
            print_anf_line(anf);
            printf("\n");
            fflush(stdout);
            break;
        }
    }
    printf("QHUNT N=%d target=%d hits=%ld evals=%ld\n", N, target, hits, evals);
    free(tt); free(anf);
}

static void batch(int k) {
    char *line = NULL;
    size_t cap = 0;
    long n = 0, cert = 0, nocert = 0;
    uint8_t *anf = malloc(L), *tt = malloc(L);
    while (getline(&line, &cap, stdin) != -1) {
        size_t len = strlen(line);
        while (len && (line[len - 1] == '\n' || line[len - 1] == '\r')) line[--len] = 0;
        if (!len) continue;
        parse_anf(line, anf);
        tt_of(anf, tt);
        if (tt[0]) die("batch: h(0) != 0");
        n++;
        if (has_cert(tt, k)) cert++; else nocert++;
    }
    printf("BATCH N=%d k=%d n=%ld cert=%ld nocert=%ld\n", N, k, n, cert, nocert);
    free(line); free(anf); free(tt);
}

int main(int argc, char **argv) {
    if (argc < 2) die("usage: nullcert self|check|o3|cert|batch|codim ...");
    if (!strcmp(argv[1], "self")) return selftest();
    if (!strcmp(argv[1], "batch") && argc >= 4) {
        set_n(atoi(argv[2]));
        batch(atoi(argv[3]));
        return 0;
    }
    if (!strcmp(argv[1], "codim") && argc >= 4) {
        set_n(atoi(argv[2]));
        codim_scan(atoi(argv[3]));
        return 0;
    }
    if (!strcmp(argv[1], "rank2") && argc >= 4) {
        set_n(atoi(argv[2]));
        rank2_scan(atoi(argv[3]));
        return 0;
    }
    if (!strcmp(argv[1], "randrank") && argc >= 7) {
        set_n(atoi(argv[2]));
        rand_rank_scan(atoi(argv[3]), atoi(argv[4]), atoi(argv[5]), (uint64_t)atoll(argv[6]));
        return 0;
    }
    if (!strcmp(argv[1], "constrank") && argc >= 7) {
        set_n(atoi(argv[2]));
        construct_rank_scan(atoi(argv[3]), atoi(argv[4]), atoi(argv[5]), (uint64_t)atoll(argv[6]));
        return 0;
    }
    if (!strcmp(argv[1], "qsearch") && argc >= 6) {
        set_n(atoi(argv[2]));
        quad_search(atoi(argv[3]), atoi(argv[4]), (uint64_t)atoll(argv[5]));
        return 0;
    }
    if (!strcmp(argv[1], "qhunt") && argc >= 6) {
        set_n(atoi(argv[2]));
        quad_hunt(atoi(argv[3]), atoi(argv[4]), (uint64_t)atoll(argv[5]));
        return 0;
    }
    if (!strcmp(argv[1], "check") && argc >= 5) {
        set_n(atoi(argv[2]));
        int k = atoi(argv[3]);
        uint8_t *tt; load_anf(argv[4], &tt);
        int Z = 0; for (uint32_t x = 0; x < L; x++) Z += !tt[x];
        int cert = has_cert(tt, k);
        printf("%s N=%d k=%d |Z|=%d\n", cert ? "CERT" : "NOCERT", N, k, Z);
        free(tt);
        return 0;
    }
    if (!strcmp(argv[1], "o3") && argc >= 4) {
        set_n(atoi(argv[2]));
        uint8_t *tt; load_anf(argv[3], &tt);
        int Z = 0; for (uint32_t x = 0; x < L; x++) Z += !tt[x];
        int od = origin_degree(tt, N);
        printf("O3 N=%d o3=%d |Z|=%d\n", N, od, Z);
        free(tt);
        return 0;
    }
    if (!strcmp(argv[1], "cert") && argc >= 5) {
        set_n(atoi(argv[2]));
        int k = atoi(argv[3]);
        uint8_t *tt; load_anf(argv[4], &tt);
        uint32_t *pts; uint8_t *mu;
        int Z = extract_cert(tt, k, &pts, &mu);
        if (Z < 0) { printf("NOCERT N=%d k=%d\n", N, k); free(tt); return 0; }
        if (!verify_cert(tt, k, pts, mu, Z)) die("internal certificate failed verification");
        printf("CERT N=%d k=%d |Z|=%d mu0=%d\n", N, k, Z, mu[0]);
        for (int i = 0; i < Z; i++) if (mu[i]) printf("%x:%d\n", pts[i], mu[i]);
        free(pts); free(mu); free(tt);
        return 0;
    }
    die("bad arguments");
    return 1;
}
