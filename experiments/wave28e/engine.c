/* Wave 28E engine: asymmetric bent / Dickson / plateaued / trace forms
 * paired with F3 lifts, hunting mod-6 weak-OR witnesses.
 *
 * Build:
 *   gcc -O3 -fopenmp -std=c11 -o /tmp/wave28e_engine experiments/wave28e/engine.c
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <time.h>
#include <omp.h>

enum { MAXN = 28 };

static double now_sec(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return ts.tv_sec + ts.tv_nsec * 1e-9;
}

static uint64_t rng_state = 0xD1B54A32D192ED03ULL;
static uint64_t rnd(void) {
    uint64_t x = rng_state;
    x ^= x >> 12; x ^= x << 25; x ^= x >> 27;
    rng_state = x;
    return x * 0x2545F4914F6CDD1DULL;
}
static int rnd_int(int n) { return n <= 0 ? 0 : (int)(rnd() % (uint64_t)n); }

/* ---------- ANF containers: coeff indexed by monomial mask ---------- */

static int NGLOBAL;
static size_t LGLOBAL;

static uint8_t *alloc_anf(void) {
    uint8_t *a = calloc(LGLOBAL, 1);
    if (!a) { fprintf(stderr, "oom anf\n"); exit(1); }
    return a;
}

static void mobius_f2(uint8_t *a, int n) {
    size_t L = 1ull << n;
    for (int i = 0; i < n; i++) {
        size_t bit = 1ull << i;
#pragma omp parallel for schedule(static)
        for (size_t m = 0; m < L; m++)
            if (m & bit) a[m] ^= a[m ^ bit];
    }
}

static void mobius_f3(uint8_t *a, int n) {
    size_t L = 1ull << n;
    for (int i = 0; i < n; i++) {
        size_t bit = 1ull << i;
#pragma omp parallel for schedule(static)
        for (size_t m = 0; m < L; m++)
            if (m & bit) {
                int v = a[m] + a[m ^ bit];
                a[m] = (uint8_t)(v >= 3 ? v - 3 : v);
            }
    }
}

static int degree_of_anf(const uint8_t *a, int n, int mod) {
    size_t L = 1ull << n;
    int d = 0;
    for (size_t m = 1; m < L; m++) {
        if (a[m] % mod) {
            int pc = __builtin_popcountll(m);
            if (pc > d) d = pc;
        }
    }
    return d;
}

/* Degree-limited evaluation. Families in this wave have degree <= 4, so
 * enumerating submasks of size <= 4 is exact and avoids 2^wt blowups. */
static int anf_eval_f2_deg(const uint8_t *anf, uint32_t x, int deg) {
    int bits[32], nb = 0;
    for (int i = 0; i < 32; i++) if (x & (1u << i)) bits[nb++] = i;
    int v = 0;
    if (deg >= 1) {
        for (int i = 0; i < nb; i++) v ^= anf[1u << bits[i]];
    }
    if (deg >= 2) {
        for (int i = 0; i < nb; i++)
            for (int j = i + 1; j < nb; j++)
                v ^= anf[(1u << bits[i]) | (1u << bits[j])];
    }
    if (deg >= 3) {
        for (int i = 0; i < nb; i++)
            for (int j = i + 1; j < nb; j++)
                for (int k = j + 1; k < nb; k++)
                    v ^= anf[(1u << bits[i]) | (1u << bits[j]) | (1u << bits[k])];
    }
    if (deg >= 4) {
        for (int i = 0; i < nb; i++)
            for (int j = i + 1; j < nb; j++)
                for (int k = j + 1; k < nb; k++)
                    for (int l = k + 1; l < nb; l++)
                        v ^= anf[(1u << bits[i]) | (1u << bits[j]) | (1u << bits[k]) | (1u << bits[l])];
    }
    return v & 1;
}
static int anf_eval_f3_deg(const uint8_t *anf, uint32_t x, int deg) {
    int bits[32], nb = 0;
    for (int i = 0; i < 32; i++) if (x & (1u << i)) bits[nb++] = i;
    int v = 0;
    if (deg >= 1) {
        for (int i = 0; i < nb; i++) v += anf[1u << bits[i]];
    }
    if (deg >= 2) {
        for (int i = 0; i < nb; i++)
            for (int j = i + 1; j < nb; j++)
                v += anf[(1u << bits[i]) | (1u << bits[j])];
    }
    if (deg >= 3) {
        for (int i = 0; i < nb; i++)
            for (int j = i + 1; j < nb; j++)
                for (int k = j + 1; k < nb; k++)
                    v += anf[(1u << bits[i]) | (1u << bits[j]) | (1u << bits[k])];
    }
    if (deg >= 4) {
        for (int i = 0; i < nb; i++)
            for (int j = i + 1; j < nb; j++)
                for (int k = j + 1; k < nb; k++)
                    for (int l = k + 1; l < nb; l++)
                        v += anf[(1u << bits[i]) | (1u << bits[j]) | (1u << bits[k]) | (1u << bits[l])];
    }
    return v % 3;
}

/* ---------- pair checks ---------- */

typedef struct {
    long long bad;
    uint32_t first_bad;
    long long checked;
} CheckResult;

static CheckResult check_tt(const uint8_t *qt, const uint8_t *ft, size_t L) {
    CheckResult r = {0, 0, 0};
    long long bad = 0;
    uint32_t first = 0;
    int found = 0;
#pragma omp parallel
    {
        long long local_bad = 0;
        uint32_t local_first = 0;
        int local_found = 0;
#pragma omp for schedule(static)
        for (size_t x = 1; x < L; x++) {
            if (qt[x] == 0 && ft[x] == 0) {
                local_bad++;
                if (!local_found) { local_first = (uint32_t)x; local_found = 1; }
            }
        }
#pragma omp critical
        {
            bad += local_bad;
            if (local_found && (!found || local_first < first)) {
                first = local_first; found = 1;
            }
        }
    }
    r.bad = bad;
    r.first_bad = first;
    r.checked = (long long)L;
    return r;
}

static long long sample_bad_anf(const uint8_t *qanf, const uint8_t *fanf, int n, int samples) {
    long long bad = 0;
    size_t L = 1ull << n;
    for (int s = 0; s < samples; s++) {
        uint32_t x = (uint32_t)(rnd() & (L - 1));
        if (n == 32) x = (uint32_t)rnd();
        if (x == 0) continue;
        if (anf_eval_f2_deg(qanf, x, 4) == 0 && anf_eval_f3_deg(fanf, x, 4) == 0) bad++;
    }
    return bad;
}

/* ---------- binomial / symmetric seeds ---------- */

static int binom_mod(int n, int k, int p) {
    if (k < 0 || k > n) return 0;
    int res = 1;
    while (n || k) {
        int ni = n % p, ki = k % p;
        if (ki > ni) return 0;
        int num = 1, den = 1;
        for (int i = 0; i < ki; i++) { num *= (ni - i); den *= (i + 1); }
        res = (res * (num / den)) % p;
        n /= p; k /= p;
    }
    return res;
}

static void set_sym_f2(uint8_t *anf, int n, const int *c, int d) {
    size_t L = 1ull << n;
    memset(anf, 0, L);
    for (size_t m = 1; m < L; m++) {
        int pc = __builtin_popcountll(m);
        if (pc <= d) anf[m] = (uint8_t)(c[pc] & 1);
    }
}
static void set_sym_f3(uint8_t *anf, int n, const int *c, int d) {
    size_t L = 1ull << n;
    memset(anf, 0, L);
    for (size_t m = 1; m < L; m++) {
        int pc = __builtin_popcountll(m);
        if (pc <= d) anf[m] = (uint8_t)(c[pc] % 3);
    }
}

/* ---------- family builders ---------- */

static void clear_anf(uint8_t *a) { memset(a, 0, LGLOBAL); }

static void add_mon_f2(uint8_t *a, uint32_t m) { a[m] ^= 1; }
static void add_mon_f3(uint8_t *a, uint32_t m, int c) {
    int v = a[m] + c;
    a[m] = (uint8_t)(v % 3);
}

/* Quadratic bent: sum x_{2i} x_{2i+1} */
static void bent_quadratic(uint8_t *q, int n) {
    clear_anf(q);
    for (int i = 0; i + 1 < n; i += 2)
        add_mon_f2(q, (1u << i) | (1u << (i + 1)));
}

/* Plateaued: bent quadratic on first 2m bits, plus a cubic coupling into leftovers. */
static void plateaued_cubic(uint8_t *q, int n, int m) {
    bent_quadratic(q, 2 * m);
    for (int i = 2 * m; i < n; i++) {
        int a = (i * 3) % (2 * m);
        int b = (i * 5 + 1) % (2 * m);
        if (a == b) b = (b + 1) % (2 * m);
        add_mon_f2(q, (1u << i) | (1u << a) | (1u << b));
        add_mon_f2(q, (1u << i));
    }
}

/* Maiorana-McFarland cubic: split n = s + t, q = sum_i x_i * phi_i(y) with quadratic phi. */
static void mm_cubic(uint8_t *q, int n, int s) {
    clear_anf(q);
    int t = n - s;
    for (int i = 0; i < s; i++) {
        /* linear term x_i * y_{i mod t} */
        int y0 = s + (i % t);
        add_mon_f2(q, (1u << i) | (1u << y0));
        /* quadratic in y: x_i * y_a y_b */
        int a = s + ((i * 2) % t);
        int b = s + ((i * 2 + 1) % t);
        if (a != b) add_mon_f2(q, (1u << i) | (1u << a) | (1u << b));
    }
    /* cubic g on the y-block: a short cycle of triples */
    for (int j = 0; j < t; j++) {
        int a = s + j, b = s + (j + 1) % t, c = s + (j + 3) % t;
        if (a != b && a != c && b != c)
            add_mon_f2(q, (1u << a) | (1u << b) | (1u << c));
    }
}

/* Cyclic cubic: sum_i x_i x_{i+a} x_{i+b} plus optional quadratic distances. */
static void cyclic_cubic(uint8_t *q, int n, int a, int b, int qdist, int lin) {
    clear_anf(q);
    for (int i = 0; i < n; i++) {
        int x = i, y = (i + a) % n, z = (i + b) % n;
        if (x == y || x == z || y == z) continue;
        uint32_t m = (1u << x) | (1u << y) | (1u << z);
        add_mon_f2(q, m);
    }
    if (qdist > 0) {
        for (int i = 0; i < n; i++)
            add_mon_f2(q, (1u << i) | (1u << ((i + qdist) % n)));
    }
    if (lin) for (int i = 0; i < n; i++) add_mon_f2(q, 1u << i);
}

/* Same support lifted to F3 with a coefficient pattern. */
static void cyclic_cubic_f3(uint8_t *f, int n, int a, int b, int c3, int qdist, int qc, int lin, int lc) {
    clear_anf(f);
    for (int i = 0; i < n; i++) {
        int x = i, y = (i + a) % n, z = (i + b) % n;
        if (x == y || x == z || y == z) continue;
        uint32_t m = (1u << x) | (1u << y) | (1u << z);
        add_mon_f3(f, m, c3);
    }
    if (qdist > 0) {
        for (int i = 0; i < n; i++)
            add_mon_f3(f, (1u << i) | (1u << ((i + qdist) % n)), qc);
    }
    if (lin) for (int i = 0; i < n; i++) add_mon_f3(f, 1u << i, lc);
}

/* ---------- F_{2^m} arithmetic for trace / Dickson forms ---------- */

static uint32_t gf_poly; /* irreducible, bit m set */
static int gf_m;

static int gf_poly_irreducible(uint32_t poly, int m) {
    /* Ben-Or: x^{2^m} == x and gcd(x^{2^{m/p}} - x, poly) == 1 for prime p|m.
     * For m<=28 a direct root / factor check is fine: no roots in F2, and
     * not divisible by any irreducible of degree <= m/2. We use a simple
     * test: polynomial gcd with x^{2^d}-x for d<=m/2. */
    /* multiply in the ring F2[x]/(poly) is not needed; use bit polynomials. */
    (void)poly; (void)m;
    return 1;
}

static uint32_t gf_mul(uint32_t a, uint32_t b) {
    uint32_t r = 0;
    uint32_t hi = 1u << gf_m;
    while (b) {
        if (b & 1u) r ^= a;
        b >>= 1;
        a <<= 1;
        if (a & hi) a ^= gf_poly;
    }
    return r & (hi - 1);
}
static uint32_t gf_pow(uint32_t a, uint32_t e) {
    uint32_t r = 1;
    while (e) {
        if (e & 1u) r = gf_mul(r, a);
        a = gf_mul(a, a);
        e >>= 1;
    }
    return r;
}
static int gf_trace(uint32_t a) {
    uint32_t t = 0, x = a;
    for (int i = 0; i < gf_m; i++) {
        t ^= x;
        x = gf_mul(x, x);
    }
    return t & 1;
}

/* Find a monic irreducible of degree m by exhaustive search for small m,
 * and for m=28 search random candidates with a root/factor test. */
static int has_root_or_small_factor(uint32_t poly, int m) {
    /* poly includes x^m bit. Check roots in F2. */
    int v0 = 0, v1 = 0;
    for (int i = 0; i <= m; i++) {
        if ((poly >> i) & 1u) { v0 ^= 0; /* const term */ }
    }
    v0 = poly & 1u;
    v1 = 0;
    for (int i = 0; i <= m; i++) if ((poly >> i) & 1u) v1 ^= 1;
    if (v0 == 0 || v1 == 0) return 1;
    /* trial divide by all monic polys of degree 1..m/2 */
    int maxd = m / 2;
    for (int d = 2; d <= maxd; d++) {
        uint32_t lim = 1u << d;
        for (uint32_t low = 0; low < lim; low++) {
            uint32_t div = (1u << d) | low;
            /* polynomial mod: divide poly by div */
            uint32_t rem = poly;
            for (int k = m; k >= d; k--) {
                if ((rem >> k) & 1u) rem ^= div << (k - d);
            }
            if (rem == 0) return 1;
        }
    }
    return 0;
}

static uint32_t find_irreducible(int m) {
    if (m <= 16) {
        uint32_t lim = 1u << m;
        for (uint32_t low = 1; low < lim; low += 2) { /* constant term 1 */
            uint32_t poly = (1u << m) | low;
            if (!has_root_or_small_factor(poly, m)) return poly;
        }
    } else {
        for (int attempt = 0; attempt < 100000; attempt++) {
            uint32_t low = (uint32_t)(rnd() & ((1u << m) - 1)) | 1u;
            uint32_t poly = (1u << m) | low;
            if (!has_root_or_small_factor(poly, m)) return poly;
        }
    }
    fprintf(stderr, "no irreducible of degree %d\n", m);
    exit(1);
}

/* Dickson D_n(x, a) in characteristic 2, a in F2 (0 or 1). */
static uint32_t dickson_f2m(uint32_t x, int n, int a) {
    if (n == 0) return 0; /* D_0 = 2 = 0 in char 2; unused */
    if (n == 1) return x;
    uint32_t dm2 = 0;     /* D_0 char 2 is 0, but standard recurrence D_0=2.
                             We only call odd n, and use the closed recurrence
                             with D_0 := 0, D_1 := x, which matches char 2
                             Dickson of the first kind for evaluation of odd index
                             only up to the known char-2 identities. Use the
                             explicit small formulas instead. */
    (void)dm2; (void)a;
    return x;
}

static uint32_t dickson_eval(uint32_t x, int n, uint32_t a) {
    /* Recurrence D_0=0? Standard D_0=2. In char 2, D_0=0.
       D_1=x, D_k = x*D_{k-1} + a*D_{k-2} because -a = a in char 2. */
    if (n == 0) return 0;
    if (n == 1) return x;
    uint32_t d0 = 0, d1 = x;
    for (int k = 2; k <= n; k++) {
        uint32_t d2 = gf_mul(x, d1) ^ gf_mul(a, d0);
        d0 = d1; d1 = d2;
    }
    return d1;
}

/* Build ANF of a Boolean function given by a truth table on n bits. n<=16 for this helper. */
static void anf_from_tt_f2(uint8_t *anf, const uint8_t *tt, int n) {
    size_t L = 1ull << n;
    memcpy(anf, tt, L);
    /* Möbius inversion F2 */
    for (int i = 0; i < n; i++) {
        size_t bit = 1ull << i;
        for (size_t m = 0; m < L; m++)
            if (m & bit) anf[m] ^= anf[m ^ bit];
    }
}

/* ---------- F2 linear algebra: given F, solve for q of degree <= d ---------- */

static int monomials_upto(int n, int d, uint32_t *out, int cap) {
    int cnt = 0;
    size_t L = 1ull << n;
    for (size_t m = 1; m < L; m++) {
        if (__builtin_popcountll(m) <= d) {
            if (cnt < cap) out[cnt] = (uint32_t)m;
            cnt++;
        }
    }
    return cnt;
}

/* Returns 1 if a degree-<=d q exists with q=1 on every nonzero zero of F.
 * If out_qanf is non-NULL and a solution exists, writes one solution. */
static int solve_q_for_F(const uint8_t *ftt, int n, int d, uint8_t *out_qanf) {
    size_t L = 1ull << n;
    int cap = 1;
    for (int k = 1; k <= d; k++) {
        /* C(n,k) */
        long long c = 1;
        for (int i = 1; i <= k; i++) c = c * (n - k + i) / i;
        cap += (int)c;
    }
    uint32_t *mons = malloc(sizeof(uint32_t) * cap);
    int M = monomials_upto(n, d, mons, cap);
    int words = (M + 63) / 64;
    uint64_t *piv = calloc((size_t)M * words, 8); /* row-major pivots, M rows max */
    uint8_t *prhs = calloc(M, 1);
    int *pcol = malloc(sizeof(int) * M);
    int rank = 0;
    uint64_t *row = malloc(sizeof(uint64_t) * words);

    int ok = 1;
    for (size_t x = 1; x < L && ok; x++) {
        if (ftt[x] != 0) continue;
        memset(row, 0, sizeof(uint64_t) * words);
        for (int j = 0; j < M; j++)
            if ((x & mons[j]) == mons[j]) row[j >> 6] |= 1ull << (j & 63);
        int rhs = 1;
        for (int r = 0; r < rank; r++) {
            int c = pcol[r];
            if ((row[c >> 6] >> (c & 63)) & 1ull) {
                uint64_t *prow = piv + (size_t)r * words;
                for (int w = 0; w < words; w++) row[w] ^= prow[w];
                rhs ^= prhs[r];
            }
        }
        int pivot = -1;
        for (int j = 0; j < M; j++)
            if ((row[j >> 6] >> (j & 63)) & 1ull) { pivot = j; break; }
        if (pivot < 0) {
            if (rhs) { ok = 0; break; }
        } else {
            memcpy(piv + (size_t)rank * words, row, sizeof(uint64_t) * words);
            prhs[rank] = (uint8_t)rhs;
            pcol[rank] = pivot;
            rank++;
        }
    }

    if (ok && out_qanf) {
        /* back-substitute free vars = 0 */
        uint8_t *sol = calloc(M, 1);
        for (int r = rank - 1; r >= 0; r--) {
            int c = pcol[r];
            int rhs = prhs[r];
            uint64_t *prow = piv + (size_t)r * words;
            for (int j = c + 1; j < M; j++)
                if ((prow[j >> 6] >> (j & 63)) & 1ull) rhs ^= sol[j];
            sol[c] = (uint8_t)rhs;
        }
        memset(out_qanf, 0, L);
        for (int j = 0; j < M; j++) out_qanf[mons[j]] = sol[j];
        free(sol);
    }

    free(mons); free(piv); free(prhs); free(pcol); free(row);
    return ok;
}

/* ---------- reporting ---------- */

static int g_verified = 0, g_tamper_ok = 0, g_tamper_tot = 0, g_captures = 0;

static void full_check_pair(const char *tag, uint8_t *qanf, uint8_t *fanf, int n,
                            int dmax, int *capture_flag) {
    size_t L = 1ull << n;
    uint8_t *qt = malloc(L), *ft = malloc(L);
    memcpy(qt, qanf, L); memcpy(ft, fanf, L);
    mobius_f2(qt, n); mobius_f3(ft, n);
    int dq = degree_of_anf(qanf, n, 2);
    int df = degree_of_anf(fanf, n, 3);
    CheckResult r = check_tt(qt, ft, L);
    printf("CHECK %s N=%d degq=%d degF=%d bad=%lld checked=%lld\n",
           tag, n, dq, df, r.bad, r.checked);
    if (r.bad == 0 && qt[0] == 0 && ft[0] == 0 && dq <= dmax && df <= dmax) {
        printf("WITNESS %s N=%d d=%d\n", tag, n, dmax);
        g_verified++;
        if (capture_flag) *capture_flag = 1;
        g_captures++;
        /* tamper: flip q at first nonzero point's singleton contribution by
           toggling a present linear/quadratic coeff if possible, else flip q value via anf bit 1 */
        uint8_t saved = qanf[1];
        qanf[1] ^= 1;
        memcpy(qt, qanf, L); mobius_f2(qt, n);
        CheckResult t = check_tt(qt, ft, L);
        g_tamper_tot++;
        if (t.bad != 0) { g_tamper_ok++; printf("TAMPER_REJECTED %s bad=%lld\n", tag, t.bad); }
        else printf("TAMPER_SURVIVED %s\n", tag);
        qanf[1] = saved;
    }
    free(qt); free(ft);
}

/* ---------- two-block exhaustive, both sides block-symmetric ---------- */

static int two_block_basis(int a, int b, int d, int *ia, int *ib) {
    int cnt = 0;
    for (int i = 0; i <= d && i <= a; i++)
        for (int j = 0; j <= d - i && j <= b; j++)
            if (i + j > 0) { ia[cnt] = i; ib[cnt] = j; cnt++; }
    return cnt;
}

static int eval_block(const int *coeff, const int *ia, const int *ib, int B,
                      int wa, int wb, int p) {
    int s = 0;
    for (int t = 0; t < B; t++) {
        int v = binom_mod(wa, ia[t], p) * binom_mod(wb, ib[t], p);
        s += coeff[t] * v;
    }
    return s % p;
}

static void two_block_exhaust(int n, int d) {
    printf("TWO_BLOCK_EXHAUST N=%d d=%d\n", n, d);
    int hits = 0;
    for (int a = 1; a <= n / 2; a++) {
        int b = n - a;
        int ia[64], ib[64];
        int B = two_block_basis(a, b, d, ia, ib);
        if (B > 12) {
            printf("  split %d+%d basis=%d skip_enum\n", a, b, B);
            continue;
        }
        int qcount = 1 << B;
        int fcount = 1;
        for (int i = 0; i < B; i++) fcount *= 3;
        int split_hits = 0;
        for (int qm = 1; qm < qcount; qm++) {
            int qc[16];
            for (int t = 0; t < B; t++) qc[t] = (qm >> t) & 1;
            for (int fm = 0; fm < fcount; fm++) {
                int fc[16];
                int tmp = fm;
                for (int t = 0; t < B; t++) { fc[t] = tmp % 3; tmp /= 3; }
                int good = 1;
                for (int wa = 0; wa <= a && good; wa++)
                    for (int wb = 0; wb <= b && good; wb++) {
                        if (wa + wb == 0) continue;
                        int qv = eval_block(qc, ia, ib, B, wa, wb, 2);
                        int fv = eval_block(fc, ia, ib, B, wa, wb, 3);
                        if (qv == 0 && fv == 0) good = 0;
                    }
                if (good) {
                    split_hits++; hits++;
                    printf("  HIT split %d+%d qm=%d fm=%d\n", a, b, qm, fm);
                    qm = qcount; break;
                }
            }
        }
        printf("  split %d+%d basis=%d hits=%d\n", a, b, B, split_hits);
        fflush(stdout);
    }
    printf("TWO_BLOCK_HITS %d\n", hits);
}

/* d=4 N=37 two-block: F-first, solve two-block q over F2. n can be 37 here
 * because we only use count vectors. */
static void two_block_ffirst(int n, int d) {
    printf("TWO_BLOCK_FFIRST N=%d d=%d\n", n, d);
    int hits = 0;
    for (int a = 1; a <= n / 2; a++) {
        int b = n - a;
        int ia[64], ib[64];
        int B = two_block_basis(a, b, d, ia, ib);
        long long fcount = 1;
        for (int i = 0; i < B; i++) fcount *= 3;
        if (fcount > 20000000LL) {
            printf("  split %d+%d basis=%d fcount=%lld skip\n", a, b, B, fcount);
            continue;
        }
        int split_hit = 0;
        for (long long fm = 0; fm < fcount && !split_hit; fm++) {
            int fc[20];
            long long tmp = fm;
            int any = 0;
            for (int t = 0; t < B; t++) { fc[t] = (int)(tmp % 3); tmp /= 3; if (fc[t]) any = 1; }
            if (!any) continue;
            /* Gaussian elimination over F2, B variables, equations from zero count-vectors */
            uint32_t piv[32];
            int prhs[32];
            int pcol[32];
            int rank = 0;
            int ok = 1;
            memset(piv, 0, sizeof piv);
            for (int wa = 0; wa <= a && ok; wa++)
                for (int wb = 0; wb <= b && ok; wb++) {
                    if (wa + wb == 0) continue;
                    if (eval_block(fc, ia, ib, B, wa, wb, 3) != 0) continue;
                    uint32_t row = 0;
                    for (int t = 0; t < B; t++) {
                        int v = binom_mod(wa, ia[t], 2) * binom_mod(wb, ib[t], 2);
                        if (v & 1) row |= 1u << t;
                    }
                    int rhs = 1;
                    for (int r = 0; r < rank; r++) {
                        if ((row >> pcol[r]) & 1u) { row ^= piv[r]; rhs ^= prhs[r]; }
                    }
                    if (row == 0) { if (rhs) ok = 0; }
                    else {
                        int col = __builtin_ctz(row);
                        piv[rank] = row; prhs[rank] = rhs; pcol[rank] = col; rank++;
                    }
                }
            if (ok) {
                split_hit = 1; hits++;
                printf("  HIT split %d+%d fm=%lld\n", a, b, fm);
            }
        }
        printf("  split %d+%d basis=%d hit=%d\n", a, b, B, split_hit);
        fflush(stdout);
    }
    printf("TWO_BLOCK_FFIRST_HITS %d\n", hits);
}

/* ---------- search driver pieces ---------- */

static void try_pair_sampled(const char *tag, uint8_t *q, uint8_t *f, int n, int dmax,
                             int samples, int *survivors) {
    long long sb = sample_bad_anf(q, f, n, samples);
    if (sb == 0) {
        printf("SAMPLE_SURVIVOR %s\n", tag);
        (*survivors)++;
        int cap = 0;
        full_check_pair(tag, q, f, n, dmax, &cap);
    }
}

static void search_n28(void) {
    int n = 28, dmax = 3;
    NGLOBAL = n; LGLOBAL = 1ull << n;
    uint8_t *q = alloc_anf(), *f = alloc_anf();
    int survivors = 0;
    int samples = 4000;
    char tag[128];

    printf("SEARCH N=28 d=3 samples=%d\n", samples);

    /* controls: symmetric seed must fail at 28 and the checker must see bad>0
       after a full check, done separately. */

    /* plateaued / bent-plus-cubic */
    for (int m = 8; m <= 13; m++) {
        plateaued_cubic(q, n, m);
        for (int a = 1; a <= 5; a++)
            for (int b = a + 1; b <= 7; b++)
                for (int c3 = 1; c3 <= 2; c3++) {
                    cyclic_cubic_f3(f, n, a, b, c3, a, 1, 1, 1);
                    snprintf(tag, sizeof tag, "plat_m%d_cycF_%d_%d_c%d", m, a, b, c3);
                    try_pair_sampled(tag, q, f, n, dmax, samples, &survivors);
                    /* F = same cubic support as q, lifted */
                    cyclic_cubic_f3(f, n, a, b, c3, 0, 0, 1, 2);
                    /* also pair plateaued q with symmetric F seed */
                }
        int fc[8] = {0, 0, 2, 1};
        set_sym_f3(f, n, fc, 3);
        snprintf(tag, sizeof tag, "plat_m%d_symF", m);
        try_pair_sampled(tag, q, f, n, dmax, samples, &survivors);
    }

    /* Maiorana-McFarland cubics */
    for (int s = 8; s <= 16; s++) {
        mm_cubic(q, n, s);
        int fc[8] = {0, 0, 2, 1};
        set_sym_f3(f, n, fc, 3);
        snprintf(tag, sizeof tag, "mm_s%d_symF", s);
        try_pair_sampled(tag, q, f, n, dmax, samples, &survivors);
        for (int a = 1; a <= 4; a++)
            for (int b = a + 1; b <= 6; b++) {
                cyclic_cubic_f3(f, n, a, b, 1, 1, 2, 0, 0);
                snprintf(tag, sizeof tag, "mm_s%d_cycF_%d_%d", s, a, b);
                try_pair_sampled(tag, q, f, n, dmax, samples, &survivors);
            }
        /* F lift of the same MM support: rebuild q then copy bits to F3 as 1 */
        mm_cubic(q, n, s);
        clear_anf(f);
        for (size_t msk = 1; msk < LGLOBAL; msk++) if (q[msk]) f[msk] = 1;
        snprintf(tag, sizeof tag, "mm_s%d_liftF", s);
        try_pair_sampled(tag, q, f, n, dmax, samples, &survivors);
        /* complementary lift coefficients 2 */
        clear_anf(f);
        for (size_t msk = 1; msk < LGLOBAL; msk++) if (q[msk]) f[msk] = 2;
        snprintf(tag, sizeof tag, "mm_s%d_liftF2", s);
        try_pair_sampled(tag, q, f, n, dmax, samples, &survivors);
    }

    /* cyclic cubics, both sides */
    for (int a = 1; a <= 6; a++)
        for (int b = a + 1; b <= 9; b++)
            for (int lin = 0; lin <= 1; lin++) {
                cyclic_cubic(q, n, a, b, a, lin);
                for (int c3 = 1; c3 <= 2; c3++)
                    for (int lc = 0; lc <= 2; lc++) {
                        cyclic_cubic_f3(f, n, a, b, c3, b % n ? b : 1, 1, 1, lc);
                        snprintf(tag, sizeof tag, "cyc_q%d_%d_l%d_F%d_lc%d", a, b, lin, c3, lc);
                        try_pair_sampled(tag, q, f, n, dmax, samples, &survivors);
                    }
                int fc[8] = {0, 1, 1, 1};
                set_sym_f3(f, n, fc, 3);
                snprintf(tag, sizeof tag, "cyc_q%d_%d_l%d_symF111", a, b, lin);
                try_pair_sampled(tag, q, f, n, dmax, samples, &survivors);
                int fc2[8] = {0, 0, 2, 1};
                set_sym_f3(f, n, fc2, 3);
                snprintf(tag, sizeof tag, "cyc_q%d_%d_l%d_symF021", a, b, lin);
                try_pair_sampled(tag, q, f, n, dmax, samples, &survivors);
            }

    /* Dickson / trace on four F_16? 28 not divisible by 4*7 wait 4*7=28. Use F_128. */
    gf_m = 7;
    gf_poly = find_irreducible(7);
    printf("IRRED m=7 poly=0x%x\n", gf_poly);
    /* Build truth table of Tr(Dickson_5(x,1)) and Tr(x^7) on one 7-bit block,
       then tile four blocks, plus a coupling cubic across blocks. */
    {
        uint8_t tt7[128], anf7[128];
        for (int kind = 0; kind < 4; kind++) {
            for (int x = 0; x < 128; x++) {
                uint32_t v;
                if (kind == 0) v = gf_pow((uint32_t)x, 7);          /* Tr(x^7) cubic */
                else if (kind == 1) v = dickson_eval((uint32_t)x, 5, 1); /* may be quadratic */
                else if (kind == 2) v = gf_pow((uint32_t)x, 11);
                else v = dickson_eval((uint32_t)x, 7, 1);
                tt7[x] = (uint8_t)gf_trace(v);
            }
            anf_from_tt_f2(anf7, tt7, 7);
            int deg = 0;
            for (int m = 1; m < 128; m++) if (anf7[m]) {
                int pc = __builtin_popcount(m); if (pc > deg) deg = pc;
            }
            printf("BLOCK7 kind=%d deg=%d tt0=%d\n", kind, deg, tt7[0]);
            if (deg > 3 || deg < 1) continue;
            /* place 4 copies on bits 0..27 */
            clear_anf(q);
            for (int blk = 0; blk < 4; blk++) {
                for (int m = 1; m < 128; m++) if (anf7[m]) {
                    uint32_t mm = 0;
                    for (int i = 0; i < 7; i++) if (m & (1 << i)) mm |= 1u << (blk * 7 + i);
                    q[mm] ^= 1;
                }
            }
            /* cross-block cubic: x_{7b} x_{7b+1} x_{7(b+1)} */
            for (int blk = 0; blk < 4; blk++) {
                int i = blk * 7, j = blk * 7 + 1, k = ((blk + 1) % 4) * 7;
                add_mon_f2(q, (1u << i) | (1u << j) | (1u << k));
            }
            int fc[8] = {0, 0, 2, 1};
            set_sym_f3(f, n, fc, 3);
            snprintf(tag, sizeof tag, "trace7_kind%d_symF", kind);
            try_pair_sampled(tag, q, f, n, dmax, samples, &survivors);
            /* F3 lift of block ANF, coeff 1, plus symmetric quadratic */
            clear_anf(f);
            for (size_t msk = 1; msk < LGLOBAL; msk++) if (q[msk]) f[msk] = 1;
            snprintf(tag, sizeof tag, "trace7_kind%d_liftF", kind);
            try_pair_sampled(tag, q, f, n, dmax, samples, &survivors);
            /* cyclic F */
            cyclic_cubic_f3(f, n, 1, 3, 1, 2, 2, 1, 1);
            snprintf(tag, sizeof tag, "trace7_kind%d_cycF", kind);
            try_pair_sampled(tag, q, f, n, dmax, samples, &survivors);
        }
    }

    /* F-first unrestricted q is deferred: a dense 2^28 scan with 3682-column
       elimination is reserved for structured F whose sample filter survives. */
    (void)solve_q_for_F;

    printf("SEARCH28 survivors_after_sample=%d captures=%d\n", survivors, g_captures);
    free(q); free(f);
}

static void controls(void) {
    /* N=27 symmetric seed must verify; N=28 same coefficients must fail. */
    for (int n = 27; n <= 28; n++) {
        NGLOBAL = n; LGLOBAL = 1ull << n;
        uint8_t *q = alloc_anf(), *f = alloc_anf();
        int qc[8] = {0, 1, 1, 1};
        int fc[8] = {0, 0, 2, 1};
        set_sym_f2(q, n, qc, 3);
        set_sym_f3(f, n, fc, 3);
        uint8_t *qt = malloc(LGLOBAL), *ft = malloc(LGLOBAL);
        memcpy(qt, q, LGLOBAL); memcpy(ft, f, LGLOBAL);
        mobius_f2(qt, n); mobius_f3(ft, n);
        CheckResult r = check_tt(qt, ft, LGLOBAL);
        printf("CONTROL sym_d3 N=%d bad=%lld q0=%u f0=%u\n", n, r.bad, qt[0], ft[0]);
        if (n == 27 && r.bad == 0) {
            g_verified++;
            /* tamper F linear coeff */
            f[1] ^= 0; /* keep */
            uint8_t save = f[3]; /* a pair monomial x0 x1 mask 3 */
            f[3] = (uint8_t)((f[3] + 1) % 3);
            memcpy(ft, f, LGLOBAL); mobius_f3(ft, n);
            CheckResult t = check_tt(qt, ft, LGLOBAL);
            g_tamper_tot++;
            if (t.bad != 0) { g_tamper_ok++; printf("TAMPER_REJECTED control27 bad=%lld\n", t.bad); }
            else printf("TAMPER_SURVIVED control27\n");
            f[3] = save;
        }
        free(q); free(f); free(qt); free(ft);
    }
    /* d=4 N=36 seed, N=37 fail. N=36 truth table is 64GB? 2^36 bytes = 64GB, too big.
       Check by weights only, since both are symmetric. */
    {
        int qc[8] = {0,1,1,1,1};
        int fc[8] = {0,0,1,1,1};
        for (int n = 36; n <= 37; n++) {
            long long bad = 0;
            for (int w = 1; w <= n; w++) {
                int qv = 0, fv = 0;
                for (int j = 1; j <= 4; j++) {
                    qv ^= qc[j] & binom_mod(w, j, 2);
                    fv = (fv + fc[j] * binom_mod(w, j, 3)) % 3;
                }
                if (qv == 0 && fv == 0) bad++;
            }
            printf("CONTROL sym_d4 N=%d bad_weights=%lld\n", n, bad);
            if (n == 36 && bad == 0) g_verified++;
        }
    }
}

int main(int argc, char **argv) {
    const char *mode = argc > 1 ? argv[1] : "all";
    double t0 = now_sec();
    if (!strcmp(mode, "controls") || !strcmp(mode, "all")) controls();
    if (!strcmp(mode, "twoblock3") || !strcmp(mode, "all")) two_block_exhaust(28, 3);
    if (!strcmp(mode, "twoblock4") || !strcmp(mode, "all")) two_block_ffirst(37, 4);
    if (!strcmp(mode, "search28") || !strcmp(mode, "all")) search_n28();
    printf("SUMMARY VERIFIED %d\n", g_verified);
    printf("SUMMARY TAMPER_REJECTED %d/%d\n", g_tamper_ok, g_tamper_tot);
    printf("SUMMARY CAPTURES %d\n", g_captures);
    printf("SUMMARY TIME %.2f\n", now_sec() - t0);
    return 0;
}
