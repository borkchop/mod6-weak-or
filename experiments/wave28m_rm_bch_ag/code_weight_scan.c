/* Code-weight weak-OR scan.
 *
 * Build an injective linear map L : F2^N -> F2^s (a binary [s,N] code).
 * q and F are degree-d elementary-symmetric functions of the s code bits,
 * hence functions of Hamming weight. Degree in the N message bits is <= d.
 *
 * A pair works iff every nonzero occurring weight is covered:
 *   q(w) != 0 or F(w) != 0.
 *
 * Build: gcc -O3 -march=native -o code_weight_scan code_weight_scan.c
 */
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

static int C2[128][8];
static int C3[128][8];

static int binom_small(int n, int k) {
    if (k < 0 || n < 0 || k > n) return 0;
    int r = 1;
    for (int i = 1; i <= k; i++) r = r * (n - k + i) / i;
    return r;
}

static void init_binom(void) {
    for (int n = 0; n < 128; n++)
        for (int k = 0; k < 8; k++) {
            int b = binom_small(n, k);
            C2[n][k] = b & 1;
            C3[n][k] = b % 3;
        }
}

static uint64_t rng_state = 0xC0FFEE123456789ULL;
static uint64_t rnd(void) {
    uint64_t x = rng_state;
    x ^= x >> 12; x ^= x << 25; x ^= x >> 27;
    rng_state = x;
    return x * 0x2545F4914F6CDD1DULL;
}

/* Cover test: exists degree-d symmetric pair covering weight set. */
static int cover_weights(int d, const uint8_t *occ, int maxw,
                         int *qbest, int *fbest) {
    int nq = 1 << d;
    int nf = 1;
    for (int i = 0; i < d; i++) nf *= 3;
    int q[8], f[8];
    for (int qi = 1; qi < nq; qi++) {
        for (int k = 0; k < d; k++) q[k] = (qi >> k) & 1;
        for (int fi = 1; fi < nf; fi++) {
            int x = fi;
            for (int k = 0; k < d; k++) { f[k] = x % 3; x /= 3; }
            int ok = 1;
            for (int w = 1; w <= maxw; w++) if (occ[w]) {
                int qv = 0, fv = 0;
                for (int k = 1; k <= d; k++) {
                    if (q[k - 1]) qv ^= C2[w][k];
                    fv += f[k - 1] * C3[w][k];
                }
                if (qv == 0 && (fv % 3) == 0) { ok = 0; break; }
            }
            if (ok) {
                memcpy(qbest, q, sizeof(int) * (size_t)d);
                memcpy(fbest, f, sizeof(int) * (size_t)d);
                return 1;
            }
        }
    }
    return 0;
}

static void print_occ(const uint8_t *occ, int maxw) {
    printf(" weights");
    for (int w = 0; w <= maxw; w++) if (occ[w]) printf(" %d", w);
    printf("\n");
}

/* Gray-code enumeration of all codewords of a systematic-or-not generator.
 * cols[j] is the j-th column as an N-bit mask (N<=31 here).
 */
static int spectrum_enum(int N, int s, const uint32_t *cols, uint8_t *occ, int *maxw) {
    memset(occ, 0, 128);
    *maxw = 0;
    uint32_t y = 0;
    uint32_t prev = 0;
    uint32_t limit = 1u << N;
    occ[0] = 1;
    for (uint32_t x = 1; x < limit; x++) {
        uint32_t g = x ^ (x >> 1);
        uint32_t diff = g ^ prev;
        int bit = __builtin_ctz(diff);
        y ^= cols[bit]; /* wait: cols indexed by coordinate of MESSAGE, not bit of column */
        /* We store generator rows: row i is s-bit? N can be 28, s up to 64.
           Use a different representation below. */
        (void)y;
        prev = g;
        break;
    }
    (void)s;
    return 0;
}

/* rows[i] = i-th generator row, as array of s bits packed in uint64_t (s<=64). */
static void spectrum_rows(int N, int s, const uint64_t *rows, uint8_t *occ, int *maxw) {
    memset(occ, 0, 128);
    *maxw = 0;
    occ[0] = 1;
    uint64_t y = 0;
    uint64_t prevg = 0;
    uint64_t limit = 1ULL << N;
    for (uint64_t x = 1; x < limit; x++) {
        uint64_t g = x ^ (x >> 1);
        uint64_t diff = g ^ prevg;
        int bit = __builtin_ctzll(diff);
        y ^= rows[bit];
        int w = __builtin_popcountll(y);
        occ[w] = 1;
        if (w > *maxw) *maxw = w;
        prevg = g;
    }
    (void)s;
}

static int rank_rows(int N, int s, uint64_t *rows) {
    uint64_t tmp[64];
    memcpy(tmp, rows, sizeof(uint64_t) * (size_t)N);
    int rank = 0;
    for (int col = 0; col < s && rank < N; col++) {
        int piv = -1;
        for (int i = rank; i < N; i++)
            if ((tmp[i] >> col) & 1ULL) { piv = i; break; }
        if (piv < 0) continue;
        uint64_t t = tmp[rank]; tmp[rank] = tmp[piv]; tmp[piv] = t;
        for (int i = 0; i < N; i++)
            if (i != rank && ((tmp[i] >> col) & 1ULL)) tmp[i] ^= tmp[rank];
        rank++;
    }
    return rank;
}

/* Identity code padded with extra zero columns does not help. */

static void make_identity(int N, uint64_t *rows, int *s) {
    *s = N;
    for (int i = 0; i < N; i++) rows[i] = 1ULL << i;
}

/* Append a random parity column, or a structured extra column. */
static void add_column(int N, uint64_t *rows, int s, uint32_t colmask) {
    for (int i = 0; i < N; i++)
        if ((colmask >> i) & 1u) rows[i] |= 1ULL << s;
}

/* Simplex columns of dimension k: all nonzero vectors, bits in low k positions, shifted by off. */
static int simplex_rows(int k, int off, uint64_t *rows) {
    /* message length k, length 2^k-1 */
    for (int i = 0; i < k; i++) rows[i] = 0;
    int s = 0;
    for (int v = 1; v < (1 << k); v++) {
        for (int i = 0; i < k; i++)
            if ((v >> i) & 1) rows[i] |= 1ULL << (off + s);
        s++;
    }
    return s;
}

/* RM(r,m) generator: monomials of degree <= r on m bits. Message length = dim.
 * Coordinate u in 0..2^m-1. Row for monomial mask t has a 1 at u iff t subset of u.
 */
static int rm_rows(int r, int m, uint64_t *rows, int *Nout) {
    int coords = 1 << m;
    if (coords > 64) return -1;
    int N = 0;
    for (int t = 0; t < (1 << m); t++) {
        if (__builtin_popcount(t) > r) continue;
        uint64_t row = 0;
        for (int u = 0; u < coords; u++)
            if ((u & t) == t) row |= 1ULL << u;
        rows[N++] = row;
    }
    *Nout = N;
    return coords;
}

/* Dual of RM is RM. Puncture coordinate 0 (the all-eval origin) etc. */

static void puncture(int N, uint64_t *rows, int s, int drop) {
    uint64_t lowmask = (drop == 0) ? 0 : ((1ULL << drop) - 1ULL);
    for (int i = 0; i < N; i++) {
        uint64_t lo = rows[i] & lowmask;
        uint64_t hi = rows[i] >> (drop + 1);
        rows[i] = lo | (hi << drop);
    }
    (void)s;
}

/* BCH / cyclic codes via generator polynomial over F2.
 * Primitive length n=2^m-1. We'll build cyclic codes from roots.
 * For scan we use a simpler construction: parity-check from BCH designed distance.
 */

/* GF(2^m) mul */
static int gf_mul(int a, int b, int m, int prim) {
    int res = 0;
    int hi = 1 << m;
    while (b) {
        if (b & 1) res ^= a;
        b >>= 1;
        a <<= 1;
        if (a & hi) a ^= prim;
    }
    return res;
}

static int gf_pow_alpha(int e, int m, int prim) {
    int a = 1;
    int alpha = 2; /* x */
    e %= ((1 << m) - 1);
    if (e < 0) e += (1 << m) - 1;
    while (e--) a = gf_mul(a, alpha, m, prim);
    return a;
}

/* Check whether a candidate generator matrix works for degree d. */
static int try_code(const char *name, int d, int N, int s, uint64_t *rows,
                    int verbose) {
    if (N > 28) return 0; /* enumerator limit */
    if (rank_rows(N, s, rows) != N) {
        if (verbose) printf("SKIP %s rank<%d\n", name, N);
        return 0;
    }
    uint8_t occ[128];
    int maxw = 0;
    spectrum_rows(N, s, rows, occ, &maxw);
    int q[8], f[8];
    int ok = cover_weights(d, occ, maxw, q, f);
    if (ok || verbose) {
        printf("%s %s d=%d N=%d s=%d maxw=%d\n", ok ? "HIT" : "MISS", name, d, N, s, maxw);
        if (ok || verbose > 1) print_occ(occ, maxw);
        if (ok) {
            printf("Q");
            for (int k = 0; k < d; k++) if (q[k]) printf(" e%d", k + 1);
            printf("\nF");
            for (int k = 0; k < d; k++) if (f[k]) printf(" %d*e%d", f[k], k + 1);
            printf("\n");
        }
        fflush(stdout);
    }
    return ok;
}

int main(int argc, char **argv) {
    init_binom();
    int d = argc > 1 ? atoi(argv[1]) : 3;
    int N = argc > 2 ? atoi(argv[2]) : 28;
    clock_t t0 = clock();
    uint64_t rows[64];
    int hits = 0;

    /* 1. identity baseline */
    int s;
    make_identity(N, rows, &s);
    hits += try_code("identity", d, N, s, rows, 1);

    /* 2. identity plus extra random / low-weight columns: [N+t, N] codes */
    for (int extra = 1; extra <= 8; extra++) {
        int local_hits = 0;
        int trials = extra <= 3 ? 400 : 120;
        for (int tr = 0; tr < trials; tr++) {
            make_identity(N, rows, &s);
            for (int e = 0; e < extra; e++) {
                uint32_t mask;
                if (tr < 40) {
                    /* structured: single bit, pair, or all-1 */
                    if (e == 0 && tr % 3 == 0) mask = 1u; 
                    else if (tr % 3 == 1) mask = (1u << (tr % N)) | (1u << ((tr / N + 1) % N));
                    else mask = (N == 32) ? 0xffffffffu : ((1u << N) - 1u);
                    mask ^= (uint32_t)rnd(); /* mix a bit after first structured */
                    if (tr < 8) {
                        if (tr == 0) mask = (N >= 32) ? 0xffffffffu : ((1u << N) - 1u);
                        else mask = (1u << ((tr - 1) % N));
                    }
                } else {
                    mask = (uint32_t)rnd();
                    if (N < 32) mask &= (1u << N) - 1u;
                    if (!mask) mask = 1;
                }
                add_column(N, rows, s, mask);
                s++;
            }
            char name[64];
            snprintf(name, sizeof name, "I%d+x%d#%d", N, extra, tr);
            if (try_code(name, d, N, s, rows, 0)) { local_hits++; hits++; break; }
        }
        printf("extra=%d hits_this_family=%d time=%.2fs\n", extra, local_hits,
               (double)(clock() - t0) / CLOCKS_PER_SEC);
        fflush(stdout);
        if ((double)(clock() - t0) / CLOCKS_PER_SEC > 170) goto done;
    }

    /* 3. random full generator [s,N] */
    for (int ss = N; ss <= N + 10; ss++) {
        int local = 0;
        for (int tr = 0; tr < 80; tr++) {
            for (int i = 0; i < N; i++) {
                rows[i] = rnd() & ((ss == 64) ? ~0ULL : ((1ULL << ss) - 1ULL));
                if (!rows[i]) rows[i] = 1ULL << (i % ss);
            }
            char name[64];
            snprintf(name, sizeof name, "rand_s%d#%d", ss, tr);
            if (try_code(name, d, N, ss, rows, 0)) { local++; hits++; break; }
        }
        printf("rand s=%d localhits=%d time=%.2fs\n", ss, local,
               (double)(clock() - t0) / CLOCKS_PER_SEC);
        if ((double)(clock() - t0) / CLOCKS_PER_SEC > 170) goto done;
    }

    /* 4. RM families with N clipped: take first N independent rows of RM(r,m) if dim>=N */
    for (int m = 3; m <= 6; m++) {
        for (int r = 1; r <= m; r++) {
            uint64_t rm[64];
            int dim = 0;
            int len = rm_rows(r, m, rm, &dim);
            if (len < 0 || dim < N) continue;
            /* take N rows: prefer higher degree monomials mixed with linear */
            for (int i = 0; i < N; i++) rows[i] = rm[i];
            char name[64];
            snprintf(name, sizeof name, "RM(%d,%d)_prefix", r, m);
            hits += try_code(name, d, N, len, rows, 1);
            /* puncture one coordinate */
            if (len > 1) {
                for (int i = 0; i < N; i++) rows[i] = rm[i];
                puncture(N, rows, len, 0);
                snprintf(name, sizeof name, "RM(%d,%d)_punct0", r, m);
                hits += try_code(name, d, N, len - 1, rows, 1);
            }
            if ((double)(clock() - t0) / CLOCKS_PER_SEC > 170) goto done;
        }
    }

    /* 5. simplex of dim k plus identity padding to reach N, if k<=6 so simplex length 63 */
    for (int k = 3; k <= 6; k++) {
        int slen = (1 << k) - 1;
        if (k > N) continue;
        uint64_t simp[8];
        simplex_rows(k, 0, simp);
        /* direct sum: identity on N-k bits, simplex on k bits. Total length (N-k)+slen */
        int nI = N - k;
        int ss = nI + slen;
        if (ss > 64) continue;
        for (int i = 0; i < nI; i++) rows[i] = 1ULL << i;
        for (int i = 0; i < k; i++) rows[nI + i] = simp[i] << nI;
        char name[64];
        snprintf(name, sizeof name, "I%d+S%d", nI, k);
        hits += try_code(name, d, N, ss, rows, 1);
        /* puncture simplex */
        for (int drop = 0; drop < slen && drop < 4; drop++) {
            for (int i = 0; i < nI; i++) rows[i] = 1ULL << i;
            for (int i = 0; i < k; i++) rows[nI + i] = simp[i] << nI;
            puncture(N, rows, ss, nI + drop);
            snprintf(name, sizeof name, "I%d+S%d_p%d", nI, k, drop);
            hits += try_code(name, d, N, ss - 1, rows, 0);
        }
        if ((double)(clock() - t0) / CLOCKS_PER_SEC > 170) goto done;
    }

    /* 6. even-weight / parity extensions */
    for (int extra_kind = 0; extra_kind < 3; extra_kind++) {
        make_identity(N, rows, &s);
        uint32_t mask = (extra_kind == 0) ? ((N >= 32) ? 0xffffffffu : ((1u << N) - 1u))
                        : (extra_kind == 1) ? 1u
                        : ((1u << (N / 2)) - 1u);
        add_column(N, rows, s, mask);
        s++;
        char name[64];
        snprintf(name, sizeof name, "parity_kind%d", extra_kind);
        hits += try_code(name, d, N, s, rows, 1);
    }

done:
    printf("TOTAL_HITS %d time=%.2fs\n", hits, (double)(clock() - t0) / CLOCKS_PER_SEC);
    return hits ? 0 : 1;
}
