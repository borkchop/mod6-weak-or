/* Fast code-spectrum scan for degree-d weak-OR via binary linear codes.
 *
 * q and F are elementary-symmetric of degree <= d in the code bits.
 * A hit means every nonzero codeword weight is covered.
 *
 * Build: gcc -O3 -march=native -o fast_code_scan fast_code_scan.c
 */
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

enum { MAXN = 28, MAXS = 64, MAXW = 96 };

static int C2[MAXW][8], C3[MAXW][8];
static int PAIR_Q[256][8], PAIR_F[256][8], NPAIRS, DEG;

static uint64_t rng_state = 0x9E3779B97F4A7C15ULL;
static uint64_t rnd(void) {
    uint64_t x = rng_state;
    x ^= x >> 12; x ^= x << 25; x ^= x >> 27;
    rng_state = x * 0x2545F4914F6CDD1DULL;
    return x;
}

static int binom_small(int n, int k) {
    if (k < 0 || k > n || n < 0) return 0;
    int r = 1;
    for (int i = 1; i <= k; i++) r = r * (n - k + i) / i;
    return r;
}

static void init_binom(void) {
    for (int n = 0; n < MAXW; n++)
        for (int k = 0; k < 8; k++) {
            int b = binom_small(n, k);
            C2[n][k] = b & 1;
            C3[n][k] = b % 3;
        }
}

static void init_pairs(int d) {
    DEG = d;
    NPAIRS = 0;
    int nq = 1 << d, nf = 1;
    for (int i = 0; i < d; i++) nf *= 3;
    for (int qi = 1; qi < nq; qi++)
        for (int fi = 1; fi < nf; fi++) {
            int x = fi;
            for (int k = 0; k < d; k++) {
                PAIR_Q[NPAIRS][k] = (qi >> k) & 1;
                PAIR_F[NPAIRS][k] = x % 3;
                x /= 3;
            }
            NPAIRS++;
        }
}

static int covers(const uint8_t *occ, int maxw, int *pid) {
    for (int p = 0; p < NPAIRS; p++) {
        int ok = 1;
        for (int w = 1; w <= maxw; w++) if (occ[w]) {
            int qv = 0, fv = 0;
            for (int k = 1; k <= DEG; k++) {
                if (PAIR_Q[p][k - 1]) qv ^= C2[w][k];
                fv += PAIR_F[p][k - 1] * C3[w][k];
            }
            if (!qv && (fv % 3) == 0) { ok = 0; break; }
        }
        if (ok) { *pid = p; return 1; }
    }
    return 0;
}

static int rank_rows(int N, int s, const uint64_t *rows) {
    uint64_t tmp[MAXN];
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

static void spectrum(int N, const uint64_t *rows, uint8_t *occ, int *maxw) {
    memset(occ, 0, MAXW);
    occ[0] = 1;
    *maxw = 0;
    uint64_t y = 0, prev = 0, limit = 1ULL << N;
    for (uint64_t x = 1; x < limit; x++) {
        uint64_t g = x ^ (x >> 1);
        int bit = __builtin_ctzll(g ^ prev);
        y ^= rows[bit];
        int w = __builtin_popcountll(y);
        if (w < MAXW) occ[w] = 1;
        if (w > *maxw) *maxw = w;
        prev = g;
    }
}

static void print_hit(const char *name, int d, int N, int s, int pid,
                      const uint8_t *occ, int maxw) {
    printf("HIT %s d=%d N=%d s=%d pair=%d\nQ", name, d, N, s, pid);
    for (int k = 0; k < d; k++) if (PAIR_Q[pid][k]) printf(" e%d", k + 1);
    printf("\nF");
    for (int k = 0; k < d; k++) if (PAIR_F[pid][k]) printf(" %d*e%d", PAIR_F[pid][k], k + 1);
    printf("\nweights");
    for (int w = 0; w <= maxw; w++) if (occ[w]) printf(" %d", w);
    printf("\n");
    fflush(stdout);
}

static int try_rows(const char *name, int N, int s, uint64_t *rows, int verbose) {
    if (rank_rows(N, s, rows) != N) return 0;
    uint8_t occ[MAXW];
    int maxw = 0, pid = -1;
    spectrum(N, rows, occ, &maxw);
    if (covers(occ, maxw, &pid)) {
        print_hit(name, DEG, N, s, pid, occ, maxw);
        return 1;
    }
    if (verbose) {
        printf("MISS %s N=%d s=%d maxw=%d\n", name, N, s, maxw);
        fflush(stdout);
    }
    return 0;
}

/* GF(2^m) */
static int gf_mul(int a, int b, int m, int prim) {
    int res = 0, hi = 1 << m;
    while (b) {
        if (b & 1) res ^= a;
        b >>= 1;
        a <<= 1;
        if (a & hi) a ^= prim;
    }
    return res;
}
static int gf_pow(int e, int m, int prim) {
    int a = 1, alpha = 2, mod = (1 << m) - 1;
    e %= mod; if (e < 0) e += mod;
    while (e--) a = gf_mul(a, alpha, m, prim);
    return a;
}

/* Narrow-sense BCH generator polynomial for designed distance delta.
 * Roots alpha, alpha^2, ..., alpha^{delta-1} plus conjugates. */
static int bch_genpoly(int m, int prim, int delta, int *g, int *deg_out) {
    int n = (1 << m) - 1;
    uint8_t need[128];
    memset(need, 0, sizeof need);
    for (int i = 1; i < delta; i++) {
        int e = i % n;
        for (int k = 0; k < m; k++) {
            need[e] = 1;
            e = (e * 2) % n;
        }
    }
    /* cyclotomic product: start with g=1, multiply minimal polynomials */
    int poly[128];
    memset(poly, 0, sizeof poly);
    poly[0] = 1;
    int deg = 0;
    uint8_t used[128];
    memset(used, 0, sizeof used);
    for (int e = 0; e < n; e++) if (need[e] && !used[e]) {
        /* minimal polynomial of alpha^e: orbit under Frobenius */
        int orbit[16], os = 0, x = e;
        do { orbit[os++] = x; used[x] = 1; x = (x * 2) % n; } while (x != e && os < 16);
        /* multiply poly by product (z - alpha^{orbit}) in GF(2)[z] */
        /* compute minpoly coefficients by evaluating elementary? brute for m<=6 */
        /* Use linear algebra: minpoly is the least poly with given root.
           For small m, interpolate from orbit using that coeffs in F2. */
        int mp[16];
        memset(mp, 0, sizeof mp);
        mp[0] = 1;
        int md = 0;
        for (int t = 0; t < os; t++) {
            int root = gf_pow(orbit[t], m, prim);
            /* mp *= (z + root) over GF(2^m), but result must land in F2 */
            int nxt[16];
            memset(nxt, 0, sizeof nxt);
            for (int i = 0; i <= md; i++) {
                nxt[i] ^= gf_mul(mp[i], root, m, prim);
                nxt[i + 1] ^= mp[i];
            }
            md++;
            memcpy(mp, nxt, sizeof mp);
        }
        int mpf2[16];
        for (int i = 0; i <= md; i++) mpf2[i] = mp[i] & 1; /* should be 0 or 1 */
        /* multiply */
        int np[128];
        memset(np, 0, sizeof np);
        for (int i = 0; i <= deg; i++) if (poly[i])
            for (int j = 0; j <= md; j++) if (mpf2[j])
                np[i + j] ^= 1;
        deg += md;
        memcpy(poly, np, sizeof np);
    }
    memcpy(g, poly, sizeof(int) * (size_t)(deg + 1));
    *deg_out = deg;
    return n;
}

static int prim_poly(int m) {
    switch (m) {
        case 3: return 0xB;
        case 4: return 0x13;
        case 5: return 0x25;
        case 6: return 0x43;
        default: return 0;
    }
}

/* Systematic generator of cyclic code: rows are x^i * g(x), i=0..k-1, length n. */
static int cyclic_generator(int n, const int *g, int gdeg, uint64_t *rows) {
    int k = n - gdeg;
    if (n > 64 || k > 64 || k < 1) return -1;
    for (int i = 0; i < k; i++) {
        uint64_t row = 0;
        for (int j = 0; j <= gdeg; j++) if (g[j]) row |= 1ULL << (i + j);
        rows[i] = row;
    }
    return k;
}

static void shorten_first(int *N, int s, uint64_t *rows) {
    /* drop messages with first coordinate? shorten code: take rows 1..N-1 and
       puncture? Standard shortening: keep codewords with 0 in a coordinate,
       then puncture that coordinate. For generator, more work. Skip. */
    (void)N; (void)s; (void)rows;
}

int main(int argc, char **argv) {
    init_binom();
    int d = argc > 1 ? atoi(argv[1]) : 3;
    int N = argc > 2 ? atoi(argv[2]) : 28;
    int mode = argc > 3 ? atoi(argv[3]) : 0;
    init_pairs(d);
    clock_t t0 = clock();
    uint64_t rows[MAXN];
    int hits = 0, tried = 0;
    printf("fast_code_scan d=%d N=%d pairs=%d\n", d, N, NPAIRS);

    /* identity */
    for (int i = 0; i < N; i++) rows[i] = 1ULL << i;
    tried++; hits += try_rows("identity", N, N, rows, 1);

    /* BCH / cyclic codes with dimension >= N: take first N generator rows if k>=N */
    for (int m = 4; m <= 6; m++) {
        int prim = prim_poly(m);
        int n = (1 << m) - 1;
        for (int delta = 3; delta <= n; delta += 2) {
            int g[128], gdeg = 0;
            bch_genpoly(m, prim, delta, g, &gdeg);
            uint64_t full[64];
            int k = cyclic_generator(n, g, gdeg, full);
            if (k < N) continue;
            for (int i = 0; i < N; i++) rows[i] = full[i];
            char name[80];
            snprintf(name, sizeof name, "BCH_m%d_dlt%d_k%d", m, delta, k);
            tried++;
            hits += try_rows(name, N, n, rows, 1);
            /* also last N rows */
            for (int i = 0; i < N; i++) rows[i] = full[k - N + i];
            snprintf(name, sizeof name, "BCH_m%d_dlt%d_k%d_tail", m, delta, k);
            tried++;
            hits += try_rows(name, N, n, rows, 0);
            if (hits) goto done;
            if ((clock() - t0) / CLOCKS_PER_SEC > 50) goto after_bch;
        }
    }
after_bch:

    /* RM(r,m) prefixes / tails if dim>=N and length<=64 */
    for (int m = 3; m <= 6; m++) {
        int len = 1 << m;
        if (len > 64) continue;
        for (int r = 0; r <= m; r++) {
            uint64_t rm[64];
            int dim = 0;
            for (int t = 0; t < len; t++) {
                if (__builtin_popcount(t) > r) continue;
                uint64_t row = 0;
                for (int u = 0; u < len; u++)
                    if ((u & t) == t) row |= 1ULL << u;
                rm[dim++] = row;
            }
            if (dim < N) continue;
            for (int i = 0; i < N; i++) rows[i] = rm[i];
            char name[64];
            snprintf(name, sizeof name, "RM(%d,%d)_pre", r, m);
            tried++; hits += try_rows(name, N, len, rows, 1);
            for (int i = 0; i < N; i++) rows[i] = rm[dim - N + i];
            snprintf(name, sizeof name, "RM(%d,%d)_tail", r, m);
            tried++; hits += try_rows(name, N, len, rows, 0);
            /* punctured RM */
            for (int i = 0; i < N; i++) {
                uint64_t v = rm[i];
                rows[i] = (v >> 1); /* drop coordinate 0 */
            }
            snprintf(name, sizeof name, "RM(%d,%d)_pre_p0", r, m);
            tried++; hits += try_rows(name, N, len - 1, rows, 0);
            if (hits) goto done;
        }
    }

    /* random [s,N] codes and identity-plus-columns */
    {
        int budget = (mode == 1) ? 200 : 800;
        for (int s = N; s <= N + 12 && s <= 64; s++) {
            int local = 0;
            for (int tr = 0; tr < budget; tr++) {
                if (tr < budget / 2) {
                    for (int i = 0; i < N; i++) rows[i] = 1ULL << i;
                    for (int c = N; c < s; c++) {
                        uint64_t mask = rnd() & ((N == 64) ? ~0ULL : ((1ULL << N) - 1ULL));
                        if (!mask) mask = 1;
                        for (int i = 0; i < N; i++)
                            if ((mask >> i) & 1ULL) rows[i] |= 1ULL << c;
                    }
                } else {
                    uint64_t smask = (s == 64) ? ~0ULL : ((1ULL << s) - 1ULL);
                    for (int i = 0; i < N; i++) {
                        rows[i] = rnd() & smask;
                        if (!rows[i]) rows[i] = 1ULL << (i % s);
                    }
                }
                tried++;
                if (try_rows("rand", N, s, rows, 0)) { local++; hits++; goto done; }
                if ((clock() - t0) / CLOCKS_PER_SEC > 165) goto done;
            }
            printf("rand/s=%d tried_local=%d hits=%d time=%.2fs\n", s, budget, local,
                   (double)(clock() - t0) / CLOCKS_PER_SEC);
            fflush(stdout);
        }
    }

done:
    printf("SUMMARY hits=%d tried=%d time=%.2fs\n", hits, tried,
           (double)(clock() - t0) / CLOCKS_PER_SEC);
    return hits ? 0 : 1;
}
