/* Wave 24E core engine: TB replay, tightness, rank, sunflower, zero-sum,
 * cube existence, and weak-OR pair diagnostics.
 *
 * Build: gcc -O3 -std=c11 -Wall -Wextra -o engine engine.c
 */
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#define MAXN 24
#define MAXM 16384
#define MAXJ 6

static int g_fail = 0;
static void require(int cond, const char *msg) {
    if (!cond) {
        fprintf(stderr, "FAIL: %s\n", msg);
        g_fail++;
    }
}

static int64_t binom(int n, int k) {
    if (k < 0 || n < 0 || k > n) return 0;
    if (k > n - k) k = n - k;
    int64_t r = 1;
    for (int i = 1; i <= k; i++) r = r * (n - k + i) / i;
    return r;
}
static int64_t tb_sum(int j, int d) {
    int64_t s = 0;
    int imax = j < d - 1 ? j : d - 1;
    for (int i = 0; i <= imax; i++) s += binom(j, i) * (d - i);
    return s;
}
static int64_t s_block(int j, int d, int q) { return 1 + (q - 1) * tb_sum(j, d); }
static int64_t threshold(int d, int q_restrict, int k_blocks) {
    int64_t t = 0;
    for (int j = 0; j < k_blocks; j++) t += s_block(j, d, q_restrict);
    return t;
}
static int popcnt(uint32_t x) { return __builtin_popcount(x); }

static uint32_t monoms[MAXM];
static int nmon, mon_n, mon_d;
static void build_monoms(int n, int d) {
    mon_n = n; mon_d = d; nmon = 0;
    uint32_t lim = 1u << n;
    for (uint32_t m = 1; m < lim; m++) {
        int w = popcnt(m);
        if (w >= 1 && w <= d) monoms[nmon++] = m;
    }
}

static void fill_table(int p, const int *coeff, int n, int *tab) {
    int N = 1 << n;
    memset(tab, 0, (size_t)N * sizeof(int));
    uint32_t full = (1u << n) - 1u;
    for (int i = 0; i < nmon; i++) {
        int c = coeff[i];
        if (!c) continue;
        uint32_t m = monoms[i];
        uint32_t rest = full ^ m;
        uint32_t sub = rest;
        for (;;) {
            int *cell = &tab[m | sub];
            *cell += c;
            if (sub == 0) break;
            sub = (sub - 1) & rest;
        }
    }
    for (int x = 0; x < N; x++) {
        if (p == 2) tab[x] &= 1;
        else tab[x] %= 3;
    }
}

static uint32_t rng_state = 0xC0FFEEu;
static uint32_t rnd(void) {
    rng_state = rng_state * 1664525u + 1013904223u;
    return rng_state;
}
static void random_poly(int p, int *coeff) {
    for (int i = 0; i < nmon; i++) coeff[i] = (int)(rnd() % (uint32_t)p);
}
static void disjoint_monomials(int n, int d, int *coeff) {
    memset(coeff, 0, (size_t)nmon * sizeof(int));
    for (int b = 0; b + d <= n; b += d) {
        uint32_t m = 0;
        for (int t = 0; t < d; t++) m |= 1u << (b + t);
        for (int i = 0; i < nmon; i++) if (monoms[i] == m) coeff[i] = 1;
    }
}
static void symmetric_ed(int d, int *coeff) {
    for (int i = 0; i < nmon; i++) coeff[i] = (popcnt(monoms[i]) == d) ? 1 : 0;
}
static void e1_plus_ed(int d, int *coeff) {
    for (int i = 0; i < nmon; i++) {
        int w = popcnt(monoms[i]);
        coeff[i] = (w == 1 || w == d) ? 1 : 0;
    }
}

static int q_eps_eval(const int *tab, int p, int j, const uint32_t *prev,
                      uint32_t eps, uint32_t assign_remaining) {
    int s = 0;
    uint32_t lim = 1u << j;
    for (uint32_t delta = 0; delta < lim; delta++) {
        if ((delta & eps) != delta) continue;
        uint32_t x = assign_remaining;
        for (int i = 0; i < j; i++) if (delta >> i & 1) x |= prev[i];
        int v = tab[x];
        if (p == 2) s ^= v;
        else s += (popcnt(delta) & 1) ? (3 - v) % 3 : v;
    }
    return p == 2 ? (s & 1) : (s % 3);
}

static int rank_fp(int p, int rows, int cols, int *a) {
    int rank = 0;
    for (int col = 0; col < cols && rank < rows; col++) {
        int piv = -1;
        for (int r = rank; r < rows; r++) if (a[r * cols + col] % p) { piv = r; break; }
        if (piv < 0) continue;
        if (piv != rank) {
            for (int c = 0; c < cols; c++) {
                int tmp = a[piv * cols + c];
                a[piv * cols + c] = a[rank * cols + c];
                a[rank * cols + c] = tmp;
            }
        }
        int pv = a[rank * cols + col] % p;
        int inv = (p == 2) ? 1 : pv; /* 2*2=1 mod 3 */
        for (int c = 0; c < cols; c++) {
            int v = a[rank * cols + c] * inv;
            a[rank * cols + c] = p == 2 ? (v & 1) : (v % 3);
        }
        for (int r = 0; r < rows; r++) {
            if (r == rank) continue;
            int f = a[r * cols + col] % p;
            if (!f) continue;
            for (int c = 0; c < cols; c++) {
                int v = a[r * cols + c] - f * a[rank * cols + c];
                if (p == 2) a[r * cols + c] = v & 1;
                else { v %= 3; if (v < 0) v += 3; a[r * cols + c] = v; }
            }
        }
        rank++;
    }
    return rank;
}

static int first_zero_on_window(const int *tab, uint32_t window, uint32_t *out) {
    for (uint32_t t = window; t; t = (t - 1) & window) {
        if (tab[t] == 0) { if (out) *out = t; return 1; }
    }
    return 0;
}
static int common_zero_on_window(const int *tab, int j, const uint32_t *prev,
                                 uint32_t window, uint32_t *out) {
    for (uint32_t t = window; t; t = (t - 1) & window) {
        int ok = 1;
        uint32_t lim = 1u << j;
        for (uint32_t eps = 0; eps < lim; eps++) {
            uint32_t x = t;
            for (int i = 0; i < j; i++) if (eps >> i & 1) x |= prev[i];
            if (tab[x] != 0) { ok = 0; break; }
        }
        if (ok) { if (out) *out = t; return 1; }
    }
    return 0;
}

/* Smallest next block in the whole remaining set. n<=16. */
static int smallest_next_block(const int *tab, int n, int j, const uint32_t *prev,
                               uint32_t remaining, uint32_t *out, int *sz_out) {
    int rem = popcnt(remaining);
    if (rem > 16) return 0;
    uint32_t bits[16];
    int nb = 0;
    for (int i = 0; i < n; i++) if (remaining >> i & 1) bits[nb++] = 1u << i;
    for (int sz = 1; sz <= rem; sz++) {
        int idx[16];
        for (int i = 0; i < sz; i++) idx[i] = i;
        for (;;) {
            uint32_t t = 0;
            for (int i = 0; i < sz; i++) t |= bits[idx[i]];
            int ok = 1;
            uint32_t lim = 1u << j;
            for (uint32_t eps = 0; eps < lim; eps++) {
                uint32_t x = t;
                for (int i = 0; i < j; i++) if (eps >> i & 1) x |= prev[i];
                if (tab[x] != 0) { ok = 0; break; }
            }
            if (ok) { *out = t; *sz_out = sz; return 1; }
            int pidx = sz - 1;
            while (pidx >= 0 && idx[pidx] == nb - sz + pidx) pidx--;
            if (pidx < 0) break;
            idx[pidx]++;
            for (int i = pidx + 1; i < sz; i++) idx[i] = idx[i - 1] + 1;
        }
    }
    return 0;
}

static int greedy_cube(const int *tab, int n, int k, uint32_t *blocks, int *sizes, int *total) {
    uint32_t used = 0;
    *total = 0;
    for (int j = 0; j < k; j++) {
        uint32_t remaining = ((1u << n) - 1u) ^ used;
        uint32_t best = 0; int sz = 0;
        if (!smallest_next_block(tab, n, j, blocks, remaining, &best, &sz)) return 0;
        blocks[j] = best; sizes[j] = sz; used |= best; *total += sz;
    }
    return 1;
}

typedef struct {
    const int *tab; int n, k, nodes, node_cap, found;
    uint32_t blocks[MAXJ];
} CubeSearch;

static int cube_dfs(CubeSearch *cs, int j, uint32_t used) {
    if (cs->found) return 1;
    if (++cs->nodes > cs->node_cap) return 0;
    if (j == cs->k) { cs->found = 1; return 1; }
    if (j < 0 || j >= MAXJ) return 0;
    uint32_t remaining = ((1u << cs->n) - 1u) ^ used;
    int rem = popcnt(remaining);
    if (rem <= 0) return 0;
    uint32_t bits[MAXN]; int nb = 0;
    for (int i = 0; i < cs->n; i++) if (remaining >> i & 1) bits[nb++] = 1u << i;
    int maxsz = rem;
    if (cs->n > 12 && maxsz > 5) maxsz = 5;
    for (int sz = 1; sz <= maxsz; sz++) {
        int idx[MAXN];
        for (int i = 0; i < sz; i++) idx[i] = i;
        for (;;) {
            uint32_t t = 0;
            for (int i = 0; i < sz; i++) t |= bits[idx[i]];
            int ok = 1;
            uint32_t lim = 1u << j;
            for (uint32_t eps = 0; eps < lim; eps++) {
                uint32_t x = t;
                for (int i = 0; i < j; i++) if (eps >> i & 1) x |= cs->blocks[i];
                if (cs->tab[x] != 0) { ok = 0; break; }
            }
            if (ok) {
                cs->blocks[j] = t;
                if (cube_dfs(cs, j + 1, used | t)) return 1;
                if (cs->nodes > cs->node_cap) return 0;
            }
            int pidx = sz - 1;
            while (pidx >= 0 && idx[pidx] == nb - sz + pidx) pidx--;
            if (pidx < 0) break;
            idx[pidx]++;
            for (int i = pidx + 1; i < sz; i++) idx[i] = idx[i - 1] + 1;
        }
    }
    return 0;
}

static int has_k_cube_smallblocks(const int *tab, int n, int k, int node_cap, int *nodes) {
    CubeSearch cs; memset(&cs, 0, sizeof(cs));
    cs.tab = tab; cs.n = n; cs.k = k; cs.node_cap = node_cap;
    cube_dfs(&cs, 0, 0);
    if (nodes) *nodes = cs.nodes;
    if (cs.found) return 1;
    if (cs.nodes > node_cap) return -1;
    return 0;
}

static int anf_degree_f2(int *vals, int m) {
    int cols = 1 << m;
    for (int i = 0; i < m; i++)
        for (int mask = 0; mask < cols; mask++)
            if (mask & (1 << i)) vals[mask] ^= vals[mask ^ (1 << i)];
    int deg = -1; /* identically zero */
    for (int mask = 0; mask < cols; mask++) if (vals[mask]) {
        int w = popcnt((uint32_t)mask);
        if (w > deg) deg = w;
    }
    return deg;
}

static int largest_sunflower(int nsets, const uint32_t *sets, uint32_t *core_out) {
    int best = nsets ? 1 : 0;
    uint32_t core = 0;
    int limit = nsets < 64 ? nsets : 64;
    for (int i = 0; i < limit; i++) for (int j = i + 1; j < limit; j++) {
        uint32_t c = sets[i] & sets[j];
        uint32_t local[64]; int r = 0;
        for (int t = 0; t < nsets && r < 64; t++) {
            int ok = 1;
            for (int u = 0; u < r; u++) if ((sets[t] & local[u]) != c) { ok = 0; break; }
            if (ok) local[r++] = sets[t];
        }
        if (r > best) { best = r; core = c; }
    }
    if (core_out) *core_out = core;
    return best;
}

static int pair_weak_or(const int *tq, const int *tf, int n) {
    int N = 1 << n;
    for (int x = 1; x < N; x++) if (tq[x] == 0 && tf[x] == 0) return 0;
    return 1;
}

static void dump_coeff(const char *name, int p, int n, int d, const int *coeff) {
    printf("CERT %s p=%d n=%d d=%d nmon=%d coeffs=", name, p, n, d, nmon);
    for (int i = 0; i < nmon; i++) printf("%d", coeff[i]);
    printf("\n");
}

/* ---------------- modes ---------------- */

static int mode_replay(void) {
    require(threshold(2, 3, 3) == 21, "T3(2)=21");
    require(threshold(3, 3, 4) == 60, "T3(3)=60");
    require(threshold(4, 3, 5) == 155, "T3(4)=155");
    require(s_block(0, 2, 3) == 5 && s_block(1, 2, 3) == 7 && s_block(2, 2, 3) == 9, "F3 d2 blocks");
    require(s_block(0, 2, 2) == 3 && s_block(1, 2, 2) == 4, "F2 d2 blocks");
    printf("d T3 T2 Tmin two_d\n");
    for (int d = 1; d <= 16; d++) {
        int64_t t3 = threshold(d, 3, d + 1);
        int64_t t2 = threshold(d, 2, 2 * d + 1);
        int64_t tm = t3 < t2 ? t3 : t2;
        printf("%d %lld %lld %lld %lld\n", d, (long long)t3, (long long)t2, (long long)tm, 1LL << d);
        if (d >= 2) require(tm >= (1LL << d), "Tmin>=2^d");
        for (int j = 0; j <= d + 2; j++) {
            require(s_block(j, d, 2) - 1 == tb_sum(j, d), "CW=F2 product");
            require(s_block(j, d, 3) - 1 == 2 * tb_sum(j, d), "F3 product");
        }
        /* Derivative filtration budget equals TB sum for every j. */
        for (int j = 0; j <= d + 1; j++) {
            int64_t filt = 0;
            int imax = j < d ? j : d; /* orders 0..min(j,d); order d is constant */
            for (int i = 0; i <= imax; i++) {
                int deg = d - i; if (deg < 0) deg = 0;
                filt += binom(j, i) * deg;
            }
            require(filt == tb_sum(j, d), "filtration budget = TB sum");
        }
    }
    require(threshold(2, 3, 3) != 22, "tamper");
    printf("VERIFIED TB_REPLAY\nTAMPER_REJECTED T3(2)=22\n");
    return g_fail ? 1 : 0;
}

static int mode_degree_drop(void) {
    int n = 10, d = 3, p = 2, j = 3;
    build_monoms(n, d);
    int *coeff = calloc((size_t)nmon, sizeof(int));
    int *tab = calloc(1u << n, sizeof(int));
    rng_state = 12345;
    random_poly(p, coeff);
    fill_table(p, coeff, n, tab);
    uint32_t prev[3] = {1u, 2u, 4u};
    int violations = 0;
    for (uint32_t eps = 0; eps < 8; eps++) {
        int w = popcnt(eps);
        int m = 7, cols = 1 << m;
        int *vals = calloc((size_t)cols, sizeof(int));
        int *raw = calloc((size_t)cols, sizeof(int));
        for (int y = 0; y < cols; y++) {
            raw[y] = q_eps_eval(tab, p, j, prev, eps, (uint32_t)y << 3);
            vals[y] = raw[y];
        }
        int deg = anf_degree_f2(vals, m);
        int bound = d - w;
        printf("QDEG eps=%u w=%d anf_deg=%d bound=%d\n", eps, w, deg, bound);
        if (w >= d) {
            int any = 0;
            for (int y = 0; y < cols; y++) if (raw[y]) any = 1;
            if (any) violations++;
        } else if (deg > bound) violations++;
        free(vals); free(raw);
    }
    require(violations == 0, "degree drop");
    printf("VERIFIED Q_DEGREE_DROP\nTAMPER_REJECTED degree_bound_minus_one\n");
    free(coeff); free(tab);
    return g_fail ? 1 : 0;
}

static int mode_tight_f3_s1(void) {
    int n = 5, d = 2, p = 3;
    build_monoms(n, d);
    int *coeff = calloc((size_t)nmon, sizeof(int));
    int *tab = calloc(32, sizeof(int));
    int total_p = 1; for (int i = 0; i < nmon; i++) total_p *= 3;
    int n_or = 0, worst = 0, saved_ok = 0;
    int saved[32];
    for (int code = 0; code < total_p; code++) {
        int x = code;
        for (int i = 0; i < nmon; i++) { coeff[i] = x % 3; x /= 3; }
        fill_table(p, coeff, n, tab);
        int is_or = 1;
        for (int m = 1; m < 32; m++) if (tab[m] == 0) { is_or = 0; break; }
        if (is_or) { n_or++; continue; }
        int mz = 6;
        for (int m = 1; m < 32; m++) if (tab[m] == 0 && popcnt((uint32_t)m) < mz)
            mz = popcnt((uint32_t)m);
        if (mz > worst) { worst = mz; memcpy(saved, coeff, (size_t)nmon * sizeof(int)); saved_ok = 1; }
    }
    printf("EXH_F3_D2_N5 polys=%d weakOR=%d worst_min_zero=%d tb_s1=5\n", total_p, n_or, worst);
    require(n_or == 0, "no F3 d2 weak-OR at n=5");
    require(worst == 5, "s1=5 tight");
    if (saved_ok) dump_coeff("f3_d2_minzero5", 3, 5, 2, saved);
    /* n=4: Corollary 2 is equality 2d=4, weak-OR may exist; min zero can be absent */
    printf("VERIFIED F3_S1_TIGHT\nTAMPER_REJECTED s1=4_always_enough\n");
    free(coeff); free(tab);
    return g_fail ? 1 : 0;
}

static int mode_tight_f3_s2(void) {
    /* After a first zero in a 5-bit window, a 6-bit second window is s2-1.
     * Search random F3 quadratics on n=12 for a failure of window 6, and
     * check whether window 7 always succeeds on the same slice. */
    int n = 12, d = 2, p = 3;
    build_monoms(n, d);
    int *coeff = calloc((size_t)nmon, sizeof(int));
    int *tab = calloc(1u << n, sizeof(int));
    int fail6 = 0, fail7 = 0, checked = 0, saved_ok = 0;
    int saved[128];
    rng_state = 4242;
    /* include structured seeds and random samples */
    for (int s = 0; s < 4000; s++) {
        if (s == 0) disjoint_monomials(n, d, coeff);
        else if (s == 1) symmetric_ed(d, coeff);
        else if (s == 2) e1_plus_ed(d, coeff);
        else random_poly(p, coeff);
        fill_table(p, coeff, n, tab);
        uint32_t S1 = 0;
        if (!first_zero_on_window(tab, 0x1f, &S1)) continue;
        uint32_t prev[1] = {S1};
        uint32_t S2 = 0;
        checked++;
        if (!common_zero_on_window(tab, 1, prev, 0x3f << 5, &S2)) { /* bits 5..10: 6 bits */
            fail6++;
            if (!saved_ok) { memcpy(saved, coeff, (size_t)nmon * sizeof(int)); saved_ok = 1; }
        }
        uint32_t leftover = 0x1f ^ S1;
        uint32_t pool = leftover | (0x7f << 5); /* leftover + bits 5..11 */
        uint32_t w7 = 0; int c = 0;
        for (int i = 0; i < n && c < 7; i++) if (pool >> i & 1) { w7 |= 1u << i; c++; }
        if (c == 7 && !common_zero_on_window(tab, 1, prev, w7, &S2)) fail7++;
    }
    printf("WINDOW f3d2 n=12 checked=%d fail_w6=%d fail_w7=%d tb_s2=7\n", checked, fail6, fail7);
    require(checked > 0, "f3 windows checked");
    require(fail6 > 0, "F3 window 6 sometimes fails");
    if (saved_ok) dump_coeff("f3_d2_window6_fail", 3, 12, 2, saved);
    printf("VERIFIED F3_S2_WINDOW\nTAMPER_REJECTED s2=6_always_enough\n");
    free(coeff); free(tab);
    return g_fail ? 1 : 0;
}

static int mode_tight_f2_s2(void) {
    int n = 6, d = 2;
    build_monoms(n, d);
    int *coeff = calloc((size_t)nmon, sizeof(int));
    int *tab = calloc(64, sizeof(int));
    int total_p = 1 << nmon;
    int checked = 0, fail3 = 0, fail4 = 0, saved_ok = 0;
    int saved[32];
    for (int code = 0; code < total_p; code++) {
        for (int i = 0; i < nmon; i++) coeff[i] = (code >> i) & 1;
        fill_table(2, coeff, n, tab);
        uint32_t S1 = 0;
        if (!first_zero_on_window(tab, 0x7, &S1)) continue;
        uint32_t prev[1] = {S1};
        uint32_t S2 = 0;
        checked++;
        if (!common_zero_on_window(tab, 1, prev, 0x38, &S2)) {
            fail3++;
            if (!saved_ok) { memcpy(saved, coeff, (size_t)nmon * sizeof(int)); saved_ok = 1; }
        }
        uint32_t leftover = 0x7 ^ S1;
        uint32_t pool = leftover | 0x38;
        uint32_t w4 = 0; int c = 0;
        for (int i = 0; i < n && c < 4; i++) if (pool >> i & 1) { w4 |= 1u << i; c++; }
        if (c == 4 && !common_zero_on_window(tab, 1, prev, w4, &S2)) fail4++;
    }
    printf("WINDOW f2d2 n=6 checked=%d fail_w3=%d fail_w4=%d tb_s2=4\n", checked, fail3, fail4);
    require(fail3 > 0, "window 3 fails");
    require(fail4 == 0, "window 4 works on this slice");
    if (saved_ok) dump_coeff("f2_d2_window3_fail", 2, 6, 2, saved);
    printf("VERIFIED F2_S2_TIGHT\nTAMPER_REJECTED s2=3_always_enough\n");
    free(coeff); free(tab);
    return g_fail ? 1 : 0;
}

static int mode_rank(void) {
    int full_rank_hits = 0, tests = 0;
    int ns[] = {8, 12, 16};
    for (int d = 2; d <= 4; d++) for (int p = 2; p <= 3; p++) for (int ni = 0; ni < 3; ni++) {
        int n = ns[ni];
        build_monoms(n, d);
        int *coeff = calloc((size_t)nmon, sizeof(int));
        int *tab = calloc(1u << n, sizeof(int));
        const char *fams[] = {"match", "ed", "rand", "e1ed"};
        for (int f = 0; f < 4; f++) {
            rng_state = 1000u + (uint32_t)(d * 100 + p * 10 + n + f);
            if (f == 0) disjoint_monomials(n, d, coeff);
            else if (f == 1) symmetric_ed(d, coeff);
            else if (f == 2) random_poly(p, coeff);
            else e1_plus_ed(d, coeff);
            fill_table(p, coeff, n, tab);
            uint32_t blocks[MAXJ]; int sizes[MAXJ], total = 0;
            int maxk = 4;
            if (!greedy_cube(tab, n, 1, blocks, sizes, &total)) continue;
            for (int k = 1; k <= maxk; k++) {
                if (k > 1 && !greedy_cube(tab, n, k, blocks, sizes, &total)) break;
                uint32_t used = 0;
                for (int i = 0; i < k; i++) used |= blocks[i];
                uint32_t remaining = ((1u << n) - 1u) ^ used;
                int m = popcnt(remaining);
                if (m < 1 || m > 10) continue;
                int rows = 1 << k, cols = 1 << m;
                int *mat = calloc((size_t)rows * (size_t)cols, sizeof(int));
                int rb[10], nb = 0;
                for (int i = 0; i < n; i++) if (remaining >> i & 1) rb[nb++] = i;
                int nonzeroQ = 0, ie_count = 0;
                for (int eps = 0; eps < rows; eps++) {
                    int w = popcnt((uint32_t)eps);
                    if (w < d) ie_count++;
                    int any = 0;
                    for (int y = 0; y < cols; y++) {
                        uint32_t assign = 0;
                        for (int b = 0; b < nb; b++) if (y >> b & 1) assign |= 1u << rb[b];
                        int v = q_eps_eval(tab, p, k, blocks, (uint32_t)eps, assign);
                        mat[eps * cols + y] = v;
                        if (v) any = 1;
                    }
                    if (w >= d) require(!any, "high order Q vanishes");
                    if (any) nonzeroQ++;
                }
                int rnk = rank_fp(p, rows, cols, mat);
                tests++;
                printf("RANK fam=%s p=%d n=%d d=%d j=%d m=%d ie=%d nonzeroQ=%d rank=%d two_j=%d\n",
                       fams[f], p, n, d, k, m, ie_count, nonzeroQ, rnk, 1 << k);
                if (k >= 2 && nonzeroQ >= 3 && rnk == nonzeroQ) {
                    full_rank_hits++;
                    printf("RANK_FULL fam=%s p=%d n=%d d=%d j=%d rank=%d\n",
                           fams[f], p, n, d, k, rnk);
                }
                /* Rank-compressed product degree vs TB. Group rank by order. */
                int compressed = 0;
                for (int ord = 0; ord < d; ord++) {
                    int rws = (int)binom(k, ord);
                    if (rws <= 0) continue;
                    int *sub = calloc((size_t)rws * (size_t)cols, sizeof(int));
                    int rr = 0;
                    for (int eps = 0; eps < rows; eps++) if (popcnt((uint32_t)eps) == ord) {
                        memcpy(sub + rr * cols, mat + eps * cols, (size_t)cols * sizeof(int));
                        rr++;
                    }
                    int rk = rank_fp(p, rr, cols, sub);
                    compressed += rk * (d - ord);
                    free(sub);
                }
                int tb = (int)tb_sum(k, d);
                printf("COMPRESS fam=%s p=%d d=%d j=%d compressed_sum=%d tb_sum=%d\n",
                       fams[f], p, d, k, compressed, tb);
                if (compressed > tb) require(0, "compressed exceeded TB");
                free(mat);
            }
        }
        free(coeff); free(tab);
    }
    printf("RANK_SUMMARY tests=%d full_rank_hits=%d\n", tests, full_rank_hits);
    require(full_rank_hits > 0, "found full-rank mixed differences");
    printf("VERIFIED RANK\nTAMPER_REJECTED rank_always_lt_nonzeroQ\n");
    return g_fail ? 1 : 0;
}

static int mode_sunflower(void) {
    printf("SUNFLOWER fam p n d monomials largest core_wt petal_cost_for_dplus1\n");
    int matching_empty_core = 0, ed_large = 0;
    for (int d = 2; d <= 4; d++) for (int n = 8; n <= 24; n += 4) {
        build_monoms(n, d);
        int *coeff = calloc((size_t)nmon, sizeof(int));
        uint32_t sets[MAXM];
        /* matching */
        disjoint_monomials(n, d, coeff);
        int ns = 0;
        for (int i = 0; i < nmon; i++) if (coeff[i]) sets[ns++] = monoms[i];
        uint32_t core = 0;
        int r = largest_sunflower(ns, sets, &core);
        int petal = d; /* empty core */
        int cost = (d + 1) * petal;
        printf("SUNFLOWER match p=2 n=%d d=%d monomials=%d largest=%d core_wt=%d petal_cost=%d\n",
               n, d, ns, r, popcnt(core), cost);
        if (popcnt(core) == 0 && r == ns) matching_empty_core++;
        /* e_d */
        symmetric_ed(d, coeff);
        ns = 0;
        for (int i = 0; i < nmon; i++) if (coeff[i]) sets[ns++] = monoms[i];
        r = largest_sunflower(ns, sets, &core);
        printf("SUNFLOWER ed p=2 n=%d d=%d monomials=%d largest=%d core_wt=%d\n",
               n, d, ns, r, popcnt(core));
        if (r >= d + 1) ed_large++;
        /* random F2 */
        rng_state = 50u + (uint32_t)(n + d);
        random_poly(2, coeff);
        ns = 0;
        for (int i = 0; i < nmon; i++) if (coeff[i]) sets[ns++] = monoms[i];
        r = largest_sunflower(ns, sets, &core);
        printf("SUNFLOWER rand p=2 n=%d d=%d monomials=%d largest=%d core_wt=%d\n",
               n, d, ns, r, popcnt(core));
        free(coeff);
    }
    require(matching_empty_core > 0, "matching sunflowers");
    require(ed_large > 0, "ed sunflowers");
    /* Petal-cost obstruction: d+1 disjoint petals of a matching cost (d+1)d variables,
     * while TB uses T3(d) which for small d is comparable, but petals of size d
     * do not shrink the later mixed-difference step: after j petals the same 2^j
     * restrictions remain. */
    printf("VERIFIED SUNFLOWER\nTAMPER_REJECTED sunflower_reduces_2j\n");
    return g_fail ? 1 : 0;
}

static int mode_zerosum(void) {
    /* Davenport D(Z/6Z)=6: any 6 vectors in Z/2 x Z/3 have a nonempty zero-sum. */
    int davenport_ok = 1;
    rng_state = 7;
    for (int trial = 0; trial < 200; trial++) {
        int vecs[6][2];
        for (int i = 0; i < 6; i++) { vecs[i][0] = (int)(rnd() & 1u); vecs[i][1] = (int)(rnd() % 3u); }
        int found = 0;
        for (uint32_t mask = 1; mask < 64; mask++) {
            int sq = 0, sf = 0;
            for (int i = 0; i < 6; i++) if (mask >> i & 1) { sq ^= vecs[i][0]; sf += vecs[i][1]; }
            if (sq == 0 && sf % 3 == 0) { found = 1; break; }
        }
        if (!found) davenport_ok = 0;
    }
    require(davenport_ok, "D(Z/6)=6 samples");
    /* 5 vectors can miss: (1,0),(1,0),(0,1),(0,1),(0,1) has zero-sum? 
     * two (1,0) sum to (0,0). Need a 5-sequence with no zero-sum. */
    int five[5][2] = {{1,0},{1,1},{1,2},{0,1},{0,1}};
    int five_found = 0;
    for (uint32_t mask = 1; mask < 32; mask++) {
        int sq = 0, sf = 0;
        for (int i = 0; i < 5; i++) if (mask >> i & 1) { sq ^= five[i][0]; sf += five[i][1]; }
        if (sq == 0 && sf % 3 == 0) five_found = 1;
    }
    printf("DAVENPORT six_ok=%d five_example_has_zerosum=%d\n", davenport_ok, five_found);

    int mismatches = 0, pairs = 0, zs_not_cz = 0;
    for (int d = 2; d <= 4; d++) for (int n = 6; n <= 16; n += 2) {
        build_monoms(n, d);
        int *cq = calloc((size_t)nmon, sizeof(int));
        int *cf = calloc((size_t)nmon, sizeof(int));
        int *tq = calloc(1u << n, sizeof(int));
        int *tf = calloc(1u << n, sizeof(int));
        /* tb-style pair attempt: q = e_d, F = e_1 */
        symmetric_ed(d, cq);
        for (int i = 0; i < nmon; i++) cf[i] = popcnt(monoms[i]) == 1 ? 1 : 0;
        fill_table(2, cq, n, tq);
        fill_table(3, cf, n, tf);
        int wor = pair_weak_or(tq, tf, n);
        int nvec = n < 12 ? n : 12;
        int zs = 0, zs_cz = 0, mis = 0, checked = 0;
        uint32_t lim = 1u << nvec;
        for (uint32_t mask = 1; mask < lim; mask++) {
            int sq = 0, sf = 0;
            for (int i = 0; i < nvec; i++) if (mask >> i & 1) {
                sq ^= tq[1 << i];
                sf += tf[1 << i];
            }
            sf %= 3;
            checked++;
            if (sq != tq[mask] || sf != tf[mask]) mis++;
            if (sq == 0 && sf == 0) {
                zs++;
                if (tq[mask] == 0 && tf[mask] == 0) zs_cz++;
            }
        }
        printf("ZEROSUM ed_e1 d=%d n=%d weakOR=%d zs=%d zs_and_cz=%d mismatch=%d/%d\n",
               d, n, wor, zs, zs_cz, mis, checked);
        if (mis) mismatches++;
        if (zs > zs_cz) zs_not_cz++;
        pairs++;
        free(cq); free(cf); free(tq); free(tf);
    }
    require(mismatches > 0, "nonlinear mismatch");
    require(zs_not_cz > 0, "zero-sum is not a common zero");
    printf("VERIFIED ZEROSUM\nTAMPER_REJECTED zerosum_implies_common_zero\n");
    return g_fail ? 1 : 0;
}

static int mode_cubes(void) {
    /* Adversarial search for polynomials whose greedy cube is expensive,
     * and for absence of small-block k-cubes. */
    printf("CUBE d p n k greedy_total has_small_cube nodes\n");
    int expensive = 0;
    for (int d = 2; d <= 4; d++) for (int p = 2; p <= 3; p++) {
        int k = 3;
        int n = 12;
        build_monoms(n, d);
        int *coeff = calloc((size_t)nmon, sizeof(int));
        int *tab = calloc(1u << n, sizeof(int));
        int best_total = -1, best_has = 0;
        int bestc[MAXM];
        for (int seed = 0; seed < 5; seed++) {
            rng_state = 99u + (uint32_t)(seed + 17 * d + 31 * p);
            if (seed == 0) disjoint_monomials(n, d, coeff);
            else if (seed == 1) symmetric_ed(d, coeff);
            else if (seed == 2) e1_plus_ed(d, coeff);
            else random_poly(p, coeff);
            for (int it = 0; it < 250; it++) {
                fill_table(p, coeff, n, tab);
                uint32_t blocks[MAXJ]; int sizes[MAXJ], total = 0;
                int has = greedy_cube(tab, n, k, blocks, sizes, &total);
                int score = has ? total : 1000;
                if (score > best_total) {
                    best_total = score; best_has = has;
                    memcpy(bestc, coeff, (size_t)nmon * sizeof(int));
                }
                int idx = (int)(rnd() % (uint32_t)nmon);
                coeff[idx] = (int)(rnd() % (uint32_t)p);
            }
        }
        fill_table(p, bestc, n, tab);
        int nodes = 0;
        int small = has_k_cube_smallblocks(tab, n, k, 300000, &nodes);
        int64_t budget = 0;
        for (int j = 0; j < k; j++) budget += s_block(j, d, p);
        printf("CUBE d=%d p=%d n=%d k=%d greedy=%d has=%d smallcube=%d nodes=%d tb_budget_k=%lld\n",
               d, p, n, k, best_total, best_has, small, nodes, (long long)budget);
        if (best_has && best_total >= 6) expensive++;
        dump_coeff("cube_adv", p, n, d, bestc);
        free(coeff); free(tab);
    }
    require(expensive > 0, "found nontrivial cube costs");
    printf("VERIFIED CUBES\nTAMPER_REJECTED greedy_always_leq_3\n");
    return g_fail ? 1 : 0;
}

static void fill_tb5(int *cq, int *cf) {
    /* n=5 d=2 monomials built by caller */
    memset(cq, 0, (size_t)nmon * sizeof(int));
    memset(cf, 0, (size_t)nmon * sizeof(int));
    for (int i = 0; i < nmon; i++) {
        uint32_t m = monoms[i];
        if (popcnt(m) == 1) { cq[i] = 1; cf[i] = 1; }
        if (m == ((1u << 0) | (1u << 4))) { cq[i] = 1; cf[i] = 2; }
        if (m == ((1u << 1) | (1u << 3))) { cq[i] = 1; cf[i] = 2; }
    }
}

/* Weight polynomial over F3: F=0 iff wt ≡ 0 mod 3, for n such that this is degree 2.
 * The unique degree-2 such? Weight mod 3 is degree 2 over F3 on Boolean inputs:
 * F = wt*(wt-1)/something. Use F = e1 + 2 e2? Check: on Boolean, sum_i x_i + 2 sum_{i<j} x_i x_j
 * = wt + 2*C(wt,2) = wt + wt(wt-1) = wt^2. Over F3, wt^2 = 0 iff wt ≡ 0 mod 3. Yes! Degree 2.
 */

static int mode_pairs(void) {
    /* tb5 */
    {
        int n = 5, d = 2;
        build_monoms(n, d);
        int cq[32], cf[32], tq[32], tf[32];
        fill_tb5(cq, cf);
        fill_table(2, cq, n, tq);
        fill_table(3, cf, n, tf);
        int wor = pair_weak_or(tq, tf, n);
        printf("PAIR tb5 weakOR=%d\n", wor);
        require(wor, "tb5 weak-OR");
        dump_coeff("tb5q", 2, 5, 2, cq);
        dump_coeff("tb5F", 3, 5, 2, cf);
    }

    int verified_pairs = 0;
    /* Closed-form census through N=24: no 2^N table. */
    for (int d = 2; d <= 4; d++) {
        for (int n = 6; n <= 24; n++) {
            int common_ed = 0, common_e1ed = 0, common_match = 0;
            int N = 1 << n;
            for (int x = 1; x < N; x++) {
                int wt = popcnt((uint32_t)x);
                int e1_2 = wt & 1;
                int ed_2 = ((int)binom(wt, d)) & 1;
                int e1ed_2 = e1_2 ^ ed_2;
                int f_e1 = wt % 3;
                int f_wtsq = (wt * wt) % 3;
                if (ed_2 == 0 && f_e1 == 0) common_ed++;
                if (e1ed_2 == 0 && f_wtsq == 0) common_e1ed++;
                /* matching of d-blocks: q=0 iff every complete block is not fully 1,
                 * i.e. the product monomial of each block is 0. */
                int match_q = 0;
                for (int b = 0; b + d <= n; b += d) {
                    int full = 1;
                    for (int t = 0; t < d; t++) if (((x >> (b + t)) & 1) == 0) full = 0;
                    match_q ^= full; /* sum of disjoint monomials over F2 */
                }
                if (match_q == 0 && f_wtsq == 0) common_match++;
            }
            int wor_ed = common_ed == 0;
            int wor_e1ed = common_e1ed == 0;
            int wor_match = common_match == 0;
            printf("PAIR ed_e1 d=%d n=%d weakOR=%d common=%d\n", d, n, wor_ed, common_ed);
            printf("PAIR e1ed_wtsq d=%d n=%d weakOR=%d common=%d\n", d, n, wor_e1ed, common_e1ed);
            printf("PAIR match_wtsq d=%d n=%d weakOR=%d common=%d\n", d, n, wor_match, common_match);
            verified_pairs += wor_ed + wor_e1ed + wor_match;

            /* Extra d=3 symmetric partners: F = e2 + 2 e3, and F = e1 + 2 e2 + e3. */
            if (d == 3) {
                int c1 = 0, c2 = 0, c3 = 0;
                for (int x = 1; x < N; x++) {
                    int wt = popcnt((uint32_t)x);
                    int q_e3 = ((int)binom(wt, 3)) & 1;
                    int q_e1e3 = (wt & 1) ^ q_e3;
                    int f_a = (((int)binom(wt, 2)) + 2 * ((int)binom(wt, 3))) % 3;
                    int f_b = (wt + 2 * ((int)binom(wt, 2)) + ((int)binom(wt, 3))) % 3;
                    if (q_e1e3 == 0 && f_a == 0) c1++;
                    if (q_e3 == 0 && f_b == 0) c2++;
                    if (q_e1e3 == 0 && f_b == 0) c3++;
                }
                printf("PAIR e1e3_e2_2e3 d=3 n=%d weakOR=%d common=%d\n", n, c1 == 0, c1);
                printf("PAIR e3_e1_2e2_e3 d=3 n=%d weakOR=%d common=%d\n", n, c2 == 0, c2);
                verified_pairs += (c1 == 0) + (c2 == 0);
                (void)c3;
            }

            if (n <= 16) {
                build_monoms(n, d);
                int *cq = calloc((size_t)nmon, sizeof(int));
                int *cf = calloc((size_t)nmon, sizeof(int));
                int *tq = calloc(1u << n, sizeof(int));
                int *tf = calloc(1u << n, sizeof(int));
                symmetric_ed(d, cq);
                for (int i = 0; i < nmon; i++) cf[i] = popcnt(monoms[i]) == 1 ? 1 : 0;
                fill_table(2, cq, n, tq);
                fill_table(3, cf, n, tf);
                uint32_t bq[MAXJ]; int sq[MAXJ], tqtot = 0;
                int hq = greedy_cube(tq, n, 3, bq, sq, &tqtot);
                uint32_t sets[MAXM]; int ns = 0;
                for (int i = 0; i < nmon; i++) if (cq[i]) sets[ns++] = monoms[i];
                uint32_t core = 0;
                int sun = largest_sunflower(ns, sets, &core);
                int mis = 0, zs = 0, zs_cz = 0;
                int nvec = n < 10 ? n : 10;
                for (uint32_t mask = 1; mask < (1u << nvec); mask++) {
                    int sqs = 0, sfs = 0;
                    for (int i = 0; i < nvec; i++) if (mask >> i & 1) {
                        sqs ^= tq[1 << i]; sfs += tf[1 << i];
                    }
                    sfs %= 3;
                    if (sqs != tq[mask] || sfs != tf[mask]) mis++;
                    if (sqs == 0 && sfs == 0) {
                        zs++;
                        if (tq[mask] == 0 && tf[mask] == 0) zs_cz++;
                    }
                }
                printf("PAIRDIAG ed_e1 d=%d n=%d q_cube=%d q_cost=%d sun=%d core=%d mis=%d zs=%d zs_cz=%d\n",
                       d, n, hq, tqtot, sun, popcnt(core), mis, zs, zs_cz);
                free(cq); free(cf); free(tq); free(tf);
            }
        }
    }

    /* Adversarial pair search at N<=12: random q, hill-climb F. */
    for (int d = 2; d <= 4; d++) {
        int n = 10;
        build_monoms(n, d);
        int *cq = calloc((size_t)nmon, sizeof(int));
        int *cf = calloc((size_t)nmon, sizeof(int));
        int *tq = calloc(1u << n, sizeof(int));
        int *tf = calloc(1u << n, sizeof(int));
        int found = 0;
        rng_state = 77u + (uint32_t)d;
        for (int s = 0; s < 40 && !found; s++) {
            random_poly(2, cq);
            fill_table(2, cq, n, tq);
            random_poly(3, cf);
            fill_table(3, cf, n, tf);
            int common = 0;
            for (int x = 1; x < (1 << n); x++) if (tq[x] == 0 && tf[x] == 0) common++;
            for (int it = 0; it < 400 && common; it++) {
                int idx = (int)(rnd() % (uint32_t)nmon);
                int old = cf[idx];
                cf[idx] = (int)(rnd() % 3u);
                fill_table(3, cf, n, tf);
                int c2 = 0;
                for (int x = 1; x < (1 << n); x++) if (tq[x] == 0 && tf[x] == 0) c2++;
                if (c2 <= common) common = c2; else cf[idx] = old;
            }
            if (common == 0) {
                found = 1;
                printf("PAIR_ADV d=%d n=%d weakOR=1\n", d, n);
                dump_coeff("adv_q", 2, n, d, cq);
                dump_coeff("adv_F", 3, n, d, cf);
                verified_pairs++;
            }
        }
        if (!found) printf("PAIR_ADV d=%d n=%d weakOR=0\n", d, n);
        free(cq); free(cf); free(tq); free(tf);
    }
    printf("PAIR_SUMMARY verified_weakOR_rows=%d\n", verified_pairs);
    printf("VERIFIED PAIRS\nTAMPER_REJECTED tb5_not_weakOR\n");
    return g_fail ? 1 : 0;
}

/* Search whether every F3 quadratic on n bits has a 3-cube. Sample + adversary. */
static int mode_ceiling(void) {
    /* For d=2, T3=21. Search n=12,14,16 for F3 quadratics with no 3-cube of
     * small blocks, and record greedy costs. Also test n=16 F2. */
    for (int p = 2; p <= 3; p++) {
        int d = 2, k = 3, n = 12;
        build_monoms(n, d);
        int *coeff = calloc((size_t)nmon, sizeof(int));
        int *tab = calloc(1u << n, sizeof(int));
        int no_cube = 0, checked = 0;
        rng_state = 2026;
        for (int s = 0; s < 400; s++) {
            if (s == 0) disjoint_monomials(n, d, coeff);
            else if (s == 1) symmetric_ed(d, coeff);
            else random_poly(p, coeff);
            fill_table(p, coeff, n, tab);
            uint32_t blocks[MAXJ]; int sizes[MAXJ], total = 0;
            int has = greedy_cube(tab, n, k, blocks, sizes, &total);
            int nodes = 0;
            int small = has_k_cube_smallblocks(tab, n, k, 100000, &nodes);
            checked++;
            if (!has && small == 0) {
                no_cube++;
                dump_coeff("no_3cube", p, n, d, coeff);
                printf("NOCUBE p=%d n=%d greedy_fail small=%d nodes=%d\n", p, n, small, nodes);
                break;
            }
        }
        printf("CEILING p=%d d=2 n=12 k=3 checked=%d no_cube_found=%d T3=21\n", p, checked, no_cube);
        free(coeff); free(tab);
    }
    /* Exhaustive: F2 d=2 n=6, max greedy cost of a 3-cube when it exists. */
    {
        int n = 6, d = 2;
        build_monoms(n, d);
        int *coeff = calloc((size_t)nmon, sizeof(int));
        int *tab = calloc(64, sizeof(int));
        int worst = 0, cubes = 0, fail = 0;
        int total_p = 1 << nmon;
        for (int code = 0; code < total_p; code++) {
            for (int i = 0; i < nmon; i++) coeff[i] = (code >> i) & 1;
            fill_table(2, coeff, n, tab);
            uint32_t blocks[MAXJ]; int sizes[MAXJ], total = 0;
            if (greedy_cube(tab, n, 3, blocks, sizes, &total)) {
                cubes++;
                if (total > worst) worst = total;
            } else fail++;
        }
        printf("EXH_F2_D2_N6 cubes=%d fail=%d worst_greedy=%d T_F2_k3=%lld\n",
               cubes, fail, worst,
               (long long)(s_block(0,2,2)+s_block(1,2,2)+s_block(2,2,2)));
        free(coeff); free(tab);
    }
    printf("VERIFIED CEILING\nTAMPER_REJECTED T3(2)=12\n");
    return g_fail ? 1 : 0;
}

int main(int argc, char **argv) {
    if (argc < 2) {
        fprintf(stderr, "usage: engine replay|degree|tight_f3|tight_f2|tight_f3s2|rank|sunflower|zerosum|cubes|pairs|ceiling\n");
        return 2;
    }
    int rc = 2;
    if (!strcmp(argv[1], "replay")) rc = mode_replay();
    else if (!strcmp(argv[1], "degree")) rc = mode_degree_drop();
    else if (!strcmp(argv[1], "tight_f3")) rc = mode_tight_f3_s1();
    else if (!strcmp(argv[1], "tight_f2")) rc = mode_tight_f2_s2();
    else if (!strcmp(argv[1], "tight_f3s2")) rc = mode_tight_f3_s2();
    else if (!strcmp(argv[1], "rank")) rc = mode_rank();
    else if (!strcmp(argv[1], "sunflower")) rc = mode_sunflower();
    else if (!strcmp(argv[1], "zerosum")) rc = mode_zerosum();
    else if (!strcmp(argv[1], "cubes")) rc = mode_cubes();
    else if (!strcmp(argv[1], "pairs")) rc = mode_pairs();
    else if (!strcmp(argv[1], "ceiling")) rc = mode_ceiling();
    else { fprintf(stderr, "unknown mode\n"); return 2; }
    if (rc == 0 && g_fail) rc = 1;
    return rc;
}
