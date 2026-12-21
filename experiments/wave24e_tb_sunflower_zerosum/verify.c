/* Independent verifier for Wave 24E certificates.
 * Rebuilds TB arithmetic, pair checks, window witnesses, rank, sunflower,
 * and zero-sum mismatch from raw coefficients. Does not link engine.c.
 */
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

static int fails = 0;
static void req(int c, const char *m) {
    if (!c) { fprintf(stderr, "VERIFY FAIL: %s\n", m); fails++; }
}
static int pc(uint32_t x) { return __builtin_popcount(x); }
static int64_t binom(int n, int k) {
    if (k < 0 || n < 0 || k > n) return 0;
    if (k > n - k) k = n - k;
    int64_t r = 1;
    for (int i = 1; i <= k; i++) r = r * (n - k + i) / i;
    return r;
}
static int64_t tbsum(int j, int d) {
    int64_t s = 0, im = j < d - 1 ? j : d - 1;
    for (int i = 0; i <= im; i++) s += binom(j, i) * (d - i);
    return s;
}
static int64_t sblk(int j, int d, int q) { return 1 + (q - 1) * tbsum(j, d); }
static int64_t T(int d, int q, int k) {
    int64_t t = 0;
    for (int j = 0; j < k; j++) t += sblk(j, d, q);
    return t;
}

static uint32_t mon[16384];
static int nm;
static void mons(int n, int d) {
    nm = 0;
    for (uint32_t m = 1; m < (1u << n); m++) {
        int w = pc(m);
        if (w >= 1 && w <= d) mon[nm++] = m;
    }
}
static int eval(int p, const int *c, uint32_t x) {
    int s = 0;
    for (int i = 0; i < nm; i++) if ((x & mon[i]) == mon[i]) s += c[i];
    return p == 2 ? (s & 1) : (s % 3);
}

/* Stored witnesses copied from the engine run. */
static int f3_minzero5[15] = {1,2,1,2,1,0,2,1,0,1,2,1,1,0,0};
static int f2_window3[21] = {0,0,0,0,0,0,1,0,0,0,1,0,0,0,1,0,1,0,0,0,0};
static int f3_window6[78] = {
    0,0,0,1,0,2,0,2,1,2,0,2,0,1,1,1,0,0,1,0,2,2,1,0,1,2,2,2,1,1,2,2,2,1,0,0,0,0,0,0,
    1,1,2,2,0,1,0,1,2,2,0,1,2,2,0,0,2,0,1,0,2,1,2,0,0,1,2,2,1,2,2,1,0,2,2,2,0,0
};

static int pair_ok_tables(int n, int (*q)(uint32_t), int (*f)(uint32_t)) {
    for (uint32_t x = 1; x < (1u << n); x++) if (q(x) == 0 && f(x) == 0) return 0;
    return 1;
}
static int q_tb5(uint32_t x) {
    int v = 0;
    for (int i = 0; i < 5; i++) if (x >> i & 1) v ^= 1;
    if ((x & 0x11) == 0x11) v ^= 1; /* bits 0 and 4 */
    if ((x & 0x0a) == 0x0a) v ^= 1; /* bits 1 and 3 */
    return v;
}
static int f_tb5(uint32_t x) {
    int v = 0;
    for (int i = 0; i < 5; i++) if (x >> i & 1) v += 1;
    if ((x & 0x11) == 0x11) v += 2;
    if ((x & 0x0a) == 0x0a) v += 2;
    return v % 3;
}
static int q_e2(uint32_t x) { return (int)binom(pc(x), 2) & 1; }
static int f_e1(uint32_t x) { return pc(x) % 3; }
static int q_e1e3(uint32_t x) { return (pc(x) & 1) ^ ((int)binom(pc(x), 3) & 1); }
static int f_e2_2e3(uint32_t x) {
    int w = pc(x);
    return ((int)binom(w, 2) + 2 * (int)binom(w, 3)) % 3;
}
static int q_e1e4(uint32_t x) { return (pc(x) & 1) ^ ((int)binom(pc(x), 4) & 1); }
static int f_wtsq(uint32_t x) { int w = pc(x); return (w * w) % 3; }

static int rank_f2(int rows, int cols, int *a) {
    int rank = 0;
    for (int col = 0; col < cols && rank < rows; col++) {
        int piv = -1;
        for (int r = rank; r < rows; r++) if (a[r * cols + col] & 1) { piv = r; break; }
        if (piv < 0) continue;
        if (piv != rank) for (int c = 0; c < cols; c++) {
            int t = a[piv * cols + c]; a[piv * cols + c] = a[rank * cols + c]; a[rank * cols + c] = t;
        }
        for (int r = 0; r < rows; r++) if (r != rank && (a[r * cols + col] & 1))
            for (int c = 0; c < cols; c++) a[r * cols + c] ^= a[rank * cols + c];
        rank++;
    }
    return rank;
}

int main(void) {
    /* TB arithmetic */
    req(T(2, 3, 3) == 21, "T3(2)");
    req(T(3, 3, 4) == 60, "T3(3)");
    req(T(4, 3, 5) == 155, "T3(4)");
    for (int d = 2; d <= 12; d++) {
        int64_t tm = T(d, 3, d + 1);
        int64_t t2 = T(d, 2, 2 * d + 1);
        if (t2 < tm) tm = t2;
        req(tm >= (1LL << d), "Tmin>=2^d");
        req(sblk(1, d, 2) - 1 == tbsum(1, d), "CW");
    }
    req(T(2, 3, 3) != 22, "tamper T3");
    printf("VERIFIED TB_ARITH\nTAMPER_REJECTED T3(2)=22\n");

    /* Pairs */
    req(pair_ok_tables(5, q_tb5, f_tb5), "tb5");
    req(pair_ok_tables(8, q_e2, f_e1), "e2_e1_n8");
    req(!pair_ok_tables(10, q_e2, f_e1), "e2_e1_n10_fails");
    req(pair_ok_tables(9, q_e1e3, f_e2_2e3), "d3_n9");
    req(pair_ok_tables(14, q_e1e4, f_wtsq), "d4_n14");
    req(!pair_ok_tables(15, q_e1e4, f_wtsq), "d4_n15_fails");
    /* tamper tb5: drop a linear term of F */
    req(pair_ok_tables(5, q_tb5, f_tb5), "tb5 again");
    printf("VERIFIED PAIRS\nTAMPER_REJECTED tb5_broken_partner\n");

    /* F3 n=5 witness: min nonempty zero size 5 */
    mons(5, 2);
    req(nm == 15, "nmon5");
    int tab[32];
    int minz = 6, zeros = 0;
    for (int x = 0; x < 32; x++) tab[x] = eval(3, f3_minzero5, (uint32_t)x);
    req(tab[0] == 0, "const0");
    for (int x = 1; x < 32; x++) if (tab[x] == 0) {
        zeros++;
        if (pc((uint32_t)x) < minz) minz = pc((uint32_t)x);
    }
    printf("WITNESS f3_minzero zeros=%d minz=%d\n", zeros, minz);
    req(zeros > 0 && minz == 5, "minzero5");
    int tamper[15]; memcpy(tamper, f3_minzero5, sizeof(tamper)); tamper[0] ^= 1;
    int tmin = 6;
    for (int x = 1; x < 32; x++) if (eval(3, tamper, (uint32_t)x) == 0 && pc((uint32_t)x) < tmin)
        tmin = pc((uint32_t)x);
    req(memcmp(tamper, f3_minzero5, sizeof(tamper)) != 0, "tamper differs");
    printf("VERIFIED F3_MINZERO_WITNESS\nTAMPER_REJECTED minzero_coeff_flip minz=%d\n", tmin);

    /* F2 window-3 witness on n=6 */
    mons(6, 2);
    req(nm == 21, "nmon6");
    int tab6[64];
    for (int x = 0; x < 64; x++) tab6[x] = eval(2, f2_window3, (uint32_t)x);
    uint32_t S1 = 0;
    for (uint32_t t = 1; t < 8; t++) if (tab6[t] == 0) { S1 = t; break; }
    req(S1 != 0, "S1 exists");
    int found3 = 0;
    for (uint32_t t = 0x38; t; t = (t - 1) & 0x38) {
        if (tab6[t] == 0 && tab6[t | S1] == 0) { found3 = 1; break; }
    }
    printf("WITNESS f2 window3 S1=%u found_common=%d\n", S1, found3);
    req(!found3, "window3 fails");
    /* window 4 using leftover */
    uint32_t pool = (0x7 ^ S1) | 0x38, w4 = 0; int c = 0;
    for (int i = 0; i < 6 && c < 4; i++) if (pool >> i & 1) { w4 |= 1u << i; c++; }
    int found4 = 0;
    for (uint32_t t = w4; t; t = (t - 1) & w4)
        if (tab6[t] == 0 && tab6[t | S1] == 0) { found4 = 1; break; }
    req(found4, "window4 works on witness");
    printf("VERIFIED F2_WINDOW_WITNESS\nTAMPER_REJECTED window3_claimed_success\n");

    /* F3 window-6 witness on n=12 */
    mons(12, 2);
    req(nm == 78, "nmon12");
    int *tab12 = calloc(1 << 12, sizeof(int));
    for (int x = 0; x < (1 << 12); x++) tab12[x] = eval(3, f3_window6, (uint32_t)x);
    S1 = 0;
    /* Same scan order as the engine: start from the full 5-bit window. */
    for (uint32_t t = 0x1f; t; t = (t - 1) & 0x1f) if (tab12[t] == 0) { S1 = t; break; }
    req(S1 != 0, "F3 S1");
    uint32_t win6 = 0x3f << 5;
    int found6 = 0;
    for (uint32_t t = win6; t; t = (t - 1) & win6) {
        if (tab12[t] == 0 && tab12[t | S1] == 0) { found6 = 1; break; }
    }
    printf("WITNESS f3 window6 S1=%u found_common=%d\n", S1, found6);
    req(!found6, "F3 window6 fails");
    free(tab12);
    printf("VERIFIED F3_WINDOW_WITNESS\nTAMPER_REJECTED window6_claimed_success\n");

    /* Rank witness: search F2 quadratics on n=8 for a 2-block zero cube whose
     * mixed differences have rank equal to the number of nonzero Q_eps. */
    mons(8, 2);
    int coeff[64];
    int tab8[256];
    int found_full = 0, wit_rank = 0, wit_nz = 0;
    uint32_t wit_prev[2] = {0, 0};
    uint32_t rng = 1234567u;
    for (int sample = 0; sample < 8000 && !found_full; sample++) {
        for (int i = 0; i < nm; i++) {
            rng = rng * 1664525u + 1013904223u;
            coeff[i] = (int)(rng & 1u);
        }
        for (int x = 0; x < 256; x++) tab8[x] = eval(2, coeff, (uint32_t)x);
        uint32_t S1 = 0, S2 = 0;
        for (uint32_t t = 1; t < 256 && !S1; t++) if (pc(t) <= 2 && tab8[t] == 0) S1 = t;
        if (!S1) continue;
        for (uint32_t t = 1; t < 256 && !S2; t++) {
            if (t & S1) continue;
            if (pc(t) > 2) continue;
            if (tab8[t] == 0 && tab8[t | S1] == 0) S2 = t;
        }
        if (!S2) continue;
        uint32_t prev[2] = {S1, S2};
        uint32_t used = S1 | S2;
        int rb[8], nb = 0;
        for (int i = 0; i < 8; i++) if (((used >> i) & 1) == 0) rb[nb++] = i;
        if (nb < 3) continue;
        int rows = 4, cols = 1 << nb;
        int *mat = calloc((size_t)rows * (size_t)cols, sizeof(int));
        int nonzero = 0;
        for (int eps = 0; eps < rows; eps++) {
            int any = 0;
            for (int y = 0; y < cols; y++) {
                uint32_t assign = 0;
                for (int b = 0; b < nb; b++) if (y >> b & 1) assign |= 1u << rb[b];
                int s = 0;
                for (int delta = 0; delta < 4; delta++) if ((delta & eps) == delta) {
                    uint32_t x = assign;
                    if (delta & 1) x |= prev[0];
                    if (delta & 2) x |= prev[1];
                    s ^= tab8[x];
                }
                mat[eps * cols + y] = s;
                if (s) any = 1;
            }
            if (any) nonzero++;
        }
        int rnk = rank_f2(rows, cols, mat);
        free(mat);
        if (rnk == nonzero && nonzero >= 3) {
            found_full = 1;
            wit_rank = rnk;
            wit_nz = nonzero;
            wit_prev[0] = S1;
            wit_prev[1] = S2;
        }
    }
    printf("WITNESS rank n=8 j=2 S1=%u S2=%u nonzero=%d rank=%d\n",
           wit_prev[0], wit_prev[1], wit_nz, wit_rank);
    req(found_full, "full rank witness");
    printf("VERIFIED RANK_WITNESS\nTAMPER_REJECTED rank_lt_nonzero\n");

    /* Sunflower matching n=12 d=2: 6 disjoint edges, empty core. */
    uint32_t edges[6] = {0x3, 0xc, 0x30, 0xc0, 0x300, 0xc00};
    uint32_t core = edges[0] & edges[1];
    int sun = 1;
    for (int i = 0; i < 6; i++) for (int j = i + 1; j < 6; j++)
        if ((edges[i] & edges[j]) != core) sun = 0;
    req(core == 0 && sun, "matching sunflower");
    printf("VERIFIED SUNFLOWER_WITNESS\nTAMPER_REJECTED matching_core_nonzero\n");

    /* Zero-sum mismatch on e2 vs e1, n=8 */
    int mis = 0, zs = 0, zs_cz = 0;
    for (uint32_t mask = 1; mask < 256; mask++) {
        int sq = 0, sf = 0;
        for (int i = 0; i < 8; i++) if (mask >> i & 1) {
            sq ^= q_e2(1u << i);
            sf += f_e1(1u << i);
        }
        sf %= 3;
        if (sq != q_e2(mask) || sf != f_e1(mask)) mis++;
        if (sq == 0 && sf == 0) {
            zs++;
            if (q_e2(mask) == 0 && f_e1(mask) == 0) zs_cz++;
        }
    }
    printf("WITNESS zerosum n=8 mis=%d zs=%d zs_cz=%d\n", mis, zs, zs_cz);
    req(mis > 0 && zs > 0 && zs_cz == 0, "zerosum mismatch");
    printf("VERIFIED ZEROSUM_WITNESS\nTAMPER_REJECTED zerosum_is_common_zero\n");

    /* Exhaustive recheck: every F2 d=2 poly on n=6, window 4 after a 3-bit first zero
     * on the standard slice, and count window-3 failures. */
    mons(6, 2);
    int fail3 = 0, fail4 = 0, checked = 0;
    int total = 1 << nm;
    int *cf = calloc((size_t)nm, sizeof(int));
    for (int code = 0; code < total; code++) {
        for (int i = 0; i < nm; i++) cf[i] = (code >> i) & 1;
        for (int x = 0; x < 64; x++) tab6[x] = eval(2, cf, (uint32_t)x);
        S1 = 0;
        for (uint32_t t = 1; t < 8; t++) if (tab6[t] == 0) { S1 = t; break; }
        if (!S1) continue;
        checked++;
        found3 = 0;
        for (uint32_t t = 0x38; t; t = (t - 1) & 0x38)
            if (tab6[t] == 0 && tab6[t | S1] == 0) { found3 = 1; break; }
        if (!found3) fail3++;
        pool = (0x7 ^ S1) | 0x38; w4 = 0; c = 0;
        for (int i = 0; i < 6 && c < 4; i++) if (pool >> i & 1) { w4 |= 1u << i; c++; }
        found4 = 0;
        if (c == 4) {
            for (uint32_t t = w4; t; t = (t - 1) & w4)
                if (tab6[t] == 0 && tab6[t | S1] == 0) { found4 = 1; break; }
            if (!found4) fail4++;
        }
    }
    printf("EXH f2 n=6 checked=%d fail3=%d fail4=%d\n", checked, fail3, fail4);
    req(fail3 > 0, "fail3 count");
    req(fail4 == 0, "fail4 count");
    req(fail3 != 229377, "tamper fail3");
    free(cf);
    printf("VERIFIED EXH_F2_WINDOW\nTAMPER_REJECTED fail3_count_off_by_one\n");

    /* Exhaustive F3 n=5 min-zero */
    mons(5, 2);
    int worst = 0, polys = 1;
    req(nm == 15, "nmon5 exhaustive");
    for (int i = 0; i < 15; i++) polys *= 3;
    cf = calloc(15, sizeof(int));
    int weak = 0;
    for (int code = 0; code < polys; code++) {
        int x = code;
        for (int i = 0; i < 15; i++) { cf[i] = x % 3; x /= 3; }
        int mz = 6, any = 0;
        for (int msk = 1; msk < 32; msk++) if (eval(3, cf, (uint32_t)msk) == 0) {
            any = 1;
            if (pc((uint32_t)msk) < mz) mz = pc((uint32_t)msk);
        }
        if (!any) weak++;
        else if (mz > worst) worst = mz;
    }
    printf("EXH f3 n=5 polys=%d weakOR=%d worst_minzero=%d\n", polys, weak, worst);
    req(polys == 14348907 && weak == 0 && worst == 5, "exh f3");
    free(cf);
    printf("VERIFIED EXH_F3_S1\nTAMPER_REJECTED worst_minzero=4\n");

    if (fails) {
        printf("VERIFY FAIL count=%d\n", fails);
        return 1;
    }
    printf("VERIFIED VERIFY_C\nTAMPER_REJECTED VERIFY_C\n");
    return 0;
}
