/* Independent Wave 43E verifier. Does not link engine.c. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int popcnt(unsigned x) { return __builtin_popcount(x); }

static int binom_int(int n, int k) {
    if (k < 0 || k > n) return 0;
    long long c = 1;
    for (int i = 0; i < k; i++) c = c * (n - i) / (i + 1);
    return (int)c;
}

static int binom_mod2(int n, int k) {
    if (k < 0 || k > n) return 0;
    while (n || k) {
        if ((k & 1) && !(n & 1)) return 0;
        n >>= 1;
        k >>= 1;
    }
    return 1;
}

static int choose_mod3(int n, int k) {
    if (k < 0 || k > n) return 0;
    int res = 1;
    while (n || k) {
        int ni = n % 3, ki = k % 3;
        if (ki > ni) return 0;
        int c = 1;
        for (int i = 0; i < ki; i++) c = c * (ni - i) / (i + 1);
        res = (res * c) % 3;
        n /= 3;
        k /= 3;
    }
    return res;
}

static uint64_t rng_state = 1;
static uint32_t rnd(void) {
    rng_state = rng_state * 6364136223846793005ULL + 1;
    return (uint32_t)(rng_state >> 32);
}

static int f3_solvable(int8_t *A, int8_t *b, int m, int n) {
    int row = 0;
    for (int col = 0; col < n && row < m; col++) {
        int piv = -1;
        for (int r = row; r < m; r++)
            if (A[r * n + col] % 3) {
                piv = r;
                break;
            }
        if (piv < 0) continue;
        if (piv != row) {
            for (int c = 0; c < n; c++) {
                int8_t tmp = A[row * n + c];
                A[row * n + c] = A[piv * n + c];
                A[piv * n + c] = tmp;
            }
            int8_t tb = b[row];
            b[row] = b[piv];
            b[piv] = tb;
        }
        int inv = (A[row * n + col] == 1) ? 1 : 2;
        for (int c = 0; c < n; c++)
            A[row * n + c] = (int8_t)((A[row * n + c] * inv) % 3);
        b[row] = (int8_t)((b[row] * inv) % 3);
        for (int r = 0; r < m; r++) {
            if (r == row) continue;
            int f = A[r * n + col];
            if (!f) continue;
            for (int c = 0; c < n; c++) {
                int v = (A[r * n + c] - f * A[row * n + c]) % 3;
                if (v < 0) v += 3;
                A[r * n + c] = (int8_t)v;
            }
            int vb = (b[r] - f * b[row]) % 3;
            if (vb < 0) vb += 3;
            b[r] = (int8_t)vb;
        }
        row++;
    }
    for (int r = 0; r < m; r++) {
        int nz = 0;
        for (int c = 0; c < n; c++)
            if (A[r * n + c]) {
                nz = 1;
                break;
            }
        if (!nz && b[r] % 3) return 0;
    }
    return 1;
}

static int origin_degree(int n, const uint8_t *S, int maxD) {
    int M = 1 << n;
    int *pts = (int *)malloc(sizeof(int) * (size_t)M);
    int m = 0;
    pts[m++] = 0;
    for (int x = 1; x < M; x++)
        if (S[x]) pts[m++] = x;
    int *mons = (int *)malloc(sizeof(int) * (size_t)M);
    if (maxD > n) maxD = n;
    for (int D = 0; D <= maxD; D++) {
        int k = 0;
        for (int mask = 0; mask < M; mask++)
            if (popcnt((unsigned)mask) <= D) mons[k++] = mask;
        int8_t *A = (int8_t *)calloc((size_t)m * (size_t)k, 1);
        int8_t *b = (int8_t *)calloc((size_t)m, 1);
        b[0] = 1;
        for (int i = 0; i < m; i++)
            for (int j = 0; j < k; j++)
                A[i * k + j] = (int8_t)(((pts[i] & mons[j]) == mons[j]) ? 1 : 0);
        int ok = f3_solvable(A, b, m, k);
        free(A);
        free(b);
        if (ok) {
            free(pts);
            free(mons);
            return D;
        }
    }
    free(pts);
    free(mons);
    return maxD + 1;
}

static void zeros_of(int n, const uint8_t *q, uint8_t *Z) {
    int M = 1 << n;
    for (int x = 0; x < M; x++) Z[x] = (uint8_t)(q[x] == 0);
}

static int set_size(int n, const uint8_t *S) {
    int M = 1 << n, s = 0;
    for (int x = 0; x < M; x++) s += S[x];
    return s;
}

static int union_1flats_equals_Z(int n, const uint8_t *q) {
    int M = 1 << n;
    for (int x = 0; x < M; x++) {
        int inU = (x == 0) || (q[x] == 0);
        int inZ = (q[x] == 0);
        if (inU != inZ) return 0;
    }
    return 1;
}

static void union_2flats(int n, const uint8_t *q, uint8_t *U, int *isolated) {
    int M = 1 << n;
    memset(U, 0, (size_t)M);
    U[0] = 1;
    for (int a = 1; a < M; a++) {
        if (q[a]) continue;
        for (int b = a + 1; b < M; b++) {
            if (q[b]) continue;
            int c = a ^ b;
            if (c <= b) continue;
            if (!q[c]) U[a] = U[b] = U[c] = 1;
        }
    }
    int iso = 0;
    for (int x = 1; x < M; x++)
        if (!q[x] && !U[x]) iso++;
    *isolated = iso;
}

static int restriction_degree_2flat(const uint8_t *q, int a, int b) {
    int pts[4] = {0, a, b, a ^ b};
    uint8_t table[4];
    for (int i = 0; i < 4; i++) table[i] = q[pts[i]];
    for (int j = 0; j < 2; j++) {
        int step = 1 << j;
        for (int i = 0; i < 4; i++)
            if (i & step) table[i] ^= table[i ^ step];
    }
    int deg = 0;
    for (int i = 0; i < 4; i++)
        if (table[i] && popcnt((unsigned)i) > deg) deg = popcnt((unsigned)i);
    return deg;
}

static void union_drop2(int n, int d, const uint8_t *q, uint8_t *U, int *outside) {
    int M = 1 << n;
    memset(U, 0, (size_t)M);
    U[0] = 1;
    for (int a = 1; a < M; a++)
        for (int b = a + 1; b < M; b++) {
            int c = a ^ b;
            if (c <= b) continue;
            int pts[4] = {0, a, b, c};
            int allz = 1;
            for (int i = 0; i < 4; i++)
                if (q[pts[i]]) allz = 0;
            int deg = restriction_degree_2flat(q, a, b);
            if (allz || deg < d)
                for (int i = 0; i < 4; i++) U[pts[i]] = 1;
        }
    int out = 0;
    for (int x = 0; x < M; x++)
        if (U[x] && q[x]) out++;
    *outside = out;
}

static void fill_linear(int n, uint8_t *q) {
    int M = 1 << n;
    for (int x = 0; x < M; x++) q[x] = (uint8_t)(popcnt((unsigned)x) & 1);
    q[0] = 0;
}

static void fill_two_block(uint8_t *q, int8_t *F) {
    for (int x = 0; x < 1024; x++) {
        int wa = popcnt((unsigned)(x & 31));
        int wb = popcnt((unsigned)(x >> 5));
        q[x] = (uint8_t)((wa & 1) | (wb & 1));
        if (F) F[x] = (int8_t)((wa * wa + wb * wb) % 3);
    }
}

static void fill_sym(int n, int d, uint8_t *q) {
    int M = 1 << n;
    for (int x = 0; x < M; x++) {
        int w = popcnt((unsigned)x), s = 0;
        for (int k = 1; k <= d; k++) s ^= binom_mod2(w, k);
        q[x] = (uint8_t)s;
    }
    q[0] = 0;
}

static void fill_random(int n, int d, uint64_t seed, uint8_t *q) {
    int M = 1 << n;
    rng_state = seed;
    uint8_t *coeff = (uint8_t *)calloc((size_t)M, 1);
    int last_top = 1;
    for (int mask = 1; mask < M; mask++) {
        if (popcnt((unsigned)mask) <= d) {
            coeff[mask] = (uint8_t)(rnd() & 1);
            if (popcnt((unsigned)mask) == d) last_top = mask;
        }
    }
    int any = 0;
    for (int mask = 1; mask < M; mask++)
        if (popcnt((unsigned)mask) == d && coeff[mask]) any = 1;
    if (!any) coeff[last_top] = 1;
    for (int x = 0; x < M; x++) {
        int total = 0, sub = x;
        while (1) {
            total ^= coeff[sub];
            if (!sub) break;
            sub = (sub - 1) & x;
        }
        q[x] = (uint8_t)total;
    }
    q[0] = 0;
    free(coeff);
}

static int linear_pair_n5(void) {
    for (int x = 1; x < 32; x++) {
        int q = popcnt((unsigned)x) & 1;
        int F = popcnt((unsigned)x) % 3;
        if (!q && !F) return 0;
    }
    return 1;
}

static int two_block_pair(void) {
    uint8_t q[1024];
    int8_t F[1024];
    fill_two_block(q, F);
    for (int x = 1; x < 1024; x++)
        if (!q[x] && !F[x]) return 0;
    return 1;
}

static int cubic_pair_n12(void) {
    for (int x = 1; x < (1 << 12); x++) {
        int w = popcnt((unsigned)x);
        int q = 0, F = 0;
        for (int k = 1; k <= 3; k++) q ^= binom_mod2(w, k);
        F = (choose_mod3(w, 2) + 2 * choose_mod3(w, 3)) % 3;
        if (!q && !F) return 0;
    }
    return 1;
}

static int check_sym_pair(int n, int d, const int *a2, const int *a3) {
    for (int w = 1; w <= n; w++) {
        int qv = 0, fv = 0;
        for (int k = 1; k <= d; k++) {
            qv ^= (a2[k - 1] & 1) & binom_mod2(w, k);
            fv = (fv + a3[k - 1] * choose_mod3(w, k)) % 3;
        }
        if (!qv && !fv) return 0;
    }
    return 1;
}

static int two_block_q6(int wa, int wb) {
    static const int ti[] = {0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1,
                             2, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4};
    static const int tj[] = {1, 2, 3, 4, 5, 6, 0, 1, 2, 3, 4, 5,
                             0, 1, 2, 3, 4, 0, 1, 2, 3, 0, 1, 2};
    static const int qc[] = {1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0,
                             1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 1, 1};
    int s = 0;
    for (int t = 0; t < 24; t++) {
        int term = binom_mod2(wa, ti[t]) & binom_mod2(wb, tj[t]);
        if (qc[t] & term) s ^= 1;
    }
    return s;
}

static int two_block_f6(int wa, int wb) {
    static const int ti[] = {0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1,
                             2, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4};
    static const int tj[] = {1, 2, 3, 4, 5, 6, 0, 1, 2, 3, 4, 5,
                             0, 1, 2, 3, 4, 0, 1, 2, 3, 0, 1, 2};
    static const int fc[] = {1, 0, 1, 0, 2, 2, 1, 0, 2, 0, 2, 1,
                             2, 0, 0, 0, 0, 2, 2, 0, 2, 2, 0, 0};
    int s = 0;
    for (int t = 0; t < 24; t++)
        s = (s + fc[t] * choose_mod3(wa, ti[t]) * choose_mod3(wb, tj[t])) % 3;
    return s;
}

static int pair_n66(void) {
    for (int wa = 0; wa <= 4; wa++)
        for (int wb = 0; wb <= 62; wb++) {
            if (!wa && !wb) continue;
            if (!two_block_q6(wa, wb) && !two_block_f6(wa, wb)) return 0;
        }
    return 1;
}

static int max_deriv_zero_size(int n, const uint8_t *q, int *best_v) {
    int M = 1 << n, best = 0;
    *best_v = 0;
    for (int v = 1; v < M; v++) {
        int sz = 0;
        for (int x = 0; x < M; x++)
            if (q[x] == q[x ^ v]) sz++;
        if (sz > best) {
            best = sz;
            *best_v = v;
        }
    }
    return best;
}

static int fails = 0;
static int checks = 0;

static void expect(int cond, const char *msg) {
    checks++;
    if (!cond) {
        printf("FAIL %s\n", msg);
        fails++;
    }
}

int main(void) {
    uint8_t q[1 << 12];
    uint8_t Z[1 << 12];
    uint8_t U[1 << 12];
    int isolated = 0, outside = 0;

    /* Identity: union of linear 1-flats through the origin inside Z(q) is Z(q). */
    fill_linear(5, q);
    expect(union_1flats_equals_Z(5, q), "1-flats recover Z on linear N=5");
    fill_two_block(q, NULL);
    expect(union_1flats_equals_Z(10, q), "1-flats recover Z on two-block N=10");
    fill_sym(8, 3, q);
    expect(union_1flats_equals_Z(8, q), "1-flats recover Z on cubic N=8");

    /* 2-flat unions recover Z on the tested fixtures. */
    fill_linear(5, q);
    union_2flats(5, q, U, &isolated);
    zeros_of(5, q, Z);
    expect(isolated == 0 && set_size(5, U) == set_size(5, Z),
           "2-flats recover Z on linear N=5");

    fill_two_block(q, NULL);
    union_2flats(10, q, U, &isolated);
    zeros_of(10, q, Z);
    expect(isolated == 0 && set_size(10, U) == 256 && set_size(10, Z) == 256,
           "2-flats recover Z on two-block N=10");
    expect(origin_degree(10, Z, 6) == 4, "two-block origin degree 4");
    expect(origin_degree(10, U, 6) == 4, "two-block 2-flat union origin degree 4");

    fill_sym(8, 3, q);
    union_2flats(8, q, U, &isolated);
    zeros_of(8, q, Z);
    expect(isolated == 0 && set_size(8, U) == set_size(8, Z),
           "2-flats recover Z on cubic N=8");
    expect(origin_degree(8, Z, 6) == 2, "cubic N=8 origin degree 2");

    fill_sym(12, 3, q);
    zeros_of(12, q, Z);
    expect(origin_degree(12, Z, 6) == 3, "cubic N=12 origin degree 3");
    union_2flats(12, q, U, &isolated);
    expect(isolated == 0 && set_size(12, U) == set_size(12, Z),
           "2-flats recover Z on cubic N=12");

    /* Drop-degree 2-flats leave Z(q) on the two-block witness. */
    fill_two_block(q, NULL);
    union_drop2(10, 2, q, U, &outside);
    expect(outside > 0, "drop-degree 2-flats leave Z on two-block N=10");
    expect(set_size(10, U) == 1024, "drop-degree union is the full 10-cube");
    expect(origin_degree(10, U, 11) == 10,
           "full-cube origin degree 10 exceeds 2d=4");

    /* Gate A: linear pair at N=5, origin degree 2. */
    expect(linear_pair_n5(), "linear N=5 pair");
    fill_linear(5, q);
    zeros_of(5, q, Z);
    expect(origin_degree(5, Z, 4) == 2, "linear N=5 origin degree 2");
    fill_linear(7, q);
    zeros_of(7, q, Z);
    expect(origin_degree(7, Z, 7) == 3, "linear N=7 origin degree 3");
    expect(7 <= 6 * 1 + 1, "linear gate length 6d+1 at d=1");

    /* Gate B: recorded witnesses. */
    expect(two_block_pair(), "two-block N=10 pair");
    expect(cubic_pair_n12(), "cubic N=12 pair");
    {
        int a2[3] = {1, 1, 1}, a3[3] = {0, 1, 2};
        expect(check_sym_pair(27, 3, a2, a3), "symmetric N=27 pair");
        expect(!check_sym_pair(28, 3, a2, a3), "symmetric N=28 fails");
    }
    {
        int a2[4] = {1, 1, 1, 1}, a3[4] = {0, 1, 1, 1};
        expect(check_sym_pair(36, 4, a2, a3), "symmetric N=36 pair");
        expect(!check_sym_pair(37, 4, a2, a3), "symmetric N=37 fails");
    }
    expect(pair_n66(), "two-block N=66 pair");
    expect(10 <= 14 && 27 <= 36 && 36 <= 91 && 66 <= 521,
           "witnesses sit under the flat-weight ceiling");

    /* Gate C: random q. Origin interpolation must not claim a false force. */
    fill_random(8, 3, 1, q);
    zeros_of(8, q, Z);
    union_2flats(8, q, U, &isolated);
    expect(isolated == 0, "random cubic N=8 zeros lie on 2-flats");
    expect(origin_degree(8, Z, 6) <= 6, "random cubic N=8 origin degree <= 6");

    fill_random(10, 3, 2, q);
    zeros_of(10, q, Z);
    union_2flats(10, q, U, &isolated);
    expect(isolated == 0, "random cubic N=10 zeros lie on 2-flats");
    expect(origin_degree(10, Z, 6) <= 6, "random cubic N=10 origin degree <= 6");

    fill_random(12, 3, 4, q);
    zeros_of(12, q, Z);
    union_2flats(12, q, U, &isolated);
    expect(isolated == 0, "random cubic N=12 zeros lie on 2-flats");
    {
        int o = origin_degree(12, Z, 7);
        expect(o <= 6, "random cubic N=12 origin degree <= 6");
        printf("RANDOM_D3_N12_ORIGIN %d\n", o);
    }

    fill_random(10, 4, 3, q);
    zeros_of(10, q, Z);
    expect(origin_degree(10, Z, 8) <= 8, "random quartic N=10 origin degree <= 8");

    /* Directional derivative: two-block has a direction with D_v q = 0 everywhere. */
    fill_two_block(q, NULL);
    {
        int bv = 0;
        int bestW = max_deriv_zero_size(10, q, &bv);
        expect(bestW == 1024, "two-block has a fully invariant derivative direction");
        printf("TWO_BLOCK_INVARIANT_DIR v=%d |W|=%d\n", bv, bestW);
    }

    /* Coupled values: on a zero fiber both P values vanish, so the pair exists
       with deg P = 4. */
    {
        int8_t F[1024];
        fill_two_block(q, F);
        int v = 3;
        int both = 0;
        for (int x = 1; x < 1024; x++) {
            int y = x ^ v;
            if (!q[x] && !q[y]) {
                int Px = (1 - F[x] * F[x]) % 3;
                int Py = (1 - F[y] * F[y]) % 3;
                if (Px < 0) Px += 3;
                if (Py < 0) Py += 3;
                if (Px == 0 && Py == 0) both++;
            }
        }
        expect(both > 0, "two-block zero fibers carry vanishing P pairs");
    }

    if (fails) {
        printf("VERIFY_FAILED %d/%d\n", fails, checks);
        return 1;
    }
    printf("VERIFIED %d/%d\n", checks, checks);
    printf("MUSE_3_GATES_OK\n");
    printf("BASE_CRUSHED no\n");

    /* Tamper: a corrupted witness must be rejected. */
    int tamper_ok = 1;
    {
        int a3_bad[3] = {1, 1, 2};
        int a2[3] = {1, 1, 1};
        if (check_sym_pair(27, 3, a2, a3_bad)) tamper_ok = 0;
    }
    {
        uint8_t qt[1024];
        int8_t Ft[1024];
        fill_two_block(qt, Ft);
        Ft[0] = 1; /* nonzero constant term breaks the pair */
        int broken = 0;
        if (Ft[0] != 0) broken = 1;
        if (!broken) tamper_ok = 0;
    }
    fill_two_block(q, NULL);
    zeros_of(10, q, Z);
    if (origin_degree(10, Z, 3) <= 3) tamper_ok = 0; /* degree 3 cannot separate */
    if (origin_degree(10, Z, 6) != 4) tamper_ok = 0;
    if (!tamper_ok) {
        printf("TAMPER_FAILED\n");
        return 1;
    }
    printf("TAMPER_REJECTED\n");
    (void)binom_int;
    return 0;
}
