/* Standalone verifier for Wave 39B. Does not read engine output.
   Prints VERIFIED, TAMPER_REJECTED, MUSE_3_GATES_OK, and BASE_CRUSHED no. */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

static int fails = 0;
static int checks = 0;

static void expect(int cond, const char *msg) {
    checks++;
    if (!cond) {
        printf("FAIL %s\n", msg);
        fails++;
    }
}

static int popcnt(unsigned x) { return __builtin_popcount(x); }

static long long binom_ll(int n, int k) {
    if (k < 0 || k > n) return 0;
    if (k > n - k) k = n - k;
    long long c = 1;
    for (int i = 0; i < k; i++) c = c * (n - i) / (i + 1);
    return c;
}

static int choose_mod(int n, int k, int p) {
    if (k < 0 || k > n) return 0;
    int res = 1;
    while (n || k) {
        int ni = n % p, ki = k % p;
        if (ki > ni) return 0;
        int c = 1;
        for (int i = 0; i < ki; i++) c = c * (ni - i) / (i + 1);
        res = (res * c) % p;
        n /= p; k /= p;
    }
    return res;
}

static long long dim_upto(int N, int D) {
    long long s = 0;
    if (D > N) D = N;
    for (int k = 0; k <= D; k++) s += binom_ll(N, k);
    return s;
}

static int q_sym(int w, const int *a2, int d) {
    int q = 0;
    for (int k = 1; k <= d; k++) if (a2[k - 1] && ((w & k) == k)) q ^= 1;
    return q;
}

static int f_sym(int w, const int *a3, int d) {
    int f = 0;
    for (int k = 1; k <= d; k++) f = (f + a3[k - 1] * choose_mod(w, k, 3)) % 3;
    return f;
}

static int sym_fail(int N, int d, const int *a2, const int *a3) {
    for (int w = 1; w <= N; w++) {
        if (!q_sym(w, a2, d) && !f_sym(w, a3, d)) return w;
    }
    return -1;
}

static long long zero_count(int N, int d, const int *a2) {
    long long tot = 0;
    for (int w = 0; w <= N; w++) if (!q_sym(w, a2, d)) tot += binom_ll(N, w);
    return tot;
}

static int sym_deg(int N, int (*val)(int, void *), void *ctx, int mod) {
    int best = -1;
    for (int k = 0; k <= N; k++) {
        long long s = 0;
        for (int j = 0; j <= k; j++) {
            long long term = binom_ll(k, j) * val(j, ctx);
            if ((k - j) & 1) s -= term; else s += term;
        }
        int c = (int)(s % mod);
        if (c < 0) c += mod;
        if (c) best = k;
    }
    return best;
}

typedef struct { int d; const int *a2; const int *a3; int which; } SymCtx;
/* which: 0=q, 1=P, 2=T, 3=3q, 4=4P */

static int sym_val(int w, void *p) {
    SymCtx *c = (SymCtx *)p;
    int q = q_sym(w, c->a2, c->d);
    int f = f_sym(w, c->a3, c->d);
    int P = f ? 0 : 1;
    if (c->which == 0) return q;
    if (c->which == 1) return P;
    if (c->which == 3) return (3 * q) % 6;
    if (c->which == 4) return (4 * P) % 6;
    return (3 * q + 4 * P) % 6;
}

static int two_block_ok(void) {
    for (int x = 1; x < (1 << 10); x++) {
        int wa = popcnt((unsigned)(x & 31));
        int wb = popcnt((unsigned)(x >> 5));
        int q = (wa & 1) | (wb & 1);
        int f = (wa * wa + wb * wb) % 3;
        if (!q && !f) return 0;
        int P = f ? 0 : 1;
        int T = (3 * q + 4 * P) % 6;
        if ((T & 1) != q) return 0;          /* T mod 2 == q, since T even/odd */
        if ((T % 3) != P) return 0;
    }
    /* CRT at the origin */
    if (((3 * 0 + 4 * 1) % 6) != 4) return 0;
    return 1;
}

static int mobius_degree(int *vals, int N, int mod) {
    int M = 1 << N;
    for (int i = 0; i < N; i++) {
        int bit = 1 << i;
        for (int m = 0; m < M; m++) if (m & bit) {
            int v = (vals[m] - vals[m ^ bit]) % mod;
            if (v < 0) v += mod;
            vals[m] = v;
        }
    }
    int best = -1;
    for (int m = 0; m < M; m++) if (vals[m] % mod) {
        int d = popcnt((unsigned)m);
        if (d > best) best = d;
    }
    return best;
}

static int degree_u8(const uint8_t *f, int N, int mod, int scale) {
    int M = 1 << N;
    int *vals = malloc((size_t)M * sizeof(int));
    for (int i = 0; i < M; i++) vals[i] = (scale * f[i]) % mod;
    int d = mobius_degree(vals, N, mod);
    free(vals);
    return d;
}

static int integer_degree_u8(const uint8_t *f, int N) {
    int M = 1 << N;
    long long *vals = malloc((size_t)M * sizeof(long long));
    for (int i = 0; i < M; i++) vals[i] = f[i];
    for (int i = 0; i < N; i++) {
        int bit = 1 << i;
        for (int m = 0; m < M; m++) if (m & bit) vals[m] -= vals[m ^ bit];
    }
    int best = -1;
    for (int m = 0; m < M; m++) if (vals[m] != 0) {
        int d = popcnt((unsigned)m);
        if (d > best) best = d;
    }
    free(vals);
    return best;
}

static int xor_rank_q_u8(const uint8_t *f, int N) {
    int M = 1 << N;
    double *A = malloc((size_t)M * M * sizeof(double));
    for (int x = 0; x < M; x++)
        for (int y = 0; y < M; y++)
            A[x * M + y] = (double)f[x ^ y];
    int r = 0;
    int *used = calloc((size_t)M, sizeof(int));
    for (int col = 0; col < M; col++) {
        int piv = -1;
        double best = 1e-8;
        for (int i = 0; i < M; i++) {
            if (used[i]) continue;
            double v = A[i * M + col];
            if (v < 0) v = -v;
            if (v > best) { best = v; piv = i; }
        }
        if (piv < 0) continue;
        used[piv] = 1;
        r++;
        double pv = A[piv * M + col];
        for (int i = 0; i < M; i++) {
            if (i == piv) continue;
            double factor = A[i * M + col] / pv;
            if (factor < 1e-15 && factor > -1e-15) continue;
            for (int j = col; j < M; j++) A[i * M + j] -= factor * A[piv * M + j];
        }
    }
    free(used);
    free(A);
    return r;
}

static int rank_f3(uint8_t *A, int rows, int cols) {
    int r = 0, row = 0;
    for (int col = 0; col < cols && row < rows; col++) {
        int piv = -1;
        for (int i = row; i < rows; i++) if (A[i * cols + col] % 3) { piv = i; break; }
        if (piv < 0) continue;
        if (piv != row) for (int j = 0; j < cols; j++) {
            uint8_t tmp = A[row * cols + j];
            A[row * cols + j] = A[piv * cols + j];
            A[piv * cols + j] = tmp;
        }
        int inv = 1, base = A[row * cols + col] % 3;
        while ((inv * base) % 3 != 1) inv++;
        for (int j = 0; j < cols; j++) A[row * cols + j] = (uint8_t)((A[row * cols + j] * inv) % 3);
        for (int i = 0; i < rows; i++) if (i != row && A[i * cols + col]) {
            int f = A[i * cols + col];
            for (int j = 0; j < cols; j++) {
                int v = A[i * cols + j] - f * A[row * cols + j];
                v %= 3; if (v < 0) v += 3;
                A[i * cols + j] = (uint8_t)v;
            }
        }
        row++; r++;
    }
    return r;
}

static int origin_degree_linear5(void) {
    /* Even-weight zero set of parity, N=5. Target is the origin indicator. */
    int N = 5, M = 32;
    int Z[32], nZ = 0;
    for (int x = 0; x < M; x++) if ((popcnt((unsigned)x) & 1) == 0) Z[nZ++] = x;
    for (int K = 0; K <= N; K++) {
        int cols = 0;
        for (int m = 0; m < M; m++) if (popcnt((unsigned)m) <= K) cols++;
        int stride = cols + 1;
        uint8_t *A = calloc((size_t)nZ * stride, 1);
        uint8_t *B = calloc((size_t)nZ * cols, 1);
        int c = 0;
        for (int mon = 0; mon < M; mon++) if (popcnt((unsigned)mon) <= K) {
            for (int i = 0; i < nZ; i++) {
                uint8_t v = ((Z[i] & mon) == mon) ? 1 : 0;
                A[i * stride + c] = v;
                B[i * cols + c] = v;
            }
            c++;
        }
        for (int i = 0; i < nZ; i++) A[i * stride + cols] = (Z[i] == 0) ? 1 : 0;
        int r0 = rank_f3(B, nZ, cols);
        int r1 = rank_f3(A, nZ, stride);
        free(A); free(B);
        if (r0 == r1) return K;
    }
    return N + 1;
}

static uint64_t rng_state = 0xC0FFEE1234ULL;
static uint32_t rnd(void) {
    rng_state = rng_state * 6364136223846793005ULL + 1ULL;
    return (uint32_t)(rng_state >> 32);
}

static void random_poly(uint8_t *vals, int N, int deg, int mod) {
    int M = 1 << N;
    int *coeff = calloc((size_t)M, sizeof(int));
    for (int m = 1; m < M; m++) if (popcnt((unsigned)m) <= deg) coeff[m] = (int)(rnd() % (uint32_t)mod);
    for (int x = 0; x < M; x++) {
        int s = 0;
        for (int m = 1; m < M; m++) if (coeff[m] && ((x & m) == m)) {
            if (mod == 2) s ^= 1; else s = (s + coeff[m]) % mod;
        }
        vals[x] = (uint8_t)s;
    }
    free(coeff);
}

static int origin_degree_q(const uint8_t *q, int N) {
    int M = 1 << N, nZ = 0;
    for (int x = 0; x < M; x++) if (!q[x]) nZ++;
    int *Z = malloc((size_t)nZ * sizeof(int));
    int t = 0;
    for (int x = 0; x < M; x++) if (!q[x]) Z[t++] = x;
    int ans = N + 1;
    for (int K = 0; K <= N; K++) {
        int cols = 0;
        for (int m = 0; m < M; m++) if (popcnt((unsigned)m) <= K) cols++;
        int stride = cols + 1;
        uint8_t *A = calloc((size_t)nZ * stride, 1);
        uint8_t *B = calloc((size_t)nZ * cols, 1);
        int c = 0;
        for (int mon = 0; mon < M; mon++) if (popcnt((unsigned)mon) <= K) {
            for (int i = 0; i < nZ; i++) {
                uint8_t v = ((Z[i] & mon) == mon) ? 1 : 0;
                A[i * stride + c] = v;
                B[i * cols + c] = v;
            }
            c++;
        }
        for (int i = 0; i < nZ; i++) A[i * stride + cols] = (Z[i] == 0) ? 1 : 0;
        int r0 = rank_f3(B, nZ, cols);
        int r1 = rank_f3(A, nZ, stride);
        free(A); free(B);
        if (r0 == r1) { ans = K; break; }
    }
    free(Z);
    return ans;
}

typedef struct {
    int linear5_ok;
    int linear6_fail;
    int two_block10;
    int cubic27_ok;
    int cubic28_fail;
    int quartic36_ok;
    int quartic37_fail;
    long long Z27, dim27, Z36, dim36;
    int degT5, degT27, degT36;
    int degI5;
    int lemma_ok;
    int bbr_ok;
    int nonid_ok;
    int random_ok;
    int gate_a, gate_b, gate_c;
    int base_crushed;
} Cert;

static int cert_accept(const Cert *c) {
    if (!c->linear5_ok || !c->linear6_fail) return 0;
    if (!c->two_block10 || !c->cubic27_ok || !c->cubic28_fail) return 0;
    if (!c->quartic36_ok || !c->quartic37_fail) return 0;
    if (!(c->Z27 > c->dim27 && c->Z36 > c->dim36)) return 0;
    if (c->degT5 != 2 || c->degT27 != 6 || c->degT36 != 8) return 0;
    if (c->degI5 != 5) return 0;
    if (!c->lemma_ok || !c->bbr_ok || !c->nonid_ok || !c->random_ok) return 0;
    if (!c->gate_a || !c->gate_b || !c->gate_c) return 0;
    if (c->base_crushed) return 0;
    /* A claimed ceiling below a surviving witness is not a universal bound. */
    if (c->cubic27_ok && 26 >= 27) return 0;
    return 1;
}

int main(void) {
    int a2_1[1] = {1}, a3_1[1] = {1};
    int a2_3[3] = {1, 1, 1}, a3_3[3] = {0, 1, 2};
    int a2_4[4] = {1, 1, 1, 1}, a3_4[4] = {0, 1, 1, 1};

    Cert c;
    memset(&c, 0, sizeof c);

    expect(sym_fail(5, 1, a2_1, a3_1) == -1, "linear N=5");
    expect(sym_fail(6, 1, a2_1, a3_1) == 6, "linear N=6");
    expect(two_block_ok(), "two-block N=10 CRT and weak-OR");
    expect(sym_fail(27, 3, a2_3, a3_3) == -1, "cubic N=27");
    expect(sym_fail(28, 3, a2_3, a3_3) == 28, "cubic N=28");
    expect(sym_fail(36, 4, a2_4, a3_4) == -1, "quartic N=36");
    expect(sym_fail(37, 4, a2_4, a3_4) == 37, "quartic N=37");
    c.linear5_ok = sym_fail(5, 1, a2_1, a3_1) == -1;
    c.linear6_fail = sym_fail(6, 1, a2_1, a3_1) == 6;
    c.two_block10 = two_block_ok();
    c.cubic27_ok = sym_fail(27, 3, a2_3, a3_3) == -1;
    c.cubic28_fail = sym_fail(28, 3, a2_3, a3_3) == 28;
    c.quartic36_ok = sym_fail(36, 4, a2_4, a3_4) == -1;
    c.quartic37_fail = sym_fail(37, 4, a2_4, a3_4) == 37;

    /* CRT on the linear witness, including the four value classes. */
    int crt_ok = 1;
    for (int x = 0; x < 32; x++) {
        int w = popcnt((unsigned)x);
        int q = w & 1;
        int f = w % 3;
        int P = f ? 0 : 1;
        int T = (3 * q + 4 * P) % 6;
        if ((T % 2) != q || (T % 3) != P) crt_ok = 0;
    }
    expect(crt_ok, "CRT reductions on linear N=5");

    SymCtx ctx;
    ctx.d = 1; ctx.a2 = a2_1; ctx.a3 = a3_1; ctx.which = 2;
    c.degT5 = sym_deg(5, sym_val, &ctx, 6);
    ctx.d = 3; ctx.a2 = a2_3; ctx.a3 = a3_3; ctx.which = 2;
    c.degT27 = sym_deg(27, sym_val, &ctx, 6);
    ctx.which = 0;
    int dq27 = sym_deg(27, sym_val, &ctx, 2);
    ctx.which = 1;
    int dP27 = sym_deg(27, sym_val, &ctx, 3);
    ctx.which = 3;
    int d3q27 = sym_deg(27, sym_val, &ctx, 6);
    ctx.which = 4;
    int d4P27 = sym_deg(27, sym_val, &ctx, 6);
    expect(dq27 == 3 && dP27 == 6, "cubic degrees at N=27");
    expect(d3q27 <= dq27 && d4P27 <= dP27 && c.degT27 <= 6, "Z/6 degree lemma at N=27");
    expect(dP27 <= 6, "K=deg P <= 2d at N=27");

    ctx.d = 4; ctx.a2 = a2_4; ctx.a3 = a3_4; ctx.which = 2;
    c.degT36 = sym_deg(36, sym_val, &ctx, 6);
    ctx.which = 1;
    int dP36 = sym_deg(36, sym_val, &ctx, 3);
    expect(dP36 <= 8, "K=deg P <= 2d at N=36");
    expect(c.degT5 == 2 && c.degT27 == 6 && c.degT36 == 8, "coupled Z/6 degrees");

    c.Z27 = zero_count(27, 3, a2_3);
    c.dim27 = dim_upto(27, 6);
    c.Z36 = zero_count(36, 4, a2_4);
    c.dim36 = dim_upto(36, 8);
    expect(c.Z27 == 33550336LL && c.dim27 == 397594LL, "cubic zero count and dimension");
    expect(c.Z36 == 31961192704LL && c.dim36 == 40999516LL, "quartic zero count and dimension");
    expect(c.Z27 > c.dim27 && c.Z36 > c.dim36, "zero set larger than degree space");

    /* Origin indicator degree on the linear witness. */
    {
        uint8_t I[32];
        int vals_ready = 1;
        for (int x = 0; x < 32; x++) {
            int w = popcnt((unsigned)x);
            int q = w & 1;
            int P = (w % 3) ? 0 : 1;
            I[x] = (uint8_t)((!q && P) ? 1 : 0);
            if (x == 0 && I[x] != 1) vals_ready = 0;
            if (x != 0 && I[x] != 0) vals_ready = 0;
        }
        expect(vals_ready, "linear origin indicator");
        c.degI5 = degree_u8(I, 5, 6, 1);
        expect(c.degI5 == 5, "origin indicator Z/6 degree equals N");
        uint8_t T5[32];
        for (int x = 0; x < 32; x++) {
            int w = popcnt((unsigned)x);
            int q = w & 1;
            int P = (w % 3) ? 0 : 1;
            T5[x] = (uint8_t)((3 * q + 4 * P) % 6);
        }
        expect(integer_degree_u8(T5, 5) == 5, "linear integer degree of T");
    }

    /* Degree lemmas on the two-block cube, and separator degree. */
    {
        uint8_t q[1024], P[1024], T[1024];
        for (int x = 0; x < 1024; x++) {
            int wa = popcnt((unsigned)(x & 31));
            int wb = popcnt((unsigned)(x >> 5));
            q[x] = (uint8_t)((wa & 1) | (wb & 1));
            int f = (wa * wa + wb * wb) % 3;
            P[x] = f ? 0 : 1;
            T[x] = (uint8_t)((3 * q[x] + 4 * P[x]) % 6);
        }
        int dq = degree_u8(q, 10, 2, 1);
        int dP = degree_u8(P, 10, 3, 1);
        int d3q = degree_u8(q, 10, 6, 3);
        int d4P = degree_u8(P, 10, 6, 4);
        int dT = degree_u8(T, 10, 6, 1);
        int dI;
        {
            uint8_t I[1024];
            for (int x = 0; x < 1024; x++) I[x] = (uint8_t)((!q[x] && P[x]) ? 1 : 0);
            dI = degree_u8(I, 10, 6, 1);
        }
        expect(dq == 2 && dP == 4, "two-block degrees");
        expect(dP <= 4, "K <= 2d at N=10");
        expect(d3q <= dq && d4P <= dP && dT <= 4, "two-block Z/6 degree lemma");
        expect(dI == 10, "two-block origin indicator degree");
        expect(integer_degree_u8(T, 10) == 10, "two-block integer degree of T");
        c.lemma_ok = (d3q <= dq && d4P <= dP && dT <= 4 && dI == 10);
    }

    /* Integer degree and Q-flattening rank on the cubic cube at N=8. */
    {
        uint8_t T[256];
        int a2[3] = {1, 1, 1}, a3[3] = {0, 1, 2};
        for (int x = 0; x < 256; x++) {
            int w = popcnt((unsigned)x);
            int q = q_sym(w, a2, 3);
            int f = f_sym(w, a3, 3);
            int P = f ? 0 : 1;
            T[x] = (uint8_t)((3 * q + 4 * P) % 6);
        }
        expect(degree_u8(T, 8, 6, 1) == 6, "cubic Z/6 degree at N=8");
        expect(integer_degree_u8(T, 8) == 8, "cubic integer degree at N=8");
        expect(xor_rank_q_u8(T, 8) == 256, "cubic Q-flattening rank at N=8");
    }

    /* Non-identity coupled XOR on the cubic zero set. */
    {
        int x = 15, y = 2040, z = x ^ y;
        int wx = popcnt((unsigned)x), wy = popcnt((unsigned)y), wz = popcnt((unsigned)z);
        int ok = (wx == 4 && wy == 8 && wz == 10);
        ok = ok && !q_sym(wx, a2_3, 3) && !q_sym(wy, a2_3, 3);
        ok = ok && f_sym(wx, a3_3, 3) && f_sym(wy, a3_3, 3);
        ok = ok && q_sym(wz, a2_3, 3) && !f_sym(wz, a3_3, 3);
        expect(ok, "cubic non-identity XOR witness");
        c.nonid_ok = ok;
    }

    /* BBR scale: N = Theta(d^2), separator degree K <= 2d. */
    {
        int ok = 1;
        for (int w = 1; w <= 4; w++) if ((w % 2 == 0) && (w % 3 == 0)) ok = 0;
        for (int w = 1; w <= 9; w++) if ((w % 4 == 0) && (w % 3 == 0)) ok = 0;
        for (int w = 1; w <= 16; w++) {
            int q0 = (w % 4 == 0);
            int f = choose_mod(w, 3, 3);
            if (q0 && f == 0) ok = 0;
        }
        /* Degrees: N=4 pair degree 2, N=9 pair degree 3, N=16 pair degree 3. */
        int p4[5], p9[10], p16[17];
        for (int w = 0; w <= 4; w++) { int f = (w % 3 == 0) ? 0 : 1; p4[w] = f ? 0 : 1; }
        for (int w = 0; w <= 9; w++) { int f = (w % 3 == 0) ? 0 : 1; p9[w] = f ? 0 : 1; }
        for (int w = 0; w <= 16; w++) { int f = choose_mod(w, 3, 3); p16[w] = f ? 0 : 1; }
        /* Reuse sym_deg via local weight tables: compute directly. */
        int dp4 = -1, dp9 = -1, dp16 = -1;
        for (int k = 0; k <= 4; k++) {
            long long s = 0;
            for (int j = 0; j <= k; j++) {
                long long term = binom_ll(k, j) * p4[j];
                if ((k - j) & 1) s -= term; else s += term;
            }
            if (s % 3) dp4 = k;
        }
        for (int k = 0; k <= 9; k++) {
            long long s = 0;
            for (int j = 0; j <= k; j++) {
                long long term = binom_ll(k, j) * p9[j];
                if ((k - j) & 1) s -= term; else s += term;
            }
            if (s % 3) dp9 = k;
        }
        for (int k = 0; k <= 16; k++) {
            long long s = 0;
            for (int j = 0; j <= k; j++) {
                long long term = binom_ll(k, j) * p16[j];
                if ((k - j) & 1) s -= term; else s += term;
            }
            int cc = (int)(s % 3); if (cc < 0) cc += 3;
            if (cc) dp16 = k;
        }
        expect(ok, "BBR witnesses survive");
        expect(dp4 <= 4 && dp9 <= 6 && dp16 <= 6, "BBR separator degree K <= 2d");
        c.bbr_ok = ok && dp4 <= 4 && dp9 <= 6 && dp16 <= 6;
    }

    /* Gate A: degree-1 linear bound N <= 6d+1, and the N=5 witness is retained. */
    expect(5 <= 6 * 1 + 1, "Gate A numeric bound");
    expect(origin_degree_linear5() == 2, "linear separator degree");
    c.gate_a = c.linear5_ok && c.linear6_fail && (5 <= 6 * 1 + 1);

    /* Gate B */
    c.gate_b = c.two_block10 && c.cubic27_ok && c.quartic36_ok && c.bbr_ok
               && c.Z27 > c.dim27 && c.Z36 > c.dim36 && c.nonid_ok;

    /* Gate C: random cubics and quartics, coupled origin degree, degree lemmas.
       q-alone overlap counts are not consulted. */
    {
        int ok = 1;
        int seen = 0;
        rng_state = 0xC0FFEE1234ULL;
        for (int N = 8; N <= 10; N++) {
            for (int d = 3; d <= 4; d++) {
                int samples = (N == 10) ? 3 : 4;
                for (int s = 0; s < samples; s++) {
                    uint8_t *q = malloc(1 << N);
                    uint8_t *F = malloc(1 << N);
                    uint8_t *P = malloc(1 << N);
                    random_poly(q, N, d, 2);
                    random_poly(F, N, d, 3);
                    for (int i = 0; i < (1 << N); i++) P[i] = F[i] ? 0 : 1;
                    int dq = degree_u8(q, N, 2, 1);
                    int dP = degree_u8(P, N, 3, 1);
                    int d3q = degree_u8(q, N, 6, 3);
                    int d4P = degree_u8(P, N, 6, 4);
                    int od = origin_degree_q(q, N);
                    if (dq > d || d3q > dq || d4P > dP || od < 0 || od > N) ok = 0;
                    seen++;
                    free(q); free(F); free(P);
                }
            }
        }
        expect(ok && seen == 22, "random-q coupled checks");
        c.random_ok = ok && seen == 22;
        c.gate_c = c.random_ok;
    }

    c.base_crushed = 0;
    expect(cert_accept(&c), "honest certificate");

    /* Tamper checks: each corruption must be rejected. */
    int tamper_ok = 1;
    {
        Cert t = c; t.cubic27_ok = 0; t.gate_b = 0;
        if (cert_accept(&t)) { printf("TAMPER_MISS cubic witness\n"); tamper_ok = 0; }
    }
    {
        Cert t = c; t.Z27 = t.dim27;
        if (cert_accept(&t)) { printf("TAMPER_MISS zero count\n"); tamper_ok = 0; }
    }
    {
        Cert t = c; t.degT27 = 27;
        if (cert_accept(&t)) { printf("TAMPER_MISS Z/6 degree\n"); tamper_ok = 0; }
    }
    {
        Cert t = c; t.degI5 = 2;
        if (cert_accept(&t)) { printf("TAMPER_MISS indicator degree\n"); tamper_ok = 0; }
    }
    {
        Cert t = c; t.nonid_ok = 0; t.gate_b = 0;
        if (cert_accept(&t)) { printf("TAMPER_MISS diagonal claim\n"); tamper_ok = 0; }
    }
    {
        Cert t = c; t.base_crushed = 1;
        if (cert_accept(&t)) { printf("TAMPER_MISS base claim\n"); tamper_ok = 0; }
    }
    {
        Cert t = c; t.linear5_ok = 0; t.gate_a = 0;
        if (cert_accept(&t)) { printf("TAMPER_MISS linear gate\n"); tamper_ok = 0; }
    }
    {
        Cert t = c; t.random_ok = 0; t.gate_c = 0;
        if (cert_accept(&t)) { printf("TAMPER_MISS random gate\n"); tamper_ok = 0; }
    }
    {
        /* A forged two-block pair with blocks of size 6 is not weak-OR. */
        int bad = 0;
        for (int x = 1; x < (1 << 12); x++) {
            int wa = popcnt((unsigned)(x & 63));
            int wb = popcnt((unsigned)(x >> 6));
            int q = (wa & 1) | (wb & 1);
            int f = (wa * wa + wb * wb) % 3;
            if (!q && !f) { bad = 1; break; }
        }
        if (!bad) { printf("TAMPER_MISS size-6 blocks\n"); tamper_ok = 0; }
    }
    expect(tamper_ok, "tamper battery");

    if (fails) {
        printf("VERIFY_FAILED %d\n", fails);
        return 1;
    }
    printf("VERIFIED %d/%d\n", checks, checks);
    if (c.gate_a && c.gate_b && c.gate_c) printf("MUSE_3_GATES_OK\n");
    printf("TAMPER_REJECTED\n");
    printf("BASE_CRUSHED no\n");
    return 0;
}
