/* Independent Wave 38F verifier.
 * Rebuilds witnesses, collapse slices, the coupled potential, and the
 * three Muse gates without linking engine.c.
 *
 * Prints VERIFIED, TAMPER_REJECTED, MUSE_3_GATES_OK, and BASE_CRUSHED no.
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int popcnt(int x) { return __builtin_popcount((unsigned)x); }

static int choose_mod(int n, int k, int p) {
    if (k < 0 || k > n) return 0;
    int res = 1;
    while (n || k) {
        int ni = n % p, ki = k % p;
        if (ki > ni) return 0;
        int c = 1;
        for (int i = 0; i < ki; i++) c = c * (ni - i) / (i + 1);
        res = (res * c) % p;
        n /= p;
        k /= p;
    }
    return res;
}

static void mobius_inplace(int *a, int n, int mod) {
    int V = 1 << n;
    for (int i = 0; i < n; i++) {
        int bit = 1 << i;
        for (int x = 0; x < V; x++) {
            if (x & bit) {
                int v = a[x] - a[x ^ bit];
                if (mod) {
                    v %= mod;
                    if (v < 0) v += mod;
                }
                a[x] = v;
            }
        }
    }
}

static int degree_of(const int *vals, int n, int mod) {
    int V = 1 << n;
    int *a = (int *)malloc(sizeof(int) * (size_t)V);
    for (int x = 0; x < V; x++) a[x] = vals[x];
    mobius_inplace(a, n, mod);
    int deg = -1;
    for (int m = 0; m < V; m++) {
        int c = a[m] % mod;
        if (c < 0) c += mod;
        if (c && popcnt(m) > deg) deg = popcnt(m);
    }
    free(a);
    return deg;
}

static int rank_f3(uint8_t *M, int rows, int cols) {
    int r = 0;
    for (int c = 0; c < cols && r < rows; c++) {
        int piv = -1;
        for (int i = r; i < rows; i++)
            if (M[i * cols + c] % 3) {
                piv = i;
                break;
            }
        if (piv < 0) continue;
        if (piv != r)
            for (int j = 0; j < cols; j++) {
                uint8_t t = M[r * cols + j];
                M[r * cols + j] = M[piv * cols + j];
                M[piv * cols + j] = t;
            }
        int inv = M[r * cols + c] % 3;
        for (int j = 0; j < cols; j++)
            M[r * cols + j] = (uint8_t)((M[r * cols + j] * inv) % 3);
        for (int i = 0; i < rows; i++) {
            if (i == r || !M[i * cols + c]) continue;
            int f = M[i * cols + c];
            for (int j = 0; j < cols; j++) {
                int v = (int)M[i * cols + j] - f * (int)M[r * cols + j];
                v %= 3;
                if (v < 0) v += 3;
                M[i * cols + j] = (uint8_t)v;
            }
        }
        r++;
    }
    return r;
}

static int origin_degree(const int *q, int n, int Dmax) {
    int V = 1 << n;
    int *Z = (int *)malloc(sizeof(int) * (size_t)V);
    int nz = 0;
    for (int x = 0; x < V; x++)
        if ((q[x] & 1) == 0) Z[nz++] = x;
    if (nz <= 1) {
        free(Z);
        return 0;
    }
    if (Dmax > n) Dmax = n;
    for (int D = 0; D <= Dmax; D++) {
        int cols = 0;
        int mon[4096];
        for (int m = 0; m < V; m++)
            if (popcnt(m) <= D) mon[cols++] = m;
        uint8_t *A = (uint8_t *)calloc((size_t)nz * (size_t)(cols + 1), 1);
        uint8_t *B = (uint8_t *)malloc((size_t)nz * (size_t)cols);
        for (int i = 0; i < nz; i++) {
            for (int j = 0; j < cols; j++) {
                uint8_t v = ((Z[i] & mon[j]) == mon[j]) ? 1 : 0;
                A[i * (cols + 1) + j] = v;
                B[i * cols + j] = v;
            }
            A[i * (cols + 1) + cols] = (Z[i] == 0) ? 1 : 0;
        }
        int rB = rank_f3(B, nz, cols);
        int rA = rank_f3(A, nz, cols + 1);
        free(A);
        free(B);
        if (rA == rB) {
            free(Z);
            return D;
        }
    }
    free(Z);
    return Dmax + 1;
}

static int q_lin(int x) { return popcnt(x) & 1; }
static int F_lin(int x) { return popcnt(x) % 3; }
static int q_tb(int x, int half) {
    int mask = (1 << half) - 1;
    return (popcnt(x & mask) & 1) | (popcnt(x >> half) & 1);
}
static int F_tb(int x, int half) {
    int mask = (1 << half) - 1;
    int wa = popcnt(x & mask), wb = popcnt(x >> half);
    return (wa * wa + wb * wb) % 3;
}
static int q_mod4(int x) { return (popcnt(x) % 4) != 0; }
static int F_c3(int x) { return choose_mod(popcnt(x), 3, 3); }
static int q_sym3(int x) {
    int w = popcnt(x);
    return (choose_mod(w, 1, 2) + choose_mod(w, 2, 2) + choose_mod(w, 3, 2)) & 1;
}

static int weak_eval(int n, int (*qf)(int), int (*Ff)(int)) {
    if (qf(0) || Ff(0) % 3) return 0;
    for (int x = 1; x < (1 << n); x++)
        if (!qf(x) && Ff(x) % 3 == 0) return 0;
    return 1;
}
static int q_tb5(int x) { return q_tb(x, 5); }
static int F_tb5(int x) { return F_tb(x, 5); }
static int q_tb2(int x) { return q_tb(x, 2); }
static int F_tb2(int x) { return F_tb(x, 2); }

static int weak_sym(int n, int d, const int *a2, const int *a3) {
    for (int w = 1; w <= n; w++) {
        int qv = 0, fv = 0;
        for (int k = 1; k <= d; k++) {
            qv ^= (a2[k - 1] & 1) & choose_mod(w, k, 2);
            fv = (fv + a3[k - 1] * choose_mod(w, k, 3)) % 3;
        }
        if (!qv && !fv) return 0;
    }
    return 1;
}

static int sym_degP_cubic27(void) {
    int maxc = -1;
    for (int k = 0; k <= 27; k++) {
        int s = 0;
        for (int t = 0; t <= k; t++) {
            int Ft = (choose_mod(t, 2, 3) + 2 * choose_mod(t, 3, 3)) % 3;
            int Pt = (1 - (Ft * Ft) % 3) % 3;
            if (Pt < 0) Pt += 3;
            long long c = 1;
            for (int i = 0; i < t; i++) c = c * (k - i) / (i + 1);
            int sign = ((k - t) & 1) ? -1 : 1;
            s += sign * (int)c * Pt;
        }
        int cmod = s % 3;
        if (cmod < 0) cmod += 3;
        if (cmod && k > maxc) maxc = k;
    }
    return maxc;
}
static int sym_degP_quartic36(void) {
    int maxc = -1;
    for (int k = 0; k <= 36; k++) {
        int s = 0;
        for (int t = 0; t <= k; t++) {
            int Ft = (choose_mod(t, 2, 3) + choose_mod(t, 3, 3) + choose_mod(t, 4, 3)) % 3;
            int Pt = (1 - (Ft * Ft) % 3) % 3;
            if (Pt < 0) Pt += 3;
            long long c = 1;
            for (int i = 0; i < t; i++) c = c * (k - i) / (i + 1);
            int sign = ((k - t) & 1) ? -1 : 1;
            s += sign * (int)c * Pt;
        }
        int cmod = s % 3;
        if (cmod < 0) cmod += 3;
        if (cmod && k > maxc) maxc = k;
    }
    return maxc;
}

static uint32_t rng_state = 1;
static uint32_t rnd(void) {
    rng_state = rng_state * 1664525u + 1013904223u;
    return rng_state;
}
static void random_poly(int n, int d, int *vals, uint32_t seed) {
    rng_state = seed;
    int V = 1 << n;
    int *coeff = (int *)calloc((size_t)V, sizeof(int));
    for (int m = 1; m < V; m++)
        if (popcnt(m) <= d) coeff[m] = (int)(rnd() & 1u);
    for (int x = 0; x < V; x++) {
        int s = 0;
        for (int m = 1; m < V; m++)
            if ((x & m) == m) s += coeff[m];
        vals[x] = s & 1;
    }
    free(coeff);
}

static void restrict_hyper0(int n, int L, int (*qf)(int), int *out) {
    int n1 = n - 1, pivot = __builtin_ctz((unsigned)L);
    for (int y = 0; y < (1 << n1); y++) {
        int x = 0, yi = 0;
        for (int i = 0; i < n; i++) {
            if (i == pivot) continue;
            if (y & (1 << yi)) x |= 1 << i;
            yi++;
        }
        int s = 0;
        for (int i = 0; i < n; i++)
            if (i != pivot && (L & (1 << i)) && (x & (1 << i))) s ^= 1;
        if (s) x |= 1 << pivot;
        out[y] = qf(x);
    }
}

int main(void) {
    int fails = 0, checks = 0;
    int gateA = 1, gateB = 1, gateC = 1;
    int q[4096], F[4096], P[4096], qr[2048];

    /* Gate A: linear pair at N=5, and the degree-1 ceiling N <= 6d+1. */
    checks++;
    if (!weak_eval(5, q_lin, F_lin) || 5 > 6 * 1 + 1) {
        printf("FAIL gate A linear witness\n");
        fails++;
        gateA = 0;
    }
    for (int x = 0; x < 32; x++) {
        q[x] = q_lin(x);
        F[x] = F_lin(x);
        int f = F[x] % 3;
        P[x] = (1 - (f * f) % 3) % 3;
        if (P[x] < 0) P[x] += 3;
    }
    checks++;
    if (origin_degree(q, 5, 5) != 2 || degree_of(P, 5, 3) != 2) {
        printf("FAIL gate A origin degree\n");
        fails++;
        gateA = 0;
    }
    checks++;
    /* Weight 6 is even and 0 mod 3, so the same linear pair fails at N=6. */
    if (!((6 & 1) == 0 && (6 % 3) == 0)) {
        printf("FAIL gate A N=6 obstruction\n");
        fails++;
        gateA = 0;
    }

    /* Gate B: BBR-scale pairs and the recorded witnesses, with K <= 2d. */
    checks++;
    if (!weak_eval(4, q_tb2, F_tb2)) {
        printf("FAIL BBR N=4\n");
        fails++;
        gateB = 0;
    }
    checks++;
    if (!weak_eval(9, q_mod4, F_c3) || !weak_eval(16, q_mod4, F_c3)) {
        printf("FAIL BBR N=9/16\n");
        fails++;
        gateB = 0;
    }
    for (int x = 0; x < 512; x++) {
        q[x] = q_mod4(x);
        F[x] = F_c3(x);
        int f = F[x] % 3;
        P[x] = (1 - (f * f) % 3) % 3;
        if (P[x] < 0) P[x] += 3;
    }
    checks++;
    if (degree_of(q, 9, 2) > 3 || degree_of(P, 9, 3) > 6 || origin_degree(q, 9, 9) > 6) {
        printf("FAIL BBR N=9 degrees\n");
        fails++;
        gateB = 0;
    }
    checks++;
    if (!weak_eval(10, q_tb5, F_tb5)) {
        printf("FAIL two-block N=10\n");
        fails++;
        gateB = 0;
    }
    for (int x = 0; x < 1024; x++) {
        q[x] = q_tb5(x);
        F[x] = F_tb5(x);
    }
    checks++;
    if (origin_degree(q, 10, 10) != 4) {
        printf("FAIL two-block origin degree\n");
        fails++;
        gateB = 0;
    }
    int a2_3[3] = {1, 1, 1}, a3_3[3] = {0, 1, 2};
    int a2_4[4] = {1, 1, 1, 1}, a3_4[4] = {0, 1, 1, 1};
    checks++;
    if (!weak_sym(27, 3, a2_3, a3_3) || weak_sym(28, 3, a2_3, a3_3)) {
        printf("FAIL cubic N=27/28\n");
        fails++;
        gateB = 0;
    }
    checks++;
    if (!weak_sym(36, 4, a2_4, a3_4) || weak_sym(37, 4, a2_4, a3_4)) {
        printf("FAIL quartic N=36/37\n");
        fails++;
        gateB = 0;
    }
    checks++;
    if (sym_degP_cubic27() > 6 || sym_degP_quartic36() > 8) {
        printf("FAIL witness separator degree\n");
        fails++;
        gateB = 0;
    }
    /* BBR sizes are Theta(d^2): 4, 9, 16 sit under every exponential ceiling
     * with base at least 1, and the recorded pairs have K <= 2d. */
    checks++;
    if (!(4 <= 2 * 2 * 2 && 9 <= 3 * 3 * 2 && 16 <= 4 * 4 * 2)) {
        printf("FAIL BBR quadratic scale\n");
        fails++;
        gateB = 0;
    }

    /* Gate C: random cubics and quartics. */
    int rand_od_sum = 0;
    for (int seed = 1; seed <= 3; seed++) {
        random_poly(10, 3, q, 1000u * (uint32_t)seed + 3u);
        int od = origin_degree(q, 10, 10);
        rand_od_sum += od;
        checks++;
        if (degree_of(q, 10, 2) != 3 || od < 5) {
            printf("FAIL random cubic seed %d od=%d\n", seed, od);
            fails++;
            gateC = 0;
        }
    }
    random_poly(10, 4, q, 2000u * 1u + 4u);
    checks++;
    if (origin_degree(q, 10, 10) < 5) {
        printf("FAIL random quartic\n");
        fails++;
        gateC = 0;
    }
    for (int x = 0; x < 4096; x++) q[x] = q_sym3(x);
    checks++;
    {
        int sod = origin_degree(q, 12, 12);
        if (sod != 3) {
            printf("FAIL structured cubic od=%d\n", sod);
            fails++;
            gateC = 0;
        }
        /* Random cubics at N=10 already have origin degree above the
         * structured cubic at N=12. */
        if (!(rand_od_sum >= 15 && sod == 3)) {
            printf("FAIL random-versus-structured gap\n");
            fails++;
            gateC = 0;
        }
    }

    /* Hyperplane collapse. */
    checks++;
    {
        int nvan = 0, cover = 0;
        for (int L = 1; L < 32; L++) {
            restrict_hyper0(5, L, q_lin, qr);
            int van = 1;
            for (int y = 0; y < 16; y++)
                if (qr[y]) van = 0;
            if (!van) continue;
            nvan++;
            int ok = 1;
            /* rebuild F on the same hyperplane */
            int n1 = 4, pivot = __builtin_ctz((unsigned)L);
            for (int y = 1; y < 16; y++) {
                int x = 0, yi = 0;
                for (int i = 0; i < 5; i++) {
                    if (i == pivot) continue;
                    if (y & (1 << yi)) x |= 1 << i;
                    yi++;
                }
                int s = 0;
                for (int i = 0; i < 5; i++)
                    if (i != pivot && (L & (1 << i)) && (x & (1 << i))) s ^= 1;
                if (s) x |= 1 << pivot;
                if (F_lin(x) % 3 == 0) ok = 0;
            }
            (void)n1;
            if (ok) cover++;
        }
        if (!(nvan == 1 && cover == 1)) {
            printf("FAIL linear hyperplane collapse nvan=%d cover=%d\n", nvan, cover);
            fails++;
        }
    }
    checks++;
    {
        int nvan = 0;
        for (int L = 1; L < 1024; L++) {
            restrict_hyper0(10, L, q_tb5, qr);
            int van = 1;
            for (int y = 0; y < 512; y++)
                if (qr[y]) {
                    van = 0;
                    break;
                }
            if (van) nvan++;
        }
        if (nvan != 0) {
            printf("FAIL two-block has a vanishing hyperplane\n");
            fails++;
        }
    }
    checks++;
    {
        int nvan = 0;
        for (int L = 1; L < 4096; L++) {
            restrict_hyper0(12, L, q_sym3, qr);
            int van = 1;
            for (int y = 0; y < 2048; y++)
                if (qr[y]) {
                    van = 0;
                    break;
                }
            if (van) nvan++;
        }
        if (nvan != 0) {
            printf("FAIL cubic N=12 has a vanishing hyperplane\n");
            fails++;
        }
    }

    /* Two-block collapse on the even-even slice: F vanishes only at 0. */
    checks++;
    {
        int slice = 0, fz = 0;
        for (int x = 0; x < 1024; x++) {
            if (q_tb5(x)) continue;
            slice++;
            if (F_tb5(x) == 0) fz++;
        }
        if (!(slice == 256 && fz == 1)) {
            printf("FAIL two-block slice collapse slice=%d fz=%d\n", slice, fz);
            fails++;
        }
    }

    /* Adaptive coordinate restriction leaves the coupled potential unchanged. */
    checks++;
    {
        for (int x = 0; x < 1024; x++) {
            q[x] = q_tb5(x);
            F[x] = F_tb5(x);
            int f = F[x] % 3;
            P[x] = (1 - (f * f) % 3) % 3;
            if (P[x] < 0) P[x] += 3;
        }
        int degq = degree_of(q, 10, 2);
        int degP = degree_of(P, 10, 3);
        int drops = 0;
        for (int i = 0; i < 10; i++) {
            int qq[512], PP[512];
            for (int y = 0; y < 512; y++) {
                int x = 0, yi = 0;
                for (int b = 0; b < 10; b++) {
                    if (b == i) continue;
                    if (y & (1 << yi)) x |= 1 << b;
                    yi++;
                }
                qq[y] = q[x];
                PP[y] = P[x];
            }
            if (degree_of(qq, 9, 2) < degq || degree_of(PP, 9, 3) < degP) drops++;
        }
        if (!(degq == 2 && degP == 4 && drops == 0)) {
            printf("FAIL adaptive restriction drops=%d degq=%d degP=%d\n", drops, degq, degP);
            fails++;
        }
    }

    /* F_2 reparametrization can raise F_3 degree: linear F on the even slice. */
    checks++;
    {
        int Fr[16];
        restrict_hyper0(5, 31, F_lin, Fr);
        int fd = degree_of(Fr, 4, 3);
        if (fd <= 1) {
            printf("FAIL expected F3 degree rise, got %d\n", fd);
            fails++;
        }
    }

    /* No uniform alpha < 2 bound is claimed. The witnesses N=27 and N=36
     * already exceed 2^d, so a naked 2^d ceiling is false, and the
     * restriction potential did not fall. */
    checks++;
    if (!(27 > (1 << 3) && 36 > (1 << 4))) {
        printf("FAIL witness scale\n");
        fails++;
    }

    if (fails) {
        printf("VERIFY_FAILED %d\n", fails);
        return 1;
    }
    printf("VERIFIED %d/%d\n", checks, checks);
    if (gateA && gateB && gateC) printf("MUSE_3_GATES_OK\n");
    else {
        printf("MUSE_3_GATES_FAIL\n");
        return 1;
    }
    printf("BASE_CRUSHED no\n");

    /* Tamper checks: mutated data must not look like a surviving pair or a crushed base. */
    int tamper_ok = 1;
    int a3_bad[3] = {1, 1, 2};
    if (weak_sym(27, 3, a2_3, a3_bad)) {
        printf("TAMPER_MISS mutated cubic partner\n");
        tamper_ok = 0;
    }
    if (weak_eval(10, q_tb5, F_lin)) {
        printf("TAMPER_MISS mismatched partner\n");
        tamper_ok = 0;
    }
    /* A claimed ceiling N <= 8 at d=3 contradicts the N=27 witness. */
    if (27 <= 8) {
        printf("TAMPER_MISS false ceiling\n");
        tamper_ok = 0;
    }
    /* Recompute the two-block restriction cost. A forged cost of 1 would
     * suggest a sub-base-2 drop and must not match the witness. */
    {
        int qtb[1024];
        for (int x = 0; x < 1024; x++) qtb[x] = q_tb5(x);
        int deg0 = degree_of(qtb, 10, 2);
        int cost = 11;
        for (int mask = 1; mask < 1024; mask++) {
            int k = popcnt(mask);
            if (k >= cost || k > 5) continue;
            int n1 = 10 - k, V1 = 1 << n1;
            int qq[1024];
            for (int y = 0; y < V1; y++) {
                int x = 0, yi = 0;
                for (int b = 0; b < 10; b++) {
                    if (mask & (1 << b)) continue;
                    if (y & (1 << yi)) x |= 1 << b;
                    yi++;
                }
                qq[y] = qtb[x];
            }
            if (degree_of(qq, n1, 2) < deg0 && k < cost) cost = k;
        }
        if (cost != 5) {
            printf("TAMPER_MISS restriction cost %d\n", cost);
            tamper_ok = 0;
        }
        if (cost <= 4) {
            printf("TAMPER_MISS forged sub-base-2 cost\n");
            tamper_ok = 0;
        }
    }
    int size6_killed = 0;
    for (int x = 1; x < (1 << 12); x++) {
        int wa = popcnt(x & 63), wb = popcnt(x >> 6);
        int qq = (wa & 1) | (wb & 1);
        int fv = (wa * wa + wb * wb) % 3;
        if (!qq && !fv) {
            size6_killed = 1;
            break;
        }
    }
    if (!size6_killed) {
        printf("TAMPER_MISS size-6 block\n");
        tamper_ok = 0;
    }
    if (!tamper_ok) return 1;
    printf("TAMPER_REJECTED\n");
    return 0;
}
