/* Exact multilinear degrees of square-combiner compositions.
 * For N<=20 the full Mobius transform is used. For N=37 and N=54 the
 * degree-5 and degree-6 coefficients are evaluated on every monomial of
 * that weight, which decides whether the composed degree drops far enough
 * to beat a standing finite ceiling. */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>

static int C2[64][8], C3[64][8];
static void init_binom(void) {
    memset(C2, 0, sizeof C2);
    memset(C3, 0, sizeof C3);
    for (int n = 0; n < 64; n++) {
        C2[n][0] = C3[n][0] = 1;
        for (int k = 1; k <= n && k < 8; k++) {
            C2[n][k] = (C2[n-1][k] + C2[n-1][k-1]) & 1;
            C3[n][k] = (C3[n-1][k] + C3[n-1][k-1]) % 3;
        }
    }
}
static int popcnt64(uint64_t x) { return __builtin_popcountll(x); }
static int G2(int w, int deg) {
    int s = 0;
    for (int j = 1; j <= deg; j++) {
        int term = C2[w][j];
        if ((j & 1) == 0) term = -term;
        s += term;
    }
    return (s % 2 + 2) % 2;
}
static int d3_F_w(int w) {
    return (2 * C3[w][2] + C3[w][3]) % 3;
}
static int P27_bits(uint64_t x) {
    int w = popcnt64(x);
    int q = G2(w, 3);
    int F = d3_F_w(w);
    for (int p = 0; p < 6; p++) if (p % 2 == q && p % 3 == F) return p;
    return 0;
}
static int P10_bits(uint64_t x) {
    int s = 0, p = 0;
    for (int i = 0; i < 10; i++) {
        int xi = (int)((x >> i) & 1);
        s += xi;
        int j = 9 - i;
        if (i < j) p += xi * (int)((x >> j) & 1);
    }
    return (s + 5 * p) % 6;
}
static int comb(int u, int v) {
    return (u * u + 5 * v * v + u * v) % 6;
}

/* kind: 0 = two pair10, 1 = d3 then pair10, 2 = two d3 */
static int NLEFT, NRIGHT, KIND;
static int Peval(uint64_t x) {
    uint64_t left = x & ((1ULL << NLEFT) - 1);
    uint64_t right = (x >> NLEFT) & ((NRIGHT == 64) ? ~0ULL : ((1ULL << NRIGHT) - 1));
    int u = (KIND == 0) ? P10_bits(left) : P27_bits(left);
    int v = (KIND == 2) ? P27_bits(right) : P10_bits(right);
    return comb(u, v);
}

static int mobius_degree(int N, int mod, int *deg_out) {
    int size = 1 << N;
    int *coeff = (int *)malloc(sizeof(int) * size);
    if (!coeff) return -1;
    for (int x = 0; x < size; x++) coeff[x] = Peval((uint64_t)x) % mod;
    for (int i = 0; i < N; i++) {
        int bit = 1 << i;
        for (int mask = 0; mask < size; mask++) {
            if (mask & bit) {
                int v = coeff[mask] - coeff[mask ^ bit];
                v %= mod;
                if (v < 0) v += mod;
                coeff[mask] = v;
            }
        }
    }
    int deg = 0, nz = 0;
    for (int mask = 0; mask < size; mask++) {
        if (coeff[mask] % mod) {
            nz++;
            int w = __builtin_popcount(mask);
            if (w > deg) deg = w;
        }
    }
    free(coeff);
    *deg_out = deg;
    return nz;
}

/* Evaluate one Mobius coefficient of monomial `mon` (bitmask) over modulus mod. */
static int mobius_coeff(uint64_t mon, int mod) {
    int bits[64], k = 0;
    uint64_t t = mon;
    while (t) {
        int b = __builtin_ctzll(t);
        bits[k++] = b;
        t &= t - 1;
    }
    int s = 0;
    int lim = 1 << k;
    for (int sub = 0; sub < lim; sub++) {
        uint64_t x = 0;
        int pc = 0;
        for (int i = 0; i < k; i++) if (sub & (1 << i)) { x |= 1ULL << bits[i]; pc++; }
        int val = Peval(x) % mod;
        if (((k - pc) & 1) == 0) s += val;
        else s -= val;
    }
    s %= mod;
    if (s < 0) s += mod;
    return s;
}

static int first_nonzero_weight(int N, int weight, int mod, uint64_t *wit) {
    /* iterate combinations of `weight` bits out of N */
    int idx[8];
    if (weight > 8) return -1;
    for (int i = 0; i < weight; i++) idx[i] = i;
    long long seen = 0;
    while (1) {
        uint64_t mon = 0;
        for (int i = 0; i < weight; i++) mon |= 1ULL << idx[i];
        if (mobius_coeff(mon, mod) != 0) {
            *wit = mon;
            return 1;
        }
        seen++;
        /* next combination */
        int p = weight - 1;
        while (p >= 0 && idx[p] == N - weight + p) p--;
        if (p < 0) break;
        idx[p]++;
        for (int i = p + 1; i < weight; i++) idx[i] = idx[i - 1] + 1;
    }
    (void)seen;
    return 0;
}

static void report_small(const char *name, int kind, int nl, int nr) {
    KIND = kind; NLEFT = nl; NRIGHT = nr;
    int N = nl + nr;
    int dq = 0, df = 0;
    int nzq = mobius_degree(N, 2, &dq);
    int nzf = mobius_degree(N, 3, &df);
    int bad = 0;
    uint64_t lim = 1ULL << N;
    for (uint64_t x = 1; x < lim; x++) {
        int P = Peval(x);
        if (P % 2 == 0 && P % 3 == 0) bad++;
    }
    printf("SMALL %s N=%d q0=%d bad=%d deg_q=%d deg_F=%d deg=%d nzq=%d nzf=%d\n",
           name, N, Peval(0), bad, dq, df, dq > df ? dq : df, nzq, nzf);
}

static void report_large(const char *name, int kind, int nl, int nr, int wmax) {
    KIND = kind; NLEFT = nl; NRIGHT = nr;
    int N = nl + nr;
    printf("LARGE %s N=%d P0=%d\n", name, N, Peval(0));
    for (int w = wmax; w >= 1; w--) {
        uint64_t wit2 = 0, wit3 = 0;
        clock_t t0 = clock();
        int hit2 = first_nonzero_weight(N, w, 2, &wit2);
        int hit3 = first_nonzero_weight(N, w, 3, &wit3);
        double dt = (double)(clock() - t0) / CLOCKS_PER_SEC;
        printf("LARGE %s weight=%d nonzero_q=%d nonzero_F=%d wit_q=%llu wit_F=%llu sec=%.3f\n",
               name, w, hit2, hit3,
               (unsigned long long)wit2, (unsigned long long)wit3, dt);
        if (hit2 || hit3) {
            printf("LARGE %s degree_at_least=%d\n", name, w);
            return;
        }
    }
    printf("LARGE %s degree_at_most=%d\n", name, 0);
}

int main(void) {
    init_binom();
    report_small("square_pair10_pair10", 0, 10, 10);
    /* N=37: look for a degree-5 or degree-6 coefficient. If both vanish,
       degree <= 4 and N=37 would beat the d=4 ceiling 36. */
    report_large("square_d3_pair10", 1, 27, 10, 6);
    /* N=54: degree <= 5 would beat the d=5 ceiling 53. */
    report_large("square_d3_d3", 2, 27, 27, 6);
    return 0;
}
