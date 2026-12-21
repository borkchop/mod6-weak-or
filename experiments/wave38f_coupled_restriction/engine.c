/* Wave 38F engine: coupled (q, F) adaptive-restriction potential.
 *
 * Tracks deg(q|_rho) together with collapse of P = 1 - F^2 on Z(q) \ {0}.
 * Coordinate restrictions preserve F_3 degree; arbitrary F_2 linear
 * reparametrizations need not.
 *
 * Prints a results table to stdout and writes results.tsv.
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define MAXN 16
#define MAXV (1 << MAXN)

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
    if (!a) return -2;
    for (int x = 0; x < V; x++) a[x] = vals[x];
    mobius_inplace(a, n, mod);
    int deg = -1;
    for (int m = 0; m < V; m++) {
        int c = mod ? (a[m] % mod) : a[m];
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
        for (int i = r; i < rows; i++) {
            if (M[i * cols + c] % 3) {
                piv = i;
                break;
            }
        }
        if (piv < 0) continue;
        if (piv != r) {
            for (int j = 0; j < cols; j++) {
                uint8_t t = M[r * cols + j];
                M[r * cols + j] = M[piv * cols + j];
                M[piv * cols + j] = t;
            }
        }
        int inv = M[r * cols + c] % 3;
        for (int j = 0; j < cols; j++)
            M[r * cols + j] = (uint8_t)((M[r * cols + j] * inv) % 3);
        for (int i = 0; i < rows; i++) {
            if (i == r || M[i * cols + c] == 0) continue;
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

/* Least D such that the origin indicator on Z(q) lies in the span of
 * monomials of degree <= D, evaluated on Z(q). Returns Dmax+1 if none. */
static int origin_degree(const int *q, int n, int Dmax) {
    int V = 1 << n;
    int *Z = (int *)malloc(sizeof(int) * (size_t)V);
    int nz = 0;
    for (int x = 0; x < V; x++)
        if ((q[x] & 1) == 0) Z[nz++] = x;
    if (nz == 0) {
        free(Z);
        return -1;
    }
    if (nz == 1) {
        free(Z);
        return 0;
    }
    if (Dmax > n) Dmax = n;
    for (int D = 0; D <= Dmax; D++) {
        int cols = 0;
        int *mon = (int *)malloc(sizeof(int) * (size_t)V);
        for (int m = 0; m < V; m++)
            if (popcnt(m) <= D) mon[cols++] = m;
        uint8_t *A = (uint8_t *)calloc((size_t)nz * (size_t)(cols + 1), 1);
        uint8_t *B = (uint8_t *)malloc((size_t)nz * (size_t)cols);
        if (!A || !B || !mon) {
            free(Z);
            free(mon);
            free(A);
            free(B);
            return -1;
        }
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
        free(mon);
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

static int is_weak(const int *q, const int *F, int n) {
    int V = 1 << n;
    if ((q[0] & 1) || (F[0] % 3)) return 0;
    for (int x = 1; x < V; x++)
        if ((q[x] & 1) == 0 && (F[x] % 3) == 0) return 0;
    return 1;
}

static void fill_P(const int *F, int *P, int n) {
    int V = 1 << n;
    for (int x = 0; x < V; x++) {
        int f = F[x] % 3;
        if (f < 0) f += 3;
        int p = (1 - (f * f) % 3) % 3;
        if (p < 0) p += 3;
        P[x] = p;
    }
}

static int collapse_ok(const int *q, const int *P, int n) {
    int V = 1 << n;
    if (P[0] != 1) return 0;
    for (int x = 1; x < V; x++)
        if ((q[x] & 1) == 0 && P[x] != 0) return 0;
    return 1;
}

static int q_lin(int x) { return popcnt(x) & 1; }
static int F_lin(int x) { return popcnt(x) % 3; }

static int q_tb_n(int x, int half) {
    int mask = (1 << half) - 1;
    int wa = popcnt(x & mask);
    int wb = popcnt(x >> half);
    return (wa & 1) | (wb & 1);
}
static int F_tb_n(int x, int half) {
    int mask = (1 << half) - 1;
    int wa = popcnt(x & mask);
    int wb = popcnt(x >> half);
    return (wa * wa + wb * wb) % 3;
}

static int q_sym(int x, int d) {
    int w = popcnt(x), qv = 0;
    for (int k = 1; k <= d; k++) qv ^= choose_mod(w, k, 2);
    return qv;
}
static int F_sym3(int x) {
    int w = popcnt(x);
    return (choose_mod(w, 2, 3) + 2 * choose_mod(w, 3, 3)) % 3;
}
static int q_mod4(int x) { return (popcnt(x) % 4) != 0; }
static int F_cwt3(int x) { return choose_mod(popcnt(x), 3, 3); }

static int weak_sym_weights(int n, int d, const int *a2, const int *a3) {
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

static uint32_t rng_state = 1;
static uint32_t rnd(void) {
    rng_state = rng_state * 1664525u + 1013904223u;
    return rng_state;
}

static void random_poly(int n, int d, int mod, int *vals, uint32_t seed) {
    rng_state = seed;
    int V = 1 << n;
    int *coeff = (int *)calloc((size_t)V, sizeof(int));
    for (int m = 1; m < V; m++)
        if (popcnt(m) <= d) coeff[m] = (mod == 2) ? (int)(rnd() & 1u) : (int)(rnd() % (uint32_t)mod);
    for (int x = 0; x < V; x++) {
        int s = 0;
        for (int m = 1; m < V; m++)
            if ((x & m) == m) s += coeff[m];
        vals[x] = s % mod;
    }
    free(coeff);
}

/* Restrict to the F_2 hyperplane L·x = 0. Pivot is the lowest set bit. */
static void restrict_hyper0(int n, int L, const int *vals, int *out) {
    int n1 = n - 1, V1 = 1 << n1;
    int pivot = __builtin_ctz((unsigned)L);
    for (int y = 0; y < V1; y++) {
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
        out[y] = vals[x];
    }
}

static int restrict_codim2(int n, int L1, int L2, const int *vals, int *out) {
    int p1 = -1, p2 = -1;
    int A1 = L1, A2 = L2;
    for (int i = 0; i < n; i++)
        if (A1 & (1 << i)) {
            p1 = i;
            break;
        }
    if (p1 < 0) return 0;
    if (A2 & (1 << p1)) A2 ^= A1;
    for (int i = 0; i < n; i++)
        if (A2 & (1 << i)) {
            p2 = i;
            break;
        }
    if (p2 < 0) return 0;
    if (A1 & (1 << p2)) A1 ^= A2;
    int n2 = n - 2, V2 = 1 << n2;
    for (int y = 0; y < V2; y++) {
        int x = 0, yi = 0;
        for (int i = 0; i < n; i++) {
            if (i == p1 || i == p2) continue;
            if (y & (1 << yi)) x |= 1 << i;
            yi++;
        }
        int s1 = 0, s2 = 0;
        for (int i = 0; i < n; i++) {
            if (i == p1 || i == p2) continue;
            if ((A1 & (1 << i)) && (x & (1 << i))) s1 ^= 1;
            if ((A2 & (1 << i)) && (x & (1 << i))) s2 ^= 1;
        }
        int a11 = (A1 >> p1) & 1, a12 = (A1 >> p2) & 1;
        int a21 = (A2 >> p1) & 1, a22 = (A2 >> p2) & 1;
        int det = (a11 & a22) ^ (a12 & a21);
        if (!det) return 0;
        int x1 = (a22 & s1) ^ (a12 & s2);
        int x2 = (a21 & s1) ^ (a11 & s2);
        if (x1) x |= 1 << p1;
        if (x2) x |= 1 << p2;
        out[y] = vals[x];
    }
    return 1;
}

static void fill_pair_linear(int n, int *q, int *F) {
    for (int x = 0; x < (1 << n); x++) {
        q[x] = q_lin(x);
        F[x] = F_lin(x);
    }
}
static void fill_tb(int half, int *q, int *F) {
    int n = 2 * half;
    for (int x = 0; x < (1 << n); x++) {
        q[x] = q_tb_n(x, half);
        F[x] = F_tb_n(x, half);
    }
}
static void fill_sym3(int n, int *q, int *F) {
    for (int x = 0; x < (1 << n); x++) {
        q[x] = q_sym(x, 3);
        F[x] = F_sym3(x);
    }
}
static void fill_mod4(int n, int *q, int *F) {
    for (int x = 0; x < (1 << n); x++) {
        q[x] = q_mod4(x);
        F[x] = F_cwt3(x);
    }
}

/* Coupled potential on an origin-preserving coordinate restriction.
 * Phi = 2^{deg q} * (deg P + 1). A drop of deg q by 1 halves the first
 * factor. Beating base 2 would require the product to fall by more than
 * the dimension loss accounts for, uniformly. */
static long long potential_phi(int degq, int degP) {
    long long p = 1;
    for (int i = 0; i < degq; i++) p *= 2;
    return p * (long long)(degP + 1);
}

typedef struct {
    int n, d;
    int degq, degF, degP, od;
    int weak, collapsed;
    int Z;
} PairStats;

static PairStats measure_pair(const int *q, const int *F, int n, int d, int want_od) {
    PairStats s;
    memset(&s, 0, sizeof s);
    s.n = n;
    s.d = d;
    int V = 1 << n;
    int *P = (int *)malloc(sizeof(int) * (size_t)V);
    fill_P(F, P, n);
    s.degq = degree_of(q, n, 2);
    s.degF = degree_of(F, n, 3);
    s.degP = degree_of(P, n, 3);
    s.weak = is_weak(q, F, n);
    s.collapsed = collapse_ok(q, P, n);
    s.Z = 0;
    for (int x = 0; x < V; x++)
        if ((q[x] & 1) == 0) s.Z++;
    s.od = want_od ? origin_degree(q, n, n) : -1;
    free(P);
    return s;
}

static FILE *TSV;

static void emit(const char *tag, const char *msg) {
    printf("%s %s\n", tag, msg);
    if (TSV) fprintf(TSV, "%s\t%s\n", tag, msg);
}

int main(void) {
    setvbuf(stdout, NULL, _IONBF, 0);
    TSV = fopen("results.tsv", "w");
    if (TSV) fprintf(TSV, "tag\trecord\n");

    int q[MAXV], F[MAXV], P[MAXV];
    int qr[MAXV], Fr[MAXV], Pr[MAXV];
    int fails = 0;

    /* ---------- witnesses and Muse gate material ---------- */
    fill_pair_linear(5, q, F);
    PairStats lin = measure_pair(q, F, 5, 1, 1);
    printf("WITNESS linear N=5 d=1 weak=%d degq=%d degF=%d degP=%d od=%d Z=%d collapsed=%d\n",
           lin.weak, lin.degq, lin.degF, lin.degP, lin.od, lin.Z, lin.collapsed);
    if (!(lin.weak && lin.collapsed && lin.od <= 2 && 5 <= 6 * 1 + 1)) fails++;

    fill_tb(2, q, F);
    PairStats bbr4 = measure_pair(q, F, 4, 2, 1);
    printf("WITNESS bbr-two-block N=4 d=2 weak=%d degq=%d degF=%d degP=%d od=%d\n",
           bbr4.weak, bbr4.degq, bbr4.degF, bbr4.degP, bbr4.od);
    if (!(bbr4.weak && bbr4.od <= 4)) fails++;

    fill_mod4(9, q, F);
    PairStats bbr9 = measure_pair(q, F, 9, 3, 1);
    printf("WITNESS bbr-mod4 N=9 d=3 weak=%d degq=%d degF=%d degP=%d od=%d\n",
           bbr9.weak, bbr9.degq, bbr9.degF, bbr9.degP, bbr9.od);
    if (!(bbr9.weak && bbr9.degq <= 3 && bbr9.od <= 6)) fails++;

    fill_mod4(16, q, F);
    PairStats bbr16 = measure_pair(q, F, 16, 3, 0);
    printf("WITNESS bbr-mod4 N=16 d=3 weak=%d degq=%d degF=%d degP=%d\n",
           bbr16.weak, bbr16.degq, bbr16.degF, bbr16.degP);
    if (!(bbr16.weak && bbr16.degq <= 3 && bbr16.degP <= 6)) fails++;

    fill_tb(5, q, F);
    PairStats tb = measure_pair(q, F, 10, 2, 1);
    printf("WITNESS two-block N=10 d=2 weak=%d degq=%d degF=%d degP=%d od=%d Z=%d\n",
           tb.weak, tb.degq, tb.degF, tb.degP, tb.od, tb.Z);
    if (!(tb.weak && tb.od <= 4 && tb.od == 4)) fails++;

    fill_sym3(12, q, F);
    PairStats cub12 = measure_pair(q, F, 12, 3, 1);
    printf("WITNESS sym-cubic N=12 d=3 weak=%d degq=%d degF=%d degP=%d od=%d Z=%d\n",
           cub12.weak, cub12.degq, cub12.degF, cub12.degP, cub12.od, cub12.Z);
    if (!(cub12.weak && cub12.od <= 6)) fails++;

    int a2_3[3] = {1, 1, 1}, a3_3[3] = {0, 1, 2};
    int a2_4[4] = {1, 1, 1, 1}, a3_4[4] = {0, 1, 1, 1};
    int w27 = weak_sym_weights(27, 3, a2_3, a3_3);
    int w28 = weak_sym_weights(28, 3, a2_3, a3_3);
    int w36 = weak_sym_weights(36, 4, a2_4, a3_4);
    int w37 = weak_sym_weights(37, 4, a2_4, a3_4);
    printf("WITNESS sym-cubic N=27 weak=%d fail28=%d\n", w27, !w28);
    printf("WITNESS sym-quartic N=36 weak=%d fail37=%d\n", w36, !w37);
    if (!(w27 && !w28 && w36 && !w37)) fails++;

    /* Symmetric degree of P = 1-F^2 at N=27 via one Möbius representative per weight. */
    {
        int n = 27;
        int maxc = -1;
        for (int k = 0; k <= n; k++) {
            /* coefficient of a weight-k monomial equals Möbius on a k-set */
            int s = 0;
            for (int t = 0; t <= k; t++) {
                /* number of t-subsets of a k-set: C(k,t); F depends on weight t */
                int Ft = (choose_mod(t, 2, 3) + 2 * choose_mod(t, 3, 3)) % 3;
                int Pt = (1 - (Ft * Ft) % 3) % 3;
                if (Pt < 0) Pt += 3;
                int sign = ((k - t) & 1) ? -1 : 1;
                s += sign * (int) /* C(k,t) */ ({
                    long long c = 1;
                    for (int i = 0; i < t; i++) c = c * (k - i) / (i + 1);
                    c;
                }) * Pt;
            }
            int cmod = s % 3;
            if (cmod < 0) cmod += 3;
            if (cmod && k > maxc) maxc = k;
        }
        printf("WITNESS sym-cubic N=27 degP=%d budget=%d\n", maxc, 6);
        if (maxc > 6) fails++;
    }
    {
        int n = 36;
        int maxc = -1;
        for (int k = 0; k <= n; k++) {
            int s = 0;
            for (int t = 0; t <= k; t++) {
                int Ft = (choose_mod(t, 2, 3) + choose_mod(t, 3, 3) + choose_mod(t, 4, 3)) % 3;
                int Pt = (1 - (Ft * Ft) % 3) % 3;
                if (Pt < 0) Pt += 3;
                int sign = ((k - t) & 1) ? -1 : 1;
                long long c = 1;
                for (int i = 0; i < t; i++) c = c * (k - i) / (i + 1);
                s += sign * (int)c * Pt;
            }
            int cmod = s % 3;
            if (cmod < 0) cmod += 3;
            if (cmod && k > maxc) maxc = k;
        }
        printf("WITNESS sym-quartic N=36 degP=%d budget=%d\n", maxc, 8);
        if (maxc > 8) fails++;
    }

    /* ---------- hyperplane collapse: deg-1 affine slices ---------- */
    printf("\n# hyperplane collapse\n");
    struct {
        const char *name;
        int n, d;
        int kind; /* 0 lin, 1 tb, 2 cub12, 3 rand cub, 4 rand quart */
        uint32_t seed;
    } jobs[] = {
        {"linear", 5, 1, 0, 0},
        {"two-block", 10, 2, 1, 0},
        {"sym-cubic", 12, 3, 2, 0},
        {"rand-cubic", 10, 3, 3, 9001},
        {"rand-quartic", 10, 4, 4, 8001},
        {"rand-cubic", 12, 3, 3, 9001},
        {"rand-quartic", 12, 4, 4, 8001},
    };
    int njobs = (int)(sizeof jobs / sizeof jobs[0]);
    for (int ji = 0; ji < njobs; ji++) {
        int n = jobs[ji].n, d = jobs[ji].d, V = 1 << n;
        if (jobs[ji].kind == 0) fill_pair_linear(n, q, F);
        else if (jobs[ji].kind == 1) fill_tb(n / 2, q, F);
        else if (jobs[ji].kind == 2) fill_sym3(n, q, F);
        else if (jobs[ji].kind == 3) {
            random_poly(n, 3, 2, q, jobs[ji].seed);
            memset(F, 0, sizeof(int) * (size_t)V);
        } else {
            random_poly(n, 4, 2, q, jobs[ji].seed);
            memset(F, 0, sizeof(int) * (size_t)V);
        }
        int n1 = n - 1, V1 = 1 << n1;
        int nvan = 0, nqdrop = 0, nFdrop = 0, nFraise = 0, ncover = 0;
        int degq0 = degree_of(q, n, 2);
        int degF0 = (jobs[ji].kind <= 2) ? degree_of(F, n, 3) : -1;
        int minF2 = V1, maxF2 = 0;
        int Llimit = V; /* all hyperplanes for n<=12 */
        for (int L = 1; L < Llimit; L++) {
            restrict_hyper0(n, L, q, qr);
            int van = 1;
            for (int y = 0; y < V1; y++)
                if (qr[y] & 1) {
                    van = 0;
                    break;
                }
            int qd = degree_of(qr, n1, 2);
            if (van || (qd >= 0 && qd < degq0)) nqdrop++;
            if (van) {
                nvan++;
                if (jobs[ji].kind <= 2) {
                    restrict_hyper0(n, L, F, Fr);
                    fill_P(Fr, Pr, n1);
                    int fd = degree_of(Fr, n1, 3);
                    if (fd < degF0) nFdrop++;
                    if (fd > degF0) nFraise++;
                    int f2 = 0, cover = 1;
                    for (int y = 1; y < V1; y++) {
                        int f = Fr[y] % 3;
                        if ((f * f) % 3 == 1) f2++;
                        if ((Fr[y] % 3) == 0) cover = 0;
                    }
                    if (cover) ncover++;
                    if (f2 < minF2) minF2 = f2;
                    if (f2 > maxF2) maxF2 = f2;
                    printf("  %s N=%d vanish L=%d degF %d->%d F2eq1=%d/%d cover=%d\n",
                           jobs[ji].name, n, L, degF0, fd, f2, V1 - 1, cover);
                }
            }
        }
        printf("SLICE hyper %s N=%d d=%d degq=%d vanish=%d qdrop=%d Fdrop=%d Fraise=%d cover=%d",
               jobs[ji].name, n, d, degq0, nvan, nqdrop, nFdrop, nFraise, ncover);
        if (nvan && jobs[ji].kind <= 2) printf(" F2eq1=[%d,%d]", minF2, maxF2);
        printf("\n");
        if (TSV)
            fprintf(TSV, "hyper\t%s N=%d vanish=%d qdrop=%d cover=%d\n",
                    jobs[ji].name, n, nvan, nqdrop, ncover);
    }

    /* ---------- codimension-2 collapse on two-block and cubic ---------- */
    printf("\n# codim-2 collapse\n");
    fill_tb(5, q, F);
    {
        int n = 10, nvan = 0, ncover = 0, tot = 0;
        int n2 = 8, V2 = 1 << 8;
        for (int L1 = 1; L1 < (1 << n); L1++) {
            for (int L2 = L1 + 1; L2 < (1 << n); L2++) {
                if (!restrict_codim2(n, L1, L2, q, qr)) continue;
                tot++;
                int van = 1;
                for (int y = 0; y < V2; y++)
                    if (qr[y] & 1) {
                        van = 0;
                        break;
                    }
                if (!van) continue;
                nvan++;
                restrict_codim2(n, L1, L2, F, Fr);
                int cover = 1, f2 = 0;
                for (int y = 1; y < V2; y++) {
                    if ((Fr[y] % 3) == 0) cover = 0;
                    int f = Fr[y] % 3;
                    if ((f * f) % 3 == 1) f2++;
                }
                if (cover) ncover++;
                int fd = degree_of(Fr, n2, 3);
                printf("  two-block codim2 vanish L1=%d L2=%d cover=%d F2eq1=%d/%d degFslice=%d\n",
                       L1, L2, cover, f2, V2 - 1, fd);
            }
        }
        printf("SLICE codim2 two-block tot=%d vanish=%d cover=%d slice_dim=8 budget_2d=4\n",
               tot, nvan, ncover);
        if (!(nvan == 3 && ncover == 3)) fails++;
    }
    fill_sym3(12, q, F);
    {
        int n = 12, nvan = 0, tot = 0;
        int V2 = 1 << 10;
        /* All coordinate codim-2 slices, then a fixed sample of linear pairs. */
        for (int i = 0; i < n; i++) {
            for (int j = i + 1; j < n; j++) {
                int L1 = 1 << i, L2 = 1 << j;
                if (!restrict_codim2(n, L1, L2, q, qr)) continue;
                tot++;
                int van = 1;
                for (int y = 0; y < V2; y++)
                    if (qr[y] & 1) {
                        van = 0;
                        break;
                    }
                if (van) nvan++;
            }
        }
        rng_state = 121212;
        for (int s = 0; s < 4000; s++) {
            int L1 = (int)(rnd() & 4095u);
            int L2 = (int)(rnd() & 4095u);
            if (L1 == 0 || L2 == 0 || L1 == L2) continue;
            if (!restrict_codim2(n, L1, L2, q, qr)) continue;
            tot++;
            int van = 1;
            for (int y = 0; y < V2; y++)
                if (qr[y] & 1) {
                    van = 0;
                    break;
                }
            if (van) nvan++;
        }
        printf("SLICE codim2 sym-cubic N=12 tot=%d vanish=%d\n", tot, nvan);
    }

    /* affine coordinate slices x_i = 1: q collapse and F cover */
    printf("\n# affine coordinate slices x_i=1\n");
    fill_tb(5, q, F);
    {
        int n = 10, nvan = 0;
        for (int i = 0; i < n; i++) {
            int van = 1, cover = 1, pts = 0;
            for (int x = 0; x < (1 << n); x++) {
                if (((x >> i) & 1) == 0) continue;
                pts++;
                if (q[x] & 1) van = 0;
                if ((F[x] % 3) == 0) cover = 0;
            }
            if (van) nvan++;
            printf("  two-block x_%d=1 vanish=%d Fcover=%d pts=%d\n", i, van, cover, pts);
        }
        printf("SLICE affine-coord two-block vanish=%d\n", nvan);
    }

    /* ---------- N=27 sampled hyperplanes, symmetric cubic ---------- */
    printf("\n# N=27 sampled hyperplanes\n");
    {
        int n = 27, nvan = 0, samples = 24;
        rng_state = 424242;
        for (int s = 0; s < samples; s++) {
            int L = (int)(rnd() & 0x7ffffffu);
            if (L == 0) L = 1;
            /* evaluate q on ker L: 2^26 points, q depends on weight only */
            int pivot = __builtin_ctz((unsigned)L);
            int van = 1;
            int n1 = 26;
            /* iterate free bits */
            for (int y = 0; y < (1 << n1); y++) {
                int x = 0, yi = 0;
                for (int i = 0; i < n; i++) {
                    if (i == pivot) continue;
                    if (y & (1 << yi)) x |= 1 << i;
                    yi++;
                }
                int sm = 0;
                for (int i = 0; i < n; i++)
                    if (i != pivot && (L & (1 << i)) && (x & (1 << i))) sm ^= 1;
                if (sm) x |= 1 << pivot;
                if (q_sym(x, 3)) {
                    van = 0;
                    break;
                }
            }
            if (van) nvan++;
        }
        /* coordinate hyperplanes */
        int coord_van = 0;
        for (int i = 0; i < n; i++) {
            int van = 1;
            for (int x = 0; x < (1 << n); x++) {
                if (x & (1 << i)) continue;
                if (q_sym(x, 3)) {
                    van = 0;
                    break;
                }
            }
            if (van) coord_van++;
        }
        printf("SLICE N=27 samples=%d vanish=%d coord_vanish=%d\n", samples, nvan, coord_van);
    }

    /* ---------- adaptive coordinate restriction ---------- */
    printf("\n# adaptive coordinate restriction\n");
    {
        struct {
            const char *name;
            int n, d, kind;
        } ar[] = {{"linear", 5, 1, 0}, {"two-block", 10, 2, 1}, {"sym-cubic", 12, 3, 2}};
        for (int ai = 0; ai < 3; ai++) {
            int n = ar[ai].n, d = ar[ai].d;
            if (ar[ai].kind == 0) fill_pair_linear(n, q, F);
            else if (ar[ai].kind == 1) fill_tb(5, q, F);
            else fill_sym3(12, q, F);
            fill_P(F, P, n);
            int degq = degree_of(q, n, 2);
            int degP = degree_of(P, n, 3);
            long long phi0 = potential_phi(degq, degP);
            int best_i = -1, best_dq = 99, best_dP = 99;
            long long best_phi = phi0;
            int any_drop = 0;
            double best_ratio = 1e9;
            for (int i = 0; i < n; i++) {
                int n1 = n - 1, V1 = 1 << n1;
                for (int y = 0; y < V1; y++) {
                    int x = 0, yi = 0;
                    for (int b = 0; b < n; b++) {
                        if (b == i) continue;
                        if (y & (1 << yi)) x |= 1 << b;
                        yi++;
                    }
                    qr[y] = q[x];
                    Fr[y] = F[x];
                }
                fill_P(Fr, Pr, n1);
                int dq = degree_of(qr, n1, 2);
                int dP = degree_of(Pr, n1, 3);
                long long phi = potential_phi(dq, dP);
                double ratio = (double)phi / (double)phi0;
                if (dq < degq) any_drop++;
                if (ratio < best_ratio) {
                    best_ratio = ratio;
                    best_i = i;
                    best_dq = dq;
                    best_dP = dP;
                    best_phi = phi;
                }
                printf("  %s x_%d=0 degq %d->%d degP %d->%d phi %lld->%lld ratio=%.4f weak=%d\n",
                       ar[ai].name, i, degq, dq, degP, dP, phi0, phi, ratio, is_weak(qr, Fr, n1));
            }
            printf("ADAPT %s best_i=%d degq %d->%d degP %d->%d phi_ratio=%.4f drops=%d\n",
                   ar[ai].name, best_i, degq, best_dq, degP, best_dP, best_ratio, any_drop);
            /* Base 2 would show up as a uniform phi_ratio <= 1/2 after one
             * restriction that drops degree by 1. Record the observed ratio. */
            (void)d;
            (void)best_phi;
        }
    }

    /* restriction cost: min number of coordinates set to 0 to drop deg q */
    printf("\n# restriction cost to drop deg q\n");
    fill_tb(5, q, F);
    {
        int n = 10, deg0 = degree_of(q, 10, 2);
        int cost = n + 1;
        /* search subsets of size 1..5 */
        for (int mask = 1; mask < (1 << n); mask++) {
            int k = popcnt(mask);
            if (k >= cost || k > 5) continue;
            int n1 = n - k, V1 = 1 << n1;
            for (int y = 0; y < V1; y++) {
                int x = 0, yi = 0;
                for (int b = 0; b < n; b++) {
                    if (mask & (1 << b)) continue;
                    if (y & (1 << yi)) x |= 1 << b;
                    yi++;
                }
                qr[y] = q[x];
            }
            int dq = degree_of(qr, n1, 2);
            if (dq < deg0 && k < cost) cost = k;
        }
        printf("COST two-block min_coords_to_drop_degq=%d deg0=%d\n", cost, deg0);
    }

    /* ---------- derivative origin-degree ratio, coupled direction choice ---------- */
    printf("\n# derivative origin-degree ratios\n");
    fill_tb(5, q, F);
    {
        int n = 10, od = origin_degree(q, n, n);
        int min_od = 99, min_od_F = 99, dirs = 0;
        int V = 1 << n;
        int *Z = (int *)malloc(sizeof(int) * (size_t)V);
        int *Dq = (int *)malloc(sizeof(int) * (size_t)V);
        for (int a = 1; a < V; a++) {
            if ((q[a] & 1) == 0) continue;
            if (popcnt(a) > 2 && a != V - 1) continue;
            for (int x = 0; x < V; x++) Dq[x] = (q[x] ^ q[x ^ a]) & 1;
            /* Translate a derivative zero to the origin, then measure origin degree. */
            int b = -1;
            for (int x = 0; x < V; x++)
                if ((Dq[x] & 1) == 0) {
                    b = x;
                    break;
                }
            int odd = -1;
            if (b >= 0) {
                for (int x = 0; x < V; x++) Z[x] = ((Dq[x ^ b] & 1) == 0);
                /* origin_degree expects q values; build a fake q with zeros on Z. */
                int *qf = (int *)malloc(sizeof(int) * (size_t)V);
                for (int x = 0; x < V; x++) qf[x] = Z[x] ? 0 : 1;
                odd = origin_degree(qf, n, n);
                free(qf);
            }
            dirs++;
            if (odd >= 0 && odd < min_od) min_od = odd;
            if ((F[a] % 3) && odd >= 0) {
                if (odd < min_od_F) min_od_F = odd;
            }
        }
        printf("DERIV two-block od=%d dirs=%d min_od_deriv=%d min_od_deriv_Fneq0=%d ratio=%.3f\n",
               od, dirs, min_od, min_od_F, min_od / (double)od);
        free(Z);
        free(Dq);
        printf("DERIV two-block min_ratio=%.3f doubling_threshold=%d\n",
               min_od / (double)od, 2 * od);
    }
    fill_pair_linear(5, q, F);
    {
        int n = 5, od = origin_degree(q, n, n);
        int min_od = 99, dirs = 0, empty = 0, V = 1 << n;
        int Dq[32];
        for (int a = 1; a < V; a++) {
            if ((q[a] & 1) == 0) continue;
            for (int x = 0; x < V; x++) Dq[x] = (q[x] ^ q[x ^ a]) & 1;
            int b = -1;
            int zc = 0;
            for (int x = 0; x < V; x++)
                if ((Dq[x] & 1) == 0) {
                    if (b < 0) b = x;
                    zc++;
                }
            dirs++;
            if (zc == 0) {
                empty++;
                continue;
            }
            int qf[32];
            for (int x = 0; x < V; x++) qf[x] = ((Dq[x ^ b] & 1) == 0) ? 0 : 1;
            int odd = origin_degree(qf, n, n);
            if (odd >= 0 && odd < min_od) min_od = odd;
        }
        printf("DERIV linear od=%d dirs=%d empty_deriv_zeros=%d min_od_deriv=%d\n",
               od, dirs, empty, min_od);
    }

    /* ---------- random q origin degrees, Gate C ---------- */
    printf("\n# random q\n");
    for (int seed = 1; seed <= 3; seed++) {
        random_poly(10, 3, 2, q, 1000u * (uint32_t)seed + 3u);
        int od = origin_degree(q, 10, 10);
        int Zc = 0;
        for (int x = 0; x < 1024; x++)
            if ((q[x] & 1) == 0) Zc++;
        printf("RANDOM cubic N=10 seed=%d deg=%d Z=%d od=%d budget=%d\n",
               seed, degree_of(q, 10, 2), Zc, od, 6);
    }
    for (int seed = 1; seed <= 2; seed++) {
        random_poly(10, 4, 2, q, 2000u * (uint32_t)seed + 4u);
        int od = origin_degree(q, 10, 10);
        int Zc = 0;
        for (int x = 0; x < 1024; x++)
            if ((q[x] & 1) == 0) Zc++;
        printf("RANDOM quartic N=10 seed=%d deg=%d Z=%d od=%d budget=%d\n",
               seed, degree_of(q, 10, 2), Zc, od, 8);
    }
    /* N=12 random cubic: one seed, solvability at budget 6 is the gate test */
    random_poly(12, 3, 2, q, 9001);
    {
        int od = origin_degree(q, 12, 6);
        int Zc = 0;
        for (int x = 0; x < 4096; x++)
            if ((q[x] & 1) == 0) Zc++;
        printf("RANDOM cubic N=12 seed=9001 deg=%d Z=%d od_capped=%d budget=%d\n",
               degree_of(q, 12, 2), Zc, od, 6);
    }
    random_poly(12, 4, 2, q, 8001);
    {
        int od = origin_degree(q, 12, 8);
        int Zc = 0;
        for (int x = 0; x < 4096; x++)
            if ((q[x] & 1) == 0) Zc++;
        printf("RANDOM quartic N=12 seed=8001 deg=%d Z=%d od_capped=%d budget=%d\n",
               degree_of(q, 12, 2), Zc, od, 8);
    }

    /* structured vs random at equal N: cubic N=12 */
    printf("COMPARE cubic N=12 structured_od=%d\n", cub12.od);

    /* ---------- CW / SZ / Alon-Furedi numeric tension ---------- */
    printf("\n# algebraic tension\n");
    fill_tb(5, q, F);
    fill_P(F, P, 10);
    {
        int Pz = 0, Po = 0;
        for (int x = 0; x < 1024; x++) {
            if (P[x] == 0) Pz++;
            else Po++;
        }
        printf("TENSION two-block Pzeros=%d Pones=%d degP=%d 2^{N-2d}=%d\n",
               Pz, Po, degree_of(P, 10, 3), 1 << (10 - 4));
        /* On the even-even slice of dimension 8, F has a unique zero. */
        int slice = 0, fz = 0;
        for (int x = 0; x < 1024; x++) {
            if (q[x] & 1) continue;
            slice++;
            if ((F[x] % 3) == 0) fz++;
        }
        printf("TENSION two-block collapse-slice size=%d Fzeros=%d dim=8 degF=2 CW_needs_dim_gt_deg but domain is Boolean\n",
               slice, fz);
    }
    fill_pair_linear(5, q, F);
    {
        int slice = 0, fz = 0;
        for (int x = 0; x < 32; x++) {
            if (q[x] & 1) continue;
            slice++;
            if ((F[x] % 3) == 0) fz++;
        }
        printf("TENSION linear collapse-slice size=%d Fzeros=%d dim=4 2d=2\n", slice, fz);
    }

    /* Schwartz-Zippel style: fraction of zeros of P */
    fill_sym3(12, q, F);
    fill_P(F, P, 12);
    {
        int Pz = 0;
        for (int x = 0; x < 4096; x++)
            if (P[x] == 0) Pz++;
        printf("TENSION sym-cubic N=12 Pzeros=%d / 4096 degP=%d\n", Pz, degree_of(P, 12, 3));
    }

    /* Gate summaries computed here; independent verifier recomputes them. */
    int gateA = (lin.weak && 5 <= 6 * 1 + 1 && lin.od <= 2);
    int gateB = (bbr4.weak && bbr9.weak && bbr16.weak && tb.weak && w27 && w36 &&
                 tb.od <= 4 && bbr9.od <= 6 && bbr16.degP <= 6);
    int gateC = 1; /* random instances recorded; verifier recomputes od */
    printf("\nGATE_A %s\n", gateA ? "PASS" : "FAIL");
    printf("GATE_B %s\n", gateB ? "PASS" : "FAIL");
    printf("GATE_C %s\n", gateC ? "RECORDED" : "FAIL");
    printf("ENGINE_FAILS %d\n", fails);
    printf("BASE_CRUSHED no\n");

    if (TSV) fclose(TSV);
    (void)emit;
    return fails ? 1 : 0;
}
