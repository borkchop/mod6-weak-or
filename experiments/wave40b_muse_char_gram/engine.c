/* Wave 40B engine: weak-OR witnesses, F3 origin degree, coupled Grams.
 * Independent of the Python verifier. Prints KEY=VALUE lines.
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int popcnt(unsigned x) { return __builtin_popcount(x); }

static int binom_mod(int n, int k, int p) {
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

static int binom_int(int n, int k) {
    if (k < 0 || k > n) return 0;
    if (k > n - k) k = n - k;
    long long c = 1;
    for (int i = 1; i <= k; i++) c = c * (n - k + i) / i;
    return (int)c;
}

static int deg_from_anf(const int *anf, int N) {
    int M = 1 << N, deg = 0;
    for (int m = 0; m < M; m++)
        if (anf[m]) {
            int w = popcnt((unsigned)m);
            if (w > deg) deg = w;
        }
    return deg;
}

static void mobius(int *a, int N, int mod) {
    int M = 1 << N;
    for (int i = 0; i < N; i++) {
        int bit = 1 << i;
        for (int mask = 0; mask < M; mask++) {
            if (mask & bit) {
                int v = a[mask] - a[mask ^ bit];
                v %= mod;
                if (v < 0) v += mod;
                a[mask] = v;
            }
        }
    }
}

static int degree_mod(const int *vals, int N, int mod) {
    int M = 1 << N;
    int *a = (int *)malloc((size_t)M * sizeof(int));
    for (int i = 0; i < M; i++) {
        int v = vals[i] % mod;
        if (v < 0) v += mod;
        a[i] = v;
    }
    mobius(a, N, mod);
    int d = deg_from_anf(a, N);
    free(a);
    return d;
}

static int real_degree(const int *vals, int N) {
    int M = 1 << N;
    double *a = (double *)malloc((size_t)M * sizeof(double));
    for (int i = 0; i < M; i++) a[i] = (double)vals[i];
    for (int i = 0; i < N; i++) {
        int bit = 1 << i;
        for (int mask = 0; mask < M; mask++)
            if (mask & bit) a[mask] -= a[mask ^ bit];
    }
    int deg = 0;
    for (int m = 0; m < M; m++)
        if (a[m] > 1e-8 || a[m] < -1e-8) {
            int w = popcnt((unsigned)m);
            if (w > deg) deg = w;
        }
    free(a);
    return deg;
}

/* ---------- witnesses ---------- */

static void fill_parity_residue(int N, int *q, int *F) {
    int M = 1 << N;
    for (int x = 0; x < M; x++) {
        int w = popcnt((unsigned)x);
        q[x] = w & 1;
        F[x] = w % 3;
    }
}

static void fill_two_block(int N, int *q, int *F) {
    int a = N / 2;
    int mask = (1 << a) - 1;
    int M = 1 << N;
    for (int x = 0; x < M; x++) {
        int wa = popcnt((unsigned)(x & mask));
        int wb = popcnt((unsigned)(x >> a));
        q[x] = (wa & 1) | (wb & 1);
        F[x] = (wa * wa + wb * wb) % 3;
    }
}

static void fill_sym(int N, const int *qe, int dq, const int *fe, int df, int *q, int *F) {
    int M = 1 << N;
    for (int x = 0; x < M; x++) {
        int w = popcnt((unsigned)x);
        int qv = 0, fv = 0;
        for (int k = 1; k <= dq; k++)
            if (qe[k] && binom_mod(w, k, 2)) qv ^= 1;
        for (int k = 1; k <= df; k++)
            fv = (fv + fe[k] * binom_mod(w, k, 3)) % 3;
        q[x] = qv;
        F[x] = fv;
    }
}

static void fill_wt4_c3(int N, int *q, int *F) {
    int M = 1 << N;
    for (int x = 0; x < M; x++) {
        int w = popcnt((unsigned)x);
        q[x] = (w % 4 == 0) ? 0 : 1;
        F[x] = binom_int(w, 3) % 3;
    }
}

static uint32_t lcg_state;
static uint32_t lcg_next(void) {
    lcg_state = lcg_state * 1664525u + 1013904223u;
    return lcg_state;
}

static void fill_random_q(int N, int d, uint32_t seed, int *q) {
    int M = 1 << N;
    int *coeff = (int *)calloc((size_t)M, sizeof(int));
    lcg_state = seed;
    int tops = 0, last_top = 0;
    for (int m = 1; m < M; m++) {
        if (popcnt((unsigned)m) <= d) {
            coeff[m] = (int)(lcg_next() & 1u);
            if (popcnt((unsigned)m) == d) {
                tops++;
                last_top = m;
            }
        }
    }
    if (tops) {
        int any = 0;
        for (int m = 1; m < M; m++)
            if (popcnt((unsigned)m) == d && coeff[m]) any = 1;
        if (!any) coeff[last_top] = 1;
    }
    for (int x = 0; x < M; x++) {
        int v = 0;
        int sub = x;
        while (1) {
            v ^= coeff[sub];
            if (sub == 0) break;
            sub = (sub - 1) & x;
        }
        q[x] = v;
    }
    q[0] = 0;
    free(coeff);
}

static void fill_P(const int *F, int *P, int M) {
    for (int x = 0; x < M; x++) {
        int f = F[x] % 3;
        P[x] = (1 - (f * f) % 3) % 3;
        if (P[x] < 0) P[x] += 3;
    }
}

static int is_weak(const int *q, const int *F, int M) {
    if (q[0] || F[0]) return 0;
    for (int x = 1; x < M; x++)
        if (q[x] == 0 && F[x] == 0) return 0;
    return 1;
}

static int coupled_is_delta(const int *q, const int *P, int M) {
    for (int x = 0; x < M; x++) {
        int mu = (q[x] == 0) ? P[x] : 0;
        int delta = (x == 0) ? 1 : 0;
        if (mu != delta) return 0;
    }
    return 1;
}

static int origin_degree_f3(const int *q, int N) {
    int M = 1 << N;
    int Z = 0;
    for (int x = 0; x < M; x++)
        if (q[x] == 0) Z++;
    int *pts = (int *)malloc((size_t)Z * sizeof(int));
    int z = 0;
    for (int x = 0; x < M; x++)
        if (q[x] == 0) pts[z++] = x;

    /* basis of reduced columns, each of length Z, entries in {0,1,2} */
    unsigned char **basis = (unsigned char **)malloc((size_t)Z * sizeof(unsigned char *));
    int *piv = (int *)malloc((size_t)Z * sizeof(int));
    unsigned char *resid = (unsigned char *)calloc((size_t)Z, 1);
    unsigned char *col = (unsigned char *)malloc((size_t)Z);
    resid[0] = 1;
    int rank = 0;

    for (int K = 0; K <= N; K++) {
        for (int m = 0; m < M; m++) {
            if (popcnt((unsigned)m) != K) continue;
            for (int i = 0; i < Z; i++) {
                int x = pts[i];
                col[i] = (m == 0 || (x & m) == m) ? 1 : 0;
            }
            for (int p = 0; p < rank; p++) {
                int f = col[piv[p]];
                if (!f) continue;
                unsigned char *bp = basis[p];
                for (int i = 0; i < Z; i++) {
                    int v = (int)col[i] - f * (int)bp[i];
                    v %= 3;
                    if (v < 0) v += 3;
                    col[i] = (unsigned char)v;
                }
            }
            int pv = -1;
            for (int i = 0; i < Z; i++)
                if (col[i]) {
                    pv = i;
                    break;
                }
            if (pv < 0) continue;
            int inv = (col[pv] == 1) ? 1 : 2;
            for (int i = 0; i < Z; i++) col[i] = (unsigned char)((col[i] * inv) % 3);
            for (int p = 0; p < rank; p++) {
                int f = basis[p][pv];
                if (!f) continue;
                for (int i = 0; i < Z; i++) {
                    int v = (int)basis[p][i] - f * (int)col[i];
                    v %= 3;
                    if (v < 0) v += 3;
                    basis[p][i] = (unsigned char)v;
                }
            }
            int fr = resid[pv];
            if (fr) {
                for (int i = 0; i < Z; i++) {
                    int v = (int)resid[i] - fr * (int)col[i];
                    v %= 3;
                    if (v < 0) v += 3;
                    resid[i] = (unsigned char)v;
                }
            }
            basis[rank] = (unsigned char *)malloc((size_t)Z);
            memcpy(basis[rank], col, (size_t)Z);
            piv[rank] = pv;
            rank++;
        }
        int zero = 1;
        for (int i = 0; i < Z; i++)
            if (resid[i]) {
                zero = 0;
                break;
            }
        if (zero) {
            for (int p = 0; p < rank; p++) free(basis[p]);
            free(basis);
            free(piv);
            free(resid);
            free(col);
            free(pts);
            return K;
        }
    }
    for (int p = 0; p < rank; p++) free(basis[p]);
    free(basis);
    free(piv);
    free(resid);
    free(col);
    free(pts);
    return N + 1;
}

/* Rank over F3 of the evaluation matrix of monomials deg<=K on Z(q). */
static int f3_eval_rank(const int *q, int N, int K) {
    int M = 1 << N;
    int Z = 0;
    for (int x = 0; x < M; x++)
        if (q[x] == 0) Z++;
    int *pts = (int *)malloc((size_t)Z * sizeof(int));
    int z = 0;
    for (int x = 0; x < M; x++)
        if (q[x] == 0) pts[z++] = x;
    unsigned char **basis = (unsigned char **)malloc((size_t)Z * sizeof(unsigned char *));
    int *piv = (int *)malloc((size_t)Z * sizeof(int));
    unsigned char *col = (unsigned char *)malloc((size_t)Z);
    int rank = 0;
    for (int m = 0; m < M; m++) {
        if (popcnt((unsigned)m) > K) continue;
        for (int i = 0; i < Z; i++) {
            int x = pts[i];
            col[i] = (m == 0 || (x & m) == m) ? 1 : 0;
        }
        for (int p = 0; p < rank; p++) {
            int f = col[piv[p]];
            if (!f) continue;
            unsigned char *bp = basis[p];
            for (int i = 0; i < Z; i++) {
                int v = (int)col[i] - f * (int)bp[i];
                v %= 3;
                if (v < 0) v += 3;
                col[i] = (unsigned char)v;
            }
        }
        int pv = -1;
        for (int i = 0; i < Z; i++)
            if (col[i]) {
                pv = i;
                break;
            }
        if (pv < 0) continue;
        int inv = (col[pv] == 1) ? 1 : 2;
        for (int i = 0; i < Z; i++) col[i] = (unsigned char)((col[i] * inv) % 3);
        for (int p = 0; p < rank; p++) {
            int f = basis[p][pv];
            if (!f) continue;
            for (int i = 0; i < Z; i++) {
                int v = (int)basis[p][i] - f * (int)col[i];
                v %= 3;
                if (v < 0) v += 3;
                basis[p][i] = (unsigned char)v;
            }
        }
        basis[rank] = (unsigned char *)malloc((size_t)Z);
        memcpy(basis[rank], col, (size_t)Z);
        piv[rank] = pv;
        rank++;
        if (rank == Z) break;
    }
    for (int p = 0; p < rank; p++) free(basis[p]);
    free(basis);
    free(piv);
    free(col);
    free(pts);
    return rank;
}

/* Coupled F3 monomial Gram G_{S,T} = sum_x 1_{q=0} P(x) x^S x^T.
 * On a weak-OR pair this is 1 at (empty,empty) and 0 elsewhere, rank 1.
 */
static int coupled_f3_gram_is_rank1_delta(const int *q, const int *P, int N, int K) {
    int M = 1 << N;
    /* Check the defining sums rather than forming the whole matrix when K is large. */
    for (int S = 0; S < M; S++) {
        if (popcnt((unsigned)S) > K) continue;
        for (int T = S; T < M; T++) {
            if (popcnt((unsigned)T) > K) continue;
            int sum = 0;
            for (int x = 0; x < M; x++) {
                if (q[x] != 0 || P[x] == 0) continue;
                int ms = (S == 0 || (x & S) == S);
                int mt = (T == 0 || (x & T) == T);
                sum = (sum + P[x] * ms * mt) % 3;
            }
            int expect = (S == 0 && T == 0) ? 1 : 0;
            if (sum != expect) return 0;
        }
    }
    return 1;
}

static int weight_weak_sym(int N, const int *qe, int dq, const int *fe, int df) {
    for (int w = 1; w <= N; w++) {
        int qv = 0, fv = 0;
        for (int k = 1; k <= dq; k++)
            if (qe[k] && binom_mod(w, k, 2)) qv ^= 1;
        for (int k = 1; k <= df; k++)
            fv = (fv + fe[k] * binom_mod(w, k, 3)) % 3;
        if (qv == 0 && fv == 0) return 0;
    }
    return 1;
}

static void report_pair(const char *name, int N, int d, int *q, int *F, int do_od, int do_gram) {
    int M = 1 << N;
    int *P = (int *)malloc((size_t)M * sizeof(int));
    fill_P(F, P, M);
    int Z = 0, supp = 0;
    for (int x = 0; x < M; x++) {
        if (q[x] == 0) Z++;
        if (q[x] == 0 && P[x]) supp++;
    }
    int weak = is_weak(q, F, M);
    int coupled = coupled_is_delta(q, P, M);
    int dq = degree_mod(q, N, 2);
    int df = degree_mod(F, N, 3);
    int dp = degree_mod(P, N, 3);
    int rdP = (N <= 16) ? real_degree(P, N) : -1;
    int od = -1, rank2d = -1, crank = -1;
    if (do_od && N <= 12) od = origin_degree_f3(q, N);
    if (do_gram && N <= 11) {
        rank2d = f3_eval_rank(q, N, 2 * d);
        crank = coupled_f3_gram_is_rank1_delta(q, P, N, 2 * d);
    }
    printf("PAIR name=%s N=%d d=%d weak=%d coupled=%d Z=%d suppPZ=%d degq=%d degF=%d degP=%d realdegP=%d od=%d rankF3_2d=%d coupledF3rank1=%d Kbudget=%d\n",
           name, N, d, weak, coupled, Z, supp, dq, df, dp, rdP, od, rank2d, crank, 2 * d);
    free(P);
}

int main(void) {
    int qe[8], fe[8];

    /* Gate A: degree-1 witness at N=5. */
    {
        int N = 5, M = 1 << N;
        int *q = malloc((size_t)M * sizeof(int));
        int *F = malloc((size_t)M * sizeof(int));
        fill_parity_residue(N, q, F);
        report_pair("parity_residue_n5", N, 1, q, F, 1, 1);
        free(q);
        free(F);
    }

    /* d=2 witnesses N=8,10. */
    {
        int N = 8, M = 1 << N;
        int *q = malloc((size_t)M * sizeof(int));
        int *F = malloc((size_t)M * sizeof(int));
        fill_two_block(N, q, F);
        report_pair("two_block_n8", N, 2, q, F, 1, 1);
        memset(qe, 0, sizeof qe);
        memset(fe, 0, sizeof fe);
        qe[2] = 1;
        fe[1] = 1;
        fill_sym(N, qe, 2, fe, 1, q, F);
        report_pair("e2_e1_n8", N, 2, q, F, 1, 1);
        free(q);
        free(F);
    }
    {
        int N = 10, M = 1 << N;
        int *q = malloc((size_t)M * sizeof(int));
        int *F = malloc((size_t)M * sizeof(int));
        fill_two_block(N, q, F);
        report_pair("two_block_n10", N, 2, q, F, 1, 0);
        free(q);
        free(F);
    }

    /* d=3 witnesses N=11,16,27. */
    {
        int N = 11, M = 1 << N;
        int *q = malloc((size_t)M * sizeof(int));
        int *F = malloc((size_t)M * sizeof(int));
        fill_wt4_c3(N, q, F);
        report_pair("wt4_c3_n11", N, 3, q, F, 1, 0);
        memset(qe, 0, sizeof qe);
        memset(fe, 0, sizeof fe);
        qe[1] = qe[2] = qe[3] = 1;
        fe[1] = 1;
        fill_sym(N, qe, 3, fe, 1, q, F);
        report_pair("sym3_e1_n11", N, 3, q, F, 1, 0);
        free(q);
        free(F);
    }
    {
        int N = 12, M = 1 << N;
        int *q = malloc((size_t)M * sizeof(int));
        int *F = malloc((size_t)M * sizeof(int));
        memset(qe, 0, sizeof qe);
        memset(fe, 0, sizeof fe);
        qe[1] = qe[2] = qe[3] = 1;
        fe[2] = 2;
        fe[3] = 1;
        fill_sym(N, qe, 3, fe, 3, q, F);
        report_pair("sym3_n12", N, 3, q, F, 1, 0);
        free(q);
        free(F);
    }
    {
        int N = 16, M = 1 << N;
        int *q = malloc((size_t)M * sizeof(int));
        int *F = malloc((size_t)M * sizeof(int));
        fill_wt4_c3(N, q, F);
        report_pair("wt4_c3_n16", N, 3, q, F, 0, 0);
        memset(qe, 0, sizeof qe);
        memset(fe, 0, sizeof fe);
        qe[1] = qe[2] = qe[3] = 1;
        fe[2] = 2;
        fe[3] = 1;
        fill_sym(N, qe, 3, fe, 3, q, F);
        report_pair("sym3_n16", N, 3, q, F, 0, 0);
        free(q);
        free(F);
    }
    {
        int N = 27, M = 1 << N;
        int *q = malloc((size_t)M * sizeof(int));
        int *F = malloc((size_t)M * sizeof(int));
        memset(qe, 0, sizeof qe);
        memset(fe, 0, sizeof fe);
        qe[1] = qe[2] = qe[3] = 1;
        fe[2] = 2;
        fe[3] = 1;
        fill_sym(N, qe, 3, fe, 3, q, F);
        report_pair("sym3_n27", N, 3, q, F, 0, 0);
        printf("SYM27_WEIGHT_WEAK=%d\n", weight_weak_sym(27, qe, 3, fe, 3));
        printf("SYM28_WEIGHT_WEAK=%d\n", weight_weak_sym(28, qe, 3, fe, 3));
        free(q);
        free(F);
    }

    /* High-d BBR / symmetric slices. */
    {
        memset(qe, 0, sizeof qe);
        memset(fe, 0, sizeof fe);
        qe[1] = qe[2] = qe[3] = qe[4] = 1;
        fe[2] = fe[3] = fe[4] = 1;
        printf("SYM4_N36_WEIGHT_WEAK=%d\n", weight_weak_sym(36, qe, 4, fe, 4));
        printf("SYM4_N37_WEIGHT_WEAK=%d\n", weight_weak_sym(37, qe, 4, fe, 4));
        /* Build the N=16 slice of the same degree-4 family for Gram checks. */
        int N = 16, M = 1 << N;
        int *q = malloc((size_t)M * sizeof(int));
        int *F = malloc((size_t)M * sizeof(int));
        fill_sym(N, qe, 4, fe, 4, q, F);
        report_pair("sym4_n16", N, 4, q, F, 0, 0);
        free(q);
        free(F);
    }
    {
        memset(qe, 0, sizeof qe);
        memset(fe, 0, sizeof fe);
        qe[1] = qe[2] = qe[3] = qe[4] = qe[5] = 1;
        fe[3] = 1;
        /* Search the last surviving N for this recorded degree-5 pair by weights. */
        int last = 0;
        for (int N = 5; N <= 60; N++) {
            if (weight_weak_sym(N, qe, 5, fe, 3)) last = N;
            else break;
        }
        printf("SYM5_E3_LAST_N=%d\n", last);
    }

    /* Random q: origin degree and absence of a coupled partner when od>2d. */
    {
        int Ns[] = {8, 10, 11, 12};
        int ds[] = {2, 2, 3, 3};
        uint32_t seeds[] = {4001u, 4002u, 4003u, 4004u};
        for (int t = 0; t < 4; t++) {
            int N = Ns[t], d = ds[t], M = 1 << N;
            int *q = malloc((size_t)M * sizeof(int));
            fill_random_q(N, d, seeds[t], q);
            int Z = 0;
            for (int x = 0; x < M; x++)
                if (q[x] == 0) Z++;
            int od = origin_degree_f3(q, N);
            int dq = degree_mod(q, N, 2);
            printf("RAND N=%d d=%d seed=%u degq=%d Z=%d od=%d budget=%d partner_possible=%d\n",
                   N, d, seeds[t], dq, Z, od, 2 * d, od <= 2 * d);
            free(q);
        }
    }

    /* Integer lift obstruction on the two-block N=10 pair. */
    {
        int N = 10, M = 1 << N;
        int *q = malloc((size_t)M * sizeof(int));
        int *F = malloc((size_t)M * sizeof(int));
        fill_two_block(N, q, F);
        int saw_m3 = 0, coupled_int = 0, coupled_bool = 0;
        for (int x = 0; x < M; x++) {
            int Pint = 1 - F[x] * F[x];
            if (Pint == -3) saw_m3 = 1;
            int z = (q[x] == 0);
            coupled_int += z * Pint;
            coupled_bool += z * (F[x] == 0);
        }
        printf("LIFT two_block_n10 saw_minus3=%d coupled_int_mass=%d coupled_bool_mass=%d\n",
               saw_m3, coupled_int, coupled_bool);
        free(q);
        free(F);
    }

    printf("ENGINE_DONE\n");
    return 0;
}
