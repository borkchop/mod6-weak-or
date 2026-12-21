/* Wave 39D exact engine: witnesses, symmetric census, F_3 origin duals.
   Couples q (mod 2) with P = 1-F^2 (mod 3). No q-alone overlap bound is used. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int popcnt(uint32_t x) { return __builtin_popcount(x); }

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
    long long c = 1;
    for (int i = 0; i < k; i++) c = c * (n - i) / (i + 1);
    return (int)c;
}

static int dim_leq(int N, int K) {
    int s = 0;
    if (K > N) K = N;
    for (int j = 0; j <= K; j++) s += binom_int(N, j);
    return s;
}

/* ---------- witnesses ---------- */

static int two_block_n10(void) {
    for (int x = 1; x < (1 << 10); x++) {
        int wa = popcnt((uint32_t)(x & 31));
        int wb = popcnt((uint32_t)(x >> 5));
        int q = (wa & 1) | (wb & 1);
        int fv = (wa * wa + wb * wb) % 3;
        if (!q && !fv) return 0;
    }
    return 1;
}

static int d1_n5(void) {
    for (int x = 1; x < 32; x++) {
        int w = popcnt((uint32_t)x);
        if ((w & 1) == 0 && (w % 3) == 0) return 0;
    }
    return 1;
}

static int sym_pair_ok(int n, int d, const int *a2, const int *a3, int *fail_w) {
    for (int w = 1; w <= n; w++) {
        int qv = 0, fv = 0;
        for (int k = 1; k <= d; k++) {
            qv ^= (a2[k - 1] & 1) & binom_mod(w, k, 2);
            fv = (fv + a3[k - 1] * binom_mod(w, k, 3)) % 3;
        }
        if (!qv && !fv) {
            if (fail_w) *fail_w = w;
            return 0;
        }
    }
    if (fail_w) *fail_w = -1;
    return 1;
}

/* BBR-style pair at N=16, d=3: zeros of q on weights 0 mod 4, F = C(wt,3). */
static int bbr_n16_d3(void) {
    for (int x = 1; x < (1 << 16); x++) {
        int w = popcnt((uint32_t)x);
        int q = (w % 4) != 0; /* 1 unless weight divisible by 4 */
        /* q as stated must be a degree-<=3 F2 function. Weight mod 4 is NOT
           automatically degree 3. This routine only checks the numeric pair
           (wt mod 4 == 0) => C(wt,3) != 0, used as a covering check. */
        int fv = binom_mod(w, 3, 3);
        if ((w % 4) == 0 && fv == 0) return 0;
        (void)q;
    }
    return 1;
}

static int matching_n4(void) {
    /* q = x0 x1 + x2 x3, F = x0 + x1 + x2 + x3 over F3. Degree 2. */
    for (int x = 1; x < 16; x++) {
        int q = (((x >> 0) & 1) & ((x >> 1) & 1)) ^ (((x >> 2) & 1) & ((x >> 3) & 1));
        int fv = (((x >> 0) & 1) + ((x >> 1) & 1) + ((x >> 2) & 1) + ((x >> 3) & 1)) % 3;
        if (!q && !fv) return 0;
    }
    return 1;
}

/* ---------- F3 Gaussian origin degree ---------- */

static int gauss_in_span(int rows, int cols, uint8_t *M, uint8_t *target) {
    /* M is rows x cols, row-major. Return 1 if target is in the column span. */
    int r = 0;
    int *pivcol = (int *)malloc((size_t)cols * sizeof(int));
    uint8_t *A = (uint8_t *)malloc((size_t)rows * (size_t)(cols + 1));
    if (!pivcol || !A) {
        free(pivcol);
        free(A);
        return -1;
    }
    for (int i = 0; i < rows; i++) {
        memcpy(A + i * (cols + 1), M + i * cols, (size_t)cols);
        A[i * (cols + 1) + cols] = target[i];
    }
    for (int c = 0; c < cols && r < rows; c++) {
        int piv = -1;
        for (int i = r; i < rows; i++) {
            if (A[i * (cols + 1) + c]) {
                piv = i;
                break;
            }
        }
        if (piv < 0) continue;
        if (piv != r) {
            for (int j = c; j <= cols; j++) {
                uint8_t tmp = A[r * (cols + 1) + j];
                A[r * (cols + 1) + j] = A[piv * (cols + 1) + j];
                A[piv * (cols + 1) + j] = tmp;
            }
        }
        uint8_t inv = A[r * (cols + 1) + c] == 1 ? 1 : 2; /* inverse in F3 */
        for (int j = c; j <= cols; j++)
            A[r * (cols + 1) + j] = (uint8_t)((A[r * (cols + 1) + j] * inv) % 3);
        for (int i = 0; i < rows; i++) {
            if (i == r) continue;
            uint8_t f = A[i * (cols + 1) + c];
            if (!f) continue;
            for (int j = c; j <= cols; j++) {
                int v = A[i * (cols + 1) + j] - f * A[r * (cols + 1) + j];
                v %= 3;
                if (v < 0) v += 3;
                A[i * (cols + 1) + j] = (uint8_t)v;
            }
        }
        pivcol[r] = c;
        r++;
    }
    int ok = 1;
    for (int i = r; i < rows; i++) {
        if (A[i * (cols + 1) + cols]) {
            ok = 0;
            break;
        }
    }
    free(A);
    free(pivcol);
    return ok;
}

/* Extract a dual: mu on rows with M^T mu = 0 and mu·target != 0.
   Returns support size, writes mu[0..rows). */
static int extract_dual(int rows, int cols, uint8_t *M, uint8_t *target, uint8_t *mu) {
    /* Solve M^T mu = 0 by Gaussian elimination on the transpose system.
       Unknowns: `rows` values of mu. Equations: `cols` moment constraints.
       We also want mu·target = 1. */
    int unk = rows;
    int eqs = cols + 1;
    uint8_t *A = (uint8_t *)calloc((size_t)eqs * (size_t)(unk + 1), 1);
    if (!A) return -1;
    for (int c = 0; c < cols; c++) {
        for (int i = 0; i < rows; i++) A[c * (unk + 1) + i] = M[i * cols + c];
        A[c * (unk + 1) + unk] = 0;
    }
    for (int i = 0; i < rows; i++) A[cols * (unk + 1) + i] = target[i];
    A[cols * (unk + 1) + unk] = 1;

    int r = 0;
    int *where = (int *)malloc((size_t)unk * sizeof(int));
    for (int i = 0; i < unk; i++) where[i] = -1;
    for (int c = 0; c < unk && r < eqs; c++) {
        int piv = -1;
        for (int i = r; i < eqs; i++) {
            if (A[i * (unk + 1) + c]) {
                piv = i;
                break;
            }
        }
        if (piv < 0) continue;
        if (piv != r) {
            for (int j = c; j <= unk; j++) {
                uint8_t tmp = A[r * (unk + 1) + j];
                A[r * (unk + 1) + j] = A[piv * (unk + 1) + j];
                A[piv * (unk + 1) + j] = tmp;
            }
        }
        uint8_t inv = A[r * (unk + 1) + c] == 1 ? 1 : 2;
        for (int j = c; j <= unk; j++)
            A[r * (unk + 1) + j] = (uint8_t)((A[r * (unk + 1) + j] * inv) % 3);
        for (int i = 0; i < eqs; i++) {
            if (i == r) continue;
            uint8_t f = A[i * (unk + 1) + c];
            if (!f) continue;
            for (int j = c; j <= unk; j++) {
                int v = A[i * (unk + 1) + j] - f * A[r * (unk + 1) + j];
                v %= 3;
                if (v < 0) v += 3;
                A[i * (unk + 1) + j] = (uint8_t)v;
            }
        }
        where[c] = r;
        r++;
    }
    for (int i = r; i < eqs; i++) {
        int nz = 0;
        for (int j = 0; j < unk; j++) nz |= A[i * (unk + 1) + j];
        if (!nz && A[i * (unk + 1) + unk]) {
            free(A);
            free(where);
            return -1;
        }
    }
    memset(mu, 0, (size_t)rows);
    for (int c = 0; c < unk; c++) {
        if (where[c] >= 0) mu[c] = A[where[c] * (unk + 1) + unk];
    }
    int supp = 0, ip = 0;
    for (int i = 0; i < rows; i++) {
        if (mu[i]) supp++;
        ip = (ip + mu[i] * target[i]) % 3;
    }
    free(A);
    free(where);
    if (ip == 0) return -1;
    return supp;
}

static int collect_monomials(int N, int K, uint32_t *out) {
    int D = 0;
    uint32_t lim = 1u << N;
    for (uint32_t m = 0; m < lim; m++) {
        if (popcnt(m) <= K) out[D++] = m;
    }
    return D;
}

static int origin_degree_leq(int N, int K, const uint32_t *Z, int zsz, uint8_t *Mbuf,
                             uint32_t *mons) {
    int D = collect_monomials(N, K, mons);
    uint8_t *target = (uint8_t *)malloc((size_t)zsz);
    int origin_row = -1;
    for (int i = 0; i < zsz; i++) {
        if (Z[i] == 0) origin_row = i;
        target[i] = (Z[i] == 0) ? 1 : 0;
        uint32_t x = Z[i];
        for (int c = 0; c < D; c++) Mbuf[i * D + c] = ((x & mons[c]) == mons[c]) ? 1 : 0;
    }
    if (origin_row < 0) {
        free(target);
        return 0;
    }
    int ok = gauss_in_span(zsz, D, Mbuf, target);
    free(target);
    return ok;
}

static int origin_degree(int N, const uint32_t *Z, int zsz) {
    int Dmax = dim_leq(N, N);
    uint8_t *Mbuf = (uint8_t *)malloc((size_t)zsz * (size_t)Dmax);
    uint32_t *mons = (uint32_t *)malloc((size_t)Dmax * sizeof(uint32_t));
    if (!Mbuf || !mons) {
        free(Mbuf);
        free(mons);
        return -1;
    }
    int ans = N + 1;
    int lo = 0, hi = N;
    while (lo <= hi) {
        int mid = (lo + hi) / 2;
        if (origin_degree_leq(N, mid, Z, zsz, Mbuf, mons)) {
            ans = mid;
            hi = mid - 1;
        } else {
            lo = mid + 1;
        }
    }
    free(Mbuf);
    free(mons);
    return ans;
}

/* Evaluate F2 ANF given coefficients packed by monomial mask. */
static int eval_f2_anf(int N, const uint8_t *coeff, uint32_t x) {
    int v = 0;
    uint32_t lim = 1u << N;
    for (uint32_t m = 1; m < lim; m++) {
        if (coeff[m] && ((x & m) == m)) v ^= 1;
    }
    return v;
}

static uint32_t rng_state = 0xC0FFEE11u;
static uint32_t rnd(void) {
    rng_state = rng_state * 1664525u + 1013904223u;
    return rng_state;
}

static void random_anf(int N, int d, uint8_t *coeff) {
    uint32_t lim = 1u << N;
    memset(coeff, 0, lim);
    for (uint32_t m = 1; m < lim; m++) {
        if (popcnt(m) <= d) coeff[m] = (uint8_t)(rnd() & 1u);
    }
}

static int fill_zeros(int N, const uint8_t *coeff, uint32_t *Z) {
    int zsz = 0;
    uint32_t lim = 1u << N;
    for (uint32_t x = 0; x < lim; x++) {
        if (eval_f2_anf(N, coeff, x) == 0) Z[zsz++] = x;
    }
    return zsz;
}

/* Symmetric elementary ANF: coeff of monomials of size k equal a_k. */
static void symmetric_anf(int N, int d, const int *a2, uint8_t *coeff) {
    uint32_t lim = 1u << N;
    memset(coeff, 0, lim);
    for (uint32_t m = 1; m < lim; m++) {
        int k = popcnt(m);
        if (k <= d) coeff[m] = (uint8_t)(a2[k - 1] & 1);
    }
}

static void print_dual_weights(int N, const uint32_t *Z, int zsz, const uint8_t *mu) {
    int wt[64];
    int mass[3];
    memset(wt, 0, sizeof(wt));
    memset(mass, 0, sizeof(mass));
    int supp = 0;
    for (int i = 0; i < zsz; i++) {
        if (!mu[i]) continue;
        supp++;
        mass[mu[i]]++;
        wt[popcnt(Z[i])]++;
    }
    printf("DUAL_SUPPORT %d MASS1 %d MASS2 %d MU0 %d WEIGHTS", supp, mass[1], mass[2],
           0);
    for (int i = 0; i < zsz; i++) {
        if (Z[i] == 0) {
            printf(" MU0 %d", mu[i]);
            break;
        }
    }
    printf(" BY_WT");
    for (int w = 0; w <= N; w++) {
        if (wt[w]) printf(" %d:%d", w, wt[w]);
    }
    printf("\n");
}

static int try_extract_and_print(int N, int K, const uint32_t *Z, int zsz) {
    int D = dim_leq(N, K);
    uint32_t *mons = (uint32_t *)malloc((size_t)D * sizeof(uint32_t));
    uint8_t *M = (uint8_t *)malloc((size_t)zsz * (size_t)D);
    uint8_t *target = (uint8_t *)malloc((size_t)zsz);
    uint8_t *mu = (uint8_t *)malloc((size_t)zsz);
    collect_monomials(N, K, mons);
    for (int i = 0; i < zsz; i++) {
        target[i] = (Z[i] == 0) ? 1 : 0;
        for (int c = 0; c < D; c++) M[i * D + c] = ((Z[i] & mons[c]) == mons[c]) ? 1 : 0;
    }
    int in_span = gauss_in_span(zsz, D, M, target);
    int supp = -1;
    if (!in_span) {
        supp = extract_dual(zsz, D, M, target, mu);
        printf("SEPARATOR_FAIL N %d K %d Z %d DUAL_SUPP %d\n", N, K, zsz, supp);
        if (supp > 0) {
            print_dual_weights(N, Z, zsz, mu);
            printf("DUAL_POINTS");
            for (int i = 0; i < zsz; i++) {
                if (!mu[i]) continue;
                printf(" %u:%u", Z[i], mu[i]);
            }
            printf("\n");
        }
    } else {
        printf("SEPARATOR_OK N %d K %d Z %d\n", N, K, zsz);
    }
    free(mons);
    free(M);
    free(target);
    free(mu);
    return in_span;
}

/* q-alone t-overlap diagnostic: max over coordinates of |Z ∩ (Z xor e_i)|.
   This ignores P and is recorded only as a dead control. */
static int q_alone_overlap(int N, const uint8_t *inZ) {
    uint32_t lim = 1u << N;
    int best = 0;
    for (int i = 0; i < N; i++) {
        int cnt = 0;
        uint32_t bit = 1u << i;
        for (uint32_t x = 0; x < lim; x++) {
            if (inZ[x] && inZ[x ^ bit]) cnt++;
        }
        if (cnt > best) best = cnt;
    }
    return best;
}

int main(void) {
    int fails = 0;

    printf("WITNESS d1_n5 %d\n", d1_n5());
    printf("WITNESS two_block_n10 %d\n", two_block_n10());
    printf("WITNESS matching_n4 %d\n", matching_n4());
    printf("COVER_n16_wt_mod4 %d\n", bbr_n16_d3());

    int a2_3[3] = {1, 1, 1}, a3_3[3] = {0, 1, 2};
    int fw = 0;
    printf("WITNESS d3_n27 %d\n", sym_pair_ok(27, 3, a2_3, a3_3, &fw));
    printf("OBSTRUCTION d3_n28_failw %d\n",
           sym_pair_ok(28, 3, a2_3, a3_3, &fw) ? -1 : fw);
    int a2_4[4] = {1, 1, 1, 1}, a3_4[4] = {0, 1, 1, 1};
    printf("WITNESS d4_n36 %d\n", sym_pair_ok(36, 4, a2_4, a3_4, &fw));
    printf("OBSTRUCTION d4_n37_failw %d\n",
           sym_pair_ok(37, 4, a2_4, a3_4, &fw) ? -1 : fw);

    /* Symmetric census: max N in 1..37 for each d. */
    for (int d = 1; d <= 4; d++) {
        int best = 0;
        int ba2[4] = {0}, ba3[4] = {0};
        int ncoeff2 = 1 << d;
        int ncoeff3 = 1;
        for (int i = 0; i < d; i++) ncoeff3 *= 3;
        for (int N = 1; N <= 37; N++) {
            int found = 0;
            int ca2[4] = {0}, ca3[4] = {0};
            for (int m2 = 1; m2 < ncoeff2 && !found; m2++) {
                for (int k = 0; k < d; k++) ca2[k] = (m2 >> k) & 1;
                for (int m3 = 1; m3 < ncoeff3 && !found; m3++) {
                    int t = m3;
                    int nonzero = 0;
                    for (int k = 0; k < d; k++) {
                        ca3[k] = t % 3;
                        t /= 3;
                        nonzero |= ca3[k];
                    }
                    if (!nonzero) continue;
                    if (sym_pair_ok(N, d, ca2, ca3, &fw)) {
                        found = 1;
                        best = N;
                        memcpy(ba2, ca2, sizeof(ba2));
                        memcpy(ba3, ca3, sizeof(ba3));
                    }
                }
            }
            printf("SYM_EXISTS d %d N %d %d\n", d, N, found);
        }
        printf("SYM_MAX d %d N %d Q", d, best);
        for (int k = 0; k < d; k++) printf(" %d", ba2[k]);
        printf(" F");
        for (int k = 0; k < d; k++) printf(" %d", ba3[k]);
        printf("\n");
    }

    /* Exact unrestricted origin degrees and coupled duals, N<=10 samples. */
    for (int N = 6; N <= 10; N++) {
        for (int d = 1; d <= 4 && d <= N; d++) {
            int K = 2 * d;
            int samples = (N <= 8) ? 8 : 4;
            int min_o = N + 1, max_o = -1, n_sep = 0, n_fail = 0;
            int overlap_sep = 0, overlap_fail = 0;
            uint8_t *coeff = (uint8_t *)malloc(1u << N);
            uint32_t *Z = (uint32_t *)malloc((1u << N) * sizeof(uint32_t));
            uint8_t *inZ = (uint8_t *)malloc(1u << N);
            rng_state = 0xC0FFEE11u + 17u * (uint32_t)N + 31u * (uint32_t)d;
            for (int s = 0; s < samples; s++) {
                random_anf(N, d, coeff);
                int zsz = fill_zeros(N, coeff, Z);
                memset(inZ, 0, 1u << N);
                for (int i = 0; i < zsz; i++) inZ[Z[i]] = 1;
                int o = origin_degree(N, Z, zsz);
                if (o < min_o) min_o = o;
                if (o > max_o) max_o = o;
                int ov = q_alone_overlap(N, inZ);
                if (o <= K) {
                    n_sep++;
                    overlap_sep += ov;
                } else {
                    n_fail++;
                    overlap_fail += ov;
                    if (n_fail == 1) try_extract_and_print(N, K, Z, zsz);
                }
                printf("RAND_O N %d d %d sample %d Z %d o %d K %d overlap %d\n", N, d, s,
                       zsz, o, K, ov);
            }
            printf("RAND_SUMMARY N %d d %d min_o %d max_o %d n_sep %d n_fail %d "
                   "mean_ov_sep %d mean_ov_fail %d\n",
                   N, d, min_o, max_o, n_sep, n_fail,
                   n_sep ? overlap_sep / n_sep : -1, n_fail ? overlap_fail / n_fail : -1);
            free(coeff);
            free(Z);
            free(inZ);
        }
    }

    /* Structured seeds: two-block at N=10, symmetric cubics/quartics at small N. */
    {
        int N = 10, d = 2, K = 4;
        uint8_t *coeff = (uint8_t *)calloc(1u << N, 1);
        uint32_t *Z = (uint32_t *)malloc((1u << N) * sizeof(uint32_t));
        /* two-block q = parity(A) OR parity(B) = pA + pB + pA pB over F2. */
        for (uint32_t m = 1; m < (1u << N); m++) {
            int inA = (m & 31) == m;
            int inB = (m & ~31u) == m;
            int k = popcnt(m);
            if (inA && k == 1) coeff[m] = 1;
            if (inB && k == 1) coeff[m] = 1;
        }
        /* pA pB is sum of x_i x_j for i in A, j in B. */
        for (int i = 0; i < 5; i++)
            for (int j = 5; j < 10; j++) coeff[(1u << i) | (1u << j)] = 1;
        int zsz = fill_zeros(N, coeff, Z);
        int o = origin_degree(N, Z, zsz);
        printf("SEED two_block N 10 d 2 Z %d o %d K %d\n", zsz, o, K);
        try_extract_and_print(N, K, Z, zsz);
        free(coeff);
        free(Z);
    }

    for (int N = 6; N <= 12; N++) {
        int d = 3, K = 6;
        if (N < 3) continue;
        uint8_t *coeff = (uint8_t *)malloc(1u << N);
        uint32_t *Z = (uint32_t *)malloc((1u << N) * sizeof(uint32_t));
        int a2[3] = {1, 1, 1};
        symmetric_anf(N, 3, a2, coeff);
        int zsz = fill_zeros(N, coeff, Z);
        int o = origin_degree(N, Z, zsz);
        printf("SEED sym_e123 N %d Z %d o %d K %d\n", N, zsz, o, K);
        if (o > K) try_extract_and_print(N, K, Z, zsz);
        free(coeff);
        free(Z);
    }

    /* Linear parity seeds for Gate A scale. */
    for (int N = 5; N <= 8; N++) {
        uint8_t *coeff = (uint8_t *)calloc(1u << N, 1);
        uint32_t *Z = (uint32_t *)malloc((1u << N) * sizeof(uint32_t));
        for (int i = 0; i < N; i++) coeff[1u << i] = 1;
        int zsz = fill_zeros(N, coeff, Z);
        int o = origin_degree(N, Z, zsz);
        printf("SEED parity N %d Z %d o %d K2 %d\n", N, zsz, o, 2);
        free(coeff);
        free(Z);
    }

    if (!d1_n5() || !two_block_n10()) fails++;
    printf("ENGINE_FAILS %d\n", fails);
    return fails ? 1 : 0;
}
