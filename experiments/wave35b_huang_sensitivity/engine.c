/* Wave 35B engine: Huang signed hypercube, Cauchy interlacing,
 * Nisan-Szegedy/Tal sensitivity, and discrete Laplacian on the joint
 * pair (Z(q), P = 1 - F^2).
 *
 * Points are bitmasks. q is stored over F_2, F and P over F_3.
 */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define MAXN 16
#define MAXV (1 << MAXN)
#define MAXROWS 640

static int Nglob;
static int Vglob;
static int8_t Qv[MAXV], Fv[MAXV], Pv[MAXV];
static uint8_t InZq[MAXV], InZf[MAXV], InUn[MAXV], InPz[MAXV];

static int popcnt(int x) { return __builtin_popcount((unsigned)x); }

static int huang_sign(int n, int x, int i) {
    int bit = n - 1;
    if (i == bit) return 1;
    if (x & (1 << bit)) return -huang_sign(n - 1, x & ((1 << bit) - 1), i);
    return huang_sign(n - 1, x, i);
}

static int huang_sign_f3(int n, int x, int i) {
    return huang_sign(n, x, i) > 0 ? 1 : 2;
}

static uint64_t splitmix64(uint64_t *s) {
    uint64_t z = (*s += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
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
        n /= p;
        k /= p;
    }
    return res;
}

static void mobius_mod(int *a, int n, int mod) {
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

static int degree_from_values(const int8_t *vals, int n, int mod) {
    int V = 1 << n;
    int *a = (int *)malloc(sizeof(int) * (size_t)V);
    if (!a) return -2;
    for (int x = 0; x < V; x++) a[x] = vals[x];
    mobius_mod(a, n, mod);
    int deg = -1;
    for (int m = 0; m < V; m++) {
        int c = mod ? (a[m] % mod) : a[m];
        if (c) {
            int d = popcnt(m);
            if (d > deg) deg = d;
        }
    }
    free(a);
    return deg;
}

static void fill_weight_indicator(int8_t *out, int n, int modulus) {
    int V = 1 << n;
    for (int x = 0; x < V; x++) out[x] = (int8_t)((popcnt(x) % modulus) == 0 ? 0 : 1);
    out[0] = 0;
}

static void fill_binom_sym(int8_t *out, int n, int k, int prime) {
    int V = 1 << n;
    for (int x = 0; x < V; x++) out[x] = (int8_t)choose_mod(popcnt(x), k, prime);
    out[0] = 0;
}

static void fill_random_q(int n, int d, uint64_t seed) {
    int V = 1 << n;
    int *coeff = (int *)calloc((size_t)V, sizeof(int));
    uint64_t st = seed ? seed : 1;
    int tops[MAXV], nt = 0;
    for (int m = 1; m < V; m++) {
        if (popcnt(m) <= d) {
            coeff[m] = (int)(splitmix64(&st) & 1ULL);
            if (popcnt(m) == d) tops[nt++] = m;
        }
    }
    int any = 0;
    for (int i = 0; i < nt; i++) any |= coeff[tops[i]];
    if (nt && !any) coeff[tops[splitmix64(&st) % (uint64_t)nt]] = 1;
    for (int i = 0; i < n; i++) {
        int bit = 1 << i;
        for (int x = 0; x < V; x++) if (x & bit) coeff[x] ^= coeff[x ^ bit];
    }
    for (int x = 0; x < V; x++) Qv[x] = (int8_t)(coeff[x] & 1);
    Qv[0] = 0;
    free(coeff);
}

static void fill_parity(int n) {
    for (int x = 0; x < (1 << n); x++) Qv[x] = (int8_t)(popcnt(x) & 1);
    Qv[0] = 0;
}

static void two_block_n10(void) {
    Nglob = 10;
    Vglob = 1 << 10;
    for (int x = 0; x < Vglob; x++) {
        int wa = popcnt(x & 31), wb = popcnt(x >> 5);
        Qv[x] = (int8_t)((wa & 1) | (wb & 1));
        Fv[x] = (int8_t)((wa * wa + wb * wb) % 3);
    }
    Qv[0] = Fv[0] = 0;
}

static void masks_from_qP(void) {
    for (int x = 0; x < Vglob; x++) {
        InZq[x] = (Qv[x] == 0);
        InPz[x] = (Pv[x] == 0);
        InZf[x] = (Fv[x] == 0);
        InUn[x] = InZq[x] || (Pv[x] != 0); /* joint: zeros of q plus support of P */
    }
}

static void build_P_from_F(void) {
    for (int x = 0; x < Vglob; x++) {
        int f = Fv[x] % 3;
        int p = (1 - (f * f) % 3) % 3;
        if (p < 0) p += 3;
        Pv[x] = (int8_t)p;
    }
    masks_from_qP();
}

static int is_weak_or_qF(void) {
    if (Qv[0] || Fv[0]) return 0;
    for (int x = 1; x < Vglob; x++) if (Qv[x] == 0 && Fv[x] == 0) return 0;
    return 1;
}

static int is_origin_separator(void) {
    if (Pv[0] != 1) return 0;
    for (int x = 1; x < Vglob; x++) if (Qv[x] == 0 && Pv[x] != 0) return 0;
    return 1;
}

static int count_mask(const uint8_t *S) {
    int c = 0;
    for (int x = 0; x < Vglob; x++) c += S[x];
    return c;
}

static int max_induced_degree(const uint8_t *S) {
    int md = 0;
    for (int x = 0; x < Vglob; x++) if (S[x]) {
        int d = 0;
        for (int i = 0; i < Nglob; i++) d += S[x ^ (1 << i)];
        if (d > md) md = d;
    }
    return md;
}

static int cut_zq_supportP(void) {
    int e = 0;
    for (int x = 1; x < Vglob; x++) if (InZq[x]) {
        for (int i = 0; i < Nglob; i++) {
            int y = x ^ (1 << i);
            if (y > x && Pv[y] != 0 && !InZq[y]) e++;
        }
    }
    return e;
}

static void sensitivity_P(int *smax, int *s0, double *savg) {
    int mx = 0, at0 = 0;
    long sum = 0;
    for (int x = 0; x < Vglob; x++) {
        int s = 0;
        for (int i = 0; i < Nglob; i++) s += (Pv[x] != Pv[x ^ (1 << i)]);
        if (s > mx) mx = s;
        if (x == 0) at0 = s;
        sum += s;
    }
    *smax = mx;
    *s0 = at0;
    *savg = (double)sum / (double)Vglob;
}

static int joint_sensitivity_max(void) {
    int mx = 0;
    for (int x = 0; x < Vglob; x++) {
        int s = 0;
        for (int i = 0; i < Nglob; i++) {
            int y = x ^ (1 << i);
            if (Qv[x] != Qv[y] || Pv[x] != Pv[y]) s++;
        }
        if (s > mx) mx = s;
    }
    return mx;
}

static void apply_principal(const uint8_t *S, const double *v, double *w) {
    for (int x = 0; x < Vglob; x++) w[x] = 0.0;
    for (int x = 0; x < Vglob; x++) if (S[x]) {
        double s = 0.0;
        for (int i = 0; i < Nglob; i++) {
            int y = x ^ (1 << i);
            if (S[y]) s += (double)huang_sign(Nglob, x, i) * v[y];
        }
        w[x] = s;
    }
}

static double spectral_radius_signed(const uint8_t *S) {
    size_t nV = Vglob > 0 ? (size_t)Vglob : 1u;
    double *v = (double *)calloc(nV, sizeof(double));
    double *w = (double *)calloc(nV, sizeof(double));
    if (!v || !w) {
        free(v); free(w);
        return -1.0;
    }
    uint64_t st = 0x123456789abcdef0ULL;
    double nrm = 0.0;
    for (int x = 0; x < Vglob; x++) if (S[x]) {
        uint64_t r = splitmix64(&st);
        v[x] = ((int)(r >> 11) / 9007199254740992.0) * 2.0 - 1.0;
        nrm += v[x] * v[x];
    }
    nrm = sqrt(nrm);
    if (nrm < 1e-18) {
        free(v); free(w);
        return 0.0;
    }
    for (int x = 0; x < Vglob; x++) v[x] /= nrm;
    for (int it = 0; it < 70; it++) {
        apply_principal(S, v, w);
        nrm = 0.0;
        for (int x = 0; x < Vglob; x++) nrm += w[x] * w[x];
        nrm = sqrt(nrm);
        if (nrm < 1e-18) {
            free(v); free(w);
            return 0.0;
        }
        for (int x = 0; x < Vglob; x++) v[x] = w[x] / nrm;
    }
    apply_principal(S, v, w);
    nrm = 0.0;
    for (int x = 0; x < Vglob; x++) nrm += w[x] * w[x];
    double rho = sqrt(nrm);
    free(v); free(w);
    return rho;
}

static double laplacian_lambda_max(const uint8_t *S) {
    size_t nV = Vglob > 0 ? (size_t)Vglob : 1u;
    double *v = (double *)calloc(nV, sizeof(double));
    double *w = (double *)calloc(nV, sizeof(double));
    if (!v || !w) {
        free(v); free(w);
        return -1.0;
    }
    uint64_t st = 0xfedcba9876543210ULL;
    double nrm = 0.0;
    int card = 0;
    for (int x = 0; x < Vglob; x++) if (S[x]) {
        card++;
        uint64_t r = splitmix64(&st);
        v[x] = ((int)(r >> 11) / 9007199254740992.0) * 2.0 - 1.0;
        nrm += v[x] * v[x];
    }
    if (card <= 1) {
        free(v); free(w);
        return 0.0;
    }
    nrm = sqrt(nrm);
    for (int x = 0; x < Vglob; x++) v[x] /= nrm;
    double lam = 0.0;
    for (int it = 0; it < 50; it++) {
        for (int x = 0; x < Vglob; x++) w[x] = 0.0;
        for (int x = 0; x < Vglob; x++) if (S[x]) {
            int deg = 0;
            double acc = 0.0;
            for (int i = 0; i < Nglob; i++) {
                int y = x ^ (1 << i);
                if (S[y]) {
                    deg++;
                    acc += v[y];
                }
            }
            w[x] = (double)deg * v[x] - acc;
        }
        nrm = 0.0;
        lam = 0.0;
        double den = 0.0;
        for (int x = 0; x < Vglob; x++) {
            nrm += w[x] * w[x];
            lam += v[x] * w[x];
            den += v[x] * v[x];
        }
        nrm = sqrt(nrm);
        if (nrm < 1e-18) {
            lam = 0.0;
            break;
        }
        if (den > 0) lam /= den;
        for (int x = 0; x < Vglob; x++) v[x] = w[x] / nrm;
    }
    free(v); free(w);
    return lam;
}

static int f3_rank_principal(const uint8_t *S) {
    int idx[MAXV], m = 0;
    for (int x = 0; x < Vglob; x++) if (S[x]) idx[m++] = x;
    if (m == 0) return 0;
    if (m > 192) return -1;
    int *A = (int *)calloc((size_t)m * (size_t)m, sizeof(int));
    if (!A) return -2;
    for (int r = 0; r < m; r++) {
        int x = idx[r];
        for (int i = 0; i < Nglob; i++) {
            int y = x ^ (1 << i);
            if (!S[y]) continue;
            for (int t = 0; t < m; t++) if (idx[t] == y) {
                A[r * m + t] = huang_sign_f3(Nglob, x, i);
                break;
            }
        }
    }
    int rank = 0, row = 0;
    for (int col = 0; col < m && row < m; col++) {
        int piv = -1;
        for (int r = row; r < m; r++) if (A[r * m + col] % 3) { piv = r; break; }
        if (piv < 0) continue;
        if (piv != row) for (int c = 0; c < m; c++) {
            int tmp = A[row * m + c];
            A[row * m + c] = A[piv * m + c];
            A[piv * m + c] = tmp;
        }
        int inv = (A[row * m + col] % 3 == 1) ? 1 : 2;
        for (int c = 0; c < m; c++) A[row * m + c] = (A[row * m + c] * inv) % 3;
        for (int r = 0; r < m; r++) if (r != row && A[r * m + col]) {
            int f = A[r * m + col];
            for (int c = 0; c < m; c++) {
                int v = (A[r * m + c] - f * A[row * m + c]) % 3;
                if (v < 0) v += 3;
                A[r * m + c] = v;
            }
        }
        row++;
        rank++;
    }
    free(A);
    return rank;
}

/* Solve for a degree-k origin separator. If coeff_out != NULL, write ANF
 * coefficients of length 1<<n (only monomials of size <= k may be nonzero). */
static int solve_separator(const int *Z, int nz, int n, int k, int *coeff_out) {
    int V = 1 << n, cols = 0;
    int *mons = (int *)malloc(sizeof(int) * (size_t)V);
    if (!mons) return 0;
    for (int m = 0; m < V; m++) if (popcnt(m) <= k) mons[cols++] = m;
    int rows = nz;
    int *A = (int *)calloc((size_t)rows * (size_t)(cols + 1), sizeof(int));
    if (!A) {
        free(mons);
        return 0;
    }
    for (int r = 0; r < rows; r++) {
        int x = Z[r];
        for (int c = 0; c < cols; c++) A[r * (cols + 1) + c] = ((mons[c] & ~x) == 0);
        A[r * (cols + 1) + cols] = (x == 0) ? 1 : 0;
    }
    int row = 0;
    int *where = (int *)malloc(sizeof(int) * (size_t)cols);
    for (int c = 0; c < cols; c++) where[c] = -1;
    for (int col = 0; col < cols && row < rows; col++) {
        int piv = -1;
        for (int r = row; r < rows; r++) if (A[r * (cols + 1) + col] % 3) { piv = r; break; }
        if (piv < 0) continue;
        if (piv != row) for (int c = 0; c <= cols; c++) {
            int tmp = A[row * (cols + 1) + c];
            A[row * (cols + 1) + c] = A[piv * (cols + 1) + c];
            A[piv * (cols + 1) + c] = tmp;
        }
        int inv = (A[row * (cols + 1) + col] % 3 == 1) ? 1 : 2;
        for (int c = 0; c <= cols; c++) A[row * (cols + 1) + c] = (A[row * (cols + 1) + c] * inv) % 3;
        for (int r = 0; r < rows; r++) if (r != row && A[r * (cols + 1) + col]) {
            int f = A[r * (cols + 1) + col];
            for (int c = 0; c <= cols; c++) {
                int v = (A[r * (cols + 1) + c] - f * A[row * (cols + 1) + c]) % 3;
                if (v < 0) v += 3;
                A[r * (cols + 1) + c] = v;
            }
        }
        where[col] = row;
        row++;
    }
    int ok = 1;
    for (int r = row; r < rows; r++) if (A[r * (cols + 1) + cols] % 3) ok = 0;
    if (ok && coeff_out) {
        memset(coeff_out, 0, sizeof(int) * (size_t)V);
        for (int col = 0; col < cols; col++) {
            if (where[col] >= 0) coeff_out[mons[col]] = A[where[col] * (cols + 1) + cols] % 3;
        }
    }
    free(where);
    free(mons);
    free(A);
    return ok;
}

static void eval_anf_f3(const int *coeff, int n, int8_t *out) {
    int V = 1 << n;
    int *a = (int *)malloc(sizeof(int) * (size_t)V);
    for (int x = 0; x < V; x++) a[x] = coeff[x] % 3;
    for (int i = 0; i < n; i++) {
        int bit = 1 << i;
        for (int x = 0; x < V; x++) if (x & bit) a[x] = (a[x] + a[x ^ bit]) % 3;
    }
    for (int x = 0; x < V; x++) out[x] = (int8_t)a[x];
    free(a);
}

static int origin_degree_and_P(int n, int writeP) {
    int V = 1 << n;
    int *Z = (int *)malloc(sizeof(int) * (size_t)V);
    int *coeff = (int *)calloc((size_t)V, sizeof(int));
    int nz = 0;
    for (int x = 0; x < V; x++) if (Qv[x] == 0) Z[nz++] = x;
    int ans = -1;
    for (int k = 0; k <= n; k++) {
        if (solve_separator(Z, nz, n, k, writeP ? coeff : NULL)) {
            ans = k;
            if (writeP) {
                eval_anf_f3(coeff, n, Pv);
                for (int x = 0; x < V; x++) Fv[x] = 0; /* F unknown; joint uses P */
                masks_from_qP();
            }
            break;
        }
    }
    free(Z);
    free(coeff);
    return ans;
}

static int eval_linear_f3(const int *coeff, int n, int x) {
    int s = 0;
    for (int i = 0; i < n; i++) if (x & (1 << i)) s += coeff[i];
    return s % 3;
}

static int search_linear_partner(int n, int *out_coeff) {
    int V = 1 << n, total = 1;
    for (int i = 0; i < n; i++) total *= 3;
    int coeff[MAXN];
    for (int code = 1; code < total; code++) {
        int t = code;
        for (int i = 0; i < n; i++) {
            coeff[i] = t % 3;
            t /= 3;
        }
        int ok = 1;
        for (int x = 1; x < V; x++) {
            if (Qv[x] == 0 && eval_linear_f3(coeff, n, x) == 0) { ok = 0; break; }
        }
        if (ok) {
            memcpy(out_coeff, coeff, sizeof(int) * (size_t)n);
            return 1;
        }
    }
    return 0;
}

static int huang_square_ok(int n) {
    if (n > 8) return 1;
    int V = 1 << n;
    int *e = (int *)calloc((size_t)V, sizeof(int));
    int *Ae = (int *)calloc((size_t)V, sizeof(int));
    int *A2e = (int *)calloc((size_t)V, sizeof(int));
    int ok = 1;
    for (int b = 0; b < V && ok; b++) {
        memset(e, 0, sizeof(int) * (size_t)V);
        e[b] = 1;
        for (int x = 0; x < V; x++) {
            int s = 0;
            for (int i = 0; i < n; i++) s += huang_sign(n, x, i) * e[x ^ (1 << i)];
            Ae[x] = s;
        }
        for (int x = 0; x < V; x++) {
            int s = 0;
            for (int i = 0; i < n; i++) s += huang_sign(n, x, i) * Ae[x ^ (1 << i)];
            A2e[x] = s;
        }
        for (int x = 0; x < V; x++) if (A2e[x] != ((x == b) ? n : 0)) ok = 0;
    }
    free(e); free(Ae); free(A2e);
    return ok;
}

static int hillclimb_F(int n, int d, uint64_t seed, int steps) {
    /* Try to find F of degree <= d with no common zero with current Qv. */
    int V = 1 << n;
    int *coeff = (int *)calloc((size_t)V, sizeof(int));
    uint64_t st = seed;
    int mons[MAXV], nm = 0;
    for (int m = 1; m < V; m++) if (popcnt(m) <= d) mons[nm++] = m;
    for (int i = 0; i < nm; i++) coeff[mons[i]] = (int)(splitmix64(&st) % 3ULL);
    int8_t cur[MAXV];
    eval_anf_f3(coeff, n, cur);
    int uncovered = 0;
    for (int x = 1; x < V; x++) if (Qv[x] == 0 && cur[x] == 0) uncovered++;
    for (int s = 0; s < steps && uncovered; s++) {
        int m = mons[splitmix64(&st) % (uint64_t)nm];
        int old = coeff[m];
        int best = old, best_u = uncovered;
        for (int v = 0; v < 3; v++) if (v != old) {
            coeff[m] = v;
            eval_anf_f3(coeff, n, cur);
            int u = 0;
            for (int x = 1; x < V; x++) if (Qv[x] == 0 && cur[x] == 0) u++;
            if (u < best_u) { best_u = u; best = v; }
        }
        coeff[m] = best;
        uncovered = best_u;
    }
    int ok = (uncovered == 0);
    if (ok) {
        eval_anf_f3(coeff, n, Fv);
        Fv[0] = 0;
        build_P_from_F();
    }
    free(coeff);
    return ok;
}

typedef struct {
    char family[32];
    int d, N, seed;
    int deg_q, deg_F, deg_P3, deg_Preal;
    int zq, zf, un, pz;
    int md_q, md_u;
    double rho_q, rho_u, lap_u, sqrtN;
    int smax, s0, sj;
    double savg;
    int cut, rank_u, odeg;
    int weak, sep, huang_u, interlacing_ok;
    int partner; /* 1 if a degree-d F partner was found */
    int p_boolean;
} Row;

static Row rows[MAXROWS];
static int nrows = 0;

static void measure_current(const char *family, int d, int seed, int odeg, int weak, int sep, int partner) {
    Row *R = &rows[nrows++];
    memset(R, 0, sizeof(*R));
    snprintf(R->family, sizeof(R->family), "%s", family);
    R->d = d; R->N = Nglob; R->seed = seed;
    R->deg_q = degree_from_values(Qv, Nglob, 2);
    R->deg_F = degree_from_values(Fv, Nglob, 3);
    R->deg_P3 = degree_from_values(Pv, Nglob, 3);
    R->deg_Preal = degree_from_values(Pv, Nglob, 0);
    R->zq = count_mask(InZq);
    R->zf = partner ? count_mask(InZf) : -1;
    R->un = count_mask(InUn);
    R->p_boolean = 1;
    for (int x = 0; x < Vglob; x++) if (Pv[x] != 0 && Pv[x] != 1) R->p_boolean = 0;
    R->pz = count_mask(InPz);
    R->md_q = max_induced_degree(InZq);
    R->md_u = max_induced_degree(InUn);
    R->rho_q = spectral_radius_signed(InZq);
    R->rho_u = spectral_radius_signed(InUn);
    R->lap_u = laplacian_lambda_max(InUn);
    R->sqrtN = sqrt((double)Nglob);
    sensitivity_P(&R->smax, &R->s0, &R->savg);
    R->sj = joint_sensitivity_max();
    R->cut = cut_zq_supportP();
    R->rank_u = f3_rank_principal(InUn);
    R->odeg = odeg;
    R->weak = weak;
    R->sep = sep;
    R->partner = partner;
    R->huang_u = R->un > (1 << (Nglob - 1));
    R->interlacing_ok = (R->rho_q <= R->sqrtN + 1e-4) && (R->rho_u <= R->sqrtN + 1e-4);
}

static void emit_header(FILE *fp) {
    fprintf(fp,
            "family\td\tN\tseed\tdeg_q\tdeg_F\tdeg_P3\tdeg_Preal\t"
            "Zq\tZF\tUnion\tPZ\tmd_Zq\tmd_U\trho_Zq\trho_U\tlap_U\tsqrtN\t"
            "sP_max\tsP_0\tsP_avg\ts_joint\tcut\trankF3_U\torigin_deg\t"
            "weak\tsep\tpartner\thuang_union\tinterlacing_ok\tp_boolean\n");
}

static void emit_row(FILE *fp, const Row *R) {
    fprintf(fp,
            "%s\t%d\t%d\t%d\t%d\t%d\t%d\t%d\t%d\t%d\t%d\t%d\t%d\t%d\t"
            "%.6f\t%.6f\t%.6f\t%.6f\t%d\t%d\t%.4f\t%d\t%d\t%d\t%d\t"
            "%d\t%d\t%d\t%d\t%d\t%d\n",
            R->family, R->d, R->N, R->seed, R->deg_q, R->deg_F, R->deg_P3, R->deg_Preal,
            R->zq, R->zf, R->un, R->pz, R->md_q, R->md_u, R->rho_q, R->rho_u, R->lap_u,
            R->sqrtN, R->smax, R->s0, R->savg, R->sj, R->cut, R->rank_u, R->odeg,
            R->weak, R->sep, R->partner, R->huang_u, R->interlacing_ok, R->p_boolean);
}

static void load_qF_and_measure(const char *family, int d, int seed, int want_o) {
    build_P_from_F();
    int o = -1;
    if (want_o && Nglob <= 10) o = origin_degree_and_P(Nglob, 0);
    /* origin_degree_and_P with writeP=0 does not clobber P */
    int weak = is_weak_or_qF();
    int sep = is_origin_separator();
    measure_current(family, d, seed, o, weak, sep, weak);
}

int main(int argc, char **argv) {
    const char *tsv_path = argc >= 2 ? argv[1] : "results.tsv";
    const char *log_path = argc >= 3 ? argv[2] : "engine.log";
    FILE *logfp = fopen(log_path, "w");
    if (!logfp) logfp = stderr;

    for (int n = 1; n <= 8; n++) {
        if (!huang_square_ok(n)) {
            fprintf(stderr, "Huang A^2 != nI at n=%d\n", n);
            return 1;
        }
    }
    fprintf(logfp, "HUANG_SQUARE_OK 1..8\n");

    /* Gate 1: linear witnesses, N <= 6d+1. */
    int linear_max_n = 0;
    int coeff[MAXN];
    for (int n = 2; n <= 7; n++) {
        Nglob = n; Vglob = 1 << n;
        fill_parity(n);
        if (search_linear_partner(n, coeff)) {
            for (int x = 0; x < Vglob; x++) Fv[x] = (int8_t)eval_linear_f3(coeff, n, x);
            Fv[0] = 0;
            if (is_weak_or_qF()) {
                load_qF_and_measure("linear_parity", 1, 0, 1);
                if (n > linear_max_n) linear_max_n = n;
                fprintf(logfp, "LINEAR_PARITY N=%d\n", n);
            }
        }
    }

    /* Two-block quadratic witness. */
    two_block_n10();
    load_qF_and_measure("two_block", 2, 0, 1);

    /* Symmetric weight-mod-4 q with F = binom(wt,3) over F3, for d=3,4. */
    for (int n = 8; n <= 16; n++) {
        Nglob = n; Vglob = 1 << n;
        fill_weight_indicator(Qv, n, 4);
        fill_binom_sym(Fv, n, 3, 3);
        if (is_weak_or_qF()) {
            int dq = degree_from_values(Qv, n, 2);
            int df = degree_from_values(Fv, n, 3);
            int d = dq > df ? dq : df;
            load_qF_and_measure(n == 16 ? "bbr_theta_d4" : "sym_mod4_c3", d, 0, n <= 10);
            fprintf(logfp, "SYM_MOD4_C3 N=%d deg=(%d,%d) pairdeg=%d\n", n, dq, df, d);
        } else {
            fprintf(logfp, "SYM_MOD4_C3 N=%d NOT_WEAK\n", n);
        }
    }

    /* Classical indicator BBR pairs with 2^a 3^b > N, degrees computed. */
    int Ns[] = {4, 5, 8, 9, 10, 12, 16};
    for (int i = 0; i < (int)(sizeof Ns / sizeof Ns[0]); i++) {
        int N = Ns[i];
        int best = 99, ba = 0, bb = 0;
        for (int a = 1; a <= 5; a++) for (int b = 1; b <= 4; b++) {
            long long m = 1LL << a;
            for (int t = 0; t < b; t++) m *= 3;
            if (m <= N) continue;
            Nglob = N; Vglob = 1 << N;
            fill_weight_indicator(Qv, N, 1 << a);
            int mod3 = 1;
            for (int t = 0; t < b; t++) mod3 *= 3;
            fill_weight_indicator(Fv, N, mod3);
            if (!is_weak_or_qF()) continue;
            int dq = degree_from_values(Qv, N, 2);
            int df = degree_from_values(Fv, N, 3);
            int d = dq > df ? dq : df;
            if (d < best) { best = d; ba = a; bb = b; }
        }
        if (best < 99) {
            Nglob = N; Vglob = 1 << N;
            fill_weight_indicator(Qv, N, 1 << ba);
            int mod3 = 1;
            for (int t = 0; t < bb; t++) mod3 *= 3;
            fill_weight_indicator(Fv, N, mod3);
            char name[32];
            snprintf(name, sizeof(name), "bbr_ind");
            load_qF_and_measure(name, best, ba * 10 + bb, N <= 10);
            fprintf(logfp, "BBR_IND N=%d a=%d b=%d deg=%d\n", N, ba, bb, best);
        }
    }

    /* Random q: origin separator P of minimal F3 degree, joint (Z(q), P).
       Also hill-climb a degree-d partner at N=8. */
    for (int d = 2; d <= 4; d++) {
        int nlist[] = {8, 9, 10};
        for (int ni = 0; ni < 3; ni++) {
            int n = nlist[ni];
            if (d == 2 && n == 10) { /* still run N=10 for d=2 */ }
            for (int seed = 1; seed <= 5; seed++) {
                Nglob = n; Vglob = 1 << n;
                fill_random_q(n, d, 0x9e3779b97f4a7c15ULL ^ ((uint64_t)d << 32) ^ ((uint64_t)n << 16) ^ (uint64_t)seed);
                int o = origin_degree_and_P(n, 1);
                int partner = 0;
                if (n == 8) partner = hillclimb_F(n, d, 99 + 13 * d + seed, 400);
                if (partner) build_P_from_F();
                int sep = is_origin_separator();
                measure_current("random_q", d, seed, o, partner, sep, partner);
                fprintf(logfp, "RANDOM d=%d N=%d seed=%d o=%d partner=%d sep=%d Zq=%d\n",
                        d, n, seed, o, partner, sep, count_mask(InZq));
            }
        }
    }

    FILE *fp = fopen(tsv_path, "w");
    if (!fp) { perror(tsv_path); return 1; }
    emit_header(fp);
    for (int i = 0; i < nrows; i++) emit_row(fp, &rows[i]);
    fclose(fp);

    int linear_ok = (linear_max_n >= 5 && linear_max_n <= 6 * 1 + 1);
    int bbr_ok = 0, rand_ok = 0, interlacing_all = 1, real_gap = 0, sens_n = 0;
    int theta_d2 = 0, theta_d3 = 0, theta_d4 = 0;
    int rand_rows = 0, rand_sep = 0;
    for (int i = 0; i < nrows; i++) {
        Row *R = &rows[i];
        if (!R->interlacing_ok) interlacing_all = 0;
        if (R->weak && R->deg_Preal > R->deg_P3) real_gap++;
        if (R->weak && R->smax == R->N) sens_n++;
        if (!strcmp(R->family, "bbr_ind") && R->weak && R->N == 4 && R->d <= 2) theta_d2 = 1;
        if (!strcmp(R->family, "bbr_ind") && R->weak && R->N == 9 && R->d <= 3) theta_d3 = 1;
        if (!strcmp(R->family, "bbr_theta_d4") && R->weak && R->N == 16 && R->deg_q <= 4 && R->deg_F <= 4) theta_d4 = 1;
        if (!strcmp(R->family, "sym_mod4_c3") && R->weak && R->N == 9) theta_d3 = 1;
        if (!strcmp(R->family, "random_q")) {
            rand_rows++;
            if (R->sep && R->odeg >= 0) rand_sep++;
        }
    }
    bbr_ok = theta_d2 && theta_d3 && theta_d4;
    rand_ok = (rand_rows > 0 && rand_sep == rand_rows);

    fprintf(logfp, "ROWS %d\n", nrows);
    fprintf(logfp, "LINEAR_GATE %s maxN=%d ceiling=%d\n", linear_ok ? "PASS" : "FAIL", linear_max_n, 7);
    fprintf(logfp, "BBR_GATE %s d2=%d d3=%d d4=%d\n", bbr_ok ? "PASS" : "FAIL", theta_d2, theta_d3, theta_d4);
    fprintf(logfp, "RANDOM_Q_GATE %s rows=%d sep=%d\n", rand_ok ? "PASS" : "FAIL", rand_rows, rand_sep);
    fprintf(logfp, "INTERLACING %s REAL_GAP_WEAK %d SENS_EQ_N_WEAK %d\n",
            interlacing_all ? "OK" : "FAIL", real_gap, sens_n);
    fprintf(logfp, "BASE_STILL_2\n");
    fclose(logfp);

    printf("ENGINE_OK rows=%d linear=%d bbr=%d random=%d\n", nrows, linear_ok, bbr_ok, rand_ok);
    return (linear_ok && bbr_ok && rand_ok && interlacing_all) ? 0 : 1;
}
