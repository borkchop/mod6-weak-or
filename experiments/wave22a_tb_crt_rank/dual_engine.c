/* Dual-certificate and origin-degree engine for CRT zero sets.
 *
 * For each N=6..24 and d=2,3,4 this builds canonical binary polynomials q,
 * computes the unrestricted F3 origin degree of Z(q) when N<=12, extracts a
 * dual through degree d when one exists, and searches for coordinate-cube
 * duals at every N. Every emitted dual is written under certificates/.
 *
 * Build: gcc -O2 -std=c11 -Wall -Wextra -o dual_engine dual_engine.c
 */
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#define MAXN 24
#define MAXD 4

static int N;
static int popcnt(unsigned x) { return __builtin_popcount(x); }

static int binom_small(int n, int k) {
    if (k < 0 || k > n) return 0;
    int r = 1;
    if (k > n - k) k = n - k;
    for (int i = 1; i <= k; i++) r = r * (n - k + i) / i;
    return r;
}

static int degree_dim(int n, int k) {
    int s = 0;
    for (int j = 0; j <= k && j <= n; j++) s += binom_small(n, j);
    return s;
}

/* Families of q. Return 1 iff q(mask)=0. q(0)=0 is required. */
enum { FAM_ED = 0, FAM_MATCH = 1, FAM_E2E1 = 2, FAM_TB5 = 3 };

static const char *fam_name(int f) {
    switch (f) {
        case FAM_ED: return "e_d";
        case FAM_MATCH: return "disjoint_d_monomials";
        case FAM_E2E1: return "e2_plus_e1";
        case FAM_TB5: return "two_block_parity_or";
        default: return "unknown";
    }
}

static int q_eval(int fam, int d, unsigned mask) {
    int w = popcnt(mask);
    if (fam == FAM_ED) {
        return binom_small(w, d) & 1 ? 1 : 0;
    }
    if (fam == FAM_MATCH) {
        /* floor(N/d) disjoint monomials of degree d. */
        int blocks = N / d;
        int parity = 0;
        for (int b = 0; b < blocks; b++) {
            unsigned m = 0;
            for (int t = 0; t < d; t++) m |= 1u << (b * d + t);
            if ((mask & m) == m) parity ^= 1;
        }
        return parity;
    }
    if (fam == FAM_E2E1) {
        /* e1 + e2 over F2: C(w,1)+C(w,2) mod 2. */
        return ((w + binom_small(w, 2)) & 1);
    }
    if (fam == FAM_TB5) {
        /* Two contiguous blocks of size floor(N/2). q = OR(parity A, parity B)
         * = pA + pB + pA pB over F2, degree 2. Only meaningful for d>=2. */
        int h = N / 2;
        int pa = 0, pb = 0;
        for (int i = 0; i < h; i++) pa ^= (mask >> i) & 1;
        for (int i = h; i < N; i++) pb ^= (mask >> i) & 1;
        return pa | pb;
    }
    return 1;
}

static int q_degree(int fam, int d) {
    if (fam == FAM_ED) return d;
    if (fam == FAM_MATCH) return d;
    if (fam == FAM_E2E1) return 2;
    if (fam == FAM_TB5) return 2;
    return d;
}

/* Enumerate monomials of degree <= k as bitmasks. */
static int fill_monomials(int n, int k, unsigned *out) {
    int m = 0;
    out[m++] = 0;
    /* iterative combinations */
    unsigned idx[MAXN + 1];
    for (int deg = 1; deg <= k && deg <= n; deg++) {
        for (int i = 0; i < deg; i++) idx[i] = i;
        for (;;) {
            unsigned mask = 0;
            for (int i = 0; i < deg; i++) mask |= 1u << idx[i];
            out[m++] = mask;
            int t = deg - 1;
            while (t >= 0 && idx[t] == (unsigned)(n - deg + t)) t--;
            if (t < 0) break;
            idx[t]++;
            for (int i = t + 1; i < deg; i++) idx[i] = idx[i - 1] + 1;
        }
    }
    return m;
}

static int mod3(int x) {
    x %= 3;
    return x < 0 ? x + 3 : x;
}

/* Solve whether origin indicator on Z lies in span of monomials of deg<=k.
 * If not, extract a dual mu supported on Z. Z listed in zeros[0..nz). */
static int origin_in_span_or_dual(int n, int k, const unsigned *zeros, int nz,
                                  int *dual_w, int *has_dual) {
    unsigned *mons = malloc(sizeof(unsigned) * degree_dim(n, k) + 8);
    int D = fill_monomials(n, k, mons);
    /* Matrix A[nz x (D+1)] over F3, last col = target 1 at origin. */
    int cols = D + 1;
    unsigned char *A = calloc((size_t)nz * cols, 1);
    if (!A || !mons) { free(A); free(mons); return -1; }
    int origin_row = -1;
    for (int r = 0; r < nz; r++) {
        unsigned x = zeros[r];
        if (x == 0) origin_row = r;
        for (int c = 0; c < D; c++) {
            A[r * cols + c] = ((x & mons[c]) == mons[c]) ? 1 : 0;
        }
        A[r * cols + D] = (x == 0) ? 1 : 0;
    }
    if (origin_row < 0) { free(A); free(mons); return -1; }

    int rank = 0;
    int *where = malloc(sizeof(int) * D);
    for (int c = 0; c < D; c++) where[c] = -1;
    for (int c = 0; c < D; c++) {
        int piv = -1;
        for (int i = rank; i < nz; i++) if (A[i * cols + c]) { piv = i; break; }
        if (piv < 0) continue;
        if (piv != rank) {
            for (int j = 0; j < cols; j++) {
                unsigned char tmp = A[rank * cols + j];
                A[rank * cols + j] = A[piv * cols + j];
                A[piv * cols + j] = tmp;
            }
        }
        int inv = (A[rank * cols + c] == 1) ? 1 : 2;
        for (int j = c; j < cols; j++) A[rank * cols + j] = (A[rank * cols + j] * inv) % 3;
        for (int i = 0; i < nz; i++) {
            if (i == rank || !A[i * cols + c]) continue;
            int f = A[i * cols + c];
            for (int j = c; j < cols; j++) {
                A[i * cols + j] = mod3(A[i * cols + j] - f * A[rank * cols + j]);
            }
        }
        where[c] = rank;
        rank++;
        if (rank == nz) break;
    }
    int in_span = 1;
    for (int i = 0; i < nz; i++) {
        int all0 = 1;
        for (int c = 0; c < D; c++) if (A[i * cols + c]) { all0 = 0; break; }
        if (all0 && A[i * cols + D]) { in_span = 0; break; }
    }

    *has_dual = 0;
    if (!in_span && dual_w) {
        /* Recompute a dual from the original evaluation matrix via left kernel
         * with origin coordinate forced. Use a fresh matrix of size D x nz:
         * rows = monomials, cols = points. Kernel vector with mu(origin) != 0
         * and sum mu = 0 automatically if constants are a row... constants ARE
         * a monomial, so E^T mu = 0 includes sum mu = 0. Need mu(0) != 0.
         *
         * Build B[D x nz], row-reduce to find a kernel vector. */
        unsigned char *B = calloc((size_t)D * nz, 1);
        unsigned char *Krow = calloc((size_t)nz, 1);
        if (B && Krow) {
            for (int c = 0; c < D; c++) {
                for (int r = 0; r < nz; r++) {
                    unsigned x = zeros[r];
                    B[c * nz + r] = ((x & mons[c]) == mons[c]) ? 1 : 0;
                }
            }
            int *wh = malloc(sizeof(int) * nz);
            for (int r = 0; r < nz; r++) wh[r] = -1;
            int rk = 0;
            for (int col = 0; col < nz; col++) {
                int piv = -1;
                for (int i = rk; i < D; i++) if (B[i * nz + col]) { piv = i; break; }
                if (piv < 0) continue;
                if (piv != rk) {
                    for (int j = 0; j < nz; j++) {
                        unsigned char tmp = B[rk * nz + j];
                        B[rk * nz + j] = B[piv * nz + j];
                        B[piv * nz + j] = tmp;
                    }
                }
                int inv = (B[rk * nz + col] == 1) ? 1 : 2;
                for (int j = col; j < nz; j++) B[rk * nz + j] = (B[rk * nz + j] * inv) % 3;
                for (int i = 0; i < D; i++) {
                    if (i == rk || !B[i * nz + col]) continue;
                    int f = B[i * nz + col];
                    for (int j = col; j < nz; j++)
                        B[i * nz + j] = mod3(B[i * nz + j] - f * B[rk * nz + j]);
                }
                wh[col] = rk;
                rk++;
                if (rk == D) break;
            }
            /* Free columns give kernel basis. Search a combination with mu(0)!=0.
             * First try each free column's basis vector. */
            int found = 0;
            for (int free_col = 0; free_col < nz && !found; free_col++) {
                if (wh[free_col] != -1) continue;
                memset(Krow, 0, nz);
                Krow[free_col] = 1;
                for (int col = 0; col < nz; col++) {
                    if (wh[col] == -1) continue;
                    int rr = wh[col];
                    /* mu[col] = - B[rr, free] * mu[free]  (since pivot row has 1 at col) */
                    int v = B[rr * nz + free_col];
                    Krow[col] = v ? (3 - v) % 3 : 0;
                }
                if (Krow[origin_row]) {
                    found = 1;
                    for (int r = 0; r < nz; r++) dual_w[r] = Krow[r];
                }
            }
            /* If no single free column works, try sums of two. */
            if (!found) {
                int frees[64];
                int nf = 0;
                for (int col = 0; col < nz && nf < 64; col++) if (wh[col] == -1) frees[nf++] = col;
                for (int a = 0; a < nf && !found; a++) {
                    for (int b = a + 1; b < nf && !found; b++) {
                        for (int ca = 1; ca <= 2 && !found; ca++) {
                            /* reconstruct mu for free_a = ca, free_b = 1 */
                            unsigned char *mu = calloc(nz, 1);
                            mu[frees[a]] = ca;
                            mu[frees[b]] = 1;
                            for (int col = 0; col < nz; col++) {
                                if (wh[col] == -1) continue;
                                int rr = wh[col];
                                int v = (B[rr * nz + frees[a]] * ca + B[rr * nz + frees[b]]) % 3;
                                mu[col] = v ? (3 - v) % 3 : 0;
                            }
                            if (mu[origin_row]) {
                                found = 1;
                                for (int r = 0; r < nz; r++) dual_w[r] = mu[r];
                            }
                            free(mu);
                        }
                    }
                }
            }
            *has_dual = found;
            free(wh);
        }
        free(B); free(Krow);
    }
    free(where); free(A); free(mons);
    return in_span ? 1 : 0;
}

static int origin_degree(int n, const unsigned *zeros, int nz, int maxk) {
    for (int k = 0; k <= maxk; k++) {
        int has_dual = 0;
        int in_span = origin_in_span_or_dual(n, k, zeros, nz, NULL, &has_dual);
        if (in_span == 1) return k;
        if (in_span < 0) return -1;
    }
    return maxk + 1;
}

static int collect_zeros(int fam, int d, unsigned *zeros) {
    int nz = 0;
    unsigned lim = 1u << N;
    for (unsigned x = 0; x < lim; x++) {
        if (q_eval(fam, d, x) == 0) zeros[nz++] = x;
    }
    return nz;
}

/* Coordinate subcube through the origin: free bits F, others 0. */
static int cube_in_zeros(int fam, int d, unsigned free_mask) {
    unsigned x = free_mask;
    /* iterate subsets of free_mask */
    unsigned s = free_mask;
    for (;;) {
        if (q_eval(fam, d, s) != 0) return 0;
        if (s == 0) break;
        s = (s - 1) & free_mask;
    }
    (void)x;
    return 1;
}

static int find_origin_cube(int fam, int d, int want_dim, unsigned *free_out) {
    /* Greedy / exhaustive for small N: try combinations of want_dim bits. */
    if (want_dim > N) return 0;
    int idx[MAXN];
    for (int i = 0; i < want_dim; i++) idx[i] = i;
    for (;;) {
        unsigned mask = 0;
        for (int i = 0; i < want_dim; i++) mask |= 1u << idx[i];
        if (cube_in_zeros(fam, d, mask)) { *free_out = mask; return 1; }
        int t = want_dim - 1;
        while (t >= 0 && idx[t] == N - want_dim + t) t--;
        if (t < 0) break;
        idx[t]++;
        for (int i = t + 1; i < want_dim; i++) idx[i] = idx[i - 1] + 1;
    }
    return 0;
}

static void write_dual_file(const char *path, int n, int k, int fam, int d,
                            const unsigned *zeros, const int *w, int nz,
                            const char *kind) {
    FILE *fp = fopen(path, "w");
    if (!fp) { perror(path); exit(1); }
    int supp = 0, origin = 0;
    for (int i = 0; i < nz; i++) if (w[i]) {
        supp++;
        if (zeros[i] == 0) origin = w[i];
    }
    fprintf(fp, "DUAL %d\n", supp);
    fprintf(fp, "# N=%d K=%d family=%s d=%d kind=%s origin=%d\n",
            n, k, fam_name(fam), d, kind, origin);
    for (int i = 0; i < nz; i++) if (w[i]) fprintf(fp, "%u %d\n", zeros[i], w[i]);
    fclose(fp);
}

static void write_cube_dual(const char *path, int n, int k, int fam, int d, unsigned free_mask) {
    int dim = popcnt(free_mask);
    int supp = 1 << dim;
    FILE *fp = fopen(path, "w");
    if (!fp) { perror(path); exit(1); }
    fprintf(fp, "DUAL %d\n", supp);
    fprintf(fp, "# N=%d K=%d family=%s d=%d kind=alternating_cube dim=%d free=%u origin=1\n",
            n, k, fam_name(fam), d, dim, free_mask);
    unsigned s = free_mask;
    /* emit all subsets, including 0 */
    for (;;) {
        int wt = popcnt(s);
        int mu = (wt & 1) ? 2 : 1; /* (-1)^wt in F3 */
        fprintf(fp, "%u %d\n", s, mu);
        if (s == 0) break;
        s = (s - 1) & free_mask;
    }
    fclose(fp);
}

int main(void) {
    const char *outdir = "experiments/wave22a_tb_crt_rank/certificates";
    /* Allow running from repo root or from the experiment directory. */
    FILE *probe = fopen("certificates/.keep", "a");
    if (probe) { fclose(probe); outdir = "certificates"; }

    printf("DUAL_ENGINE begin\n");
    printf("N d family qdeg |Z| origin_deg dual_through_d cube_dim cube_dual_K\n");

    int n_certs = 0;
    for (N = 6; N <= 24; N++) {
        unsigned *zeros = malloc(sizeof(unsigned) << N);
        if (!zeros) { fprintf(stderr, "oom\n"); return 1; }
        for (int d = 2; d <= 4; d++) {
            int fams[4] = {FAM_ED, FAM_MATCH, FAM_E2E1, FAM_TB5};
            int nf = (d == 2) ? 4 : 2; /* e2e1 and tb5 are degree 2 */
            for (int fi = 0; fi < nf; fi++) {
                int fam = fams[fi];
                int qd = q_degree(fam, d);
                if (qd > d) continue;
                int nz = collect_zeros(fam, d, zeros);
                int od = -1;
                int dual_ok = 0;
                if (N <= 12) {
                    od = origin_degree(N, zeros, nz, N);
                    if (od > d) {
                        int *w = calloc(nz, sizeof(int));
                        int has = 0;
                        origin_in_span_or_dual(N, d, zeros, nz, w, &has);
                        if (has) {
                            char path[512];
                            snprintf(path, sizeof path, "%s/dual_N%d_d%d_%s_ge.dual",
                                     outdir, N, d, fam_name(fam));
                            write_dual_file(path, N, d, fam, d, zeros, w, nz, "left_kernel");
                            dual_ok = 1;
                            n_certs++;
                        }
                        free(w);
                    }
                }
                int cube_dim = 0;
                unsigned free_mask = 0;
                if (fam == FAM_MATCH) {
                    /* Free one bit of each disjoint block: every block monomial
                     * stays off, so q vanishes on the whole cube. */
                    int blocks = N / d;
                    for (int b = 0; b < blocks; b++) free_mask |= 1u << (b * d);
                    if (cube_in_zeros(fam, d, free_mask)) cube_dim = blocks;
                } else {
                    /* Largest origin cube, exhaustive while C(N,dim) <= 2e6. */
                    int maxdim = N;
                    for (int dim = maxdim; dim >= 1; dim--) {
                        long long c = 1;
                        int kk = dim < N - dim ? dim : N - dim;
                        int skip = 0;
                        for (int i = 1; i <= kk; i++) {
                            c = c * (N - kk + i) / i;
                            if (c > 2000000) { skip = 1; break; }
                        }
                        if (skip) continue;
                        if (find_origin_cube(fam, d, dim, &free_mask)) { cube_dim = dim; break; }
                    }
                }
                int cube_K = cube_dim > 0 ? cube_dim - 1 : -1;
                if (cube_dim >= d + 1) {
                    char path[512];
                    snprintf(path, sizeof path, "%s/dual_N%d_d%d_%s_cube.dual",
                             outdir, N, d, fam_name(fam));
                    write_cube_dual(path, N, d, fam, d, free_mask);
                    n_certs++;
                    dual_ok = 1;
                }
                printf("%d %d %s %d %d %d %d %d %d\n",
                       N, d, fam_name(fam), qd, nz, od, dual_ok, cube_dim, cube_K);
            }
        }
        free(zeros);
    }
    printf("certificates_written %d\n", n_certs);
    printf("DUAL_ENGINE done\n");
    return 0;
}
