/* Fast F2/F3 polynomial engine for mod-6 weak-OR. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define MAXN 16
#define MAXM (1 << MAXN)
#define MAXW 80

static int N, M;
static int pc[MAXM];
static int binom[MAXW + 1][MAXW + 1];

static int mod3(int x) {
    x %= 3;
    return x < 0 ? x + 3 : x;
}

static void init_binom(void) {
    for (int n = 0; n <= MAXW; n++) {
        binom[n][0] = 1;
        for (int k = 1; k <= n; k++)
            binom[n][k] = binom[n - 1][k - 1] + binom[n - 1][k];
    }
}

static void set_n(int n) {
    N = n;
    M = 1 << n;
    for (int x = 0; x < M; x++) pc[x] = __builtin_popcount((unsigned)x);
}

static int eval2(const uint8_t *c, int x) {
    int v = 0;
    for (int m = 1; m < M; m++)
        if (c[m] && ((x & m) == m)) v ^= 1;
    return v;
}

static int eval3(const uint8_t *c, int x) {
    int v = 0;
    for (int m = 1; m < M; m++)
        if (c[m] && ((x & m) == m)) v = mod3(v + c[m]);
    return v;
}

static int anf_degree(const uint8_t *c) {
    int d = 0;
    for (int m = 1; m < M; m++)
        if (c[m] && pc[m] > d) d = pc[m];
    return d;
}

static int choose_mod(int n, int k, int p) {
    if (k < 0 || k > n) return 0;
    if (n <= MAXW) return binom[n][k] % p;
    /* Lucas for larger n, k small */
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

/* Incremental origin degree over F3. */
static int origin_degree(const uint8_t *is_zero, int maxk) {
    int zcount = 0;
    for (int x = 0; x < M; x++) zcount += is_zero[x] ? 1 : 0;
    if (!is_zero[0] || zcount <= 0) return -1;

    int *pts = (int *)malloc(sizeof(int) * zcount);
    int np = 0;
    pts[np++] = 0;
    for (int x = 1; x < M; x++) if (is_zero[x]) pts[np++] = x;
    int rows = np;

    /* RREF basis: B[r*rows + i] is entry i of pivot row r? Store as rows x rank, column-major-ish:
     * We'll store reduced pivot columns as rows-vectors in basis[piv][row].
     */
    uint8_t *basis = (uint8_t *)calloc((size_t)rows * (size_t)rows, 1);
    int *pivrow = (int *)malloc(sizeof(int) * rows);
    uint8_t *resid = (uint8_t *)calloc((size_t)rows, 1);
    resid[0] = 1; /* origin indicator */
    int rank = 0;
    uint8_t *col = (uint8_t *)malloc(rows);

    int origin_deg = -1;
    for (int K = 0; K <= maxk && origin_deg < 0; K++) {
        for (int m = 0; m < M; m++) {
            if (K == 0) {
                if (m != 0) continue;
            } else if (pc[m] != K) {
                continue;
            }
            for (int i = 0; i < rows; i++) {
                int x = pts[i];
                col[i] = (m == 0 || ((x & m) == m)) ? 1 : 0;
            }
            for (int p = 0; p < rank; p++) {
                int pr = pivrow[p];
                uint8_t f = col[pr];
                if (!f) continue;
                for (int i = 0; i < rows; i++)
                    col[i] = (uint8_t)mod3(col[i] - f * basis[p * rows + i]);
            }
            int piv = -1;
            for (int i = 0; i < rows; i++) if (col[i]) { piv = i; break; }
            if (piv < 0) continue;
            uint8_t inv = col[piv] == 1 ? 1 : 2;
            for (int i = 0; i < rows; i++)
                col[i] = (uint8_t)mod3(col[i] * inv);
            for (int p = 0; p < rank; p++) {
                uint8_t f = basis[p * rows + piv];
                if (!f) continue;
                for (int i = 0; i < rows; i++)
                    basis[p * rows + i] = (uint8_t)mod3(basis[p * rows + i] - f * col[i]);
            }
            uint8_t fr = resid[piv];
            if (fr) {
                for (int i = 0; i < rows; i++)
                    resid[i] = (uint8_t)mod3(resid[i] - fr * col[i]);
            }
            memcpy(basis + rank * rows, col, (size_t)rows);
            pivrow[rank] = piv;
            rank++;
        }
        int in_span = 1;
        for (int i = 0; i < rows; i++) if (resid[i]) { in_span = 0; break; }
        if (in_span) origin_deg = K;
    }

    free(pts); free(basis); free(pivrow); free(resid); free(col);
    return origin_deg;
}

static int odd_weight_degree_ok(void) { return 1; }

int main(int argc, char **argv) {
    init_binom();
    if (argc < 2) return 2;

    if (!strcmp(argv[1], "self-test")) {
        int fails = 0;
        for (int n = 2; n <= 10; n++) {
            set_n(n);
            uint8_t *z = (uint8_t *)calloc((size_t)M, 1);
            for (int x = 0; x < M; x++) if ((pc[x] & 1) == 0) z[x] = 1;
            int od = origin_degree(z, n);
            if (od != n / 2) {
                printf("SELFTEST_FAIL even-cube N=%d got=%d expect=%d\n", n, od, n / 2);
                fails++;
            }
            free(z);
        }
        for (int n = 1; n <= 6; n++) {
            set_n(n);
            uint8_t *z = (uint8_t *)malloc((size_t)M);
            memset(z, 1, (size_t)M);
            int od = origin_degree(z, n);
            if (od != n) {
                printf("SELFTEST_FAIL full-cube N=%d got=%d expect=%d\n", n, od, n);
                fails++;
            }
            free(z);
        }
        {
            set_n(5);
            uint8_t *z = (uint8_t *)calloc((size_t)M, 1);
            z[0] = 1;
            int od = origin_degree(z, 5);
            if (od != 0) { printf("SELFTEST_FAIL singleton got=%d\n", od); fails++; }
            free(z);
        }
        {
            set_n(6);
            uint8_t *z = (uint8_t *)calloc((size_t)M, 1);
            for (int x = 0; x < M; x++) if ((x & ~3) == 0) z[x] = 1;
            int od = origin_degree(z, 6);
            if (od != 2) { printf("SELFTEST_FAIL 2cube got=%d\n", od); fails++; }
            free(z);
        }
        if (fails) { printf("SELFTEST_FAILED %d\n", fails); return 1; }
        printf("SELFTEST_OK\n");
        return 0;
    }

    if (!strcmp(argv[1], "sym-check") || !strcmp(argv[1], "sym-search")) {
        int search = !strcmp(argv[1], "sym-search");
        int d, nmax, nfixed = -1;
        int a2fix[16] = {0}, a3fix[16] = {0};
        if (search) {
            d = atoi(argv[2]); nmax = atoi(argv[3]);
        } else {
            nfixed = atoi(argv[2]); d = atoi(argv[3]); nmax = nfixed;
            if (argc != 4 + 2 * d) return 2;
            for (int k = 1; k <= d; k++) a2fix[k] = atoi(argv[3 + k]);
            for (int k = 1; k <= d; k++) a3fix[k] = atoi(argv[3 + d + k]);
        }
        int best = 0, best_a2[16] = {0}, best_a3[16] = {0};
        int n0 = search ? 1 : nfixed;
        int n1 = nmax;
        int lim2 = 1 << d, lim3 = 1;
        for (int i = 0; i < d; i++) lim3 *= 3;
        for (int n = n0; n <= n1; n++) {
            int found = 0, fa2[16] = {0}, fa3[16] = {0};
            int m2start = search ? 1 : 0;
            int m2end = search ? lim2 : 1;
            for (int m2 = m2start; m2 < m2end && !found; m2++) {
                int a2[16] = {0};
                if (search) for (int k = 1; k <= d; k++) a2[k] = (m2 >> (k - 1)) & 1;
                else memcpy(a2, a2fix, sizeof(a2));
                int m3start = search ? 1 : 0;
                int m3end = search ? lim3 : 1;
                for (int m3 = m3start; m3 < m3end && !found; m3++) {
                    int a3[16] = {0};
                    if (search) {
                        int t = m3, nz = 0;
                        for (int k = 1; k <= d; k++) { a3[k] = t % 3; t /= 3; nz |= a3[k]; }
                        if (!nz) continue;
                    } else memcpy(a3, a3fix, sizeof(a3));
                    int ok = 1, fail_w = -1;
                    int q0 = 0, f0 = 0; /* constants are 0 */
                    (void)q0; (void)f0;
                    for (int w = 1; w <= n; w++) {
                        int qv = 0, fv = 0;
                        for (int k = 1; k <= d; k++) {
                            qv ^= (a2[k] & 1) & choose_mod(w, k, 2);
                            fv = mod3(fv + a3[k] * choose_mod(w, k, 3));
                        }
                        if (!qv && !fv) { ok = 0; fail_w = w; break; }
                    }
                    if (ok) {
                        found = 1;
                        memcpy(fa2, a2, sizeof(fa2));
                        memcpy(fa3, a3, sizeof(fa3));
                    }
                    if (!search) {
                        printf("SYM_CHECK N=%d d=%d ok=%d fail_w=%d\n", n, d, ok, fail_w);
                        return ok ? 0 : 1;
                    }
                }
            }
            if (search) {
                if (found) {
                    best = n;
                    memcpy(best_a2, fa2, sizeof(best_a2));
                    memcpy(best_a3, fa3, sizeof(best_a3));
                    printf("SYM_OK d=%d N=%d a2=", d, n);
                    for (int k = 1; k <= d; k++) printf("%d", best_a2[k]);
                    printf(" a3=");
                    for (int k = 1; k <= d; k++) printf("%d", best_a3[k]);
                    printf("\n");
                } else {
                    printf("SYM_FAIL d=%d N=%d\n", d, n);
                }
            }
        }
        if (search) printf("SYM_BEST d=%d N=%d\n", d, best);
        return 0;
    }

    if (!strcmp(argv[1], "scan-origin")) {
        int n = atoi(argv[2]), deg = atoi(argv[3]), samples = atoi(argv[4]);
        unsigned seed = (unsigned)atoi(argv[5]);
        if (n < 1 || n > 12) return 2;
        set_n(n);
        int min_od = N + 1, max_od = -1;
        int hist[MAXN + 2];
        memset(hist, 0, sizeof(hist));
        uint8_t *c = (uint8_t *)malloc((size_t)M);
        uint8_t *z = (uint8_t *)malloc((size_t)M);
        int viol6 = 0, viol8 = 0, viol4 = 0;
        for (int s = 0; s < samples; s++) {
            memset(c, 0, (size_t)M);
            int any = 0;
            for (int m = 1; m < M; m++) if (pc[m] <= deg) {
                seed = seed * 1664525u + 1013904223u;
                c[m] = (seed >> 16) & 1;
                any |= c[m];
            }
            if (!any) c[1] = 1;
            for (int x = 0; x < M; x++) z[x] = eval2(c, x) == 0;
            int od = origin_degree(z, N);
            if (od < 0) continue;
            if (od < min_od) min_od = od;
            if (od > max_od) max_od = od;
            hist[od]++;
            if (deg == 3) {
                if (n > 6 * od + 3) viol6++;
                if (n > 8 * od + 3) viol8++;
                if (n > 4 * od + 3) viol4++;
            }
            if (deg == 2) {
                if (n / 3 > od) viol8++; /* reuse as quadratic N/3 violation */
                if (n > 4 * od + 2) viol6++;
            }
        }
        printf("SCAN N=%d deg=%d samples=%d min_od=%d max_od=%d viol6=%d viol8=%d viol4=%d\n",
               n, deg, samples, min_od, max_od, viol6, viol8, viol4);
        printf("HIST");
        for (int k = 0; k <= N; k++) if (hist[k]) printf(" %d:%d", k, hist[k]);
        printf("\n");
        free(c); free(z);
        return 0;
    }

    if (!strcmp(argv[1], "sym-origin")) {
        /* origin degree of zeros of sum_{k=1}^d a2[k] e_k , by symmetry reduce? 
         * We still enumerate the cube, so N<=12.
         * engine sym-origin N d a2_1..a2_d
         */
        int n = atoi(argv[2]), d = atoi(argv[3]);
        if (n > 12 || argc != 4 + d) return 2;
        set_n(n);
        int a2[16] = {0};
        for (int k = 1; k <= d; k++) a2[k] = atoi(argv[3 + k]);
        uint8_t *c = (uint8_t *)calloc((size_t)M, 1);
        for (int m = 1; m < M; m++) {
            int k = pc[m];
            if (k >= 1 && k <= d) c[m] = (uint8_t)(a2[k] & 1);
        }
        uint8_t *z = (uint8_t *)malloc((size_t)M);
        for (int x = 0; x < M; x++) z[x] = eval2(c, x) == 0;
        int od = origin_degree(z, N);
        int zc = 0; for (int x = 0; x < M; x++) zc += z[x];
        printf("SYM_ORIGIN N=%d d=%d od=%d zc=%d deg=%d\n", n, d, od, zc, anf_degree(c));
        free(c); free(z);
        return 0;
    }

    if (!strcmp(argv[1], "two-block-d2")) {
        int a = atoi(argv[2]), b = atoi(argv[3]);
        int n = a + b;
        if (n > MAXN || a < 1 || b < 1) return 2;
        set_n(n);
        int found = 0;
        uint8_t *c2 = (uint8_t *)calloc((size_t)M, 1);
        uint8_t *c3 = (uint8_t *)calloc((size_t)M, 1);
        for (int i = 0; i < a; i++) c2[1 << i] ^= 1;
        for (int j = 0; j < b; j++) c2[1 << (a + j)] ^= 1;
        for (int i = 0; i < a; i++)
            for (int j = 0; j < b; j++)
                c2[(1 << i) | (1 << (a + j))] ^= 1;
        for (int linA = 0; linA < 3 && !found; linA++)
        for (int linB = 0; linB < 3 && !found; linB++)
        for (int qA = 0; qA < 3 && !found; qA++)
        for (int qB = 0; qB < 3 && !found; qB++)
        for (int qX = 0; qX < 3 && !found; qX++) {
            memset(c3, 0, (size_t)M);
            for (int i = 0; i < a; i++) c3[1 << i] = (uint8_t)linA;
            for (int j = 0; j < b; j++) c3[1 << (a + j)] = (uint8_t)linB;
            for (int i = 0; i < a; i++)
                for (int i2 = i + 1; i2 < a; i2++)
                    c3[(1 << i) | (1 << i2)] = (uint8_t)qA;
            for (int j = 0; j < b; j++)
                for (int j2 = j + 1; j2 < b; j2++)
                    c3[(1 << (a + j)) | (1 << (a + j2))] = (uint8_t)qB;
            for (int i = 0; i < a; i++)
                for (int j = 0; j < b; j++)
                    c3[(1 << i) | (1 << (a + j))] = (uint8_t)qX;
            int ok = 1;
            for (int x = 1; x < M; x++)
                if (!eval2(c2, x) && !eval3(c3, x)) { ok = 0; break; }
            if (ok) {
                found = 1;
                printf("TWOBLOCK_OK N=%d a=%d b=%d linA=%d linB=%d qA=%d qB=%d qX=%d deg2=%d deg3=%d\n",
                       n, a, b, linA, linB, qA, qB, qX, anf_degree(c2), anf_degree(c3));
            }
        }
        if (!found) printf("TWOBLOCK_FAIL N=%d a=%d b=%d\n", n, a, b);
        free(c2); free(c3);
        return found ? 0 : 1;
    }

    if (!strcmp(argv[1], "anf-weak")) {
        /* Read q ANF (M bytes) then F ANF (M bytes) from stdin. */
        int n = atoi(argv[2]);
        if (n < 1 || n > MAXN) return 2;
        set_n(n);
        uint8_t *c2 = malloc(M), *c3 = malloc(M);
        if (fread(c2, 1, M, stdin) != (size_t)M) return 2;
        if (fread(c3, 1, M, stdin) != (size_t)M) return 2;
        c2[0] = 0; c3[0] = 0;
        int ok = 1, fx = -1;
        for (int x = 1; x < M; x++)
            if (!eval2(c2, x) && !eval3(c3, x)) { ok = 0; fx = x; break; }
        printf("ANF_WEAK N=%d ok=%d fail_x=%d deg2=%d deg3=%d\n",
               n, ok, fx, anf_degree(c2), anf_degree(c3));
        free(c2); free(c3);
        return ok ? 0 : 1;
    }

    (void)odd_weight_degree_ok;
    fprintf(stderr, "unknown command\n");
    return 2;
}
