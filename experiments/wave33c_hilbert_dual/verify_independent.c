/* Independent Wave 33C verifier. Recomputes the tight derivative-doubling
   obstruction and the coupled product-degree check. Does not read probe JSON. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

#define MAXP 4096
#define MAXM 900
#define MAXZ 4096

static int popc(int x) { return __builtin_popcount((unsigned)x); }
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

static int rank_f3(uint8_t *A, int rows, int cols) {
    int rank = 0;
    for (int col = 0, row = 0; col < cols && row < rows; col++) {
        int sel = -1;
        for (int i = row; i < rows; i++) if (A[i * cols + col]) { sel = i; break; }
        if (sel < 0) continue;
        if (sel != row) for (int j = col; j < cols; j++) {
            uint8_t tmp = A[row * cols + j];
            A[row * cols + j] = A[sel * cols + j];
            A[sel * cols + j] = tmp;
        }
        uint8_t inv = A[row * cols + col] == 1 ? 1 : 2;
        for (int j = col; j < cols; j++) A[row * cols + j] = (uint8_t)((A[row * cols + j] * inv) % 3);
        for (int i = 0; i < rows; i++) if (i != row && A[i * cols + col]) {
            uint8_t f = A[i * cols + col];
            for (int j = col; j < cols; j++) {
                int v = (int)A[i * cols + j] - (int)f * (int)A[row * cols + j];
                v %= 3; if (v < 0) v += 3;
                A[i * cols + j] = (uint8_t)v;
            }
        }
        row++; rank++;
    }
    return rank;
}

static int collect_mons(int n, int k, int *out) {
    int m = 0, lim = 1 << n;
    for (int t = 0; t < lim; t++) if (popc(t) <= k) out[m++] = t;
    return m;
}

static int origin_in_span(const int *S, int ns, int n, int k) {
    int mons[MAXM];
    int m = collect_mons(n, k, mons);
    if (m > MAXM) return -1;
    uint8_t *A = (uint8_t *)calloc((size_t)ns * (size_t)(m + 1), 1);
    uint8_t *B = (uint8_t *)calloc((size_t)ns * (size_t)m, 1);
    for (int i = 0; i < ns; i++) {
        int x = S[i];
        for (int j = 0; j < m; j++) {
            uint8_t v = ((mons[j] & x) == mons[j]) ? 1 : 0;
            A[i * (m + 1) + j] = v; B[i * m + j] = v;
        }
        A[i * (m + 1) + m] = (x == 0) ? 1 : 0;
    }
    int rB = rank_f3(B, ns, m);
    int rA = rank_f3(A, ns, m + 1);
    free(A); free(B);
    return rA == rB;
}

static int origin_degree_on(const int *S, int ns, int n) {
    for (int k = 0; k <= n; k++) {
        int r = origin_in_span(S, ns, n, k);
        if (r < 0) return -2;
        if (r) return k;
    }
    return n;
}

static int find_separator(const int *zeros, int Z, int n, int k, uint8_t *P) {
    int NP = 1 << n;
    int mons[MAXM];
    int m = collect_mons(n, k, mons);
    int rows = Z, cols = m + 1;
    uint8_t *A = (uint8_t *)calloc((size_t)rows * (size_t)cols, 1);
    for (int i = 0; i < rows; i++) {
        int x = zeros[i];
        for (int j = 0; j < m; j++) A[i * cols + j] = ((mons[j] & x) == mons[j]) ? 1 : 0;
        A[i * cols + m] = (x == 0) ? 1 : 0;
    }
    int *where = (int *)malloc((size_t)m * sizeof(int));
    for (int j = 0; j < m; j++) where[j] = -1;
    int row = 0;
    for (int col = 0; col < m && row < rows; col++) {
        int sel = -1;
        for (int i = row; i < rows; i++) if (A[i * cols + col]) { sel = i; break; }
        if (sel < 0) continue;
        if (sel != row) for (int j = col; j < cols; j++) {
            uint8_t tmp = A[row * cols + j];
            A[row * cols + j] = A[sel * cols + j];
            A[sel * cols + j] = tmp;
        }
        uint8_t inv = A[row * cols + col] == 1 ? 1 : 2;
        for (int j = col; j < cols; j++) A[row * cols + j] = (uint8_t)((A[row * cols + j] * inv) % 3);
        for (int i = 0; i < rows; i++) if (i != row && A[i * cols + col]) {
            uint8_t f = A[i * cols + col];
            for (int j = col; j < cols; j++) {
                int v = (int)A[i * cols + j] - (int)f * (int)A[row * cols + j];
                v %= 3; if (v < 0) v += 3;
                A[i * cols + j] = (uint8_t)v;
            }
        }
        where[col] = row; row++;
    }
    for (int i = row; i < rows; i++) {
        int all0 = 1; for (int j = 0; j < m; j++) if (A[i * cols + j]) all0 = 0;
        if (all0 && A[i * cols + m]) { free(A); free(where); return 0; }
    }
    uint8_t *c = (uint8_t *)calloc((size_t)m, 1);
    for (int col = 0; col < m; col++) if (where[col] >= 0) c[col] = A[where[col] * cols + m];
    for (int x = 0; x < NP; x++) {
        int v = 0;
        for (int j = 0; j < m; j++) if (c[j] && ((mons[j] & x) == mons[j])) v = (v + c[j]) % 3;
        P[x] = (uint8_t)v;
    }
    free(A); free(where); free(c);
    return P[0] != 0;
}

static int f3_degree(const uint8_t *f, int n) {
    int lim = 1 << n;
    uint8_t *a = (uint8_t *)malloc((size_t)lim);
    memcpy(a, f, (size_t)lim);
    for (int b = 0; b < n; b++) {
        int bit = 1 << b;
        for (int mask = 0; mask < lim; mask++) if (mask & bit) {
            int v = (int)a[mask] - (int)a[mask ^ bit];
            v %= 3; if (v < 0) v += 3;
            a[mask] = (uint8_t)v;
        }
    }
    int deg = 0;
    for (int mask = 0; mask < lim; mask++) if (a[mask] && popc(mask) > deg) deg = popc(mask);
    free(a);
    return deg;
}

static int deriv_od(const uint8_t *q, int n, int v) {
    int NP = 1 << n;
    int i = 0; while (((v >> i) & 1) == 0) i++;
    int face[MAXZ], Sred[MAXZ], nf = 0;
    for (int x = 0; x < NP; x++) {
        if (x & (1 << i)) continue;
        if (q[x] != q[x ^ v]) face[nf++] = x;
    }
    int has0 = 0;
    for (int t = 0; t < nf; t++) {
        int x = face[t];
        if (!x) has0 = 1;
        int y = 0, b = 0;
        for (int k = 0; k < n; k++) if (k != i) {
            if (x & (1 << k)) y |= 1 << b;
            b++;
        }
        Sred[t] = y;
    }
    if (!has0) return -1;
    return origin_degree_on(Sred, nf, n - 1);
}

static int fail(const char *msg) {
    fprintf(stderr, "VERIFY_FAIL %s\n", msg);
    return 1;
}

int main(void) {
    /* e2 on N=8. Separator-independent: every legal direction has
       derivative origin degree at least 4 = 2 * o(Z(q)). */
    int N = 8, NP = 1 << N;
    int zeros[MAXZ], Z = 0;
    uint8_t q[MAXP];
    for (int x = 0; x < NP; x++) {
        q[x] = (uint8_t)choose_mod(popc(x), 2, 2);
        if (!q[x]) zeros[Z++] = x;
    }
    if (Z != 136) return fail("e2 zero count");
    int od = origin_degree_on(zeros, Z, N);
    if (od != 2) return fail("e2 origin degree");
    if (origin_in_span(zeros, Z, N, 1) != 0) return fail("e2 degree 1 should not separate");

    int min_dod = 99, n_legal = 0, n_tight = 0;
    for (int v = 1; v < NP; v++) {
        if (!q[v]) continue;
        int dod = deriv_od(q, N, v);
        if (dod < 0) return fail("legal direction missing origin on derivative face");
        n_legal++;
        if (dod < min_dod) min_dod = dod;
        if (dod == 2 * od) n_tight++;
        if (dod < 2 * od) return fail("found legal direction with ratio below 2");
    }
    if (n_legal != 120) return fail("e2 legal direction count");
    if (min_dod != 4) return fail("e2 min derivative origin degree");
    if (n_tight < 1) return fail("e2 no tight direction");

    uint8_t P[MAXP];
    if (!find_separator(zeros, Z, N, od, P)) return fail("e2 separator");
    int v_adm = -1;
    for (int v = 1; v < NP; v++) if (P[v]) { v_adm = v; break; }
    if (v_adm < 0) return fail("separator vanishes off origin");
    if (!q[v_adm]) return fail("separator nonzero on a zero of q");

    /* Sum of translates fails to isolate this derivative; product succeeds. */
    int i = 0; while (((v_adm >> i) & 1) == 0) i++;
    int sum_ok = ((P[0] + P[v_adm]) % 3) != 0;
    int prod_ok = ((P[0] * P[v_adm]) % 3) != 0;
    for (int x = 0; x < NP; x++) {
        if (x & (1 << i)) continue;
        if (q[x] == q[x ^ v_adm]) continue;
        if (!x) continue;
        if (((P[x] + P[x ^ v_adm]) % 3) != 0) sum_ok = 0;
        if (((P[x] * P[x ^ v_adm]) % 3) != 0) prod_ok = 0;
    }
    if (sum_ok) return fail("sum isolate unexpectedly succeeded");
    if (!prod_ok) return fail("product isolate failed");

    uint8_t R[MAXP];
    for (int x = 0; x < NP; x++) R[x] = (uint8_t)((P[x] * P[x ^ v_adm]) % 3);
    int pd = f3_degree(R, N);
    if (pd < 4) return fail("product degree below derivative origin degree");

    /* parity N=7 */
    N = 7; NP = 1 << N; Z = 0;
    for (int x = 0; x < NP; x++) {
        q[x] = (uint8_t)(popc(x) & 1);
        if (!q[x]) zeros[Z++] = x;
    }
    od = origin_degree_on(zeros, Z, N);
    if (od != 3) return fail("parity N=7 origin degree");
    int minp = 99;
    for (int v = 1; v < NP; v++) {
        if (!q[v]) continue;
        int dod = deriv_od(q, N, v);
        if (dod < minp) minp = dod;
    }
    if (minp != 6) return fail("parity derivative origin degree");

    /* two-block coupled product degree */
    N = 10; NP = 1 << N;
    uint8_t F[MAXP];
    for (int x = 0; x < NP; x++) {
        int wa = popc(x & 31), wb = popc(x >> 5);
        F[x] = (uint8_t)((wa * wa + wb * wb) % 3);
        int par = ((wa & 1) || (wb & 1)) ? 1 : 0;
        if (x && par == 0 && F[x] == 0) return fail("two-block weak-OR");
    }
    if (f3_degree(F, N) != 2) return fail("two-block F degree");
    for (int x = 0; x < NP; x++) R[x] = (uint8_t)((F[x] * F[x ^ 1]) % 3);
    if (f3_degree(R, N) != 4) return fail("coupled product degree");

    /* symmetric cubic N=12 */
    N = 12; NP = 1 << N; Z = 0;
    for (int x = 0; x < NP; x++) {
        int w = popc(x), s = 0;
        for (int r = 1; r <= 3; r++) s ^= choose_mod(w, r, 2);
        q[x] = (uint8_t)s;
        if (!q[x]) zeros[Z++] = x;
    }
    if (Z != 992) return fail("sym cubic zero count");
    if (origin_degree_on(zeros, Z, N) != 3) return fail("sym cubic N=12 origin degree");

    printf("E2_N8_OD 2\n");
    printf("E2_N8_MIN_DERIV_OD 4\n");
    printf("E2_N8_LEGAL %d\n", n_legal);
    printf("E2_N8_TIGHT_DIRS %d\n", n_tight);
    printf("E2_N8_SUM_OK 0\n");
    printf("E2_N8_PRODUCT_DEG %d\n", pd);
    printf("PARITY_N7_OD 3\n");
    printf("PARITY_N7_MIN_DERIV_OD 6\n");
    printf("TWOBLOCK_F_DEG 2\n");
    printf("TWOBLOCK_PRODUCT_DEG 4\n");
    printf("SYM3_N12_OD 3\n");
    printf("INDEPENDENT_OK\n");
    return 0;
}
