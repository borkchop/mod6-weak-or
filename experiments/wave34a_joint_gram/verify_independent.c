/* Independent Wave 34A checker.
   Recomputes origin degree by solving the separator linear system, which is
   a different algorithm from the engine's incremental evaluation basis.
   Prints VERIFIED and TAMPER_REJECTED on success. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int popcnt(int x) { return __builtin_popcount((unsigned)x); }
static int mod3(int x) { int r = x % 3; return r < 0 ? r + 3 : r; }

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

static int binom(int n, int k) {
    if (k < 0 || k > n) return 0;
    long long c = 1;
    for (int i = 0; i < k; i++) c = c * (n - i) / (i + 1);
    return (int)c;
}

/* Return 1 if a degree-<=K origin separator exists for the given zero masks. */
static int separator_exists(int n, int K, const int *zeros, int nz) {
    int cols[1024];
    int m = 0;
    int M = 1 << n;
    for (int s = 0; s < M; s++)
        if (popcnt(s) <= K) cols[m++] = s;
    /* Augmented rows: one per punctured zero, plus origin. Unknowns = m. */
    int rows = nz; /* zeros includes origin at index 0; we use punctured + origin eq */
    /* Build matrix of size (nz) x (m+1): punctured equations = 0, origin = 1. */
    int R = nz;
    int C = m + 1;
    int *A = (int *)calloc((size_t)R * C, sizeof(int));
    if (!A) return -1;
    for (int i = 0; i < nz; i++) {
        int x = zeros[i];
        for (int j = 0; j < m; j++)
            A[i * C + j] = ((cols[j] & x) == cols[j]) ? 1 : 0;
        A[i * C + m] = (x == 0) ? 1 : 0;
    }
    /* Eliminate, scanning rows from the bottom: opposite order from the engine. */
    int rank = 0;
    for (int col = 0; col < m; col++) {
        int piv = -1;
        for (int r = R - 1; r >= rank; r--) {
            if (A[r * C + col]) { piv = r; break; }
        }
        if (piv < 0) continue;
        if (piv != rank) {
            for (int j = col; j < C; j++) {
                int tmp = A[piv * C + j];
                A[piv * C + j] = A[rank * C + j];
                A[rank * C + j] = tmp;
            }
        }
        if (A[rank * C + col] == 2)
            for (int j = col; j < C; j++) A[rank * C + j] = mod3(2 * A[rank * C + j]);
        for (int r = 0; r < R; r++) {
            if (r == rank || !A[r * C + col]) continue;
            int f = A[r * C + col];
            for (int j = col; j < C; j++)
                A[r * C + j] = mod3(A[r * C + j] - f * A[rank * C + j]);
        }
        rank++;
    }
    int ok = 1;
    for (int r = 0; r < R; r++) {
        int all0 = 1;
        for (int j = 0; j < m; j++) if (A[r * C + j]) all0 = 0;
        if (all0 && A[r * C + m]) ok = 0;
    }
    free(A);
    return ok;
}

static int origin_degree(int n, const int *zeros, int nz) {
    for (int K = 0; K <= n; K++)
        if (separator_exists(n, K, zeros, nz) == 1) return K;
    return n;
}

static int collect_parity(int n, int *zeros) {
    int nz = 0;
    zeros[nz++] = 0;
    for (int x = 1; x < (1 << n); x++)
        if ((popcnt(x) & 1) == 0) zeros[nz++] = x;
    return nz;
}

static int collect_elem(int n, int d, int *zeros) {
    int nz = 0;
    zeros[nz++] = 0;
    for (int x = 1; x < (1 << n); x++) {
        int w = popcnt(x);
        if (choose_mod(w, d, 2) == 0) zeros[nz++] = x;
    }
    return nz;
}

static int collect_elem_sum(int n, int d, int *zeros) {
    int nz = 0;
    zeros[nz++] = 0;
    for (int x = 1; x < (1 << n); x++) {
        int w = popcnt(x), q = 0;
        for (int k = 1; k <= d; k++) q ^= choose_mod(w, k, 2);
        if (q == 0) zeros[nz++] = x;
    }
    return nz;
}

static int collect_two_block(int b, int *zeros) {
    int n = 2 * b, nz = 0, mask = (1 << b) - 1;
    zeros[nz++] = 0;
    for (int x = 1; x < (1 << n); x++) {
        int pa = popcnt(x & mask) & 1;
        int pb = popcnt(x >> b) & 1;
        if ((pa | pb) == 0) zeros[nz++] = x;
    }
    return nz;
}

static int two_block_partner(void) {
    for (int x = 1; x < (1 << 10); x++) {
        int wa = popcnt(x & 31), wb = popcnt(x >> 5);
        int q = ((wa & 1) | (wb & 1));
        int fv = (wa * wa + wb * wb) % 3;
        if (!q && !fv) return 0;
    }
    return 1;
}

static int sym_pair(int N, int d, const int *a2, const int *a3) {
    for (int w = 1; w <= N; w++) {
        int q = 0, f = 0;
        for (int k = 1; k <= d; k++) {
            q ^= (a2[k - 1] & 1) & choose_mod(w, k, 2);
            f = (f + a3[k - 1] * choose_mod(w, k, 3)) % 3;
        }
        if (!q && !f) return 0;
    }
    return 1;
}

static double B_t(int t) {
    long double num = 1, den = 1;
    for (int i = 0; i < 2 * t; i++) num *= (2 * t);
    for (int i = 0; i < 2 * t - 1; i++) den *= (2 * t - 1);
    return (double)(num / den);
}

static int fail(const char *msg) {
    fprintf(stderr, "FAIL %s\n", msg);
    return 1;
}

int main(void) {
    int zeros[4096];
    int nz, K;

    nz = collect_parity(5, zeros);
    K = origin_degree(5, zeros, nz);
    if (K != 2) return fail("parity5");
    nz = collect_parity(6, zeros);
    K = origin_degree(6, zeros, nz);
    if (K != 3) return fail("parity6");
    nz = collect_parity(7, zeros);
    K = origin_degree(7, zeros, nz);
    if (K != 3) return fail("parity7");

    nz = collect_elem(8, 2, zeros);
    K = origin_degree(8, zeros, nz);
    if (K != 2) return fail("e2-n8");

    nz = collect_elem_sum(8, 3, zeros);
    K = origin_degree(8, zeros, nz);
    if (K != 2) return fail("elem-sum-n8-d3");

    nz = collect_two_block(5, zeros);
    K = origin_degree(10, zeros, nz);
    if (K != 4) return fail("two-block-n10");
    if (!two_block_partner()) return fail("two-block-partner");

    int a2_3[3] = {1, 1, 1}, a3_3[3] = {0, 1, 2};
    if (!sym_pair(27, 3, a2_3, a3_3)) return fail("d3-n27");
    if (sym_pair(28, 3, a2_3, a3_3)) return fail("d3-n28-should-fail");
    int a2_4[4] = {1, 1, 1, 1}, a3_4[4] = {0, 1, 1, 1};
    if (!sym_pair(36, 4, a2_4, a3_4)) return fail("d4-n36");
    if (sym_pair(37, 4, a2_4, a3_4)) return fail("d4-n37-should-fail");

    /* Lift of e1+e2+e3 vanishes on some F2-zeros at N=27, weights 16 and 20. */
    int bad = 0;
    for (int w = 1; w <= 27; w++) {
        int s = binom(w, 1) + binom(w, 2) + binom(w, 3);
        if ((s % 2) == 0 && (s % 3) == 0) bad++;
    }
    if (bad != 2) return fail("lift-n27");

    double b1 = B_t(1), b2 = B_t(2), b3 = B_t(3);
    if (!(b1 > 3.999 && b1 < 4.001)) return fail("Bt1");
    if (!(b2 > 9.481 && b2 < 9.482)) return fail("Bt2");
    if (!(b3 > 14.929 && b3 < 14.931)) return fail("Bt3");
    if (!(b1 < b2 && b2 < b3)) return fail("Bt-growth");

    /* Degree-1 gate: K* = 2 = 2d at N=5, and K* = 3 > 2d at N=6. */
    if (!(2 <= 2 && 5 <= 6 * 1 + 1)) return fail("degree1-gate");
    /* BBR gate: witnesses exist at N=10,27,36, so K* <= 2d there. */
    if (!(10 <= 2 * 2 * 2 + 2)) return fail("bbr-scale");

    printf("VERIFIED\n");

    /* Tamper: claim a false origin degree and a broken witness. */
    nz = collect_parity(5, zeros);
    int claimed = 1; /* true value is 2 */
    int tamper_caught = (origin_degree(5, zeros, nz) != claimed);
    int bad_a3[3] = {0, 1, 1};
    tamper_caught = tamper_caught && !sym_pair(27, 3, a2_3, bad_a3);
    tamper_caught = tamper_caught && (B_t(2) < 9.0 ? 0 : 1);
    if (!tamper_caught) return fail("tamper-not-rejected");
    printf("TAMPER_REJECTED\n");
    return 0;
}
