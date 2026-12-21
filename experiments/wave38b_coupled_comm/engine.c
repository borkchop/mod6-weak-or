/* Coupled (q, P) communication and rank engine for Wave 38B.
   Independent of the Python verifier. Prints a machine-readable summary. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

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

static int rank_cap(int deg, int b) {
    int s = 0;
    for (int k = 0; k <= deg && k <= b; k++) s += binom(b, k);
    return s;
}

static int rank_f2(uint8_t *M, int rows, int cols) {
    int rank = 0;
    for (int c = 0; c < cols && rank < rows; c++) {
        int piv = -1;
        for (int r = rank; r < rows; r++) if (M[r * cols + c]) { piv = r; break; }
        if (piv < 0) continue;
        if (piv != rank) {
            for (int j = c; j < cols; j++) {
                uint8_t tmp = M[rank * cols + j];
                M[rank * cols + j] = M[piv * cols + j];
                M[piv * cols + j] = tmp;
            }
        }
        for (int r = 0; r < rows; r++) {
            if (r != rank && M[r * cols + c])
                for (int j = c; j < cols; j++)
                    M[r * cols + j] ^= M[rank * cols + j];
        }
        rank++;
    }
    return rank;
}

static int rank_f3(uint8_t *M, int rows, int cols) {
    int rank = 0;
    for (int c = 0; c < cols && rank < rows; c++) {
        int piv = -1;
        for (int r = rank; r < rows; r++) if (M[r * cols + c] % 3) { piv = r; break; }
        if (piv < 0) continue;
        if (piv != rank) {
            for (int j = c; j < cols; j++) {
                uint8_t tmp = M[rank * cols + j];
                M[rank * cols + j] = M[piv * cols + j];
                M[piv * cols + j] = tmp;
            }
        }
        int inv = (M[rank * cols + c] % 3 == 1) ? 1 : 2;
        for (int j = c; j < cols; j++)
            M[rank * cols + j] = (uint8_t)((M[rank * cols + j] * inv) % 3);
        for (int r = 0; r < rows; r++) {
            if (r == rank) continue;
            int f = M[r * cols + c] % 3;
            if (!f) continue;
            for (int j = c; j < cols; j++) {
                int v = (M[r * cols + j] - f * M[rank * cols + j]) % 3;
                if (v < 0) v += 3;
                M[r * cols + j] = (uint8_t)v;
            }
        }
        rank++;
    }
    return rank;
}

static int linear_q(int x) { return __builtin_popcount((unsigned)x) & 1; }
static int linear_f(int x) { return __builtin_popcount((unsigned)x) % 3; }

static int tb_q(int x) {
    int wa = __builtin_popcount((unsigned)(x & 31));
    int wb = __builtin_popcount((unsigned)(x >> 5));
    return (wa & 1) | (wb & 1);
}
static int tb_f(int x) {
    int wa = __builtin_popcount((unsigned)(x & 31));
    int wb = __builtin_popcount((unsigned)(x >> 5));
    return (wa * wa + wb * wb) % 3;
}

static int sym_q(int d, const int *a2, int w) {
    int qv = 0;
    for (int k = 1; k <= d; k++)
        qv ^= (a2[k - 1] & 1) & choose_mod(w, k, 2);
    return qv;
}
static int sym_f(int d, const int *a3, int w) {
    int fv = 0;
    for (int k = 1; k <= d; k++)
        fv = (fv + a3[k - 1] * choose_mod(w, k, 3)) % 3;
    return fv;
}

static int weight_weak(int n, int d, const int *a2, const int *a3) {
    for (int w = 1; w <= n; w++)
        if (!sym_q(d, a2, w) && !sym_f(d, a3, w)) return 0;
    return 1;
}

static int full_weak(int n, int (*qf)(int), int (*ff)(int)) {
    for (int x = 1; x < (1 << n); x++)
        if (!qf(x) && !ff(x)) return 0;
    return 1;
}

static void full_ranks(const char *name, int n, int d, int cut,
                       int (*qf)(int), int (*ff)(int)) {
    int rows = 1 << cut, cols = 1 << (n - cut);
    uint8_t *Mq = malloc((size_t)rows * cols);
    uint8_t *Mp = malloc((size_t)rows * cols);
    uint8_t *Mf = malloc((size_t)rows * cols);
    uint8_t *Rz = malloc((size_t)rows * cols);
    uint8_t *tmp = malloc((size_t)rows * cols);
    for (int x = 0; x < rows; x++) {
        for (int y = 0; y < cols; y++) {
            int bits = x | (y << cut);
            int q = qf(bits), f = ff(bits), p = (f % 3 == 0);
            Mq[x * cols + y] = (uint8_t)q;
            Mp[x * cols + y] = (uint8_t)p;
            Mf[x * cols + y] = (uint8_t)f;
            Rz[x * cols + y] = p ? 0 : (uint8_t)q;
        }
    }
    memcpy(tmp, Mq, (size_t)rows * cols);
    int rq = rank_f2(tmp, rows, cols);
    memcpy(tmp, Mp, (size_t)rows * cols);
    int rp = rank_f3(tmp, rows, cols);
    memcpy(tmp, Mf, (size_t)rows * cols);
    int rf = rank_f3(tmp, rows, cols);
    int rz = rank_f2(Rz, rows, cols);
    printf("FULL %s N=%d d=%d cut=%d+%d rankF2q=%d capq=%d rankF3P=%d capP=%d rankF3F=%d rank_q_on_P0=%d\n",
           name, n, d, cut, n - cut, rq, rank_cap(d, n - cut), rp, rank_cap(2 * d, n - cut), rf, rz);
    free(Mq); free(Mp); free(Mf); free(Rz); free(tmp);
}

static void hankel(const char *name, int n, int d, int cut, const int *a2, const int *a3) {
    int a = cut, b = n - cut;
    int rows = a + 1, cols = b + 1;
    uint8_t *Mq = calloc((size_t)rows * cols, 1);
    uint8_t *Mp = calloc((size_t)rows * cols, 1);
    uint8_t *Mf = calloc((size_t)rows * cols, 1);
    uint8_t *Rz = calloc((size_t)rows * cols, 1);
    uint8_t *tmp = malloc((size_t)rows * cols);
    for (int i = 0; i <= a; i++) {
        for (int j = 0; j <= b; j++) {
            int q = sym_q(d, a2, i + j);
            int f = sym_f(d, a3, i + j);
            int p = (f == 0);
            Mq[i * cols + j] = (uint8_t)q;
            Mp[i * cols + j] = (uint8_t)p;
            Mf[i * cols + j] = (uint8_t)f;
            Rz[i * cols + j] = p ? 0 : (uint8_t)q;
        }
    }
    memcpy(tmp, Mq, (size_t)rows * cols);
    int rq = rank_f2(tmp, rows, cols);
    memcpy(tmp, Mp, (size_t)rows * cols);
    int rp = rank_f3(tmp, rows, cols);
    memcpy(tmp, Mf, (size_t)rows * cols);
    int rf = rank_f3(tmp, rows, cols);
    int rz = rank_f2(Rz, rows, cols);
    printf("HANKEL %s N=%d d=%d cut=%d+%d rankF2q=%d capq=%d rankF3P=%d capP=%d rankF3F=%d rank_q_on_P0=%d\n",
           name, n, d, a, b, rq, rank_cap(d, b), rp, rank_cap(2 * d, b), rf, rz);
    free(Mq); free(Mp); free(Mf); free(Rz); free(tmp);
}

int main(void) {
    int a2_3[3] = {1, 1, 1}, a3_3[3] = {0, 1, 2};
    int a2_4[4] = {1, 1, 1, 1}, a3_4[4] = {0, 1, 1, 1};
    printf("WITNESS linear5 %d\n", full_weak(5, linear_q, linear_f));
    printf("WITNESS twoblock10 %d\n", full_weak(10, tb_q, tb_f));
    printf("WITNESS sym27 %d\n", weight_weak(27, 3, a2_3, a3_3));
    printf("WITNESS sym36 %d\n", weight_weak(36, 4, a2_4, a3_4));
    printf("WITNESS sym28_fail %d\n", weight_weak(28, 3, a2_3, a3_3));
    printf("WITNESS sym37_fail %d\n", weight_weak(37, 4, a2_4, a3_4));

    for (int cut = 1; cut < 5; cut++) full_ranks("linear", 5, 1, cut, linear_q, linear_f);
    for (int cut = 1; cut < 10; cut++) full_ranks("twoblock", 10, 2, cut, tb_q, tb_f);
    for (int cut = 1; cut < 27; cut++) hankel("sym27", 27, 3, cut, a2_3, a3_3);
    for (int cut = 1; cut < 36; cut++) hankel("sym36", 36, 4, cut, a2_4, a3_4);
    return 0;
}
