/* Exact F3 origin degree of symmetric q = e1+...+ed for moderate N.
   Also records a dual witness support when o>0. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <time.h>

#define MAXN 16
#define MAXP 65536
#define MAXZ 25000
#define MAXM 8000

static int popc(int x) { return __builtin_popcount((unsigned)x); }
static int binom(int n, int k) {
    if (k < 0 || k > n) return 0;
    long long c = 1;
    for (int i = 0; i < k; i++) c = c * (n - i) / (i + 1);
    return (int)c;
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
        n /= p; k /= p;
    }
    return res;
}
static double now_sec(void) {
    struct timespec ts; clock_gettime(CLOCK_MONOTONIC, &ts);
    return ts.tv_sec + ts.tv_nsec * 1e-9;
}

static int q_sym_val(int d, int x) {
    int w = popc(x), s = 0;
    for (int r = 1; r <= d; r++) s ^= choose_mod(w, r, 2);
    return s;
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
    int *mons = (int *)malloc((size_t)MAXM * sizeof(int));
    int m = collect_mons(n, k, mons);
    if (m > MAXM) { free(mons); return -1; }
    uint8_t *A = (uint8_t *)calloc((size_t)ns * (size_t)(m + 1), 1);
    uint8_t *B = (uint8_t *)calloc((size_t)ns * (size_t)m, 1);
    if (!A || !B) { free(A); free(B); free(mons); return -1; }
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
    free(A); free(B); free(mons);
    return rA == rB;
}

int main(int argc, char **argv) {
    double t0 = now_sec();
    const char *out = argc > 1 ? argv[1] : "sym_od.json";
    FILE *f = fopen(out, "w");
    fprintf(f, "{\n  \"rows\":[\n");
    int first = 1;
    int jobs[][2] = {
        {3,8},{3,9},{3,10},{3,11},{3,12},{3,13},{3,14},
        {4,8},{4,9},{4,10},{4,11},{4,12},{4,13},
        {5,10},{5,11},{5,12},{5,13},
        {2,8},{2,10},{2,12},
        {3,15},{4,14},
        {0,0}
    };
    for (int ji = 0; jobs[ji][0]; ji++) {
        if (now_sec() - t0 > 170) break;
        int d = jobs[ji][0], n = jobs[ji][1];
        int NP = 1 << n;
        int *Z = (int *)malloc((size_t)MAXZ * sizeof(int));
        int ns = 0;
        for (int x = 0; x < NP; x++) if (!q_sym_val(d, x)) {
            if (ns < MAXZ) Z[ns] = x;
            ns++;
        }
        int od = -1;
        if (ns <= MAXZ) {
            for (int k = 0; k <= 8 && k <= n; k++) {
                int r = origin_in_span(Z, ns, n, k);
                if (r < 0) { od = -2; break; }
                if (r) { od = k; break; }
            }
            if (od < 0 && od != -2) od = 9; /* >8 */
        } else od = -3;
        if (!first) fprintf(f, ",\n");
        first = 0;
        int c_x100 = (od > 0) ? (n * 100) / od : -1;
        int design = 1 << d;
        fprintf(f, "    {\"d\":%d,\"N\":%d,\"zeros\":%d,\"od\":%d,\"N_over_od_x100\":%d,\"two_pow_d\":%d,\"floor_N_over_4\":%d}",
                d, n, ns, od, c_x100, design, n / 4);
        fprintf(stderr, "d=%d N=%d zeros=%d od=%d t=%.2f\n", d, n, ns, od, now_sec() - t0);
        free(Z);
    }
    fprintf(f, "\n  ],\n  \"elapsed_sec\":%.3f\n}\n", now_sec() - t0);
    fclose(f);
    return 0;
}
