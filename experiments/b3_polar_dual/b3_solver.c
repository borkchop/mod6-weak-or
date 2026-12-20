/* Exact F3 inclusion-matrix solver for B3(q).
 *
 * Rows of A_m: U with |U| >= m (full) or |U| == m (bottom).
 * Columns: nonempty T with 3 | |T| and q(T) = 1.
 * Entry: 1 if T subset U.
 * B3 is the least K such that the all-ones vector lies in col(A_{K+3}).
 *
 * gcc -O3 -std=c11 -o b3_solver b3_solver.c
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <assert.h>

static int N, M;
static uint8_t *Q;

static int wt(int x) { return __builtin_popcount((unsigned)x); }

static int live_T(int t) {
    return t != 0 && (wt(t) % 3) == 0 && Q[t] == 1;
}

/* Dense F3 elimination. A is R x C, row-major, destroyed.
 * If rhs != NULL, returns 1 iff rhs is in the column space.
 * Returns rank in *rank_out.
 * If dual != NULL and rhs is not in the column space, writes a dual w
 * of length R with A^T w = 0 and sum w = 1 (or nonzero sum if scaling fails).
 */
static int f3_solve(uint8_t *A, int R, int C, const uint8_t *rhs,
                    int *rank_out, uint8_t *dual) {
    int track = dual != NULL;
    int W = C + (rhs ? 1 : 0) + (track ? R : 0);
    uint8_t *Mrow = (uint8_t *)malloc((size_t)R * (size_t)W);
    if (!Mrow) { fprintf(stderr, "oom elim\n"); exit(1); }
    for (int r = 0; r < R; ++r) {
        uint8_t *row = Mrow + (size_t)r * W;
        memcpy(row, A + (size_t)r * C, (size_t)C);
        int off = C;
        if (rhs) row[off++] = rhs[r] % 3;
        if (track) {
            memset(row + off, 0, (size_t)R);
            row[off + r] = 1;
        }
    }
    int rank = 0;
    for (int c = 0; c < C; ++c) {
        int piv = -1;
        for (int r = rank; r < R; ++r) {
            if (Mrow[(size_t)r * W + c]) { piv = r; break; }
        }
        if (piv < 0) continue;
        if (piv != rank) {
            uint8_t *a = Mrow + (size_t)rank * W;
            uint8_t *b = Mrow + (size_t)piv * W;
            for (int j = 0; j < W; ++j) {
                uint8_t t = a[j]; a[j] = b[j]; b[j] = t;
            }
        }
        uint8_t *prow = Mrow + (size_t)rank * W;
        if (prow[c] == 2) {
            for (int j = c; j < W; ++j)
                prow[j] = (uint8_t)((prow[j] * 2) % 3);
        }
        for (int r = 0; r < R; ++r) {
            if (r == rank) continue;
            uint8_t f = Mrow[(size_t)r * W + c];
            if (!f) continue;
            uint8_t *row = Mrow + (size_t)r * W;
            for (int j = c; j < W; ++j) {
                int v = (int)row[j] - (int)f * (int)prow[j];
                v %= 3; if (v < 0) v += 3;
                row[j] = (uint8_t)v;
            }
        }
        rank++;
        if (rank == R) break;
    }
    if (rank_out) *rank_out = rank;
    int ok = 1;
    if (rhs) {
        int bad = -1;
        for (int r = 0; r < R; ++r) {
            uint8_t *row = Mrow + (size_t)r * W;
            int z = 1;
            for (int c = 0; c < C; ++c) if (row[c]) { z = 0; break; }
            if (z && row[C]) { ok = 0; bad = r; break; }
        }
        if (!ok && dual) {
            /* Prefer a left-kernel vector with nonzero coordinate sum.
             * An inconsistent row already gives A^T w = 0 and w·1 = rhs_reduced != 0
             * only after accounting: the combination satisfies w·rhs = nonzero
             * and A^T w = 0. Since rhs is all-ones, w·1 != 0. Scale to sum 1. */
            uint8_t *coef = Mrow + (size_t)bad * W + C + 1;
            int sum = 0;
            for (int i = 0; i < R; ++i) sum = (sum + coef[i]) % 3;
            if (sum == 0) {
                /* Search every zero row of the reduced matrix for a kernel
                 * vector with nonzero sum. */
                int found = 0;
                for (int r = 0; r < R; ++r) {
                    uint8_t *row = Mrow + (size_t)r * W;
                    int z = 1;
                    for (int c = 0; c < C; ++c) if (row[c]) { z = 0; break; }
                    if (!z) continue;
                    int s = 0;
                    uint8_t *cf = row + C + 1;
                    for (int i = 0; i < R; ++i) s = (s + cf[i]) % 3;
                    if (s) { coef = cf; sum = s; found = 1; break; }
                }
                if (!found) {
                    for (int i = 0; i < R; ++i) dual[i] = coef[i];
                    free(Mrow);
                    return 0;
                }
            }
            int scale = (sum == 1) ? 1 : 2;
            for (int i = 0; i < R; ++i)
                dual[i] = (uint8_t)((coef[i] * scale) % 3);
        }
    }
    free(Mrow);
    return ok;
}

typedef struct {
    int R, C, rank, in_span, dual_supp, dual_sum;
} Result;

static Result analyze_matrix(int m, int bottom_only, uint8_t *dual_full) {
    Result res = {0, 0, 0, 1, -1, -1};
    if (m > N) { res.in_span = 1; return res; }
    int *rows = (int *)malloc(sizeof(int) * (size_t)M);
    int *cols = (int *)malloc(sizeof(int) * (size_t)M);
    int R = 0, C = 0;
    for (int u = 0; u < M; ++u) {
        int w = wt(u);
        if (bottom_only ? (w == m) : (w >= m)) rows[R++] = u;
    }
    for (int t = 1; t < M; ++t) if (live_T(t)) cols[C++] = t;
    res.R = R; res.C = C;
    if (R == 0) { free(rows); free(cols); res.in_span = 1; return res; }
    uint8_t *A = (uint8_t *)calloc((size_t)R * (size_t)(C ? C : 1), 1);
    uint8_t *b = (uint8_t *)malloc((size_t)R);
    uint8_t *dual = (uint8_t *)calloc((size_t)R, 1);
    if (!A || !b || !dual) { fprintf(stderr, "oom matrix\n"); exit(1); }
    for (int i = 0; i < R; ++i) {
        b[i] = 1;
        int u = rows[i];
        uint8_t *row = A + (size_t)i * C;
        for (int j = 0; j < C; ++j)
            row[j] = ((cols[j] & u) == cols[j]) ? 1 : 0;
    }
    int rank = 0;
    int ok = f3_solve(A, R, C, b, &rank, dual);
    res.rank = rank;
    res.in_span = ok;
    if (!ok) {
        int sp = 0, sm = 0;
        for (int i = 0; i < R; ++i) {
            if (dual[i]) sp++;
            sm = (sm + dual[i]) % 3;
            if (dual_full) dual_full[rows[i]] = dual[i];
        }
        res.dual_supp = sp;
        res.dual_sum = sm;
    }
    free(A); free(b); free(dual); free(rows); free(cols);
    return res;
}

static int zero_face_on_layer(int m, int *wit) {
    for (int u = 0; u < M; ++u) {
        if (wt(u) != m) continue;
        int live = 0;
        for (int t = u; t; t = (t - 1) & u) {
            if (live_T(t)) { live = 1; break; }
        }
        if (!live) { if (wit) *wit = u; return 1; }
    }
    return 0;
}

static int predicted_rank(int L) {
    /* sum_i C(N, N-L-3i) */
    int s = 0;
    for (int k = N - L; k >= 0; k -= 3) {
        /* binomial */
        long long c = 1;
        int kk = k;
        if (kk > N - kk) kk = N - kk;
        for (int i = 1; i <= kk; ++i) c = c * (N - kk + i) / i;
        s += (int)c;
    }
    return s;
}

static int span_at(int K, int bottom_only) {
    if (K + 3 > N) return 1;
    Result r = analyze_matrix(K + 3, bottom_only, NULL);
    return r.in_span;
}

static int compute_B3(int bottom_only) {
    /* Success is monotone in K: A_{K+4} is a row-subset of A_{K+3}. */
    if (span_at(0, bottom_only)) return 0;
    int lo = 0, hi = 1;
    while (hi < N && !span_at(hi, bottom_only)) {
        lo = hi;
        hi *= 2;
        if (hi > N) hi = N;
    }
    if (!span_at(hi, bottom_only)) return N;
    while (lo + 1 < hi) {
        int mid = (lo + hi) / 2;
        if (span_at(mid, bottom_only)) hi = mid;
        else lo = mid;
    }
    return hi;
}

int main(int argc, char **argv) {
    int dump_dual = 0;
    for (int i = 1; i < argc; ++i)
        if (!strcmp(argv[i], "--dual")) dump_dual = 1;

    if (scanf("%d", &N) != 1) return 1;
    if (N < 1 || N > 16) { fprintf(stderr, "N out of range\n"); return 1; }
    M = 1 << N;
    Q = (uint8_t *)malloc((size_t)M);
    for (int i = 0; i < M; ++i) {
        int v; if (scanf("%d", &v) != 1) return 1;
        Q[i] = (uint8_t)(v & 1);
    }
    if (Q[0] != 0) { fprintf(stderr, "q(0) != 0\n"); return 1; }

    int Bfull = compute_B3(0);
    int Bbot = compute_B3(1);

    int Kfail = Bfull - 1;
    int Lfail = (Kfail >= 0) ? (Kfail + 3) : -1;
    int Lsucc = Bfull + 3;

    Result full_fail = {0}, bot_fail = {0}, full_succ = {0};
    int zface = 0, zwit = -1;
    uint8_t *dual = NULL;
    uint8_t *full_dual = NULL;
    int full_dual_supp = -1, full_dual_sum = -1;
    int layer_supp[32];
    memset(layer_supp, 0, sizeof layer_supp);
    if (Lfail >= 0 && Lfail <= N) {
        full_dual = (uint8_t *)calloc((size_t)M, 1);
        full_fail = analyze_matrix(Lfail, 0, full_dual);
        if (!full_fail.in_span) {
            int sp = 0, sm = 0;
            for (int u = 0; u < M; ++u) {
                if (full_dual[u]) {
                    sp++;
                    layer_supp[wt(u)]++;
                }
                sm = (sm + full_dual[u]) % 3;
            }
            full_dual_supp = sp;
            full_dual_sum = sm;
        }
        dual = (uint8_t *)calloc((size_t)M, 1);
        bot_fail = analyze_matrix(Lfail, 1, dual);
        zface = zero_face_on_layer(Lfail, &zwit);
        /* independent dual check on the bottom layer */
        if (!bot_fail.in_span) {
            int sm = 0;
            for (int u = 0; u < M; ++u) if (wt(u) == Lfail) sm = (sm + dual[u]) % 3;
            if (sm == 0) { fprintf(stderr, "dual sum zero\n"); return 2; }
            for (int t = 1; t < M; ++t) if (live_T(t)) {
                int s = 0;
                if (wt(t) <= Lfail) {
                    /* enumerate L-sets containing t */
                    for (int u = 0; u < M; ++u) {
                        if (wt(u) == Lfail && (u & t) == t)
                            s = (s + dual[u]) % 3;
                    }
                }
                if (s != 0) {
                    fprintf(stderr, "bottom dual fails column %d sum %d\n", t, s);
                    return 2;
                }
            }
        }
    }
    if (Lsucc <= N)
        full_succ = analyze_matrix(Lsucc, 0, NULL);
    else {
        full_succ.in_span = 1;
        full_succ.rank = 0;
    }

    int live_cols = 0;
    for (int t = 1; t < M; ++t) if (live_T(t)) live_cols++;

    printf("N=%d B3=%d B3bottom=%d live=%d Lfail=%d full_fail_span=%d bot_fail_span=%d "
           "bot_rank=%d bot_dual_supp=%d bot_dual_sum=%d zero_face=%d zwit=%d "
           "Lsucc=%d succ_rank=%d succ_rows=%d succ_cols=%d pred_rank=%d "
           "full_dual_supp=%d full_dual_sum=%d layers=",
           N, Bfull, Bbot, live_cols, Lfail,
           full_fail.in_span, bot_fail.in_span, bot_fail.rank,
           bot_fail.dual_supp, bot_fail.dual_sum, zface, zwit,
           Lsucc, full_succ.rank, full_succ.R, full_succ.C,
           (Lsucc <= N) ? predicted_rank(Lsucc) : -1,
           full_dual_supp, full_dual_sum);
    for (int w = 0; w <= N; ++w) if (layer_supp[w]) printf("%d:%d,", w, layer_supp[w]);
    printf("\n");

    if (dump_dual && dual && Lfail >= 0) {
        printf("DUAL");
        for (int u = 0; u < M; ++u) if (wt(u) == Lfail) printf(" %d:%d", u, dual[u]);
        printf("\n");
    }
    free(Q); free(dual); free(full_dual);
    return 0;
}
