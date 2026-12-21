/* Wave 35A search engine: ring lifts and matrix-product traces mod 6.
 * Independent verification lives in verify.py and does not link this file.
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>

#define MAXK 6
#define MAXN 40
#define MAXMON 30000

static int MOD = 6;
static inline int m6(int x) {
    x %= 6;
    return x < 0 ? x + 6 : x;
}

typedef struct {
    int k;
    int a[MAXK * MAXK];
} Mat;

static uint64_t rng_state = 0x9e3779b97f4a7c15ULL;
static uint64_t rng_u64(void) {
    uint64_t z = (rng_state += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}
static int rng_mod(int m) { return (int)(rng_u64() % (uint64_t)m); }

static double now_sec(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return ts.tv_sec + ts.tv_nsec * 1e-9;
}

static void mat_zero(Mat *M, int k) {
    M->k = k;
    memset(M->a, 0, sizeof(M->a));
}
static void mat_id(Mat *M, int k) {
    mat_zero(M, k);
    for (int i = 0; i < k; i++) M->a[i * k + i] = 1;
}
static void mat_copy(Mat *D, const Mat *S) { *D = *S; }
static int mat_trace(const Mat *M) {
    int t = 0;
    for (int i = 0; i < M->k; i++) t += M->a[i * M->k + i];
    return m6(t);
}
static void mat_mul(Mat *C, const Mat *A, const Mat *B) {
    int k = A->k;
    Mat T;
    T.k = k;
    for (int i = 0; i < k; i++) {
        for (int j = 0; j < k; j++) {
            int s = 0;
            for (int t = 0; t < k; t++) s += A->a[i * k + t] * B->a[t * k + j];
            T.a[i * k + j] = m6(s);
        }
    }
    *C = T;
}
static void mat_add(Mat *C, const Mat *A, const Mat *B) {
    C->k = A->k;
    for (int i = 0; i < A->k * A->k; i++) C->a[i] = m6(A->a[i] + B->a[i]);
}
static void mat_scale(Mat *C, const Mat *A, int s) {
    C->k = A->k;
    s = m6(s);
    for (int i = 0; i < A->k * A->k; i++) C->a[i] = m6(A->a[i] * s);
}
static int mat_eq(const Mat *A, const Mat *B) {
    if (A->k != B->k) return 0;
    for (int i = 0; i < A->k * A->k; i++) if (A->a[i] != B->a[i]) return 0;
    return 1;
}
static void mat_rand(Mat *M, int k) {
    M->k = k;
    for (int i = 0; i < k * k; i++) M->a[i] = rng_mod(6);
}
static void mat_i_plus_xA(Mat *C, const Mat *A, int x) {
    mat_id(C, A->k);
    if (x) {
        for (int i = 0; i < A->k * A->k; i++) C->a[i] = m6(C->a[i] + A->a[i]);
    }
}
/* Barrington factor: (1-x)I + x G */
static void mat_barrington(Mat *C, const Mat *G, int x) {
    if (!x) mat_id(C, G->k);
    else mat_copy(C, G);
}

/* ---------- groups ---------- */
static Mat S5[120];
static int nS5 = 0;
static Mat A5[60];
static int nA5 = 0;
static Mat S5std[120];
static Mat SL2[200];
static int nSL2 = 0;
static int S5perm[120][5];

static int perm_sign(const int *p, int n) {
    int vis[8] = {0}, sign = 1;
    for (int i = 0; i < n; i++) {
        if (vis[i]) continue;
        int len = 0, j = i;
        while (!vis[j]) {
            vis[j] = 1;
            j = p[j];
            len++;
        }
        if ((len & 1) == 0) sign = -sign;
    }
    return sign;
}

static void gen_s5(void) {
    int p[5] = {0, 1, 2, 3, 4};
    nS5 = 0;
    nA5 = 0;
    /* lexicographic permutations via Heap-like nested loops */
    for (p[0] = 0; p[0] < 5; p[0]++)
    for (p[1] = 0; p[1] < 5; p[1]++) if (p[1] != p[0])
    for (p[2] = 0; p[2] < 5; p[2]++) if (p[2] != p[0] && p[2] != p[1])
    for (p[3] = 0; p[3] < 5; p[3]++) if (p[3] != p[0] && p[3] != p[1] && p[3] != p[2]) {
        int used = 0;
        for (int i = 0; i < 4; i++) used |= 1 << p[i];
        for (int v = 0; v < 5; v++) if (((used >> v) & 1) == 0) p[4] = v;
        memcpy(S5perm[nS5], p, sizeof(p));
        Mat M;
        mat_zero(&M, 5);
        for (int i = 0; i < 5; i++) M.a[p[i] * 5 + i] = 1; /* column i maps to p[i] */
        S5[nS5] = M;
        /* standard 4-dim: basis v_j = e_j - e_4.
         * p(v_j) = e_{p(j)} - e_{p(4)}, coordinates:
         *   e_a - e_b = v_a - v_b (a,b<4), v_a (b=4), -v_b (a=4). */
        Mat S;
        mat_zero(&S, 4);
        for (int j = 0; j < 4; j++) {
            if (p[j] < 4) S.a[p[j] * 4 + j] = m6(S.a[p[j] * 4 + j] + 1);
            if (p[4] < 4) S.a[p[4] * 4 + j] = m6(S.a[p[4] * 4 + j] + 5);
        }
        S5std[nS5] = S;
        if (perm_sign(p, 5) > 0) A5[nA5++] = M;
        nS5++;
    }
}

static void gen_sl2(void) {
    nSL2 = 0;
    for (int a = 0; a < 6; a++)
    for (int b = 0; b < 6; b++)
    for (int c = 0; c < 6; c++)
    for (int d = 0; d < 6; d++) {
        if (m6(a * d - b * c) == 1) {
            Mat M;
            mat_zero(&M, 2);
            M.a[0] = a; M.a[1] = b; M.a[2] = c; M.a[3] = d;
            SL2[nSL2++] = M;
        }
    }
}

/* ---------- polynomial evaluation ---------- */
/* Evaluate untruncated Tr prod (I + x_i A_i) */
static int eval_trace_ixA(const Mat *A, int N, uint64_t x) {
    Mat P, T, F;
    mat_id(&P, A[0].k);
    for (int i = 0; i < N; i++) {
        mat_i_plus_xA(&F, &A[i], (int)((x >> i) & 1ULL));
        mat_mul(&T, &P, &F);
        P = T;
    }
    return mat_trace(&P);
}
static int eval_trace_barr(const Mat *G, int N, uint64_t x) {
    Mat P, T, F;
    mat_id(&P, G[0].k);
    for (int i = 0; i < N; i++) {
        mat_barrington(&F, &G[i], (int)((x >> i) & 1ULL));
        mat_mul(&T, &P, &F);
        P = T;
    }
    return mat_trace(&P);
}

/* Truncated coefficients: monomials of size 1..d, coeff = Tr(prod A_i in order) */
typedef struct {
    int nmon;
    int deg[MAXMON];
    int idx[MAXMON][5];
    int coeff[MAXMON];
} Trunc;

static int next_comb(int *c, int r, int n) {
    int i = r - 1;
    while (i >= 0 && c[i] == n - r + i) i--;
    if (i < 0) return 0;
    c[i]++;
    for (int j = i + 1; j < r; j++) c[j] = c[j - 1] + 1;
    return 1;
}

static int build_trunc(Trunc *T, const Mat *A, int N, int d) {
    T->nmon = 0;
    for (int r = 1; r <= d; r++) {
        if (r > N) break;
        int c[5];
        for (int i = 0; i < r; i++) c[i] = i;
        do {
            if (T->nmon >= MAXMON) return 0;
            Mat P, F, U;
            mat_id(&P, A[0].k);
            for (int t = 0; t < r; t++) {
                mat_mul(&U, &P, &A[c[t]]);
                P = U;
            }
            T->deg[T->nmon] = r;
            for (int t = 0; t < r; t++) T->idx[T->nmon][t] = c[t];
            T->coeff[T->nmon] = mat_trace(&P);
            T->nmon++;
        } while (next_comb(c, r, N));
    }
    return 1;
}

static int eval_trunc(const Trunc *T, uint64_t x) {
    int s = 0;
    for (int m = 0; m < T->nmon; m++) {
        int hit = 1;
        for (int t = 0; t < T->deg[m]; t++) {
            if (((x >> T->idx[m][t]) & 1ULL) == 0) { hit = 0; break; }
        }
        if (hit) s += T->coeff[m];
    }
    return m6(s);
}

/* Untruncated high-degree leak: exists |S|>d with Tr(prod) != 0 mod 6 */
static int high_degree_leak(const Mat *A, int N, int d, int *leak_deg) {
    for (int r = d + 1; r <= N && r <= 5; r++) {
        int c[5];
        for (int i = 0; i < r; i++) c[i] = i;
        do {
            Mat P, U;
            mat_id(&P, A[0].k);
            for (int t = 0; t < r; t++) {
                mat_mul(&U, &P, &A[c[t]]);
                P = U;
            }
            if (mat_trace(&P) != 0) {
                if (leak_deg) *leak_deg = r;
                return 1;
            }
        } while (next_comb(c, r, N));
    }
    /* For r>5, sample random subsets rather than full enumeration when N large */
    if (N > 5) {
        for (int trial = 0; trial < 4000; trial++) {
            int r = d + 1 + rng_mod(N - d);
            if (r > N) r = N;
            if (r <= d) continue;
            int pick[MAXN], used[MAXN] = {0}, cnt = 0;
            while (cnt < r) {
                int j = rng_mod(N);
                if (!used[j]) { used[j] = 1; pick[cnt++] = j; }
            }
            for (int i = 0; i < r; i++)
                for (int j = i + 1; j < r; j++)
                    if (pick[j] < pick[i]) { int tmp = pick[i]; pick[i] = pick[j]; pick[j] = tmp; }
            Mat P, U;
            mat_id(&P, A[0].k);
            for (int t = 0; t < r; t++) {
                mat_mul(&U, &P, &A[pick[t]]);
                P = U;
            }
            if (mat_trace(&P) != 0) {
                if (leak_deg) *leak_deg = r;
                return 1;
            }
        }
    }
    return 0;
}

static int first_bad_trace_ixA(const Mat *A, int N, int *bad_x_out) {
    int origin = A[0].k % 6; /* Tr(I) */
    uint64_t lim = (N >= 63) ? ~0ULL : ((1ULL << N) - 1ULL);
    /* check low weights first */
    for (int i = 0; i < N; i++) {
        uint64_t x = 1ULL << i;
        if (eval_trace_ixA(A, N, x) == origin) { if (bad_x_out) *bad_x_out = (int)x; return 1; }
    }
    for (uint64_t x = 1; x <= lim; x++) {
        if (eval_trace_ixA(A, N, x) == origin) { if (bad_x_out) *bad_x_out = (int)(x & 0x7fffffff); return 1; }
        if (N >= 24 && (x & 0xfffff) == 0 && now_sec() < 0) break;
    }
    return 0;
}

static int count_bad_trunc(const Trunc *T, int N, int cap) {
    int bad = 0;
    uint64_t lim = 1ULL << N;
    for (uint64_t x = 1; x < lim; x++) {
        if (eval_trunc(T, x) == 0) {
            bad++;
            if (cap && bad >= cap) return bad;
        }
    }
    return bad;
}

static int count_bad_zeta(const Trunc *T, int N);

static int first_bad_trunc(const Trunc *T, int N) {
    /* low weights first, then the full cube */
    for (int i = 0; i < N; i++) {
        if (eval_trunc(T, 1ULL << i) == 0) return 1;
    }
    for (int i = 0; i < N; i++)
        for (int j = i + 1; j < N; j++)
            if (eval_trunc(T, (1ULL << i) | (1ULL << j)) == 0) return 1;
    if (N <= 18) {
        for (int i = 0; i < N; i++)
            for (int j = i + 1; j < N; j++)
                for (int k = j + 1; k < N; k++)
                    if (eval_trunc(T, (1ULL << i) | (1ULL << j) | (1ULL << k)) == 0) return 1;
    }
    if (N <= 28) {
        int bad = count_bad_zeta(T, N);
        return bad != 0;
    }
    uint64_t lim = 1ULL << N;
    for (uint64_t x = 1; x < lim; x++) {
        if (eval_trunc(T, x) == 0) return 1;
    }
    return 0;
}

static int low_weight_bad_trunc(const Trunc *T, int N, int wmax) {
    if (wmax >= 1) {
        for (int i = 0; i < N; i++)
            if (eval_trunc(T, 1ULL << i) == 0) return 1;
    }
    if (wmax >= 2) {
        for (int i = 0; i < N; i++)
            for (int j = i + 1; j < N; j++)
                if (eval_trunc(T, (1ULL << i) | (1ULL << j)) == 0) return 1;
    }
    if (wmax >= 3) {
        for (int i = 0; i < N; i++)
            for (int j = i + 1; j < N; j++)
                for (int k = j + 1; k < N; k++)
                    if (eval_trunc(T, (1ULL << i) | (1ULL << j) | (1ULL << k)) == 0) return 1;
    }
    return 0;
}

/* Zeta evaluation of a truncated polynomial, N <= 28. Returns bad count. */
static int count_bad_zeta(const Trunc *T, int N) {
    if (N > 28) return -1;
    int n = 1 << N;
    unsigned char *val = (unsigned char *)calloc((size_t)n, 1);
    if (!val) return -1;
    for (int m = 0; m < T->nmon; m++) {
        int mask = 0;
        for (int t = 0; t < T->deg[m]; t++) mask |= 1 << T->idx[m][t];
        val[mask] = (unsigned char)m6(val[mask] + T->coeff[m]);
    }
    for (int i = 0; i < N; i++) {
        int bit = 1 << i;
        for (int mask = 0; mask < n; mask++) {
            if (mask & bit) val[mask] = (unsigned char)m6(val[mask] + val[mask ^ bit]);
        }
    }
    int bad = 0;
    for (int x = 1; x < n; x++) if (val[x] == 0) bad++;
    free(val);
    return bad;
}

/* Möbius degree over F2 and F3 of a Boolean function given by values mod 6.
 * We pass evaluator. For N<=16 exhaustive. */
static int multilinear_degree_pair(int N, int (*eval)(void *, uint64_t), void *ctx,
                                  int *deg2, int *deg3) {
    int n = 1 << N;
    int *v2 = (int *)malloc(sizeof(int) * n);
    int *v3 = (int *)malloc(sizeof(int) * n);
    if (!v2 || !v3) { free(v2); free(v3); return -1; }
    int origin = eval(ctx, 0);
    for (int x = 0; x < n; x++) {
        int val = m6(eval(ctx, (uint64_t)x) - origin);
        v2[x] = val & 1;
        v3[x] = val % 3;
    }
    for (int i = 0; i < N; i++) {
        for (int mask = 0; mask < n; mask++) {
            if (mask & (1 << i)) {
                v2[mask] ^= v2[mask ^ (1 << i)];
                v3[mask] = (v3[mask] - v3[mask ^ (1 << i)]) % 3;
                if (v3[mask] < 0) v3[mask] += 3;
            }
        }
    }
    int d2 = 0, d3 = 0;
    for (int mask = 1; mask < n; mask++) {
        int w = __builtin_popcount((unsigned)mask);
        if (v2[mask] && w > d2) d2 = w;
        if (v3[mask] && w > d3) d3 = w;
    }
    free(v2); free(v3);
    *deg2 = d2; *deg3 = d3;
    return 0;
}

/* ---------- ring / special polynomials ---------- */
static int binom_int(int n, int k) {
    if (k < 0 || k > n) return 0;
    long long r = 1;
    for (int i = 1; i <= k; i++) r = r * (n - k + i) / i;
    return (int)r;
}

static int eval_sym_elem(const int *coeff, int d, int w, int mod) {
    int s = 0;
    for (int k = 1; k <= d; k++) s += coeff[k] * binom_int(w, k);
    if (mod == 2) return s & 1;
    if (mod == 3) { s %= 3; if (s < 0) s += 3; return s; }
    return m6(s);
}

static int dickson(int n, int x, int a) {
    /* D_n(x,a) in Z, then reduce later */
    if (n == 0) return 2;
    if (n == 1) return x;
    int d0 = 2, d1 = x;
    for (int i = 2; i <= n; i++) {
        int d2 = x * d1 - a * d0;
        d0 = d1; d1 = d2;
    }
    return d1;
}
static int chebyshev_T(int n, int x) {
    if (n == 0) return 1;
    if (n == 1) return x;
    int t0 = 1, t1 = x;
    for (int i = 2; i <= n; i++) {
        int t2 = 2 * x * t1 - t0;
        t0 = t1; t1 = t2;
    }
    return t1;
}

/* cyclotomic via recursion: Phi_n from product formula small n */
static long long cyclotomic_eval(int n, int x) {
    /* Phi_n(x) via x^n-1 = prod_{d|n} Phi_d(x), using 128-bit intermediates. */
    __int128 xn = 1;
    for (int i = 0; i < n; i++) xn *= x;
    __int128 num = xn - 1;
    for (int d = 1; d < n; d++) {
        if (n % d == 0) {
            long long phi = cyclotomic_eval(d, x);
            if (phi == 0) return 0;
            num /= phi;
        }
    }
    return (long long)num;
}

/* ---------- searches ---------- */
typedef struct {
    int found;
    int N, d, k;
    int bad;
    char family[64];
    Mat A[MAXN];
    int form; /* 0 ixA untrunc, 1 barr, 2 trunc */
} Best;

static Best gbest;

static void consider_trunc(const char *fam, const Mat *A, int N, int d, int k) {
    Trunc T;
    if (!build_trunc(&T, A, N, d)) return;
    if (first_bad_trunc(&T, N)) return;
    gbest.found = 1;
    gbest.N = N; gbest.d = d; gbest.k = k; gbest.bad = 0; gbest.form = 2;
    snprintf(gbest.family, sizeof(gbest.family), "%s", fam);
    for (int i = 0; i < N; i++) gbest.A[i] = A[i];
}

static void dump_best(const char *path) {
    FILE *f = fopen(path, "w");
    if (!f) return;
    fprintf(f, "{\n  \"found\": %d,\n  \"family\": \"%s\",\n  \"N\": %d,\n  \"d\": %d,\n  \"k\": %d,\n  \"form\": %d,\n  \"matrices\": [\n",
            gbest.found, gbest.family, gbest.N, gbest.d, gbest.k, gbest.form);
    for (int i = 0; i < gbest.N; i++) {
        fprintf(f, "    [");
        int kk = gbest.A[i].k;
        for (int t = 0; t < kk * kk; t++) fprintf(f, "%d%s", gbest.A[i].a[t], t + 1 == kk * kk ? "" : ",");
        fprintf(f, "]%s\n", i + 1 == gbest.N ? "" : ",");
    }
    fprintf(f, "  ]\n}\n");
    fclose(f);
}

static int maxN_trunc_family(const char *fam, int d, int k, int Nmax, double tlimit,
                             void (*sample)(Mat *, int, int)) {
    int bestN = 0;
    double t0 = now_sec();
    Mat A[MAXN];
    int trials = 0;
    while (now_sec() - t0 < tlimit) {
        int N = bestN + 1;
        if (N > Nmax) N = Nmax;
        if (N < 1) N = 1;
        sample(A, N, k);
        trials++;
        Trunc T;
        if (!build_trunc(&T, A, N, d)) continue;
        if (!first_bad_trunc(&T, N)) {
            if (N > bestN) {
                bestN = N;
                consider_trunc(fam, A, N, d, k);
                printf("HIT family=%s d=%d k=%d N=%d trials=%d\n", fam, d, k, N, trials);
                fflush(stdout);
                if (bestN >= Nmax) break;
            }
        } else if (N == bestN + 1) {
            /* occasionally retry same N */
        }
        /* also probe current bestN+1 always */
        if (bestN < Nmax) {
            sample(A, bestN + 1, k);
            trials++;
            if (build_trunc(&T, A, bestN + 1, d) && !first_bad_trunc(&T, bestN + 1)) {
                bestN++;
                consider_trunc(fam, A, bestN, d, k);
                printf("HIT family=%s d=%d k=%d N=%d trials=%d\n", fam, d, k, bestN, trials);
                fflush(stdout);
            }
        }
    }
    printf("FAMILY %s d=%d k=%d maxN=%d trials=%d time=%.2f\n", fam, d, k, bestN, trials, now_sec() - t0);
    return bestN;
}

static void sample_rand(Mat *A, int N, int k) {
    for (int i = 0; i < N; i++) {
        do { mat_rand(&A[i], k); } while (mat_trace(&A[i]) == 0);
    }
}
static void sample_rank1(Mat *A, int N, int k) {
    for (int i = 0; i < N; i++) {
        int u[MAXK], v[MAXK];
        int tr;
        do {
            tr = 0;
            for (int r = 0; r < k; r++) { u[r] = rng_mod(6); v[r] = rng_mod(6); tr += u[r] * v[r]; }
        } while (m6(tr) == 0);
        mat_zero(&A[i], k);
        for (int r = 0; r < k; r++)
            for (int c = 0; c < k; c++)
                A[i].a[r * k + c] = m6(u[r] * v[c]);
    }
}
static void sample_s5_perm(Mat *A, int N, int k) {
    (void)k;
    for (int i = 0; i < N; i++) {
        /* A = G - I so that I + x A is Barrington; Tr(A)=Tr(G)-5 */
        Mat G = S5[rng_mod(nS5)];
        Mat I; mat_id(&I, 5);
        for (int t = 0; t < 25; t++) A[i].a[t] = m6(G.a[t] - I.a[t]);
        A[i].k = 5;
        if (mat_trace(&A[i]) == 0) {
            /* force a transposition-like */
            G = S5[1 + rng_mod(nS5 - 1)];
            for (int t = 0; t < 25; t++) A[i].a[t] = m6(G.a[t] - I.a[t]);
        }
    }
}
static void sample_s5_std(Mat *A, int N, int k) {
    (void)k;
    Mat I; mat_id(&I, 4);
    for (int i = 0; i < N; i++) {
        Mat G = S5std[rng_mod(nS5)];
        A[i].k = 4;
        for (int t = 0; t < 16; t++) A[i].a[t] = m6(G.a[t] - I.a[t]);
        if (mat_trace(&A[i]) == 0) {
            G = S5std[1 + rng_mod(nS5 - 1)];
            for (int t = 0; t < 16; t++) A[i].a[t] = m6(G.a[t] - I.a[t]);
        }
    }
}
static void sample_a5(Mat *A, int N, int k) {
    (void)k;
    Mat I; mat_id(&I, 5);
    for (int i = 0; i < N; i++) {
        Mat G = A5[rng_mod(nA5)];
        A[i].k = 5;
        for (int t = 0; t < 25; t++) A[i].a[t] = m6(G.a[t] - I.a[t]);
        if (mat_trace(&A[i]) == 0) {
            G = A5[1 + rng_mod(nA5 - 1)];
            for (int t = 0; t < 25; t++) A[i].a[t] = m6(G.a[t] - I.a[t]);
        }
    }
}
static void sample_sl2(Mat *A, int N, int k) {
    (void)k;
    Mat I; mat_id(&I, 2);
    for (int i = 0; i < N; i++) {
        Mat G = SL2[rng_mod(nSL2)];
        A[i].k = 2;
        for (int t = 0; t < 4; t++) A[i].a[t] = m6(G.a[t] - I.a[t]);
        if (mat_trace(&A[i]) == 0) {
            G = SL2[rng_mod(nSL2)];
            for (int t = 0; t < 4; t++) A[i].a[t] = m6(G.a[t] - I.a[t]);
        }
    }
}
static void sample_s5_algebra(Mat *A, int N, int k) {
    (void)k;
    for (int i = 0; i < N; i++) {
        mat_zero(&A[i], 5);
        int terms = 1 + rng_mod(3);
        for (int t = 0; t < terms; t++) {
            Mat G = S5[rng_mod(nS5)];
            int c = 1 + rng_mod(5);
            for (int u = 0; u < 25; u++) A[i].a[u] = m6(A[i].a[u] + c * G.a[u]);
        }
        if (mat_trace(&A[i]) == 0) A[i].a[0] = m6(A[i].a[0] + 1);
    }
}
static void sample_diag_plus_nil(Mat *A, int N, int k) {
    for (int i = 0; i < N; i++) {
        mat_zero(&A[i], k);
        /* diagonal with nonzero trace, plus strict upper triangular */
        int tr = 0;
        for (int r = 0; r < k; r++) {
            A[i].a[r * k + r] = rng_mod(6);
            tr += A[i].a[r * k + r];
        }
        if (m6(tr) == 0) A[i].a[0] = m6(A[i].a[0] + 1);
        for (int r = 0; r < k; r++)
            for (int c = r + 1; c < k; c++)
                A[i].a[r * k + c] = rng_mod(6);
    }
}

/* Hill climb truncated construction at fixed N,d */
static int hill_trunc(const char *fam, int N, int d, int k, double tlimit,
                      void (*sample)(Mat *, int, int)) {
    Mat A[MAXN], B[MAXN];
    Trunc T;
    sample(A, N, k);
    build_trunc(&T, A, N, d);
    int best = (N <= 20) ? count_bad_zeta(&T, N) : count_bad_trunc(&T, N, 0);
    double t0 = now_sec();
    int steps = 0;
    printf("HILL start fam=%s N=%d d=%d k=%d bad=%d\n", fam, N, d, k, best);
    fflush(stdout);
    while (now_sec() - t0 < tlimit && best > 0) {
        for (int i = 0; i < N; i++) B[i] = A[i];
        int i = rng_mod(N);
        if (rng_mod(2) == 0) {
            int e = rng_mod(k * k);
            B[i].a[e] = rng_mod(6);
        } else {
            sample(B + i, 1, k); /* resample one matrix: sample writes N matrices, so custom */
            mat_rand(&B[i], k);
            if (mat_trace(&B[i]) == 0) B[i].a[0] = m6(B[i].a[0] + 1);
        }
        build_trunc(&T, B, N, d);
        int bad = (N <= 20) ? count_bad_zeta(&T, N) : count_bad_trunc(&T, N, best + 1);
        steps++;
        if (bad <= best) {
            best = bad;
            for (int j = 0; j < N; j++) A[j] = B[j];
            if (best == 0 || (steps % 20) == 0) {
                printf("HILL fam=%s N=%d bad=%d steps=%d\n", fam, N, best, steps);
                fflush(stdout);
            }
            if (best == 0) {
                consider_trunc(fam, A, N, d, k);
                return 0;
            }
        }
    }
    printf("HILL done fam=%s N=%d d=%d best_bad=%d steps=%d time=%.2f\n",
           fam, N, d, best, steps, now_sec() - t0);
    return best;
}

/* Untruncated weak-OR search at modest N */
static int search_untrunc(const char *fam, int N, int d, int k, double tlimit,
                          void (*sample)(Mat *, int, int), int barr) {
    Mat A[MAXN], G[MAXN];
    double t0 = now_sec();
    int trials = 0, best_fail_weight = 0;
    (void)best_fail_weight;
    while (now_sec() - t0 < tlimit) {
        sample(A, N, k);
        trials++;
        int origin, bad = 0;
        if (barr) {
            /* interpret sample as already A=G-I; rebuild G=A+I */
            for (int i = 0; i < N; i++) {
                mat_id(&G[i], A[i].k);
                for (int t = 0; t < A[i].k * A[i].k; t++) G[i].a[t] = m6(G[i].a[t] + A[i].a[t]);
            }
            origin = eval_trace_barr(G, N, 0);
            uint64_t lim = 1ULL << N;
            for (uint64_t x = 1; x < lim; x++) {
                if (eval_trace_barr(G, N, x) == origin) { bad = 1; break; }
            }
        } else {
            origin = A[0].k % 6;
            uint64_t lim = 1ULL << N;
            for (uint64_t x = 1; x < lim; x++) {
                if (eval_trace_ixA(A, N, x) == origin) { bad = 1; break; }
            }
        }
        if (!bad) {
            /* Degree of the Boolean function, not the sampled leak. */
            int d2 = 99, d3 = 99;
            if (N <= 12) {
                /* Möbius on the untruncated trace. */
                int n = 1 << N;
                int *v2 = (int *)malloc(sizeof(int) * n);
                int *v3 = (int *)malloc(sizeof(int) * n);
                int origin2 = barr ? eval_trace_barr(G, N, 0) : (A[0].k % 6);
                for (int x = 0; x < n; x++) {
                    int val = m6((barr ? eval_trace_barr(G, N, (uint64_t)x)
                                       : eval_trace_ixA(A, N, (uint64_t)x)) - origin2);
                    v2[x] = val & 1;
                    v3[x] = val % 3;
                }
                for (int i = 0; i < N; i++) {
                    for (int mask = 0; mask < n; mask++) if (mask & (1 << i)) {
                        v2[mask] ^= v2[mask ^ (1 << i)];
                        v3[mask] = (v3[mask] - v3[mask ^ (1 << i)] + 3) % 3;
                    }
                }
                d2 = d3 = 0;
                for (int mask = 1; mask < n; mask++) {
                    int w = __builtin_popcount((unsigned)mask);
                    if (v2[mask] && w > d2) d2 = w;
                    if (v3[mask] && w > d3) d3 = w;
                }
                free(v2); free(v3);
            } else {
                int ld = 0;
                if (high_degree_leak(barr ? G : A, N, d, &ld)) { d2 = ld; d3 = ld; }
                else { d2 = d; d3 = d; }
            }
            printf("UNTRUNC candidate fam=%s N=%d d=%d barr=%d deg2=%d deg3=%d trials=%d\n",
                   fam, N, d, barr, d2, d3, trials);
            if (d2 <= d && d3 <= d) {
                gbest.found = 1;
                gbest.N = N; gbest.d = d; gbest.k = k; gbest.form = barr ? 1 : 0;
                snprintf(gbest.family, sizeof(gbest.family), "%s", fam);
                for (int i = 0; i < N; i++) gbest.A[i] = barr ? G[i] : A[i];
                return 1;
            }
        }
    }
    printf("UNTRUNC fam=%s N=%d d=%d k=%d barr=%d trials=%d no_hit time=%.2f\n",
           fam, N, d, k, barr, trials, now_sec() - t0);
    return 0;
}

static void mode_obstruction(void) {
    printf("OBSTRUCTION ring-lift and nilpotent checks\n");
    /* 1. Boolean values mod 6 depend only on coefficients mod 6 */
    int mismatch = 0, trials = 2000;
    for (int t = 0; t < trials; t++) {
        int N = 6;
        int coeff6[64], coeff36[64];
        for (int m = 0; m < 64; m++) {
            coeff6[m] = rng_mod(6);
            coeff36[m] = coeff6[m] + 6 * rng_mod(6); /* lift to Z/36 */
        }
        for (int x = 0; x < 64; x++) {
            int v6 = 0, v36 = 0;
            for (int m = 0; m < 64; m++) {
                if ((x & m) == m) { v6 += coeff6[m]; v36 += coeff36[m]; }
            }
            if (m6(v6) != m6(v36)) mismatch++;
        }
    }
    printf("LIFT_MOD36_VALUE_MISMATCH %d\n", mismatch);

    /* 2. If deg mod 2 and deg mod 3 <= d then deg mod 6 <= d */
    int deg_fail = 0;
    for (int t = 0; t < 500; t++) {
        int N = 5, d = 2;
        int c[32];
        for (int m = 0; m < 32; m++) {
            int w = __builtin_popcount((unsigned)m);
            if (w > d) {
                /* divisible by 2 and 3 with some probability, else free */
                c[m] = (rng_mod(2) ? 0 : 6 * rng_mod(3));
            } else c[m] = rng_mod(6);
        }
        /* force high coeffs divisible by 6 */
        int d2 = 0, d3 = 0, d6 = 0;
        int v2[32], v3[32], v6[32];
        for (int x = 0; x < 32; x++) {
            int val = 0;
            for (int m = 0; m < 32; m++) if ((x & m) == m) val += c[m];
            v2[x] = val & 1; v3[x] = ((val % 3) + 3) % 3; v6[x] = m6(val);
        }
        for (int i = 0; i < N; i++)
            for (int mask = 0; mask < 32; mask++) if (mask & (1 << i)) {
                v2[mask] ^= v2[mask ^ (1 << i)];
                v3[mask] = (v3[mask] - v3[mask ^ (1 << i)] + 3) % 3;
                v6[mask] = m6(v6[mask] - v6[mask ^ (1 << i)]);
            }
        for (int mask = 1; mask < 32; mask++) {
            int w = __builtin_popcount((unsigned)mask);
            if (v2[mask] && w > d2) d2 = w;
            if (v3[mask] && w > d3) d3 = w;
            if (v6[mask] && w > d6) d6 = w;
        }
        if (d2 <= d && d3 <= d && d6 > d) deg_fail++;
        (void)d6;
    }
    printf("DEG_CRT_FAIL %d\n", deg_fail);

    /* 3. nilpotent => trace 0, already scanned 2x2 3x3; sample 4x4 */
    int nil = 0, niltr = 0;
    for (int t = 0; t < 200000; t++) {
        Mat A, P, U;
        mat_rand(&A, 4);
        P = A;
        int isnil = 0;
        for (int e = 1; e <= 10; e++) {
            int z = 1;
            for (int i = 0; i < 16; i++) if (P.a[i]) z = 0;
            if (z) { isnil = 1; break; }
            mat_mul(&U, &P, &A); P = U;
        }
        if (isnil) {
            nil++;
            if (mat_trace(&A)) niltr++;
        }
    }
    printf("NILPOTENT_4x4_SAMPLES nil=%d nonzero_trace=%d\n", nil, niltr);

    /* 4. S5 standard representation homomorphism spot check */
    int hom_fail = 0;
    Mat I4; mat_id(&I4, 4);
    if (!mat_eq(&S5std[0], &I4)) {
        /* identity may not be index 0; search */
        int found_id = 0;
        for (int i = 0; i < nS5; i++) if (mat_eq(&S5std[i], &I4)) found_id = 1;
        if (!found_id) hom_fail++;
    }
    for (int t = 0; t < 400; t++) {
        int i = rng_mod(nS5), j = rng_mod(nS5);
        Mat P;
        mat_mul(&P, &S5std[i], &S5std[j]);
        /* recover product permutation from 5-dim matrices */
        Mat P5;
        mat_mul(&P5, &S5[i], &S5[j]);
        int found = -1;
        for (int u = 0; u < nS5; u++) if (mat_eq(&S5[u], &P5)) { found = u; break; }
        if (found < 0 || !mat_eq(&P, &S5std[found])) hom_fail++;
    }
    printf("S5STD_HOM_FAIL %d\n", hom_fail);

    /* 5. Hensel: values of a lift modulo 6 equal original */
    printf("OBSTRUCTION_DONE\n");
}

static int symmetric_maxN(int d) {
    int best = 0;
    int q[8], F[8];
    /* enumerate coeff of e1..ed over F2 and F3 */
    int nq = 1, nF = 1;
    for (int i = 0; i < d; i++) { nq *= 2; nF *= 3; }
    for (int N = 1; N <= 80; N++) {
        int okN = 0;
        for (int iq = 0; iq < nq && !okN; iq++) {
            int t = iq;
            for (int k = 1; k <= d; k++) { q[k] = t & 1; t >>= 1; }
            for (int iF = 0; iF < nF && !okN; iF++) {
                t = iF;
                for (int k = 1; k <= d; k++) { F[k] = t % 3; t /= 3; }
                int good = 1;
                for (int w = 1; w <= N; w++) {
                    int qv = 0, fv = 0;
                    for (int k = 1; k <= d; k++) {
                        qv ^= q[k] & (binom_int(w, k) & 1);
                        fv += F[k] * (binom_int(w, k) % 3);
                    }
                    fv %= 3;
                    if (qv == 0 && fv == 0) { good = 0; break; }
                }
                if (good) okN = 1;
            }
        }
        if (okN) best = N;
        else break;
    }
    return best;
}

static void mode_special(double tlimit) {
    double t0 = now_sec();
    printf("SPECIAL Dickson/Chebyshev/cyclotomic/weighted\n");
    for (int d = 2; d <= 4; d++) {
        int bestD = 0, bestT = 0, bestC = 0, bestW = 0;
        int Nmax = (d == 2 ? 14 : d == 3 ? 16 : 16);
        for (int N = 1; N <= Nmax; N++) {
            int hitD = 0, hitT = 0, hitC = 0;
            for (int a = 0; a < 6; a++) {
                int goodD = 1, goodT = 1;
                int originD = m6(dickson(d, 0, a));
                int originT = m6(chebyshev_T(d, 0));
                for (int w = 1; w <= N; w++) {
                    if (m6(dickson(d, w, a)) == originD) goodD = 0;
                    if (m6(chebyshev_T(d, w)) == originT) goodT = 0;
                }
                if (goodD) hitD = 1;
                if (goodT) hitT = 1;
            }
            /* cyclotomic Phi_m at weight+shift */
            for (int m = 1; m <= 30; m++) {
                for (int sh = 0; sh < 6; sh++) {
                    int origin = m6((int)(cyclotomic_eval(m, sh) % 6));
                    int good = 1;
                    for (int w = 1; w <= N; w++) {
                        if (m6((int)(cyclotomic_eval(m, w + sh) % 6)) == origin) { good = 0; break; }
                    }
                    /* degree of Phi_m as polynomial in the weight is phi(m) roughly m; skip degree check here, record raw */
                    if (good) hitC = 1;
                }
            }
            if (hitD) bestD = N;
            if (hitT) bestT = N;
            if (hitC) bestC = N;
        }
        /* weighted linear Dickson: P = D_d(sum w_i x_i, a) */
        int bestWD = 0;
        while (now_sec() - t0 < tlimit * 0.3) {
            int N = bestWD + 1;
            if (N > Nmax) break;
            int w[MAXN];
            for (int i = 0; i < N; i++) w[i] = 1 + rng_mod(5);
            int a = rng_mod(6);
            int origin = m6(dickson(d, 0, a));
            int good = 1;
            uint64_t lim = 1ULL << N;
            if (N > 16) break;
            for (uint64_t x = 1; x < lim && good; x++) {
                int s = 0;
                for (int i = 0; i < N; i++) if ((x >> i) & 1ULL) s += w[i];
                if (m6(dickson(d, s, a)) == origin) good = 0;
            }
            if (good) bestWD = N;
            else if (N > bestWD + 3) break;
            if (now_sec() - t0 > tlimit) break;
        }
        printf("SPECIAL d=%d dickson_sym_maxN=%d cheby_sym_maxN=%d cyclo_raw_maxN=%d weighted_dickson_maxN=%d\n",
               d, bestD, bestT, bestC, bestWD);
        (void)bestW;
    }
}

static void mode_sym(void) {
    for (int d = 1; d <= 6; d++) {
        int N = symmetric_maxN(d);
        printf("SYM d=%d maxN=%d\n", d, N);
    }
}

int main(int argc, char **argv) {
    const char *mode = argc > 1 ? argv[1] : "all";
    double cap = 170.0;
    if (argc > 2) cap = atof(argv[2]);
    rng_state ^= (uint64_t)time(NULL);
    gen_s5();
    gen_sl2();
    printf("GROUPS S5=%d A5=%d SL2=%d\n", nS5, nA5, nSL2);
    memset(&gbest, 0, sizeof(gbest));

    if (!strcmp(mode, "obstruction") || !strcmp(mode, "all")) mode_obstruction();
    if (!strcmp(mode, "sym") || !strcmp(mode, "all")) mode_sym();
    if (!strcmp(mode, "special") || !strcmp(mode, "all")) mode_special(cap > 40 ? 40 : cap);

    if (!strcmp(mode, "matrix") || !strcmp(mode, "all")) {
        double slice = cap / 24.0;
        if (slice < 3) slice = 3;
        if (slice > 6) slice = 6;
        for (int d = 2; d <= 4; d++) {
            int Nmax = (d == 2 ? 14 : 16);
            maxN_trunc_family("rand", d, 3, Nmax, slice, sample_rand);
            maxN_trunc_family("rank1", d, 3, Nmax, slice, sample_rank1);
            maxN_trunc_family("diag_nil", d, 4, Nmax, slice, sample_diag_plus_nil);
            maxN_trunc_family("s5_perm", d, 5, Nmax, slice, sample_s5_perm);
            maxN_trunc_family("s5_std", d, 4, Nmax, slice, sample_s5_std);
            maxN_trunc_family("a5", d, 5, Nmax, slice, sample_a5);
            maxN_trunc_family("sl2", d, 2, Nmax, slice, sample_sl2);
            maxN_trunc_family("s5_alg", d, 5, Nmax, slice, sample_s5_algebra);
        }
    }

    if (!strcmp(mode, "target") || !strcmp(mode, "all")) {
        /* try to beat records with hill climb on truncated traces */
        hill_trunc("rand", 11, 2, 3, 10, sample_rand);
        hill_trunc("rank1", 11, 2, 4, 10, sample_rank1);
        hill_trunc("diag_nil", 11, 2, 4, 8, sample_diag_plus_nil);
        hill_trunc("s5_perm", 11, 2, 5, 8, sample_s5_perm);
        /* target sizes: low-weight filter, then full check of survivors */
        {
            struct { const char *fam; int N, d, k; void (*sample)(Mat *, int, int); } tg[] = {
                {"s5_perm", 28, 3, 5, sample_s5_perm},
                {"s5_alg", 28, 3, 5, sample_s5_algebra},
                {"s5_std", 28, 3, 4, sample_s5_std},
                {"sl2", 28, 3, 2, sample_sl2},
                {"diag_nil", 28, 3, 4, sample_diag_plus_nil},
                {"rank1", 28, 3, 4, sample_rank1},
                {"s5_perm", 37, 4, 5, sample_s5_perm},
                {"s5_std", 37, 4, 4, sample_s5_std},
                {"a5", 37, 4, 5, sample_a5},
                {"s5_alg", 37, 4, 5, sample_s5_algebra},
                {"rank1", 14, 2, 4, sample_rank1},
                {"rand", 14, 2, 3, sample_rand},
            };
            for (unsigned ti = 0; ti < sizeof(tg) / sizeof(tg[0]); ti++) {
                double t0 = now_sec();
                int trials = 0, surv = 0, best_low = 1;
                Mat A[MAXN];
                Trunc T;
                while (now_sec() - t0 < 8.0) {
                    tg[ti].sample(A, tg[ti].N, tg[ti].k);
                    trials++;
                    if (!build_trunc(&T, A, tg[ti].N, tg[ti].d)) continue;
                    if (!low_weight_bad_trunc(&T, tg[ti].N, 3)) {
                        surv++;
                        if (tg[ti].N <= 28) {
                            int bad = count_bad_zeta(&T, tg[ti].N);
                            printf("TARGET survivor fam=%s N=%d bad=%d\n", tg[ti].fam, tg[ti].N, bad);
                            if (bad == 0) {
                                consider_trunc(tg[ti].fam, A, tg[ti].N, tg[ti].d, tg[ti].k);
                                printf("TARGET HIT fam=%s N=%d d=%d\n", tg[ti].fam, tg[ti].N, tg[ti].d);
                            }
                        } else {
                            /* N=37: sample high-weight points; a capture still needs a later full check */
                            int sample_bad = 0;
                            for (int s = 0; s < 20000; s++) {
                                uint64_t x = rng_u64() & ((1ULL << 37) - 1ULL);
                                if (x && eval_trunc(&T, x) == 0) { sample_bad = 1; break; }
                            }
                            if (!sample_bad) {
                                printf("TARGET sample-clean fam=%s N=%d (not a capture without full check)\n",
                                       tg[ti].fam, tg[ti].N);
                            }
                        }
                    }
                    (void)best_low;
                }
                printf("TARGET fam=%s N=%d d=%d trials=%d lowweight_survivors=%d time=%.2f\n",
                       tg[ti].fam, tg[ti].N, tg[ti].d, trials, surv, now_sec() - t0);
                fflush(stdout);
            }
        }
        /* untruncated small N */
        search_untrunc("rand", 8, 2, 3, 6, sample_rand, 0);
        search_untrunc("s5_barr", 8, 3, 5, 6, sample_s5_perm, 1);
        search_untrunc("sl2_barr", 8, 3, 2, 6, sample_sl2, 1);
    }

    if (!strcmp(mode, "barr") || !strcmp(mode, "all")) {
        printf("BARRINGTON untruncated traces with exact degree\n");
        for (int d = 2; d <= 4; d++) {
            int best = 0;
            for (int N = 1; N <= 12; N++) {
                int hit = 0;
                hit |= search_untrunc("s5_barr", N, d, 5, 2.0, sample_s5_perm, 1);
                hit |= search_untrunc("a5_barr", N, d, 5, 1.5, sample_a5, 1);
                hit |= search_untrunc("sl2_barr", N, d, 2, 1.5, sample_sl2, 1);
                hit |= search_untrunc("s5_std_barr", N, d, 4, 1.5, sample_s5_std, 1);
                if (hit) best = N;
                else if (N > best + 1) break;
            }
            printf("BARR d=%d maxN=%d\n", d, best);
        }
    }

    if (!strcmp(mode, "scale") || !strcmp(mode, "all")) {
        printf("SCALE truncated random matrices, d=3, varying k\n");
        for (int k = 2; k <= 5; k++) {
            maxN_trunc_family("rand_scale", 3, k, 16, 8, sample_rand);
        }
    }

    dump_best("best_candidate.json");
    printf("BEST found=%d family=%s N=%d d=%d form=%d\n",
           gbest.found, gbest.family, gbest.N, gbest.d, gbest.form);
    printf("ENGINE_DONE\n");
    return 0;
}
