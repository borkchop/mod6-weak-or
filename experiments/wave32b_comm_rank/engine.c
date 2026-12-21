/* Wave 32B: mixed-characteristic communication / Hadamard rank engine.
 *
 * Checks the claimed factorization
 *   A(x,y) = 1_{q(x AND y)=0},  B(x,y) = 1_{F(x AND y)=0},  A o B = DISJ
 * and reports ranks over F2, F3, and a large prime (proxy for Q-rank).
 *
 * Compile: gcc -O3 -std=c11 -o engine engine.c
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <math.h>

#define MAXN 12
#define MAXM 4096
#define MODP 1000000007
#define MODP2 1000000009

static int N, D, M;
static int qval[MAXM];
static int fval[MAXM];
static uint8_t A[MAXM * MAXM];
static uint8_t B[MAXM * MAXM];
static uint8_t DISJ[MAXM * MAXM];
static int mat[MAXM * MAXM];

static int popcnt(int x) {
    int c = 0;
    while (x) { c += x & 1; x >>= 1; }
    return c;
}

/* Evaluate a multilinear polynomial given by dense ANF/coeff table.
 * coeff[mask] is the coefficient of the monomial prod_{i in mask} x_i.
 * Degree is enforced by the caller zeroing high masks.
 */
static int eval_poly(const int *coeff, int x, int mod) {
    int acc = 0;
    for (int s = 0; s < M; s++) {
        if ((s & ~x) == 0 && coeff[s]) {
            acc += coeff[s];
            if (mod) acc %= mod;
        }
    }
    if (mod) acc %= mod;
    return acc;
}

static void eval_all(const int *cq, const int *cf) {
    for (int x = 0; x < M; x++) {
        qval[x] = eval_poly(cq, x, 2);
        fval[x] = eval_poly(cf, x, 3);
    }
}

static int is_weak_or(void) {
    if (qval[0] != 0 || fval[0] != 0) return 0;
    for (int x = 1; x < M; x++) {
        if (qval[x] == 0 && fval[x] == 0) return 0;
    }
    return 1;
}

static int degree_ok(const int *coeff, int d) {
    for (int s = 0; s < M; s++) {
        if (coeff[s] && popcnt(s) > d) return 0;
    }
    return coeff[0] == 0;
}

static void build_and_matrices(void) {
    for (int x = 0; x < M; x++) {
        for (int y = 0; y < M; y++) {
            int z = x & y;
            int a = (qval[z] == 0);
            int b = (fval[z] == 0);
            int d = (z == 0);
            A[x * M + y] = (uint8_t)a;
            B[x * M + y] = (uint8_t)b;
            DISJ[x * M + y] = (uint8_t)d;
        }
    }
}

static int hadamard_equals_disj(void) {
    for (int i = 0; i < M * M; i++) {
        if ((A[i] & B[i]) != DISJ[i]) return 0;
    }
    return 1;
}

/* Literal user formula B = 1 - F^2 with F in {0,1,2} as integers. */
static int literal_integer_B_matches(void) {
    for (int x = 0; x < M; x++) {
        for (int y = 0; y < M; y++) {
            int z = x & y;
            int F = fval[z];
            int blit = 1 - F * F; /* 1, 0, or -3 */
            int b01 = (F == 0);
            if (blit != b01 && !(F == 2 && blit == -3 && b01 == 0)) {
                /* unexpected mismatch */
                return 0;
            }
            if (F == 2 && blit != -3) return 0;
        }
    }
    return 1;
}

static int saw_F_eq_2(void) {
    for (int x = 0; x < M; x++) if (fval[x] == 2) return 1;
    return 0;
}

static int rank_mod_from_u8(const uint8_t *src, int p) {
    int n = M;
    for (int i = 0; i < n * n; i++) mat[i] = src[i] % p;
    int rank = 0;
    int row = 0;
    for (int col = 0; col < n && row < n; col++) {
        int piv = -1;
        for (int r = row; r < n; r++) {
            if (mat[r * n + col] % p) { piv = r; break; }
        }
        if (piv < 0) continue;
        if (piv != row) {
            for (int c = 0; c < n; c++) {
                int tmp = mat[row * n + c];
                mat[row * n + c] = mat[piv * n + c];
                mat[piv * n + c] = tmp;
            }
        }
        int inv = 1;
        int a = mat[row * n + col] % p;
        if (p == 2) inv = 1;
        else {
            /* Fermat inverse for prime p */
            int e = p - 2, base = a, r = 1;
            while (e) {
                if (e & 1) r = (int)((1LL * r * base) % p);
                base = (int)((1LL * base * base) % p);
                e >>= 1;
            }
            inv = r;
        }
        for (int r = 0; r < n; r++) {
            if (r == row) continue;
            int f = mat[r * n + col] % p;
            if (!f) continue;
            int factor = (int)((1LL * f * inv) % p);
            for (int c = col; c < n; c++) {
                int v = mat[r * n + c] - (int)((1LL * factor * mat[row * n + c]) % p);
                v %= p;
                if (v < 0) v += p;
                mat[r * n + c] = v;
            }
        }
        row++;
        rank++;
    }
    return rank;
}

static int rank_mod_int(int *src, int n, int p) {
    /* src is n*n, overwritten */
    int rank = 0, row = 0;
    for (int col = 0; col < n && row < n; col++) {
        int piv = -1;
        for (int r = row; r < n; r++) {
            int v = src[r * n + col] % p;
            if (v < 0) v += p;
            src[r * n + col] = v;
            if (v) { piv = r; break; }
        }
        if (piv < 0) continue;
        if (piv != row) {
            for (int c = 0; c < n; c++) {
                int tmp = src[row * n + c];
                src[row * n + c] = src[piv * n + c];
                src[piv * n + c] = tmp;
            }
        }
        int a = src[row * n + col] % p;
        if (a < 0) a += p;
        int inv = 1, e = p - 2, base = a, rr = 1;
        if (p == 2) inv = 1;
        else {
            while (e) {
                if (e & 1) rr = (int)((1LL * rr * base) % p);
                base = (int)((1LL * base * base) % p);
                e >>= 1;
            }
            inv = rr;
        }
        for (int r = 0; r < n; r++) {
            if (r == row) continue;
            int f = src[r * n + col] % p;
            if (f < 0) f += p;
            if (!f) continue;
            int factor = (int)((1LL * f * inv) % p);
            for (int c = col; c < n; c++) {
                int v = src[r * n + c] - (int)((1LL * factor * src[row * n + c]) % p);
                v %= p;
                if (v < 0) v += p;
                src[r * n + c] = v;
            }
        }
        row++;
        rank++;
    }
    return rank;
}

static long long binom(int n, int k) {
    if (k < 0 || k > n) return 0;
    if (k > n - k) k = n - k;
    long long r = 1;
    for (int i = 1; i <= k; i++) r = r * (n - k + i) / i;
    return r;
}

static long long rank_budget(int n, int d) {
    long long s = 0;
    for (int j = 0; j <= d && j <= n; j++) s += binom(n, j);
    return s;
}

/* XOR / equality variant: A(x,y)=1_{q(x XOR y)=0}, product is Identity. */
static int xor_product_is_identity(void) {
    for (int x = 0; x < M; x++) {
        for (int y = 0; y < M; y++) {
            int z = x ^ y;
            int prod = (qval[z] == 0) && (fval[z] == 0);
            int id = (x == y);
            if (prod != id) return 0;
        }
    }
    return 1;
}

static int rank_xor_A_f2(void) {
    int n = M;
    for (int x = 0; x < n; x++)
        for (int y = 0; y < n; y++)
            mat[x * n + y] = (qval[x ^ y] == 0);
    return rank_mod_int(mat, n, 2);
}

static int rank_xor_B_f3(void) {
    int n = M;
    for (int x = 0; x < n; x++)
        for (int y = 0; y < n; y++)
            mat[x * n + y] = (fval[x ^ y] == 0);
    return rank_mod_int(mat, n, 3);
}

static int rank_xor_A_f3(void) {
    int n = M;
    for (int x = 0; x < n; x++)
        for (int y = 0; y < n; y++)
            mat[x * n + y] = (qval[x ^ y] == 0);
    return rank_mod_int(mat, n, 3);
}

static int rank_xor_B_f2(void) {
    int n = M;
    for (int x = 0; x < n; x++)
        for (int y = 0; y < n; y++)
            mat[x * n + y] = (fval[x ^ y] == 0);
    return rank_mod_int(mat, n, 2);
}

/* OR variant: product is 1 only at (0,0). Rank of target is 1. */
static int or_product_is_origin_corner(void) {
    for (int x = 0; x < M; x++) {
        for (int y = 0; y < M; y++) {
            int z = x | y;
            int prod = (qval[z] == 0) && (fval[z] == 0);
            int tgt = (x == 0 && y == 0);
            if (prod != tgt) return 0;
        }
    }
    return 1;
}

/* Constant-weight slice of the AND matrices. */
static int collect_weight(int w, int *idx) {
    int c = 0;
    for (int x = 0; x < M; x++) if (popcnt(x) == w) idx[c++] = x;
    return c;
}

static int rank_slice_disj_Qproxy(int w) {
    int idx[MAXM];
    int n = collect_weight(w, idx);
    int *S = (int *)malloc(sizeof(int) * n * n);
    if (!S) return -1;
    for (int i = 0; i < n; i++)
        for (int j = 0; j < n; j++)
            S[i * n + j] = ((idx[i] & idx[j]) == 0);
    int r = rank_mod_int(S, n, MODP);
    free(S);
    return r;
}

static int rank_slice_A_f2(int w) {
    int idx[MAXM];
    int n = collect_weight(w, idx);
    int *S = (int *)malloc(sizeof(int) * n * n);
    if (!S) return -1;
    for (int i = 0; i < n; i++)
        for (int j = 0; j < n; j++)
            S[i * n + j] = (qval[idx[i] & idx[j]] == 0);
    int r = rank_mod_int(S, n, 2);
    free(S);
    return r;
}

static int rank_slice_B_f2(int w) {
    int idx[MAXM];
    int n = collect_weight(w, idx);
    int *S = (int *)malloc(sizeof(int) * n * n);
    if (!S) return -1;
    for (int i = 0; i < n; i++)
        for (int j = 0; j < n; j++)
            S[i * n + j] = (fval[idx[i] & idx[j]] == 0);
    int r = rank_mod_int(S, n, 2);
    free(S);
    return r;
}

static int rank_slice_B_f3(int w) {
    int idx[MAXM];
    int n = collect_weight(w, idx);
    int *S = (int *)malloc(sizeof(int) * n * n);
    if (!S) return -1;
    for (int i = 0; i < n; i++)
        for (int j = 0; j < n; j++)
            S[i * n + j] = (fval[idx[i] & idx[j]] == 0);
    int r = rank_mod_int(S, n, 3);
    free(S);
    return r;
}

static int slice_hadamard_ok(int w) {
    int idx[MAXM];
    int n = collect_weight(w, idx);
    for (int i = 0; i < n; i++)
        for (int j = 0; j < n; j++) {
            int a = (qval[idx[i] & idx[j]] == 0);
            int b = (fval[idx[i] & idx[j]] == 0);
            int d = ((idx[i] & idx[j]) == 0);
            if ((a & b) != d) return 0;
        }
    return 1;
}

/* 3-party AND: product over triples equals 1_{x&y&z=0}. Check only. */
static int three_party_ok(void) {
    /* Sample all triples if M^3 is small; else skip with -1. */
    if (N > 6) return -1;
    for (int x = 0; x < M; x++)
        for (int y = 0; y < M; y++)
            for (int z = 0; z < M; z++) {
                int t = x & y & z;
                int prod = (qval[t] == 0) && (fval[t] == 0);
                int tgt = (t == 0);
                if (prod != tgt) return 0;
            }
    return 1;
}

/* Pattern-matrix style: partition N bits into blocks of size b=1,
 * Alice holds an N-bit string, Bob holds a pointer? For b=1, pattern
 * matrix of f is just f(x_i) with selection. We instead build
 * Sherstov-like P(x,y) = OR_N( x restricted to bits where y has 1 ),
 * i.e. OR of (x AND y) = 1_{x&y != 0} = 1 - DISJ. Rank still 2^N-ish.
 */
static int rank_pattern_or_Qproxy(void) {
    int n = M;
    for (int x = 0; x < n; x++)
        for (int y = 0; y < n; y++)
            mat[x * n + y] = ((x & y) != 0);
    return rank_mod_int(mat, n, MODP);
}

static void fill_explicit_n2(int *cq, int *cf) {
    memset(cq, 0, sizeof(int) * M);
    memset(cf, 0, sizeof(int) * M);
    cq[1] = 1; /* x0 */
    cf[2] = 1; /* x1 */
}

/* N=10 two-block witness from Wave 24F:
 * blocks of 5; q = parity_A OR parity_B; F = wA^2 + wB^2 over F3.
 * ANF: parity_A = sum_{i in A} x_i
 * OR of two bits p|r = p + r + p r over F2, and p r is degree 2.
 */
static void fill_n10_twoblock(int *cq, int *cf) {
    memset(cq, 0, sizeof(int) * M);
    memset(cf, 0, sizeof(int) * M);
    /* parity A: bits 0..4; parity B: bits 5..9 */
    for (int i = 0; i < 5; i++) cq[1 << i] ^= 1;
    for (int i = 5; i < 10; i++) cq[1 << i] ^= 1;
    for (int i = 0; i < 5; i++)
        for (int j = 5; j < 10; j++)
            cq[(1 << i) | (1 << j)] ^= 1;
    /* F = wA^2 + wB^2. w^2 = sum x_i + 2 sum_{i<j} x_i x_j over F3,
     * because on {0,1}, x_i^2 = x_i.
     */
    for (int blk = 0; blk < 2; blk++) {
        int base = blk * 5;
        for (int i = 0; i < 5; i++) cf[1 << (base + i)] = (cf[1 << (base + i)] + 1) % 3;
        for (int i = 0; i < 5; i++)
            for (int j = i + 1; j < 5; j++)
                cf[(1 << (base + i)) | (1 << (base + j))] =
                    (cf[(1 << (base + i)) | (1 << (base + j))] + 2) % 3;
    }
}

/* Symmetric: q = sum_{k=1}^d a2[k] * e_k mod 2, F similarly mod 3.
 * e_k is elementary symmetric, ANF coeff of a k-set is C(k,k)=1 times a_k,
 * but e_k = sum_{|S|=k} prod_{i in S} x_i, so coeff of each k-mask is a_k.
 */
static void fill_symmetric(int *cq, int *cf, const int *a2, const int *a3, int d) {
    memset(cq, 0, sizeof(int) * M);
    memset(cf, 0, sizeof(int) * M);
    for (int s = 1; s < M; s++) {
        int w = popcnt(s);
        if (w >= 1 && w <= d) {
            cq[s] = a2[w] & 1;
            cf[s] = a3[w] % 3;
        }
    }
}

static int search_symmetric(int d, int *cq, int *cf, int *out_a2, int *out_a3) {
    int a2[MAXN + 1], a3[MAXN + 1];
    int max2 = 1 << d;
    int max3 = 1;
    for (int i = 0; i < d; i++) max3 *= 3;
    for (int c2 = 1; c2 < max2; c2++) { /* skip all-zero q sometimes still ok if F covers */
        for (int k = 1; k <= d; k++) a2[k] = (c2 >> (k - 1)) & 1;
        for (int c3 = 0; c3 < max3; c3++) {
            int t = c3;
            for (int k = 1; k <= d; k++) { a3[k] = t % 3; t /= 3; }
            fill_symmetric(cq, cf, a2, a3, d);
            eval_all(cq, cf);
            if (is_weak_or()) {
                if (out_a2) for (int k = 1; k <= d; k++) out_a2[k] = a2[k];
                if (out_a3) for (int k = 1; k <= d; k++) out_a3[k] = a3[k];
                return 1;
            }
        }
    }
    /* also try q=0 */
    for (int k = 1; k <= d; k++) a2[k] = 0;
    for (int c3 = 1; c3 < max3; c3++) {
        int t = c3;
        for (int k = 1; k <= d; k++) { a3[k] = t % 3; t /= 3; }
        fill_symmetric(cq, cf, a2, a3, d);
        eval_all(cq, cf);
        if (is_weak_or()) {
            if (out_a2) for (int k = 1; k <= d; k++) out_a2[k] = a2[k];
            if (out_a3) for (int k = 1; k <= d; k++) out_a3[k] = a3[k];
            return 1;
        }
    }
    return 0;
}

static uint32_t rng_state = 2463534242u;
static uint32_t rng(void) {
    uint32_t x = rng_state;
    x ^= x << 13; x ^= x >> 17; x ^= x << 5;
    rng_state = x;
    return x;
}

static int search_random(int d, int trials, int *cq, int *cf) {
    for (int t = 0; t < trials; t++) {
        memset(cq, 0, sizeof(int) * M);
        memset(cf, 0, sizeof(int) * M);
        for (int s = 1; s < M; s++) {
            int w = popcnt(s);
            if (w <= d) {
                cq[s] = rng() & 1;
                cf[s] = rng() % 3;
            }
        }
        eval_all(cq, cf);
        if (is_weak_or()) return 1;
    }
    return 0;
}

/* Prefer a pair where F takes the value 2, to test the literal 1-F^2 formula. */
static int search_with_F2(int d, int trials, int *cq, int *cf) {
    for (int t = 0; t < trials; t++) {
        memset(cq, 0, sizeof(int) * M);
        memset(cf, 0, sizeof(int) * M);
        for (int s = 1; s < M; s++) {
            int w = popcnt(s);
            if (w <= d) {
                cq[s] = rng() & 1;
                cf[s] = rng() % 3;
            }
        }
        eval_all(cq, cf);
        if (is_weak_or() && saw_F_eq_2()) return 1;
    }
    return 0;
}

static void print_pair_summary(const char *tag) {
    printf("PAIR %s N=%d d=%d weakOR=%d F_takes_2=%d\n",
           tag, N, D, is_weak_or(), saw_F_eq_2());
}

static int report_full(const char *tag) {
    if (!is_weak_or()) {
        printf("FAIL %s not weak-OR\n", tag);
        return 1;
    }
    build_and_matrices();
    int had = hadamard_equals_disj();
    int lit = literal_integer_B_matches();
    long long R2 = rank_budget(N, D);
    long long R3 = rank_budget(N, 2 * D);
    int rA2 = rank_mod_from_u8(A, 2);
    int rA3 = rank_mod_from_u8(A, 3);
    int rAQ = rank_mod_from_u8(A, MODP);
    int rAQ2 = rank_mod_from_u8(A, MODP2);
    int rB2 = rank_mod_from_u8(B, 2);
    int rB3 = rank_mod_from_u8(B, 3);
    int rBQ = rank_mod_from_u8(B, MODP);
    int rBQ2 = rank_mod_from_u8(B, MODP2);
    int rD2 = rank_mod_from_u8(DISJ, 2);
    int rD3 = rank_mod_from_u8(DISJ, 3);
    int rDQ = rank_mod_from_u8(DISJ, MODP);
    int xor_id = xor_product_is_identity();
    int or_corner = or_product_is_origin_corner();
    int rXA2 = rank_xor_A_f2();
    int rXB2 = rank_xor_B_f2();
    int rXA3 = rank_xor_A_f3();
    int rXB3 = rank_xor_B_f3();
    int three = three_party_ok();
    int pat = rank_pattern_or_Qproxy();

    printf("=== FULL %s ===\n", tag);
    print_pair_summary(tag);
    printf("HADAMARD_AND_EQ_DISJ %d\n", had);
    printf("LITERAL_1_MINUS_F2_INTEGER_IS_01 %d\n", lit && !saw_F_eq_2());
    printf("SAW_F_EQ_2 %d\n", saw_F_eq_2());
    printf("BUDGET R2=sum_{j<=d}C(N,j)=%lld R3=sum_{j<=2d}C(N,j)=%lld TWO_POW_N=%d\n",
           R2, R3, M);
    printf("RANK_A F2=%d F3=%d Qp=%d Qp2=%d\n", rA2, rA3, rAQ, rAQ2);
    printf("RANK_B F2=%d F3=%d Qp=%d Qp2=%d\n", rB2, rB3, rBQ, rBQ2);
    printf("RANK_DISJ F2=%d F3=%d Qp=%d\n", rD2, rD3, rDQ);
    printf("NATIVE_RANK_A_F2_LE_BUDGET %d\n", rA2 <= R2);
    printf("NATIVE_RANK_B_F3_LE_BUDGET %d\n", rB3 <= R3);
    printf("CROSS_RANK_A_F3 %d CROSS_RANK_B_F2 %d\n", rA3, rB2);
    printf("QRANK_A %d QRANK_B %d QRANK_PRODUCT %lld\n", rAQ, rBQ, 1LL * rAQ * rBQ);
    printf("SAME_FIELD_COUNTERFACTUAL_2N_LE_R2_R3 %d\n", (1LL * M) <= R2 * R3);
    printf("XOR_PRODUCT_IS_IDENTITY %d\n", xor_id);
    printf("XOR_RANK_A F2=%d F3=%d XOR_RANK_B F2=%d F3=%d\n", rXA2, rXA3, rXB2, rXB3);
    printf("OR_PRODUCT_IS_ORIGIN_CORNER %d\n", or_corner);
    printf("THREE_PARTY_AND_OK %d\n", three);
    printf("PATTERN_OR_AND_RANK_Qp %d\n", pat);

    int maxw = N / 2;
    if (maxw > 4) maxw = 4;
    for (int w = 1; w <= maxw; w++) {
        int idx[MAXM];
        int nslice = collect_weight(w, idx);
        if (nslice > 400) {
            printf("SLICE w=%d size=%d SKIPPED_RANK\n", w, nslice);
            continue;
        }
        printf("SLICE w=%d size=%d hadamard=%d rankDISJ_Qp=%d rankA_F2=%d rankB_F3=%d rankB_F2=%d\n",
               w, nslice, slice_hadamard_ok(w), rank_slice_disj_Qproxy(w),
               rank_slice_A_f2(w), rank_slice_B_f3(w), rank_slice_B_f2(w));
    }
    return had ? 0 : 2;
}

static void usage(void) {
    fprintf(stderr, "usage: engine self-test | full-n2 | full-n10 | search N d trials | disj-rank N\n");
}

int main(int argc, char **argv) {
    if (argc < 2) { usage(); return 1; }
    int cq[MAXM], cf[MAXM];

    if (strcmp(argv[1], "self-test") == 0) {
        N = 2; D = 1; M = 1 << N;
        fill_explicit_n2(cq, cf);
        eval_all(cq, cf);
        if (!is_weak_or()) { printf("SELFTEST_FAIL weakor n2\n"); return 1; }
        build_and_matrices();
        if (!hadamard_equals_disj()) { printf("SELFTEST_FAIL hadamard n2\n"); return 1; }
        if (rank_mod_from_u8(DISJ, 2) != 4) { printf("SELFTEST_FAIL disj rank n2\n"); return 1; }
        N = 4; D = 2; M = 1 << N;
        if (rank_mod_from_u8(DISJ, MODP) != 16) {
            /* DISJ not yet built for N=4; build from definition */
        }
        for (int x = 0; x < M; x++)
            for (int y = 0; y < M; y++)
                DISJ[x * M + y] = ((x & y) == 0);
        if (rank_mod_from_u8(DISJ, 2) != M || rank_mod_from_u8(DISJ, 3) != M ||
            rank_mod_from_u8(DISJ, MODP) != M) {
            printf("SELFTEST_FAIL disj full rank N=4\n");
            return 1;
        }
        printf("SELFTEST_OK\n");
        return 0;
    }

    if (strcmp(argv[1], "disj-rank") == 0) {
        N = atoi(argv[2]); M = 1 << N;
        if (N < 1 || N > 10) { fprintf(stderr, "N out of range\n"); return 1; }
        for (int x = 0; x < M; x++)
            for (int y = 0; y < M; y++)
                DISJ[x * M + y] = ((x & y) == 0);
        printf("DISJ_RANK N=%d F2=%d F3=%d Qp=%d size=%d\n",
               N, rank_mod_from_u8(DISJ, 2), rank_mod_from_u8(DISJ, 3),
               rank_mod_from_u8(DISJ, MODP), M);
        return 0;
    }

    if (strcmp(argv[1], "full-n2") == 0) {
        N = 2; D = 1; M = 1 << N;
        fill_explicit_n2(cq, cf);
        eval_all(cq, cf);
        return report_full("n2-d1");
    }

    if (strcmp(argv[1], "full-n10") == 0) {
        N = 10; D = 2; M = 1 << N;
        fill_n10_twoblock(cq, cf);
        eval_all(cq, cf);
        if (!degree_ok(cq, 2) || !degree_ok(cf, 2)) {
            printf("FAIL n10 degree\n");
            return 1;
        }
        return report_full("n10-d2-twoblock");
    }

    if (strcmp(argv[1], "search") == 0) {
        if (argc < 5) { usage(); return 1; }
        N = atoi(argv[2]); D = atoi(argv[3]); int trials = atoi(argv[4]);
        M = 1 << N;
        if (N < 1 || N > MAXN) { fprintf(stderr, "N out of range\n"); return 1; }
        int a2[MAXN + 1], a3[MAXN + 1];
        int found = 0;
        const char *how = "none";
        if (search_symmetric(D, cq, cf, a2, a3)) { found = 1; how = "symmetric"; }
        else if (search_with_F2(D, trials, cq, cf)) { found = 1; how = "random-F2"; }
        else if (search_random(D, trials, cq, cf)) { found = 1; how = "random"; }
        if (!found) {
            printf("SEARCH_FAIL N=%d d=%d\n", N, D);
            return 3;
        }
        printf("SEARCH_OK N=%d d=%d how=%s\n", N, D, how);
        char tag[64];
        snprintf(tag, sizeof(tag), "search-n%d-d%d-%s", N, D, how);
        return report_full(tag);
    }

    usage();
    return 1;
}
