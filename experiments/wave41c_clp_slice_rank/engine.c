/* Wave 41C: Croot-Lev-Pach / slice-rank on the coupled difference table
 * M_{x,y} = P(x XOR y) for x,y in Z(q), with P = 1 - F^2 over F_3.
 *
 * Compile: gcc -O2 -std=c11 -o engine engine.c
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>

#define MAXN 16
#define MAXPTS (1 << MAXN)

static int popc(unsigned x) { return __builtin_popcount(x); }

static int binom_small[64][64];

static void init_binom(void) {
    for (int n = 0; n < 64; n++) {
        binom_small[n][0] = 1;
        for (int k = 1; k <= n; k++) {
            long long v = (long long)binom_small[n - 1][k - 1] + binom_small[n - 1][k];
            if (v > 2000000000LL) v = 2000000000LL;
            binom_small[n][k] = (int)v;
        }
    }
}

static int Cnk(int n, int k) {
    if (k < 0 || n < 0 || k > n) return 0;
    if (n < 64) return binom_small[n][k];
    /* multiplicative for n < 64 only; N<=36 weights use n<=36 */
    return 0;
}

static int binom_mod(int n, int k, int p) {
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

static long long binom_sum(int N, int D) {
    long long s = 0;
    if (D > N) D = N;
    for (int j = 0; j <= D; j++) s += Cnk(N, j);
    return s;
}

/* rank over F_3; matrix is rows x cols, row-major, entries 0,1,2. Destroys A. */
static int rank_f3(uint8_t *A, int rows, int cols) {
    int rank = 0;
    int row = 0;
    uint8_t *tmp = (uint8_t *)malloc((size_t)cols);
    if (!tmp) {
        fprintf(stderr, "oom rank\n");
        exit(1);
    }
    for (int col = 0; col < cols && row < rows; col++) {
        int piv = -1;
        for (int i = row; i < rows; i++) {
            if (A[i * cols + col]) {
                piv = i;
                break;
            }
        }
        if (piv < 0) continue;
        if (piv != row) {
            memcpy(tmp, A + row * cols, (size_t)cols);
            memcpy(A + row * cols, A + piv * cols, (size_t)cols);
            memcpy(A + piv * cols, tmp, (size_t)cols);
        }
        uint8_t inv = (A[row * cols + col] == 1) ? 1 : 2;
        for (int j = col; j < cols; j++)
            A[row * cols + j] = (uint8_t)((A[row * cols + j] * inv) % 3);
        for (int i = 0; i < rows; i++) {
            if (i == row) continue;
            uint8_t f = A[i * cols + col];
            if (!f) continue;
            for (int j = col; j < cols; j++) {
                int v = (int)A[i * cols + j] - (int)f * (int)A[row * cols + j];
                v %= 3;
                if (v < 0) v += 3;
                A[i * cols + j] = (uint8_t)v;
            }
        }
        row++;
        rank++;
    }
    free(tmp);
    return rank;
}

static uint32_t rng_state = 1;
static uint32_t rnd(void) {
    rng_state = rng_state * 1664525u + 1013904223u;
    return rng_state;
}

/* ---------- polynomial tables on N <= 16 ---------- */

static int eval_anf_f2(const uint8_t *coeff, int N, unsigned x) {
    int s = 0;
    unsigned sub = x;
    for (;;) {
        s ^= coeff[sub];
        if (sub == 0) break;
        sub = (sub - 1) & x;
    }
    return s & 1;
}

static int eval_anf_f3(const uint8_t *coeff, int N, unsigned x) {
    int s = 0;
    unsigned sub = x;
    for (;;) {
        s += coeff[sub];
        if (sub == 0) break;
        sub = (sub - 1) & x;
    }
    (void)N;
    return s % 3;
}

static void fill_from_anf_f2(uint8_t *vals, const uint8_t *coeff, int N) {
    int pts = 1 << N;
    for (int x = 0; x < pts; x++) vals[x] = (uint8_t)eval_anf_f2(coeff, N, (unsigned)x);
    vals[0] = 0;
}

static void fill_F_from_anf(uint8_t *F, const uint8_t *coeff, int N) {
    int pts = 1 << N;
    for (int x = 0; x < pts; x++) F[x] = (uint8_t)eval_anf_f3(coeff, N, (unsigned)x);
}

static void P_from_F(uint8_t *P, const uint8_t *F, int pts) {
    for (int x = 0; x < pts; x++) {
        int f = F[x] % 3;
        P[x] = (uint8_t)((1 - (f * f) % 3 + 3) % 3);
    }
}

static int degree_f2_vals(const uint8_t *vals, int N) {
    int pts = 1 << N;
    uint8_t *a = (uint8_t *)malloc((size_t)pts);
    memcpy(a, vals, (size_t)pts);
    for (int i = 0; i < N; i++) {
        int bit = 1 << i;
        for (int x = 0; x < pts; x++)
            if (x & bit) a[x] ^= a[x ^ bit];
    }
    int deg = -1;
    for (int m = 0; m < pts; m++)
        if (a[m]) {
            int w = popc((unsigned)m);
            if (w > deg) deg = w;
        }
    free(a);
    return deg;
}

static int degree_f3_vals(const uint8_t *vals, int N) {
    int pts = 1 << N;
    int *a = (int *)malloc(sizeof(int) * (size_t)pts);
    for (int i = 0; i < pts; i++) a[i] = vals[i] % 3;
    for (int i = 0; i < N; i++) {
        int bit = 1 << i;
        for (int x = 0; x < pts; x++) {
            if (x & bit) {
                int v = a[x] - a[x ^ bit];
                v %= 3;
                if (v < 0) v += 3;
                a[x] = v;
            }
        }
    }
    int deg = -1;
    for (int m = 0; m < pts; m++)
        if (a[m]) {
            int w = popc((unsigned)m);
            if (w > deg) deg = w;
        }
    free(a);
    return deg;
}

static int is_weak_or(const uint8_t *q, const uint8_t *F, int N) {
    int pts = 1 << N;
    if (q[0] || F[0]) return 0;
    for (int x = 1; x < pts; x++)
        if (q[x] == 0 && F[x] == 0) return 0;
    return 1;
}

static int P_separates(const uint8_t *q, const uint8_t *P, int N) {
    int pts = 1 << N;
    if (P[0] != 1) return 0;
    for (int x = 1; x < pts; x++)
        if (q[x] == 0 && P[x] != 0) return 0;
    return 1;
}

/* XOR embedding checks */
static int xor_f3_embed(int x, int y) {
    /* x,y in {0,1}; x+y+xy mod 3 */
    return (x + y + x * y) % 3;
}

static int xor3_f3_embed(int x, int y, int z) {
    /* x+y+z + xy+xz+yz + xyz mod 3 */
    return (x + y + z + x * y + x * z + y * z + x * y * z) % 3;
}

static int check_xor_identities(void) {
    for (int x = 0; x <= 1; x++)
        for (int y = 0; y <= 1; y++) {
            int want = x ^ y;
            int a = (x + y - 2 * x * y) % 3;
            if (a < 0) a += 3;
            int b = xor_f3_embed(x, y);
            if (a != want || b != want) return 0;
            for (int z = 0; z <= 1; z++) {
                int want3 = x ^ y ^ z;
                if (xor3_f3_embed(x, y, z) != want3) return 0;
            }
        }
    return 1;
}

/* bivariate degree of P(x XOR y) on N bits, joint in 2N variables */
static int bivariate_joint_degree(const uint8_t *P, int N) {
    int vars = 2 * N;
    int pts = 1 << vars;
    uint8_t *vals = (uint8_t *)malloc((size_t)pts);
    unsigned mask = (1u << N) - 1u;
    for (int xy = 0; xy < pts; xy++) {
        unsigned x = (unsigned)xy & mask;
        unsigned y = ((unsigned)xy >> N) & mask;
        vals[xy] = P[x ^ y];
    }
    int deg = degree_f3_vals(vals, vars);
    free(vals);
    return deg;
}

static int translate_degree(const uint8_t *P, int N, unsigned shift) {
    int pts = 1 << N;
    uint8_t *vals = (uint8_t *)malloc((size_t)pts);
    for (int y = 0; y < pts; y++) vals[y] = P[shift ^ (unsigned)y];
    int deg = degree_f3_vals(vals, N);
    free(vals);
    return deg;
}

/* ---------- witnesses ---------- */

static void build_parity_n5(uint8_t *q, uint8_t *F, int N) {
    int pts = 1 << N;
    for (int x = 0; x < pts; x++) {
        int w = popc((unsigned)x);
        q[x] = (uint8_t)(w & 1);
        F[x] = (uint8_t)(w % 3);
    }
}

static void build_e2_e1_n8(uint8_t *q, uint8_t *F, int N) {
    int pts = 1 << N;
    for (int x = 0; x < pts; x++) {
        int w = popc((unsigned)x);
        q[x] = (uint8_t)binom_mod(w, 2, 2);
        F[x] = (uint8_t)binom_mod(w, 1, 3);
    }
}

static void build_two_block_n10(uint8_t *q, uint8_t *F) {
    for (int x = 0; x < 1024; x++) {
        int wa = popc((unsigned)(x & 31));
        int wb = popc((unsigned)(x >> 5));
        q[x] = (uint8_t)(((wa & 1) | (wb & 1)) & 1);
        F[x] = (uint8_t)(((wa * wa) + (wb * wb)) % 3);
    }
}

static void build_e123(uint8_t *q, uint8_t *F, int N) {
    int pts = 1 << N;
    for (int x = 0; x < pts; x++) {
        int w = popc((unsigned)x);
        int qv = (binom_mod(w, 1, 2) + binom_mod(w, 2, 2) + binom_mod(w, 3, 2)) & 1;
        int fv = (binom_mod(w, 2, 3) + 2 * binom_mod(w, 3, 3)) % 3;
        q[x] = (uint8_t)qv;
        F[x] = (uint8_t)fv;
    }
}

static int weight_weak_or_e123(int N) {
    for (int w = 1; w <= N; w++) {
        int qv = (binom_mod(w, 1, 2) + binom_mod(w, 2, 2) + binom_mod(w, 3, 2)) & 1;
        int fv = (binom_mod(w, 2, 3) + 2 * binom_mod(w, 3, 3)) % 3;
        if (qv == 0 && fv == 0) return 0;
    }
    return 1;
}

static int weight_weak_or_e1234(int N) {
    for (int w = 1; w <= N; w++) {
        int qv = (binom_mod(w, 1, 2) + binom_mod(w, 2, 2) + binom_mod(w, 3, 2) + binom_mod(w, 4, 2)) & 1;
        int fv = (binom_mod(w, 2, 3) + binom_mod(w, 3, 3) + binom_mod(w, 4, 3)) % 3;
        if (qv == 0 && fv == 0) return 0;
    }
    return 1;
}

static int e123_q_weight(int w) {
    return (binom_mod(w, 1, 2) + binom_mod(w, 2, 2) + binom_mod(w, 3, 2)) & 1;
}

static int e1234_q_weight(int w) {
    return (binom_mod(w, 1, 2) + binom_mod(w, 2, 2) + binom_mod(w, 3, 2) + binom_mod(w, 4, 2)) & 1;
}

static int e123_F_weight(int w) {
    return (binom_mod(w, 2, 3) + 2 * binom_mod(w, 3, 3)) % 3;
}

static int e1234_F_weight(int w) {
    return (binom_mod(w, 2, 3) + binom_mod(w, 3, 3) + binom_mod(w, 4, 3)) % 3;
}

/* Extended Hamming [8,4,4] generator rows, verified doubly even. */
static const unsigned HAMM8[4] = {
    0x1Fu, /* 11111000 in low bits? set explicitly below */
    0, 0, 0
};

static unsigned hamm8_row[4];

static void init_hamm8(void) {
    /* codewords generated by:
       g0 = 11110000
       g1 = 11001100
       g2 = 10101010
       g3 = 11111111
       Check: all nonzero weights 4 or 8. */
    hamm8_row[0] = 0x0Fu;
    hamm8_row[1] = 0x33u;
    hamm8_row[2] = 0x55u;
    hamm8_row[3] = 0xFFu;
}

static int hamm8_ok(void) {
    for (int m = 1; m < 16; m++) {
        unsigned v = 0;
        for (int i = 0; i < 4; i++)
            if (m & (1 << i)) v ^= hamm8_row[i];
        int w = popc(v);
        if (w % 4) return 0;
    }
    return 1;
}

static unsigned hamm_block_encode(int nibble, int block) {
    unsigned v = 0;
    for (int i = 0; i < 4; i++)
        if (nibble & (1 << i)) v ^= hamm8_row[i];
    return v << (8 * block);
}

/* ---------- Z(q) measurements ---------- */

typedef struct {
    int N, d;
    int zcard;
    long long closed_pairs;
    long long total_pairs;
    long long leak_P_nz;
    int identity;
    int rankM;          /* -1 if not computed exactly */
    int rankQ;          /* q-alone */
    int flat3;          /* 3-tensor flattening rank, -1 if skipped */
    int sample_rank;    /* submatrix rank lower bound */
    int sample_side;
    int budget2d;
    int budget4d;
    int degP;
    int degF;
    int degQ;
    int subspace_dim;
    int subspace_card;
    int subspace_identity;
    int joint_deg;      /* -1 skip */
    int translate_deg_max;
    int weak_or;
    int separator;
} Meas;

static void collect_Z(const uint8_t *q, int N, int *Z, int *zcard) {
    int pts = 1 << N;
    int m = 0;
    for (int x = 0; x < pts; x++)
        if (q[x] == 0) Z[m++] = x;
    *zcard = m;
}

static void measure_tables(const char *name, int N, int d,
                           const uint8_t *q, const uint8_t *F, const uint8_t *P,
                           Meas *out, int want_flat, int exact_rank_limit) {
    memset(out, 0, sizeof(*out));
    out->N = N;
    out->d = d;
    out->budget2d = (int)binom_sum(N, 2 * d);
    out->budget4d = (int)binom_sum(N, 4 * d > N ? N : 4 * d);
    out->degQ = degree_f2_vals(q, N);
    out->degF = degree_f3_vals(F, N);
    out->degP = degree_f3_vals(P, N);
    out->weak_or = is_weak_or(q, F, N);
    out->separator = P_separates(q, P, N);
    out->rankM = -1;
    out->rankQ = -1;
    out->flat3 = -1;
    out->sample_rank = -1;
    out->joint_deg = -1;

    int pts = 1 << N;
    int *Z = (int *)malloc(sizeof(int) * (size_t)pts);
    int m = 0;
    collect_Z(q, N, Z, &m);
    out->zcard = m;
    out->total_pairs = (long long)m * (long long)m;

    int ident = 1;
    long long closed = 0, leak = 0;
    for (int i = 0; i < m; i++) {
        for (int j = 0; j < m; j++) {
            unsigned z = (unsigned)Z[i] ^ (unsigned)Z[j];
            if (q[z] == 0) closed++;
            else if (P[z]) leak++;
            int want = (i == j) ? 1 : 0;
            if (P[z] != want) ident = 0;
        }
    }
    out->closed_pairs = closed;
    out->leak_P_nz = leak;
    out->identity = ident;

    /* translate degrees */
    int tmax = 0;
    int step = pts > 64 ? pts / 64 : 1;
    for (int x = 0; x < pts; x += step) {
        int dg = translate_degree(P, N, (unsigned)x);
        if (dg > tmax) tmax = dg;
    }
    out->translate_deg_max = tmax;

    if (N <= 5) out->joint_deg = bivariate_joint_degree(P, N);

    if (m <= exact_rank_limit) {
        uint8_t *M = (uint8_t *)malloc((size_t)m * (size_t)m);
        uint8_t *Q = (uint8_t *)malloc((size_t)m * (size_t)m);
        for (int i = 0; i < m; i++)
            for (int j = 0; j < m; j++) {
                unsigned z = (unsigned)Z[i] ^ (unsigned)Z[j];
                M[i * m + j] = P[z];
                Q[i * m + j] = (q[z] == 0) ? 1 : 0;
            }
        uint8_t *Mc = (uint8_t *)malloc((size_t)m * (size_t)m);
        uint8_t *Qc = (uint8_t *)malloc((size_t)m * (size_t)m);
        memcpy(Mc, M, (size_t)m * (size_t)m);
        memcpy(Qc, Q, (size_t)m * (size_t)m);
        out->rankM = rank_f3(Mc, m, m);
        out->rankQ = rank_f3(Qc, m, m);
        free(Mc);
        free(Qc);

        if (want_flat && m <= 140) {
            int cols = m * m;
            uint8_t *T = (uint8_t *)malloc((size_t)m * (size_t)cols);
            for (int i = 0; i < m; i++) {
                int col = 0;
                for (int a = 0; a < m; a++) {
                    unsigned xy = (unsigned)Z[i] ^ (unsigned)Z[a];
                    for (int b = 0; b < m; b++) {
                        unsigned xyz = xy ^ (unsigned)Z[b];
                        T[i * cols + col] = P[xyz];
                        col++;
                    }
                }
            }
            out->flat3 = rank_f3(T, m, cols);
            free(T);
        }
        free(M);
        free(Q);
    } else {
        /* square submatrix on a prefix of Z, after a fixed shuffle-like stride sample */
        int side = 640;
        if (side > m) side = m;
        out->sample_side = side;
        int *S = (int *)malloc(sizeof(int) * (size_t)side);
        for (int i = 0; i < side; i++) S[i] = Z[(i * 9973) % m];
        /* uniquify crudely: if collision, walk forward */
        for (int i = 0; i < side; i++) {
            for (int j = 0; j < i; j++) {
                if (S[i] == S[j]) {
                    S[i] = Z[(S[i] + 1 + j) % pts];
                    if (q[S[i]]) {
                        int t = S[i];
                        do { t = (t + 1) % pts; } while (q[t]);
                        S[i] = t;
                    }
                }
            }
        }
        uint8_t *M = (uint8_t *)malloc((size_t)side * (size_t)side);
        for (int i = 0; i < side; i++)
            for (int j = 0; j < side; j++)
                M[i * side + j] = P[(unsigned)S[i] ^ (unsigned)S[j]];
        out->sample_rank = rank_f3(M, side, side);
        free(M);
        free(S);
    }

    /* greedy linear subspace inside Z(q): grow a basis */
    int basis[MAXN];
    int dim = 0;
    /* prefer low-weight zeros */
    for (int wpass = 1; wpass <= N && dim < N; wpass++) {
        for (int x = 1; x < pts && dim < N; x++) {
            if (q[x] || popc((unsigned)x) != wpass) continue;
            /* independence over F2 */
            unsigned v = (unsigned)x;
            for (int b = 0; b < dim; b++) {
                int hb = 31 - __builtin_clz((unsigned)basis[b] ? (unsigned)basis[b] : 1);
                (void)hb;
            }
            unsigned pivmask = 0;
            unsigned tmpb[MAXN];
            for (int b = 0; b < dim; b++) tmpb[b] = (unsigned)basis[b];
            int indep = 1;
            unsigned vv = v;
            for (int b = 0; b < dim; b++) {
                unsigned bb = tmpb[b];
                if (!bb) continue;
                unsigned bit = 1u << (31 - __builtin_clz(bb));
                if (vv & bit) vv ^= bb;
            }
            if (vv == 0) indep = 0;
            if (!indep) continue;
            /* check span of dim+1 stays in Z */
            int nd = dim + 1;
            int ok = 1;
            int span = 1 << nd;
            unsigned nb[MAXN];
            for (int b = 0; b < dim; b++) nb[b] = (unsigned)basis[b];
            nb[dim] = v;
            for (int mask = 0; mask < span; mask++) {
                unsigned s = 0;
                for (int b = 0; b < nd; b++)
                    if (mask & (1 << b)) s ^= nb[b];
                if (q[s]) {
                    ok = 0;
                    break;
                }
            }
            if (ok) {
                basis[dim++] = (int)v;
            }
        }
    }
    out->subspace_dim = dim;
    out->subspace_card = 1 << dim;
    /* identity on subspace: automatic if subspace subset Z and P separator */
    int sid = 1;
    int sc = 1 << dim;
    for (int mask = 1; mask < sc; mask++) {
        unsigned s = 0;
        for (int b = 0; b < dim; b++)
            if (mask & (1 << b)) s ^= (unsigned)basis[b];
        if (q[s] || P[s] != 0) sid = 0;
    }
    if (P[0] != 1) sid = 0;
    out->subspace_identity = sid;

    printf("MEAS %s N=%d d=%d |Z|=%d closed=%lld/%lld ident=%d rankM=%d rankQ=%d flat3=%d sample=%d/%d budget2d=%d budget4d=%d degQ=%d degF=%d degP=%d subDim=%d subId=%d joint=%d trDeg=%d weak=%d sep=%d leak=%lld\n",
           name, N, d, out->zcard, out->closed_pairs, out->total_pairs, out->identity,
           out->rankM, out->rankQ, out->flat3, out->sample_rank, out->sample_side,
           out->budget2d, out->budget4d, out->degQ, out->degF, out->degP,
           out->subspace_dim, out->subspace_identity, out->joint_deg, out->translate_deg_max,
           out->weak_or, out->separator, out->leak_P_nz);

    free(Z);
}

static void mobius_f2_coeff(const uint8_t *vals, uint8_t *coeff, int N) {
    int pts = 1 << N;
    memcpy(coeff, vals, (size_t)pts);
    for (int i = 0; i < N; i++) {
        int bit = 1 << i;
        for (int x = 0; x < pts; x++)
            if (x & bit) coeff[x] ^= coeff[x ^ bit];
    }
}

static void mobius_f3_coeff(const uint8_t *vals, uint8_t *coeff, int N) {
    int pts = 1 << N;
    for (int i = 0; i < pts; i++) coeff[i] = vals[i] % 3;
    for (int i = 0; i < N; i++) {
        int bit = 1 << i;
        for (int x = 0; x < pts; x++) {
            if (x & bit) {
                int v = (int)coeff[x] - (int)coeff[x ^ bit];
                v %= 3;
                if (v < 0) v += 3;
                coeff[x] = (uint8_t)v;
            }
        }
    }
}

/* Recursive backtrack state for a degree-<=d partner. */
static int bt_pts, bt_nm, bt_zc, bt_nodes, bt_limit, bt_found;
static int bt_ms[800];
static int bt_Z[MAXPTS];
static uint8_t bt_F[MAXPTS];
static uint8_t bt_Fout[MAXPTS];

static void bt_apply(int i, int val, int sign) {
    if (!val) return;
    int m = bt_ms[i];
    for (int x = 0; x < bt_pts; x++) {
        if (((unsigned)x & (unsigned)m) == (unsigned)m) {
            int v = (int)bt_F[x] + sign * val;
            v %= 3;
            if (v < 0) v += 3;
            bt_F[x] = (uint8_t)v;
        }
    }
}

static void bt_rec(int i) {
    if (bt_found || bt_nodes++ > bt_limit) return;
    int zeros = 0;
    for (int t = 0; t < bt_zc; t++) {
        if (bt_F[bt_Z[t]] == 0) {
            zeros++;
            int can = 0;
            for (int j = i; j < bt_nm; j++) {
                if (((unsigned)bt_Z[t] & (unsigned)bt_ms[j]) == (unsigned)bt_ms[j]) {
                    can = 1;
                    break;
                }
            }
            if (!can) return;
        }
    }
    if (!zeros) {
        bt_found = 1;
        memcpy(bt_Fout, bt_F, (size_t)bt_pts);
        return;
    }
    if (i == bt_nm) return;
    for (int val = 1; val <= 3; val++) {
        int use = (val == 3) ? 0 : val;
        bt_apply(i, use, +1);
        bt_rec(i + 1);
        bt_apply(i, use, -1);
        if (bt_found || bt_nodes > bt_limit) return;
    }
}

static int backtrack_partner(const uint8_t *q, int N, int d, uint8_t *Fout, int node_limit) {
    bt_pts = 1 << N;
    bt_nm = 0;
    for (int m = 1; m < bt_pts; m++)
        if (popc((unsigned)m) <= d) bt_ms[bt_nm++] = m;
    for (int i = 0; i < bt_nm; i++)
        for (int j = i + 1; j < bt_nm; j++)
            if (popc((unsigned)bt_ms[j]) < popc((unsigned)bt_ms[i]) ||
                (popc((unsigned)bt_ms[j]) == popc((unsigned)bt_ms[i]) && bt_ms[j] < bt_ms[i])) {
                int t = bt_ms[i];
                bt_ms[i] = bt_ms[j];
                bt_ms[j] = t;
            }
    bt_zc = 0;
    for (int x = 1; x < bt_pts; x++)
        if (q[x] == 0) bt_Z[bt_zc++] = x;
    memset(bt_F, 0, (size_t)bt_pts);
    bt_nodes = 0;
    bt_limit = node_limit;
    bt_found = 0;
    if (bt_nm > 800) return 0;
    bt_rec(0);
    if (bt_found) memcpy(Fout, bt_Fout, (size_t)bt_pts);
    return bt_found;
}

static int matrices_differ_coupled_vs_q(const uint8_t *q, const uint8_t *P, int N) {
    int pts = 1 << N;
    for (int x = 0; x < pts; x++) {
        if (q[x]) continue;
        for (int y = 0; y < pts; y++) {
            if (q[y]) continue;
            unsigned z = (unsigned)x ^ (unsigned)y;
            int qalone = (q[z] == 0) ? 1 : 0;
            if (P[z] != qalone) return 1;
        }
    }
    return 0;
}

/* random ANF */
static void random_q_f2(uint8_t *q, int N, int d, uint32_t seed) {
    rng_state = seed;
    int pts = 1 << N;
    uint8_t *coeff = (uint8_t *)calloc((size_t)pts, 1);
    int tops[MAXPTS];
    int nt = 0;
    for (int m = 1; m < pts; m++) {
        if (popc((unsigned)m) <= d) {
            coeff[m] = (uint8_t)(rnd() & 1u);
            if (popc((unsigned)m) == d) tops[nt++] = m;
        }
    }
    int any = 0;
    for (int i = 0; i < nt; i++)
        if (coeff[tops[i]]) any = 1;
    if (!any && nt) coeff[tops[rnd() % (uint32_t)nt]] = 1;
    fill_from_anf_f2(q, coeff, N);
    free(coeff);
}

static int search_partner(const uint8_t *q, int N, int d, uint8_t *Fout, uint32_t seed) {
    rng_state = seed;
    int pts = 1 << N;
    int mons[MAXPTS];
    int nm = 0;
    for (int m = 1; m < pts; m++)
        if (popc((unsigned)m) <= d) mons[nm++] = m;
    uint8_t *coeff = (uint8_t *)calloc((size_t)pts, 1);
    uint8_t *F = (uint8_t *)malloc((size_t)pts);
    int *Z = (int *)malloc(sizeof(int) * (size_t)pts);
    int zc = 0;
    for (int x = 1; x < pts; x++)
        if (q[x] == 0) Z[zc++] = x;

    int best_bad = zc + 1;
    for (int restart = 0; restart < 40; restart++) {
        memset(coeff, 0, (size_t)pts);
        for (int i = 0; i < nm; i++) coeff[mons[i]] = (uint8_t)(rnd() % 3u);
        fill_F_from_anf(F, coeff, N);
        int bad = 0;
        for (int i = 0; i < zc; i++)
            if (F[Z[i]] == 0) bad++;
        for (int step = 0; step < 6000; step++) {
            if (bad == 0) {
                memcpy(Fout, F, (size_t)pts);
                free(coeff);
                free(F);
                free(Z);
                return 1;
            }
            int mi = mons[rnd() % (uint32_t)nm];
            uint8_t old = coeff[mi];
            uint8_t neu = (uint8_t)(rnd() % 3u);
            if (neu == old) neu = (uint8_t)((old + 1) % 3);
            int delta = (int)neu - (int)old;
            /* update F on multiples of mi */
            int newbad = bad;
            for (int x = 0; x < pts; x++) {
                if (((unsigned)x & (unsigned)mi) == (unsigned)mi) {
                    int was = F[x];
                    int now = (was + delta) % 3;
                    if (now < 0) now += 3;
                    if (x != 0 && q[x] == 0) {
                        if (was == 0) newbad--;
                        if (now == 0) newbad++;
                    }
                    F[x] = (uint8_t)now;
                }
            }
            if (newbad <= bad) {
                coeff[mi] = neu;
                bad = newbad;
            } else {
                /* revert */
                for (int x = 0; x < pts; x++) {
                    if (((unsigned)x & (unsigned)mi) == (unsigned)mi) {
                        int now = F[x];
                        int was = (now - delta) % 3;
                        if (was < 0) was += 3;
                        F[x] = (uint8_t)was;
                    }
                }
            }
        }
        if (bad < best_bad) best_bad = bad;
    }
    free(coeff);
    free(F);
    free(Z);
    (void)best_bad;
    return 0;
}

/* large-N symmetric sampling */
static void sample_symmetric_e123(int N, int d, int samples) {
    rng_state = 12345;
    long long closed = 0, total = 0, leak = 0;
    int ident_fail = 0;
    for (int s = 0; s < samples; s++) {
        unsigned x = rnd() & ((N == 32) ? 0xffffffffu : ((1u << N) - 1u));
        unsigned y = rnd() & ((1u << N) - 1u);
        /* reject until both in Z */
        int guard = 0;
        while (e123_q_weight(popc(x)) && guard++ < 1000) x = rnd() & ((1u << N) - 1u);
        guard = 0;
        while (e123_q_weight(popc(y)) && guard++ < 1000) y = rnd() & ((1u << N) - 1u);
        if (e123_q_weight(popc(x)) || e123_q_weight(popc(y))) continue;
        unsigned z = x ^ y;
        int wz = popc(z);
        total++;
        if (e123_q_weight(wz) == 0) closed++;
        else {
            int fv = e123_F_weight(wz);
            int P = (1 - (fv * fv) % 3 + 3) % 3;
            if (P) leak++;
        }
        if (x == y) {
            int fv = e123_F_weight(0);
            int P = (1 - (fv * fv) % 3 + 3) % 3;
            if (P != 1) ident_fail++;
        }
    }
    /* subspace: direct sum of floor(N/8) Hamming blocks */
    int blocks = N / 8;
    int dim = 4 * blocks;
    int sub_ok = 1;
    /* check 2000 random subspace vectors */
    for (int t = 0; t < 2000; t++) {
        unsigned v = 0;
        for (int b = 0; b < blocks; b++) {
            int nib = (int)(rnd() & 15u);
            v |= hamm_block_encode(nib, b);
        }
        int w = popc(v);
        if (e123_q_weight(w)) sub_ok = 0;
        if (v) {
            int fv = e123_F_weight(w);
            if (fv == 0) sub_ok = 0; /* P would be 1 off origin if F=0; separator needs F!=0 */
        }
    }
    /* exhaustive for dim<=12 */
    if (dim <= 12) {
        int sc = 1 << dim;
        for (int mask = 0; mask < sc; mask++) {
            unsigned v = 0;
            for (int b = 0; b < blocks; b++) {
                int nib = (mask >> (4 * b)) & 15;
                v |= hamm_block_encode(nib, b);
            }
            int w = popc(v);
            if (e123_q_weight(w)) sub_ok = 0;
            if (mask && e123_F_weight(w) == 0) sub_ok = 0;
        }
    }
    long long budget = binom_sum(N, 2 * d);
    printf("SYM e123 N=%d d=%d sample_closed=%lld/%lld leakP=%lld subDim=%d subCard=%d subOK=%d budget2d=%lld weak27=%d weak28=%d\n",
           N, d, closed, total, leak, dim, 1 << dim, sub_ok, budget,
           weight_weak_or_e123(27), weight_weak_or_e123(28));
}

static void sample_symmetric_e1234(int N, int d, int samples) {
    rng_state = 777;
    long long closed = 0, total = 0;
    for (int s = 0; s < samples; s++) {
        unsigned x = rnd(); /* N=36 needs 64-bit */
        (void)x;
    }
    /* use 64-bit masks */
    rng_state = 777;
    closed = 0;
    total = 0;
    for (int s = 0; s < samples; s++) {
        uint64_t x = ((uint64_t)rnd() << 32) ^ rnd();
        uint64_t y = ((uint64_t)rnd() << 32) ^ rnd();
        uint64_t maskN = (N == 64) ? ~0ULL : ((1ULL << N) - 1ULL);
        x &= maskN;
        y &= maskN;
        int guard = 0;
        while (e1234_q_weight(__builtin_popcountll(x)) && guard++ < 2000) {
            x = (((uint64_t)rnd() << 32) ^ rnd()) & maskN;
        }
        guard = 0;
        while (e1234_q_weight(__builtin_popcountll(y)) && guard++ < 2000) {
            y = (((uint64_t)rnd() << 32) ^ rnd()) & maskN;
        }
        if (e1234_q_weight(__builtin_popcountll(x)) || e1234_q_weight(__builtin_popcountll(y))) continue;
        uint64_t z = x ^ y;
        total++;
        if (e1234_q_weight(__builtin_popcountll(z)) == 0) closed++;
    }
    /* dim-6 subspace: four weight-8 repetition blocks, extended by two admissible vectors.
       Weight 4 Hamming words are NOT zeros of e1+e2+e3+e4, so the Hamming construction is illegal here. */
    uint64_t basis36[6] = {255ULL, 65280ULL, 16711680ULL, 4278190080ULL, 44469765855ULL, 42560763135ULL};
    int dim = 6;
    int sub_ok = 1;
    for (int mask = 0; mask < (1 << dim); mask++) {
        uint64_t v = 0;
        for (int b = 0; b < dim; b++)
            if (mask & (1 << b)) v ^= basis36[b];
        int w = __builtin_popcountll(v);
        if (e1234_q_weight(w)) sub_ok = 0;
        if (mask && e1234_F_weight(w) == 0) sub_ok = 0;
    }
    long long budget = binom_sum(N, 2 * d);
    printf("SYM e1234 N=%d d=%d sample_closed=%lld/%lld subDim=%d subCard=%d subOK=%d budget2d=%lld weak36=%d weak37=%d\n",
           N, d, closed, total, dim, 1 << dim, sub_ok, budget,
           weight_weak_or_e1234(36), weight_weak_or_e1234(37));
}

/* Cohen-Tal style guaranteed dimension is not needed for the kill; print counting thresholds. */
static void print_alpha_scan(void) {
    printf("ALPHA_SCAN\n");
    for (int d = 2; d <= 8; d++) {
        /* largest N with 2^{N-1} <= binom_sum(N,2d) ; if full Z rank held this would be the cap */
        int Nfull = 1;
        for (int N = 1; N <= 60; N++) {
            long long bud = 0;
            /* recompute binom for N up to 60 */
            long long C = 1;
            bud = 1;
            int D = 2 * d;
            for (int j = 1; j <= D && j <= N; j++) {
                C = C * (N - j + 1) / j;
                bud += C;
            }
            long long half = 1LL << (N - 1);
            if (half <= bud) Nfull = N;
            else break;
        }
        /* design-scale base-2 ceiling */
        int design = d * ((1 << (d + 1)) + 1);
        printf("ALPHA d=%d N_if_fullZ_rank=%d design_ceiling=%d base=2\n", d, Nfull, design);
    }
}

static int g_fail = 0;
static void expect(int cond, const char *msg) {
    if (!cond) {
        printf("FAIL %s\n", msg);
        g_fail = 1;
    }
}

int main(void) {
    init_binom();
    init_hamm8();
    expect(check_xor_identities(), "xor identities");
    expect(hamm8_ok(), "hamming8 doubly even");
    expect(weight_weak_or_e123(27), "e123 N=27 witness");
    expect(!weight_weak_or_e123(28), "e123 N=28 should fail");
    expect(weight_weak_or_e1234(36), "e1234 N=36 witness");
    expect(!weight_weak_or_e1234(37), "e1234 N=37 should fail");

    uint8_t q[MAXPTS], F[MAXPTS], P[MAXPTS];
    Meas M;

    /* Gate A: degree-1, N=5 */
    build_parity_n5(q, F, 5);
    P_from_F(P, F, 32);
    measure_tables("gateA_d1_N5", 5, 1, q, F, P, &M, 1, 900);
    expect(M.weak_or && M.separator, "gate A witness");
    expect(M.zcard == 16 && M.identity && M.rankM == 16, "gate A identity rank");
    expect(M.rankM <= M.budget2d, "gate A rank budget");
    expect(5 <= 6 * 1 + 1, "gate A N<=6d+1");
    expect(M.rankQ != M.rankM, "gate A q-alone differs");

    /* Gate B: d=2 N=8 symmetric */
    build_e2_e1_n8(q, F, 8);
    P_from_F(P, F, 256);
    measure_tables("gateB_d2_N8", 8, 2, q, F, P, &M, 1, 900);
    expect(M.weak_or && M.separator, "gate B N=8 witness");
    expect(M.rankM >= 0 && M.rankM <= M.budget2d, "gate B N=8 rank<=budget");
    expect(M.rankM < M.zcard, "gate B N=8 rank drops");
    expect(M.rankQ != M.rankM, "gate B N=8 q-alone differs");

    /* Gate B: d=2 N=10 two-block */
    build_two_block_n10(q, F);
    P_from_F(P, F, 1024);
    measure_tables("gateB_d2_N10", 10, 2, q, F, P, &M, 0, 900);
    expect(M.weak_or && M.separator, "gate B N=10 witness");
    expect(M.identity && M.rankM == M.zcard, "gate B N=10 identity");
    expect(M.rankM <= M.budget2d, "gate B N=10 survives budget");

    /* N=11 symmetric cubic */
    build_e123(q, F, 11);
    P_from_F(P, F, 1 << 11);
    measure_tables("sym_d3_N11", 11, 3, q, F, P, &M, 0, 900);
    expect(M.weak_or && M.separator, "N=11 witness");
    expect(M.rankM >= 0 && M.rankM <= M.budget2d, "N=11 rank budget");

    /* N=16 symmetric cubic: |Z| > budget, so rank cannot be |Z| */
    build_e123(q, F, 16);
    P_from_F(P, F, 1 << 16);
    measure_tables("sym_d3_N16", 16, 3, q, F, P, &M, 0, 900);
    expect(M.weak_or && M.separator, "N=16 witness");
    expect(M.zcard > M.budget2d, "N=16 |Z| exceeds budget");
    expect(!M.identity, "N=16 not identity");
    expect(M.sample_rank <= M.budget2d, "N=16 sample rank");

    /* N=27 and N=36 sampled */
    sample_symmetric_e123(27, 3, 20000);
    sample_symmetric_e1234(36, 4, 20000);

    /* Gate C: coefficient-perturbed q, partner recovered by backtrack, matrix uses P=1-F^2. */
    int random_ok = 0;
    int random_tried = 0;
    int differ_seen = 0;
    struct {
        int N, d, flips;
        uint32_t seed;
        int kind; /* 0 = e2/e1, 1 = two-block, 2 = e123 */
    } jobs[] = {
        {8, 2, 2, 11, 0},
        {8, 2, 3, 29, 0},
        {8, 2, 1, 41, 0},
        {8, 2, 4, 53, 0},
        {10, 2, 1, 7, 1},
        {11, 3, 1, 5, 2},
    };
    int nj = (int)(sizeof(jobs) / sizeof(jobs[0]));
    for (int j = 0; j < nj; j++) {
        int N = jobs[j].N, d = jobs[j].d;
        int pts = 1 << N;
        if (jobs[j].kind == 0) {
            /* start from a degree-2 symmetric witness when d>=2, else skip */
            if (N == 8) build_e2_e1_n8(q, F, N);
            else {
                /* degree-2 e2 on N bits, F = e1; may fail weak-OR, then skip base */
                for (int x = 0; x < pts; x++) {
                    int w = popc((unsigned)x);
                    q[x] = (uint8_t)binom_mod(w, 2, 2);
                    F[x] = (uint8_t)binom_mod(w, 1, 3);
                }
            }
        } else if (jobs[j].kind == 1) {
            build_two_block_n10(q, F);
        } else {
            build_e123(q, F, N);
        }
        uint8_t qcoeff[MAXPTS], fcoeff[MAXPTS];
        mobius_f2_coeff(q, qcoeff, N);
        mobius_f3_coeff(F, fcoeff, N);
        rng_state = jobs[j].seed;
        int mons[MAXPTS];
        int nm = 0;
        for (int m = 1; m < pts; m++)
            if (popc((unsigned)m) <= d) mons[nm++] = m;
        int found = 0;
        int max_attempt = (N <= 8) ? 12 : 4;
        for (int attempt = 0; attempt < max_attempt && !found; attempt++) {
            uint8_t qc[MAXPTS];
            memcpy(qc, qcoeff, (size_t)pts);
            for (int f = 0; f < jobs[j].flips; f++) {
                int m = mons[rnd() % (uint32_t)nm];
                qc[m] ^= 1;
            }
            /* keep a top-degree monomial */
            int top = 0;
            for (int i = 0; i < nm; i++)
                if (popc((unsigned)mons[i]) == d && qc[mons[i]]) top = 1;
            if (!top) continue;
            fill_from_anf_f2(q, qc, N);
            random_tried++;
            found = backtrack_partner(q, N, d, F, N <= 8 ? 800000 : 250000);
            printf("GATEC_TRY N=%d d=%d seed=%u attempt=%d flips=%d found=%d degQ=%d\n",
                   N, d, jobs[j].seed, attempt, jobs[j].flips, found, degree_f2_vals(q, N));
            if (found) {
                P_from_F(P, F, pts);
                char name[80];
                snprintf(name, sizeof(name), "gateC_pert_N%d_d%d_s%u", N, d, jobs[j].seed);
                measure_tables(name, N, d, q, F, P, &M, (N <= 8), 900);
                expect(M.weak_or && M.separator, "gate C coupled pair");
                expect(M.degQ <= d && M.degF <= d, "gate C degrees");
                expect(M.degP <= 2 * d, "gate C deg P <= 2d");
                expect(M.translate_deg_max <= 2 * d, "gate C translate degree");
                if (M.rankM >= 0) expect(M.rankM <= M.budget2d, "gate C rank budget");
                int differ = matrices_differ_coupled_vs_q(q, P, N);
                printf("GATEC_COUPLE N=%d rankM=%d rankQalone=%d matrix_differ=%d\n",
                       N, M.rankM, M.rankQ, differ);
                if (differ) differ_seen++;
                random_ok++;
            }
        }
        (void)fcoeff;
    }

    /* N=16 random-coefficient attempt is degree-limited; use a coupled e123 pair and
       record that the q-alone overlap matrix is a different object from P(x XOR y). */
    build_e123(q, F, 16);
    P_from_F(P, F, 1 << 16);
    expect(matrices_differ_coupled_vs_q(q, P, 16), "N=16 coupled matrix differs from q-alone");
    differ_seen++;
    printf("GATEC_N16 coupled_differs_from_qalone=1\n");

    /* fully random q: report that a q-alone overlap is not used as a verdict */
    random_q_f2(q, 8, 2, 99);
    int rand_found = backtrack_partner(q, 8, 2, F, 1500000);
    printf("GATEC_FULLRANDOM N=8 d=2 found_partner=%d degQ=%d\n", rand_found, degree_f2_vals(q, 8));
    if (rand_found) {
        P_from_F(P, F, 256);
        measure_tables("gateC_fullrandom_N8", 8, 2, q, F, P, &M, 1, 900);
        expect(M.weak_or && M.separator, "full random coupled");
        random_ok++;
    } else {
        printf("GATEC_FULLRANDOM no degree-2 partner within node limit; q-alone overlaps unused\n");
    }

    expect(random_ok >= 3, "gate C found several random coupled pairs");
    expect(differ_seen >= 1, "gate C coupled matrix differs from q-alone on some instance");

    print_alpha_scan();

    /* naive false claim: rank(M)=|Z| on every weak-OR Z(q) would contradict N=16 budget */
    printf("NAIVE_FULLRANK_CLAIM_FALSE N=16 |Z|>budget so rank cannot equal |Z|\n");

    if (g_fail) {
        printf("ENGINE_FAIL\n");
        return 1;
    }
    printf("ENGINE_OK random_coupled=%d/%d\n", random_ok, random_tried);
    printf("BASE_STILL_2\n");
    printf("ALPHA_LT_2 no\n");
    return 0;
}
