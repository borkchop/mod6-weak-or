/* Block-symmetric search for one row (d, s = 2) of N + 1 <= (d + 1)(2s + 1).
 *
 * F is a block-symmetric quadratic over F_3 on r blocks of sizes n_1..n_r:
 *     F = sum_b a_b w_b + sum_b be_b C(w_b, 2) + sum_{b<c} ga_bc w_b w_c   (mod 3),
 * w_b the weight of block b.  This is the general S_{n_1} x ... x S_{n_r}-invariant multilinear
 * quadratic with F(0) = 0.  The binary side is NOT restricted: for each size vector the exact
 * F_2 engine decides whether some g of degree <= d (any monomials) has g(0) = 1 and g = 0 on
 * Z(F) minus {0}.  q = 1 + g then gives a (d, s = 2) weak-OR mod 6 pair on N = sum n_b variables.
 *
 * "o2 <= d" is closed under shrinking a block (restriction of g), so for each F-type the size
 * vectors with o2 <= d form a down-set; a BFS from the empty vector finds all of it up to NMAX.
 *
 * usage: blocksearch d r NMAX [SHARD NSHARDS]
 * prints, for each F-type orbit (block permutations and F -> 2F), the largest N reached and one
 * maximal size vector; a final line BEST d r N sizes params.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

enum { MAXR = 5, MAXN = 22 };
static int N; static uint32_t L;
static int D;

/* ---------- F2 engine (echelon, cutting planes), decision only ---------- */
typedef struct { int k, C, W; uint32_t *mons; uint64_t *miss; uint64_t **R; uint64_t *pivmask; int rank; int *plist; uint8_t *val; uint64_t *cb; } Eng;
static Eng *E_cache[MAXN + 1];
static Eng *eng_get(void) {
    if (E_cache[N]) return E_cache[N];
    Eng *E = calloc(1, sizeof *E); int k = D; E->k = k;
    int C = 0; for (uint32_t s = 0; s < L; s++) if (__builtin_popcount(s) <= k) C++;
    E->C = C; E->W = (C + 63) >> 6;
    E->mons = malloc(C * 4); C = 0;
    for (int d = 0; d <= k; d++) for (uint32_t s = 0; s < L; s++) if (__builtin_popcount(s) == d) E->mons[C++] = s;
    E->miss = calloc((size_t)N * E->W, 8);
    for (int j = 0; j < E->C; j++) for (int i = 0; i < N; i++) if (!((E->mons[j] >> i) & 1)) E->miss[(size_t)i * E->W + (j >> 6)] |= 1ULL << (j & 63);
    E->R = calloc(E->C, sizeof(uint64_t *));
    for (int j = 0; j < E->C; j++) E->R[j] = malloc(E->W * 8);
    E->pivmask = calloc(E->W, 8); E->plist = malloc(E->C * sizeof(int));
    E->val = malloc(L); E->cb = malloc(E->W * 8);
    E_cache[N] = E; return E;
}
static void zeta2(uint8_t *a) { for (int i = 0; i < N; i++) { uint32_t b = 1u << i; for (uint32_t m = 0; m < L; m++) if (m & b) a[m] ^= a[m ^ b]; } }
static int cmpint(const void *a, const void *b) { return *(const int *)a - *(const int *)b; }
static void extract(Eng *E) {
    int W = E->W; memset(E->cb, 0, W * 8); E->cb[0] = 1;
    int *pl = malloc((E->rank + 1) * sizeof(int)); memcpy(pl, E->plist, E->rank * sizeof(int));
    qsort(pl, E->rank, sizeof(int), cmpint);
    for (int t = 0; t < E->rank; t++) {
        int p = pl[t]; const uint64_t *r = E->R[p]; uint64_t par = 0;
        for (int i = 0; i <= (p >> 6); i++) par ^= r[i] & E->cb[i];
        if (__builtin_parityll(par)) E->cb[p >> 6] |= 1ULL << (p & 63);
    }
    free(pl);
    memset(E->val, 0, L);
    for (int j = 0; j < E->C; j++) E->val[E->mons[j]] = (E->cb[j >> 6] >> (j & 63)) & 1;
    zeta2(E->val);
}
static int insert(Eng *E, uint32_t x, uint64_t *a) {
    int W = E->W, C = E->C;
    for (int i = 0; i < W; i++) a[i] = ~0ULL;
    if (C & 63) a[W - 1] = (1ULL << (C & 63)) - 1;
    uint32_t m = (L - 1) ^ x;
    while (m) { const uint64_t *mk = E->miss + (size_t)__builtin_ctz(m) * W; for (int i = 0; i < W; i++) a[i] &= mk[i]; m &= m - 1; }
    for (int w = W - 1; w >= 0; w--) {
        for (;;) {
            uint64_t mm = a[w] & E->pivmask[w];
            if (!mm) break;
            int h = (w << 6) + 63 - __builtin_clzll(mm);
            const uint64_t *r = E->R[h];
            for (int i = 0; i <= w; i++) a[i] ^= r[i];
        }
        if (a[w]) {
            int h = (w << 6) + 63 - __builtin_clzll(a[w]);
            memcpy(E->R[h], a, W * 8); E->pivmask[w] |= 1ULL << (h & 63); E->plist[E->rank++] = h;
            return h == 0 ? 2 : 0;
        }
    }
    return 1;
}
/* Zl: nonzero points of Z, by weight. returns 1 if o2 <= D */
static uint32_t *Zl; static int nZ;
static int o2_le(void) {
    Eng *E = eng_get();
    memset(E->pivmask, 0, E->W * 8); E->rank = 0;
    if (nZ == 0) return 1;
    if (D == 0) return 0;
    uint64_t *a = malloc(E->W * 8);
    int B = 32;
    for (;;) {
        extract(E);
        int tried = 0;
        for (int i = 0; i < nZ && tried < B; i++) {
            uint32_t x = Zl[i];
            if (!E->val[x]) continue;
            tried++;
            if (insert(E, x, a) == 2) { free(a); return 0; }
        }
        if (!tried) { free(a); return 1; }
        if (B < 1024) B *= 2;
    }
}

/* ---------- F-types ---------- */
static int R_; static int frontier;
static int npar;                         /* r + r + r(r-1)/2 */
static int par[64];
static int Fval(const int *w) {
    int v = 0, p = 0;
    for (int b = 0; b < R_; b++) v += par[p++] * w[b];
    for (int b = 0; b < R_; b++) v += par[p++] * (w[b] * (w[b] - 1) / 2);
    for (int b = 0; b < R_; b++) for (int c = b + 1; c < R_; c++) v += par[p++] * w[b] * w[c];
    return v % 3;
}
static int sizes[MAXR];
static uint32_t *ptmp;
static int test_sizes(void) {
    N = 0; for (int b = 0; b < R_; b++) N += sizes[b];
    L = 1u << N;
    int off[MAXR + 1]; off[0] = 0; for (int b = 0; b < R_; b++) off[b + 1] = off[b] + sizes[b];
    nZ = 0;
    for (int wt = 1; wt <= N; wt++) for (uint32_t x = 1; x < L; x++) if (__builtin_popcount(x) == wt) {
        int w[MAXR];
        for (int b = 0; b < R_; b++) w[b] = __builtin_popcount((x >> off[b]) & ((1u << sizes[b]) - 1));
        if (Fval(w) == 0) Zl[nZ++] = x;
    }
    return o2_le();
}
/* canonical: params minimal over block permutations and scaling by 2 */
static void permute(const int *src, const int *pi, int sc, int *dst) {
    int p = 0;
    for (int b = 0; b < R_; b++) dst[b] = (src[pi[b]] * sc) % 3;
    for (int b = 0; b < R_; b++) dst[R_ + b] = (src[R_ + pi[b]] * sc) % 3;
    int idx[MAXR][MAXR]; p = 2 * R_;
    for (int b = 0; b < R_; b++) for (int c = b + 1; c < R_; c++) { idx[b][c] = idx[c][b] = p++; }
    p = 2 * R_;
    for (int b = 0; b < R_; b++) for (int c = b + 1; c < R_; c++) dst[p++] = (src[idx[pi[b]][pi[c]]] * sc) % 3;
}
static int perms[120][MAXR], nperm;
static void genperm(int *a, int k) {
    if (k == R_) { memcpy(perms[nperm++], a, sizeof(int) * R_); return; }
    for (int i = k; i < R_; i++) { int t = a[k]; a[k] = a[i]; a[i] = t; genperm(a, k + 1); t = a[k]; a[k] = a[i]; a[i] = t; }
}
static int is_canonical(void) {
    int img[64];
    for (int q = 0; q < nperm; q++) for (int sc = 1; sc <= 2; sc++) {
        permute(par, perms[q], sc, img);
        for (int i = 0; i < npar; i++) { if (img[i] < par[i]) return 0; if (img[i] > par[i]) break; }
    }
    return 1;
}

int main(int argc, char **argv) {
    if (argc < 4) { fprintf(stderr, "usage: blocksearch d r NMAX [SHARD NSHARDS]\n"); return 1; }
    D = atoi(argv[1]); R_ = atoi(argv[2]); int NMAX = atoi(argv[3]);
    int shard = argc > 5 ? atoi(argv[4]) : 0, nsh = argc > 5 ? atoi(argv[5]) : 1;
    frontier = getenv("FRONTIER") != NULL;
    npar = 2 * R_ + R_ * (R_ - 1) / 2;
    int id[MAXR]; for (int i = 0; i < R_; i++) id[i] = i; genperm(id, 0);
    Zl = malloc(sizeof(uint32_t) << NMAX);
    long total = 1; for (int i = 0; i < npar; i++) total *= 3;
    int best = -1; int bestsz[MAXR]; int bestpar[64];
    /* visited sizes: index in (NMAX+1)^R */
    long V = 1; for (int b = 0; b < R_; b++) V *= (NMAX + 1);
    uint8_t *vis = malloc(V);
    int *queue = malloc(sizeof(int) * V * MAXR);
    long cnt = 0;
    for (long t = 0; t < total; t++) {
        long u = t; for (int i = 0; i < npar; i++) { par[i] = u % 3; u /= 3; }
        if (!is_canonical()) continue;
        if ((cnt++ % nsh) != shard) continue;
        memset(vis, 0, V);
        int qh = 0, qt = 0, maxN = 0, maxsz[MAXR] = {0};
        for (int b = 0; b < R_; b++) queue[qt * MAXR + b] = 0; qt++; vis[0] = 1;
        while (qh < qt) {
            int cur[MAXR]; memcpy(cur, queue + qh * MAXR, sizeof(int) * R_); qh++;
            int n = 0; for (int b = 0; b < R_; b++) n += cur[b];
            if (n > maxN) { maxN = n; memcpy(maxsz, cur, sizeof(int) * R_); }
            if (n >= NMAX) continue;
            for (int b = 0; b < R_; b++) {
                int nx[MAXR]; memcpy(nx, cur, sizeof(int) * R_); nx[b]++;
                long key = 0; for (int c = R_ - 1; c >= 0; c--) key = key * (NMAX + 1) + nx[c];
                if (vis[key]) continue; vis[key] = 1;
                memcpy(sizes, nx, sizeof(int) * R_);
                if (test_sizes()) { memcpy(queue + qt * MAXR, nx, sizeof(int) * R_); qt++; }
                else if (frontier) {
                    /* minimal failing: every predecessor passes (is in the down-set) */
                    int minimal = 1;
                    for (int c = 0; c < R_ && minimal; c++) if (nx[c] > 0) {
                        int pv[MAXR]; memcpy(pv, nx, sizeof(int) * R_); pv[c]--;
                        long pk = 0; for (int e = R_ - 1; e >= 0; e--) pk = pk * (NMAX + 1) + pv[e];
                        int inq = 0;
                        for (int z = 0; z < qt && !inq; z++) if (!memcmp(queue + z * MAXR, pv, sizeof(int) * R_)) inq = 1;
                        if (!inq) minimal = 0;
                    }
                    if (minimal) {
                        printf("FRONTIER");
                        for (int c = 0; c < R_; c++) printf(" %d", nx[c]);
                        printf(" |");
                        for (int i = 0; i < npar; i++) printf(" %d", par[i]);
                        printf("\n");
                    }
                }
            }
        }
        printf("%d", maxN);
        for (int b = 0; b < R_; b++) printf(" %d", maxsz[b]);
        printf(" |");
        for (int i = 0; i < npar; i++) printf(" %d", par[i]);
        printf("\n"); fflush(stdout);
        if (maxN > best) { best = maxN; memcpy(bestsz, maxsz, sizeof bestsz); memcpy(bestpar, par, sizeof(int) * npar); }
    }
    printf("BEST d=%d r=%d N=%d sizes", D, R_, best);
    for (int b = 0; b < R_; b++) printf(" %d", bestsz[b]);
    printf(" params");
    for (int i = 0; i < npar; i++) printf(" %d", bestpar[i]);
    printf("\n");
    return 0;
}
