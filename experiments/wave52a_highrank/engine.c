/* Wave 52A high-rank search engine for M(d,2) pairs.
 *
 * Pair: F over F_3, deg <= 2, F(0)=0;  g = 1+h over F_2, deg(h) <= D, h(0)=0.
 * Escape: x != 0 with F(x)=0 and h(x)=0.
 *
 * Modes:
 *   joint   N D seed seconds rankmin avoidsupp   SA on (F,h)
 *   hfirst  N D seed seconds rankmin             SA on h, WalkSAT F on Z(h)
 *   fsolve  N D seed seconds rankmin             SA on F, ISD/exact decode of h
 *   hfile   N D path seconds                     F-search for a fixed h (masks)
 *   rank    N                                    read h masks on stdin, print rank
 *
 * On a 0-escape candidate writes HIT_*.json in the cwd.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <math.h>
#include <time.h>

#define MAXN 18
#define MAXNM 4096
#define MAXW 64

static int N, D, NX, NM, NW;
static uint32_t mons[MAXNM];
static int mdeg[MAXNM];
static uint8_t Fv[1 << MAXN], Hv[1 << MAXN];
static int lin[MAXN], Q[MAXN][MAXN];
static uint8_t hc[MAXNM];
static uint64_t rs = 0x9E3779B97F4A7C15ULL;

static inline uint64_t rnd(void) {
    rs ^= rs << 13; rs ^= rs >> 7; rs ^= rs << 17; return rs;
}
static inline double urand(void) {
    return (rnd() >> 11) * (1.0 / 9007199254740992.0);
}
static double now(void) {
    struct timespec ts; clock_gettime(CLOCK_MONOTONIC, &ts);
    return ts.tv_sec + 1e-9 * ts.tv_nsec;
}

static void build_mons(void) {
    NM = 0;
    for (uint32_t m = 1; m < (uint32_t)NX; m++) {
        int d = __builtin_popcount(m);
        if (d >= 1 && d <= D) { mons[NM] = m; mdeg[NM] = d; NM++; }
    }
    NW = (NM + 63) / 64;
}

static int polar_rank(void) {
    /* symplectic rank of the quadratic part of h */
    int A[MAXN][MAXN];
    memset(A, 0, sizeof A);
    for (int t = 0; t < NM; t++) if (hc[t] && mdeg[t] == 2) {
        uint32_t m = mons[t];
        int i = __builtin_ctz(m); int j = __builtin_ctz(m ^ (1u << i));
        A[i][j] ^= 1; A[j][i] ^= 1;
    }
    int r = 0;
    for (int c = 0; c < N; c++) {
        int piv = -1;
        for (int i = r; i < N; i++) if (A[i][c]) { piv = i; break; }
        if (piv < 0) continue;
        if (piv != r) for (int j = 0; j < N; j++) { int tmp = A[r][j]; A[r][j] = A[piv][j]; A[piv][j] = tmp; }
        for (int i = 0; i < N; i++) if (i != r && A[i][c])
            for (int j = 0; j < N; j++) A[i][j] ^= A[r][j];
        r++;
    }
    return r;
}

static int pfaffian4_nonzero(void) {
    /* any 4x4 principal Pfaffian of the quadratic part nonzero? */
    int B[MAXN][MAXN]; memset(B, 0, sizeof B);
    for (int t = 0; t < NM; t++) if (hc[t] && mdeg[t] == 2) {
        uint32_t m = mons[t];
        int i = __builtin_ctz(m); int j = __builtin_ctz(m ^ (1u << i));
        B[i][j] = B[j][i] = 1;
    }
    for (int a = 0; a < N; a++) for (int b = a + 1; b < N; b++)
    for (int c = b + 1; c < N; c++) for (int d = c + 1; d < N; d++) {
        int pf = (B[a][b] & B[c][d]) ^ (B[a][c] & B[b][d]) ^ (B[a][d] & B[b][c]);
        if (pf) return 1;
    }
    return 0;
}

static int cubic_deriv_rank_sum(void) {
    /* for D>=3: sum of polar ranks of quadratic derivatives D_i h (proxy) */
    if (D < 3) return polar_rank();
    int sum = 0;
    for (int v = 0; v < N; v++) {
        int A[MAXN][MAXN]; memset(A, 0, sizeof A);
        for (int t = 0; t < NM; t++) if (hc[t] && mdeg[t] == 3 && (mons[t] & (1u << v))) {
            uint32_t m = mons[t] ^ (1u << v);
            int i = __builtin_ctz(m); int j = __builtin_ctz(m ^ (1u << i));
            A[i][j] ^= 1; A[j][i] ^= 1;
        }
        int r = 0;
        for (int c = 0; c < N; c++) {
            int piv = -1;
            for (int i = r; i < N; i++) if (A[i][c]) { piv = i; break; }
            if (piv < 0) continue;
            if (piv != r) for (int j = 0; j < N; j++) { int tmp = A[r][j]; A[r][j] = A[piv][j]; A[piv][j] = tmp; }
            for (int i = 0; i < N; i++) if (i != r && A[i][c])
                for (int j = 0; j < N; j++) A[i][j] ^= A[r][j];
            r++;
        }
        sum += r;
    }
    return sum;
}

static int supp_contained(void) {
    /* 1 if every nonzero F monomial is an h monomial */
    uint8_t inh[1 << MAXN];
    memset(inh, 0, NX);
    for (int t = 0; t < NM; t++) if (hc[t]) inh[mons[t]] = 1;
    for (int i = 0; i < N; i++) if (lin[i] && !inh[1u << i]) return 0;
    for (int i = 0; i < N; i++) for (int j = i + 1; j < N; j++)
        if (Q[i][j] && !inh[(1u << i) | (1u << j)]) return 0;
    return 1;
}

static void recompute_F(void) {
    memset(Fv, 0, NX);
    for (uint32_t x = 1; x < (uint32_t)NX; x++) {
        int s = 0;
        for (int i = 0; i < N; i++) if (x >> i & 1) {
            s += lin[i];
            for (int j = i + 1; j < N; j++) if (x >> j & 1) s += Q[i][j];
        }
        Fv[x] = (uint8_t)(s % 3);
    }
}
static void recompute_H(void) {
    memset(Hv, 0, NX);
    for (uint32_t x = 1; x < (uint32_t)NX; x++) {
        int s = 0;
        for (int t = 0; t < NM; t++) if (hc[t] && (x & mons[t]) == mons[t]) s ^= 1;
        Hv[x] = (uint8_t)s;
    }
}

static long count_escapes(void) {
    long e = 0;
    for (uint32_t x = 1; x < (uint32_t)NX; x++) e += (Fv[x] == 0 && Hv[x] == 0);
    return e;
}

static void apply_F_mon(uint32_t m, int c) {
    uint32_t comp = ((uint32_t)NX - 1) & ~m, s = comp;
    for (;;) {
        uint32_t x = m | s;
        Fv[x] = (uint8_t)((Fv[x] + c) % 3);
        if (!s) break;
        s = (s - 1) & comp;
    }
}
static void apply_H_mon(uint32_t m) {
    uint32_t comp = ((uint32_t)NX - 1) & ~m, s = comp;
    for (;;) {
        uint32_t x = m | s;
        Hv[x] ^= 1;
        if (!s) break;
        s = (s - 1) & comp;
    }
}

static long delta_F_mon(uint32_t m, int c) {
    uint32_t comp = ((uint32_t)NX - 1) & ~m, s = comp; long d = 0;
    for (;;) {
        uint32_t x = m | s;
        if (Hv[x] == 0) {
            int b = (Fv[x] == 0);
            int nv = (Fv[x] + c) % 3;
            int a = (nv == 0);
            d += a - b;
        }
        if (!s) break;
        s = (s - 1) & comp;
    }
    return d;
}
static long delta_H_mon(uint32_t m) {
    uint32_t comp = ((uint32_t)NX - 1) & ~m, s = comp; long d = 0;
    for (;;) {
        uint32_t x = m | s;
        if (Fv[x] == 0) d += Hv[x] ? 1 : -1; /* flip h: if h was 0, escape dies; if h was 1, escape born */
        if (!s) break;
        s = (s - 1) & comp;
    }
    return d;
}

static void dump_json(const char *fn, long esc, int rank) {
    FILE *f = fopen(fn, "w");
    fprintf(f, "{\"N\": %d, \"d\": %d, \"s\": 2, \"escapes\": %ld, \"rank\": %d,\n", N, D, esc, rank);
    fprintf(f, " \"lin\": [");
    for (int i = 0; i < N; i++) fprintf(f, "%s%d", i ? ", " : "", lin[i]);
    fprintf(f, "],\n \"quad\": [");
    int first = 1;
    for (int i = 0; i < N; i++) for (int j = i + 1; j < N; j++) if (Q[i][j]) {
        fprintf(f, "%s[%d, %d, %d]", first ? "" : ", ", i, j, Q[i][j]); first = 0;
    }
    fprintf(f, "],\n \"g\": [");
    first = 1;
    for (int t = 0; t < NM; t++) if (hc[t]) {
        fprintf(f, "%s[", first ? "" : ", ");
        int ff = 1;
        for (int i = 0; i < N; i++) if (mons[t] >> i & 1) { fprintf(f, "%s%d", ff ? "" : ", ", i); ff = 0; }
        fprintf(f, "]"); first = 0;
    }
    fprintf(f, "]}\n");
    fclose(f);
}

static int mon_index(uint32_t m) {
    for (int t = 0; t < NM; t++) if (mons[t] == m) return t;
    return -1;
}

static void set_h_from_masks_file(const char *path) {
    memset(hc, 0, sizeof hc);
    FILE *f = fopen(path, "r");
    if (!f) { perror(path); exit(1); }
    unsigned v;
    while (fscanf(f, "%u", &v) == 1) {
        if (!v) continue;
        int t = mon_index(v);
        if (t < 0) { fprintf(stderr, "mask %u not a deg<=%d monomial\n", v, D); exit(1); }
        hc[t] = 1;
    }
    fclose(f);
}

static void random_F(void) {
    memset(lin, 0, sizeof lin); memset(Q, 0, sizeof Q);
    for (int i = 0; i < N; i++) lin[i] = rnd() % 3;
    for (int i = 0; i < N; i++) for (int j = i + 1; j < N; j++) Q[i][j] = rnd() % 3;
}
static void random_h_rank(int rankmin) {
    for (int tries = 0; tries < 10000; tries++) {
        memset(hc, 0, sizeof hc);
        for (int t = 0; t < NM; t++) hc[t] = (rnd() & 1);
        if (D < 2 || polar_rank() >= rankmin) return;
    }
}

static void seed_squares_F(void) {
    /* F = (sum_{i<N-2} x_i)^2 + (x_{N-2}+x_{N-1})^2 */
    memset(lin, 0, sizeof lin); memset(Q, 0, sizeof Q);
    int n = N - 2;
    for (int i = 0; i < N; i++) lin[i] = 1;
    for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) Q[i][j] = 2;
    Q[N - 2][N - 1] = 2;
}

static void seed_bent_h(void) {
    memset(hc, 0, sizeof hc);
    for (int i = 0; i + 1 < N; i += 2) {
        int t = mon_index((1u << i) | (1u << (i + 1)));
        if (t >= 0) hc[t] = 1;
    }
}

/* ---------- F WalkSAT / SA given fixed h ---------- */
static long search_F_given_h(double secs, int seed_kind) {
    if (seed_kind == 1) seed_squares_F();
    else random_F();
    recompute_F();
    long E = count_escapes(), best = E;
    int blin[MAXN], bQ[MAXN][MAXN];
    memcpy(blin, lin, sizeof lin); memcpy(bQ, Q, sizeof Q);
    double T = 1.5, t0 = now(); long it = 0;
    uint32_t Fm[MAXN + MAXN * MAXN]; int nFm = 0;
    for (int i = 0; i < N; i++) Fm[nFm++] = 1u << i;
    for (int i = 0; i < N; i++) for (int j = i + 1; j < N; j++) Fm[nFm++] = (1u << i) | (1u << j);

    /* collect escapes occasionally for WalkSAT */
    uint32_t *esc = malloc(4 * NX);
    while (now() - t0 < secs) {
        it++;
        if (E == 0) break;
        if ((it & 7) == 0) {
            /* WalkSAT: pick an escape, try all F monomials that hit it */
            int ne = 0;
            for (uint32_t x = 1; x < (uint32_t)NX; x++) if (Fv[x] == 0 && Hv[x] == 0) esc[ne++] = x;
            if (!ne) { E = 0; break; }
            uint32_t x = esc[rnd() % ne];
            long bestd = 1 << 30; uint32_t bestm = 0; int bestc = 1;
            for (int u = 0; u < nFm; u++) if ((x & Fm[u]) == Fm[u]) {
                for (int c = 1; c <= 2; c++) {
                    long d = delta_F_mon(Fm[u], c);
                    if (d < bestd) { bestd = d; bestm = Fm[u]; bestc = c; }
                }
            }
            if (bestm && (bestd <= 0 || urand() < exp(-bestd / T))) {
                apply_F_mon(bestm, bestc); E += bestd;
                int pc = __builtin_popcount(bestm);
                if (pc == 1) { int i = __builtin_ctz(bestm); lin[i] = (lin[i] + bestc) % 3; }
                else {
                    int i = __builtin_ctz(bestm); int j = __builtin_ctz(bestm ^ (1u << i));
                    Q[i][j] = (Q[i][j] + bestc) % 3;
                }
            }
        } else {
            int u = rnd() % nFm; int c = 1 + rnd() % 2;
            long d = delta_F_mon(Fm[u], c);
            if (d <= 0 || urand() < exp(-d / T)) {
                apply_F_mon(Fm[u], c); E += d;
                int pc = __builtin_popcount(Fm[u]);
                if (pc == 1) { int i = __builtin_ctz(Fm[u]); lin[i] = (lin[i] + c) % 3; }
                else {
                    int i = __builtin_ctz(Fm[u]); int j = __builtin_ctz(Fm[u] ^ (1u << i));
                    Q[i][j] = (Q[i][j] + c) % 3;
                }
            }
        }
        T *= 0.99995; if (T < 0.05) T = 1.2;
        if (E < best) {
            best = E; memcpy(blin, lin, sizeof lin); memcpy(bQ, Q, sizeof Q);
        }
    }
    memcpy(lin, blin, sizeof lin); memcpy(Q, bQ, sizeof Q); recompute_F();
    free(esc);
    return count_escapes();
}

/* ---------- F2 linear algebra for h given F ---------- */
static int eval_h_coeff(const uint64_t *c, uint32_t x) {
    int par = 0;
    for (int k = 0; k < NM; k++) if ((c[k >> 6] >> (k & 63)) & 1)
        if ((x & mons[k]) == mons[k]) par ^= 1;
    return par;
}

static int gauss_decode(uint32_t *Z, int nz, uint8_t *hout, int R, int *esc_out) {
    /* Exact F2 solve of h(x)=1 on Z, plus ISD restarts for a low-escape interpolant.
       If the system is consistent, also searches a small kernel for higher polar rank. */
    static uint64_t row[1 << 16][MAXW];
    static uint64_t basis[MAXNM][MAXW];
    static int bpiv[MAXNM], brhs[MAXNM];
    static uint64_t kern[16][MAXW];
    if (nz > (1 << 16)) nz = 1 << 16;
    for (int t = 0; t < nz; t++) {
        memset(row[t], 0, NW * 8);
        uint32_t x = Z[t];
        for (int k = 0; k < NM; k++) if ((x & mons[k]) == mons[k])
            row[t][k >> 6] |= 1ULL << (k & 63);
    }

    /* deterministic elimination for consistency + particular solution + kernel */
    int nb = 0, inconsistent = 0;
    uint8_t usedpiv[MAXNM]; memset(usedpiv, 0, NM);
    for (int t = 0; t < nz; t++) {
        uint64_t r[MAXW]; memcpy(r, row[t], NW * 8); int rhs = 1;
        for (int b = 0; b < nb; b++) if (r[bpiv[b] >> 6] >> (bpiv[b] & 63) & 1) {
            for (int w = 0; w < NW; w++) r[w] ^= basis[b][w];
            rhs ^= brhs[b];
        }
        int p = -1;
        for (int w = 0; w < NW && p < 0; w++) if (r[w]) p = w * 64 + __builtin_ctzll(r[w]);
        if (p < 0) { if (rhs) inconsistent = 1; continue; }
        for (int b = 0; b < nb; b++) if (basis[b][p >> 6] >> (p & 63) & 1) {
            for (int w = 0; w < NW; w++) basis[b][w] ^= r[w];
            brhs[b] ^= rhs;
        }
        memcpy(basis[nb], r, NW * 8); bpiv[nb] = p; brhs[nb] = rhs; usedpiv[p] = 1; nb++;
    }
    uint64_t bestc[MAXW]; memset(bestc, 0, sizeof bestc);
    int best = nz + 1;
    if (!inconsistent) {
        uint64_t part[MAXW]; memset(part, 0, sizeof part);
        for (int b = 0; b < nb; b++) if (brhs[b]) part[bpiv[b] >> 6] |= 1ULL << (bpiv[b] & 63);
        memcpy(bestc, part, NW * 8); best = 0;
        /* kernel basis */
        int nk = 0;
        for (int f = 0; f < NM && nk < 16; f++) if (!usedpiv[f]) {
            memset(kern[nk], 0, NW * 8);
            kern[nk][f >> 6] |= 1ULL << (f & 63);
            for (int b = 0; b < nb; b++) if (basis[b][f >> 6] >> (f & 63) & 1)
                kern[nk][bpiv[b] >> 6] |= 1ULL << (bpiv[b] & 63);
            nk++;
        }
        /* prefer a high-rank interpolant when several exist */
        memset(hc, 0, NM);
        for (int k = 0; k < NM; k++) hc[k] = (bestc[k >> 6] >> (k & 63)) & 1;
        int best_rk = polar_rank();
        int trials_k = (nk <= 10) ? (1 << nk) : 256;
        for (int mask = 1; mask < trials_k; mask++) {
            uint64_t c[MAXW]; memcpy(c, part, NW * 8);
            if (nk <= 10) {
                for (int i = 0; i < nk; i++) if (mask >> i & 1)
                    for (int w = 0; w < NW; w++) c[w] ^= kern[i][w];
            } else {
                for (int i = 0; i < nk; i++) if (rnd() & 1)
                    for (int w = 0; w < NW; w++) c[w] ^= kern[i][w];
            }
            memset(hc, 0, NM);
            for (int k = 0; k < NM; k++) hc[k] = (c[k >> 6] >> (k & 63)) & 1;
            int rk = polar_rank();
            if (rk > best_rk) { best_rk = rk; memcpy(bestc, c, NW * 8); }
        }
        goto done;
    }

    /* inconsistent: ISD for approximate min escapes */
    for (int trial = 0; trial < R; trial++) {
        for (int t = nz - 1; t > 0; t--) {
            int j = rnd() % (t + 1);
            uint32_t tmp = Z[t]; Z[t] = Z[j]; Z[j] = tmp;
            uint64_t tr[MAXW]; memcpy(tr, row[t], NW * 8); memcpy(row[t], row[j], NW * 8); memcpy(row[j], tr, NW * 8);
        }
        nb = 0;
        for (int t = 0; t < nz; t++) {
            uint64_t r[MAXW]; memcpy(r, row[t], NW * 8); int rhs = 1;
            for (int b = 0; b < nb; b++) if (r[bpiv[b] >> 6] >> (bpiv[b] & 63) & 1) {
                for (int w = 0; w < NW; w++) r[w] ^= basis[b][w];
                rhs ^= brhs[b];
            }
            int p = -1;
            for (int w = 0; w < NW && p < 0; w++) if (r[w]) p = w * 64 + __builtin_ctzll(r[w]);
            if (p < 0) continue;
            for (int b = 0; b < nb; b++) if (basis[b][p >> 6] >> (p & 63) & 1) {
                for (int w = 0; w < NW; w++) basis[b][w] ^= r[w];
                brhs[b] ^= rhs;
            }
            memcpy(basis[nb], r, NW * 8); bpiv[nb] = p; brhs[nb] = rhs; nb++;
            if (nb == NM) break;
        }
        uint64_t c[MAXW]; memset(c, 0, sizeof c);
        for (int b = 0; b < nb; b++) if (brhs[b]) c[bpiv[b] >> 6] |= 1ULL << (bpiv[b] & 63);
        int e = 0;
        for (int t = 0; t < nz; t++) e += (eval_h_coeff(c, Z[t]) == 0);
        if (e < best) { best = e; memcpy(bestc, c, NW * 8); }
        if (best == 0) break;
    }
done:
    memset(hout, 0, NM);
    for (int k = 0; k < NM; k++) hout[k] = (bestc[k >> 6] >> (k & 63)) & 1;
    *esc_out = best;
    return best == 0;
}

static int collect_Z_F(uint32_t *Z) {
    int nz = 0;
    for (uint32_t x = 1; x < (uint32_t)NX; x++) if (Fv[x] == 0) Z[nz++] = x;
    return nz;
}

/* ---------- modes ---------- */
static int rankmin_ok(int rankmin) {
    if (D <= 1) return 1;
    if (D == 2) return polar_rank() >= rankmin;
    /* cubics/quartics: require high derivative-rank proxy and polar rank of quadratic part */
    int pr = polar_rank();
    int ds = cubic_deriv_rank_sum();
    return (pr >= rankmin) || (ds >= rankmin * N);
}

static int maybe_hit(long E, int rankmin, int avoidsupp, const char *tag, int seed) {
    if (E != 0) return 0;
    int rk = polar_rank();
    if (avoidsupp && supp_contained()) {
        fprintf(stderr, "note: 0-escape but supp(F) subset supp(g); recording anyway\n");
    }
    char fn[128];
    sprintf(fn, "HIT_%s_N%d_D%d_s%d.json", tag, N, D, seed);
    dump_json(fn, E, rk);
    printf("HIT %s N=%d D=%d seed=%d rank=%d rankmin=%d supp_contained=%d file=%s\n",
           tag, N, D, seed, rk, rankmin, supp_contained(), fn);
    fflush(stdout);
    return 1;
}

static int mode_joint(int seed, double secs, int rankmin, int avoidsupp) {
    rs ^= (uint64_t)seed * 0xD1B54A32D192ED03ULL; for (int i = 0; i < 20; i++) rnd();
    if (seed % 3 == 0) { seed_squares_F(); seed_bent_h(); }
    else if (seed % 3 == 1) { random_F(); seed_bent_h(); }
    else { random_F(); random_h_rank(rankmin); }
    /* ensure rank */
    if (D == 2 && polar_rank() < rankmin) random_h_rank(rankmin);
    recompute_F(); recompute_H();
    long E = count_escapes(), best = E;
    double T = 2.0, t0 = now(); long it = 0;
    int last_report_best = (int)best;
    while (now() - t0 < secs) {
        it++;
        double r = urand();
        if (r < 0.45) {
            int t = rnd() % NM;
            /* tentative rank check */
            hc[t] ^= 1;
            int ok = rankmin_ok(rankmin);
            hc[t] ^= 1;
            if (!ok) continue;
            long d = delta_H_mon(mons[t]);
            if (d <= 0 || urand() < exp(-d / T)) {
                apply_H_mon(mons[t]); hc[t] ^= 1; E += d;
            }
        } else {
            uint32_t m; int c = 1 + rnd() % 2;
            if (r < 0.60) { int i = rnd() % N; m = 1u << i; }
            else {
                int i = rnd() % N, j = rnd() % N; if (i == j) continue;
                if (i > j) { int tmp = i; i = j; j = tmp; }
                m = (1u << i) | (1u << j);
            }
            long d = delta_F_mon(m, c);
            if (avoidsupp && d < 0) {
                /* mild penalty: skip some moves that increase support containment? skip */
            }
            if (d <= 0 || urand() < exp(-d / T)) {
                apply_F_mon(m, c); E += d;
                if (__builtin_popcount(m) == 1) { int i = __builtin_ctz(m); lin[i] = (lin[i] + c) % 3; }
                else {
                    int i = __builtin_ctz(m); int j = __builtin_ctz(m ^ (1u << i));
                    Q[i][j] = (Q[i][j] + c) % 3;
                }
            }
        }
        T *= 0.999992; if (T < 0.08) T = 1.6;
        if (E < best) best = E;
        if (E == 0) { maybe_hit(E, rankmin, avoidsupp, "joint", seed); return 0; }
        if ((it & 0x3ffff) == 0 && best < last_report_best) {
            printf("joint N=%d D=%d seed=%d it=%ld best=%ld rank=%d t=%.1f\n",
                   N, D, seed, it, best, polar_rank(), now() - t0);
            fflush(stdout); last_report_best = (int)best;
        }
    }
    printf("DONE joint N=%d D=%d seed=%d its=%ld best_escapes=%ld rank=%d pf4=%d supp=%d\n",
           N, D, seed, it, best, polar_rank(), D == 2 ? pfaffian4_nonzero() : -1, supp_contained());
    char fn[128]; sprintf(fn, "best_joint_N%d_D%d_s%d.json", N, D, seed);
    dump_json(fn, best, polar_rank());
    return 0;
}

static int mode_hfirst(int seed, double secs, int rankmin) {
    rs ^= (uint64_t)seed * 0xD1B54A32D192ED03ULL; for (int i = 0; i < 20; i++) rnd();
    if (seed % 2 == 0) seed_bent_h(); else random_h_rank(rankmin);
    if (D == 2 && polar_rank() < rankmin) random_h_rank(rankmin);
    recompute_H();
    double t0 = now();
    long best = NX;
    int stall = 0;
    /* initial F search */
    double slice = secs < 8 ? secs / 4 : 1.5;
    while (now() - t0 < secs) {
        double left = secs - (now() - t0);
        double use = left < slice ? left : slice;
        if (use < 0.05) break;
        long e = search_F_given_h(use, stall % 2);
        if (e < best) {
            best = e;
            printf("hfirst N=%d D=%d seed=%d best=%ld rank=%d |Z|=", N, D, seed, best, polar_rank());
            int z = 0; for (uint32_t x = 1; x < (uint32_t)NX; x++) z += (Hv[x] == 0);
            printf("%d t=%.1f\n", z, now() - t0); fflush(stdout);
            char fn[128]; sprintf(fn, "best_hfirst_N%d_D%d_s%d.json", N, D, seed);
            dump_json(fn, best, polar_rank());
            stall = 0;
        } else stall++;
        if (e == 0) { maybe_hit(0, rankmin, 0, "hfirst", seed); return 0; }
        /* mutate h, keep rank */
        int flips = 1 + (rnd() % 3);
        uint8_t backup[MAXNM]; memcpy(backup, hc, NM);
        for (int f = 0; f < flips; f++) {
            int t = rnd() % NM; hc[t] ^= 1;
        }
        if (!rankmin_ok(rankmin)) memcpy(hc, backup, NM);
        recompute_H();
        if (stall > 12) { random_h_rank(rankmin); recompute_H(); stall = 0; }
    }
    printf("DONE hfirst N=%d D=%d seed=%d best_escapes=%ld rank=%d\n", N, D, seed, best, polar_rank());
    return 0;
}

static int mode_fsolve(int seed, double secs, int rankmin) {
    rs ^= (uint64_t)seed * 0xD1B54A32D192ED03ULL; for (int i = 0; i < 20; i++) rnd();
    if (seed % 2 == 0) seed_squares_F(); else random_F();
    recompute_F();
    uint32_t *Z = malloc(4 * NX);
    uint8_t hout[MAXNM];
    int nz = collect_Z_F(Z);
    int esc; gauss_decode(Z, nz, hout, 12, &esc);
    memcpy(hc, hout, NM); recompute_H();
    long best = esc, cur = esc;
    printf("fsolve N=%d D=%d seed=%d it=0 best=%ld |Z|=%d rank=%d\n",
           N, D, seed, best, nz, polar_rank()); fflush(stdout);
    if (cur == 0) {
        maybe_hit(0, rankmin, 0, "fsolve", seed);
        free(Z); return 0;
    }
    double T = 2.0, t0 = now(); long it = 0;
    int blin[MAXN], bQ[MAXN][MAXN]; uint8_t bhc[MAXNM];
    memcpy(blin, lin, sizeof lin); memcpy(bQ, Q, sizeof Q); memcpy(bhc, hc, NM);
    while (now() - t0 < secs) {
        it++;
        uint32_t m; int c = 1 + rnd() % 2;
        if (rnd() % 5 == 0) { int i = rnd() % N; m = 1u << i; }
        else {
            int i = rnd() % N, j = rnd() % N; if (i == j) continue;
            if (i > j) { int tmp = i; i = j; j = tmp; }
            m = (1u << i) | (1u << j);
        }
        apply_F_mon(m, c);
        if (__builtin_popcount(m) == 1) { int i = __builtin_ctz(m); lin[i] = (lin[i] + c) % 3; }
        else {
            int i = __builtin_ctz(m); int j = __builtin_ctz(m ^ (1u << i));
            Q[i][j] = (Q[i][j] + c) % 3;
        }
        nz = collect_Z_F(Z);
        gauss_decode(Z, nz, hout, 8, &esc);
        if (esc < cur || urand() < exp((cur - esc) / T)) {
            cur = esc; memcpy(hc, hout, NM);
            if (cur < best) {
                best = cur;
                memcpy(blin, lin, sizeof lin); memcpy(bQ, Q, sizeof Q); memcpy(bhc, hc, NM);
                printf("fsolve N=%d D=%d seed=%d it=%ld best=%ld |Z|=%d t=%.1f\n",
                       N, D, seed, it, best, nz, now() - t0); fflush(stdout);
            }
        } else {
            /* undo F */
            int uc = (3 - c) % 3;
            apply_F_mon(m, uc);
            if (__builtin_popcount(m) == 1) { int i = __builtin_ctz(m); lin[i] = (lin[i] + uc) % 3; }
            else {
                int i = __builtin_ctz(m); int j = __builtin_ctz(m ^ (1u << i));
                Q[i][j] = (Q[i][j] + uc) % 3;
            }
        }
        T *= 0.9992; if (T < 0.12) T = 1.8;
        if (cur == 0) {
            recompute_H(); recompute_F();
            maybe_hit(0, rankmin, 0, "fsolve", seed);
            free(Z); return 0;
        }
    }
    memcpy(lin, blin, sizeof lin); memcpy(Q, bQ, sizeof Q); memcpy(hc, bhc, NM);
    recompute_F(); recompute_H();
    printf("DONE fsolve N=%d D=%d seed=%d its=%ld best_escapes=%ld rank=%d counted=%ld\n",
           N, D, seed, it, best, polar_rank(), count_escapes());
    char fn[128]; sprintf(fn, "best_fsolve_N%d_D%d_s%d.json", N, D, seed);
    dump_json(fn, best, polar_rank());
    free(Z);
    return 0;
}

static int mode_hfile(const char *path, double secs, int seed) {
    rs ^= (uint64_t)seed * 0xD1B54A32D192ED03ULL; for (int i = 0; i < 20; i++) rnd();
    set_h_from_masks_file(path);
    recompute_H();
    int z = 0; for (uint32_t x = 1; x < (uint32_t)NX; x++) z += (Hv[x] == 0);
    long e = search_F_given_h(secs, seed % 2);
    printf("DONE hfile N=%d D=%d seed=%d escapes=%ld rank=%d |Z|=%d pf4=%d file=%s\n",
           N, D, seed, e, polar_rank(), z, D == 2 ? pfaffian4_nonzero() : -1, path);
    char fn[128]; sprintf(fn, "best_hfile_N%d_D%d_s%d.json", N, D, seed);
    dump_json(fn, e, polar_rank());
    if (e == 0) maybe_hit(0, 0, 0, "hfile", seed);
    return 0;
}

int main(int argc, char **argv) {
    if (argc < 2) {
        fprintf(stderr, "usage: engine MODE ...\n"); return 1;
    }
    const char *mode = argv[1];
    if (!strcmp(mode, "joint") && argc >= 8) {
        N = atoi(argv[2]); D = atoi(argv[3]); int seed = atoi(argv[4]);
        double secs = atof(argv[5]); int rankmin = atoi(argv[6]); int avoid = atoi(argv[7]);
        NX = 1 << N; build_mons();
        return mode_joint(seed, secs, rankmin, avoid);
    }
    if (!strcmp(mode, "hfirst") && argc >= 7) {
        N = atoi(argv[2]); D = atoi(argv[3]); int seed = atoi(argv[4]);
        double secs = atof(argv[5]); int rankmin = atoi(argv[6]);
        NX = 1 << N; build_mons();
        return mode_hfirst(seed, secs, rankmin);
    }
    if (!strcmp(mode, "fsolve") && argc >= 7) {
        N = atoi(argv[2]); D = atoi(argv[3]); int seed = atoi(argv[4]);
        double secs = atof(argv[5]); int rankmin = atoi(argv[6]);
        NX = 1 << N; build_mons();
        return mode_fsolve(seed, secs, rankmin);
    }
    if (!strcmp(mode, "hfile") && argc >= 7) {
        N = atoi(argv[2]); D = atoi(argv[3]); const char *path = argv[4];
        double secs = atof(argv[5]); int seed = atoi(argv[6]);
        NX = 1 << N; build_mons();
        return mode_hfile(path, secs, seed);
    }
    fprintf(stderr, "bad args\n");
    return 1;
}
