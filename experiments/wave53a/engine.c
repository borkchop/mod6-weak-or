/* Wave 53A: non-binary Z/6Z matching-vector search engine.
 *
 * Modes:
 *   exact N TIMELIMIT_MS          branch-and-bound maximum family, n<=3
 *   greedy N RESTARTS SEED ALPHA  randomized greedy, ALPHA in {2,3,4,6}
 *   anneal N STEPS SEED           ruin-and-recreate from a greedy seed
 *   insert FILE                   exhaustive/sampled isotropic insertion
 *   check FILE                    verify a stored family
 *
 * Family file format:
 *   m M
 *   M lines of m left coordinates
 *   M lines of m right coordinates
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

static int NDIM;
static int NVEC;
static int ALPHA = 6;

static inline int mod6(int x) {
    x %= 6;
    return x < 0 ? x + 6 : x;
}

static uint64_t rng_state = 1;
static uint64_t rng_u64(void) {
    uint64_t x = rng_state;
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    rng_state = x;
    return x;
}
static int rng_int(int m) { return (int)(rng_u64() % (uint64_t)m); }

static void decode(int idx, int *v) {
    for (int i = 0; i < NDIM; ++i) {
        v[i] = idx % 6;
        idx /= 6;
    }
}

static int encode(const int *v) {
    int idx = 0, p = 1;
    for (int i = 0; i < NDIM; ++i) {
        idx += v[i] * p;
        p *= 6;
    }
    return idx;
}

static int ip_vec(const int *a, const int *b) {
    int s = 0;
    for (int i = 0; i < NDIM; ++i) s += a[i] * b[i];
    return mod6(s);
}

static int ip_idx(int a, int b) {
    int s = 0;
    for (int i = 0; i < NDIM; ++i) {
        s += (a % 6) * (b % 6);
        a /= 6;
        b /= 6;
    }
    return mod6(s);
}

static int in_alpha(int idx, int alpha) {
    if (alpha >= 6) return 1;
    for (int i = 0; i < NDIM; ++i) {
        int c = idx % 6;
        if (c >= alpha) return 0;
        idx /= 6;
    }
    return 1;
}

static int is_zero(int idx) { return idx == 0; }

/* ---------- family storage ---------- */
typedef struct {
    int m, M;
    int *U; /* M * m */
    int *V;
} Family;

static void family_free(Family *f) {
    free(f->U);
    free(f->V);
    f->U = f->V = NULL;
}

static int load_family(const char *path, Family *f) {
    FILE *fp = fopen(path, "r");
    if (!fp) return 0;
    if (fscanf(fp, "%d %d", &f->m, &f->M) != 2) {
        fclose(fp);
        return 0;
    }
    f->U = calloc((size_t)f->M * f->m, sizeof(int));
    f->V = calloc((size_t)f->M * f->m, sizeof(int));
    for (int i = 0; i < f->M; ++i)
        for (int k = 0; k < f->m; ++k)
            if (fscanf(fp, "%d", &f->U[i * f->m + k]) != 1) {
                fclose(fp);
                return 0;
            }
    for (int i = 0; i < f->M; ++i)
        for (int k = 0; k < f->m; ++k)
            if (fscanf(fp, "%d", &f->V[i * f->m + k]) != 1) {
                fclose(fp);
                return 0;
            }
    fclose(fp);
    return 1;
}

static void save_family(const char *path, int m, int M, int *U, int *V) {
    FILE *fp = fopen(path, "w");
    fprintf(fp, "%d %d\n", m, M);
    for (int i = 0; i < M; ++i) {
        for (int k = 0; k < m; ++k) fprintf(fp, "%d%c", U[i * m + k], k + 1 == m ? '\n' : ' ');
    }
    for (int i = 0; i < M; ++i) {
        for (int k = 0; k < m; ++k) fprintf(fp, "%d%c", V[i * m + k], k + 1 == m ? '\n' : ' ');
    }
    fclose(fp);
}

static int check_family_uv(int m, int M, const int *U, const int *V) {
    for (int i = 0; i < M; ++i) {
        int d = 0;
        for (int k = 0; k < m; ++k) d += U[i * m + k] * V[i * m + k];
        if (mod6(d) != 0) return 0;
        for (int j = 0; j < M; ++j) {
            if (i == j) continue;
            int s = 0;
            for (int k = 0; k < m; ++k) s += U[i * m + k] * V[j * m + k];
            if (mod6(s) == 0) return 0;
        }
    }
    /* distinct sides */
    for (int i = 0; i < M; ++i)
        for (int j = i + 1; j < M; ++j) {
            int sameU = 1, sameV = 1;
            for (int k = 0; k < m; ++k) {
                if (U[i * m + k] != U[j * m + k]) sameU = 0;
                if (V[i * m + k] != V[j * m + k]) sameV = 0;
            }
            if (sameU || sameV) return 0;
        }
    return 1;
}

/* ---------- exact clique search on isotropic pairs, n<=3 ---------- */
static int now_ms_from(clock_t t0) {
    return (int)((clock() - t0) * 1000 / CLOCKS_PER_SEC);
}

typedef struct {
    int nwords;
    int np;
    int *pu, *pv;
    uint64_t *adj; /* np * nwords */
    int best;
    int *best_clique;
    int cur_sz;
    int *cur;
    int timed;
    int limit_ms;
    clock_t t0;
} CliqueCtx;

static inline int adj_test(const CliqueCtx *c, int i, int j) {
    return (c->adj[i * c->nwords + (j >> 6)] >> (j & 63)) & 1u;
}
static inline void adj_set(CliqueCtx *c, int i, int j) {
    c->adj[i * c->nwords + (j >> 6)] |= 1ull << (j & 63);
}

static int compat_pairs(int u, int v, int uu, int vv) {
    if (u == uu || v == vv) return 0;
    if (ip_idx(u, vv) == 0 || ip_idx(uu, v) == 0) return 0;
    return 1;
}

static int color_bound(CliqueCtx *c, const uint64_t *P, int *order, int *colors) {
    /* Greedy coloring of P. Returns number of vertices placed; colors are 1..k. */
    int n = 0;
    uint64_t avail_store[8];
    /* collect vertices */
    int verts[512];
    int nv = 0;
    for (int i = 0; i < c->np; ++i)
        if ((P[i >> 6] >> (i & 63)) & 1u) verts[nv++] = i;
    int maxc = 0;
    uint64_t uncolored_init[8];
    int nw = c->nwords;
    for (int w = 0; w < nw; ++w) uncolored_init[w] = P[w];
    (void)avail_store;
    for (int col = 1; nv > 0; ++col) {
        uint64_t forbidden[8] = {0};
        int kept = 0;
        for (int t = 0; t < nv; ++t) {
            int v = verts[t];
            if ((forbidden[v >> 6] >> (v & 63)) & 1u) {
                verts[kept++] = v;
                continue;
            }
            order[n] = v;
            colors[n] = col;
            n++;
            for (int w = 0; w < nw; ++w)
                forbidden[w] |= c->adj[v * nw + w];
        }
        nv = kept;
        if (col > maxc) maxc = col;
        if (col > 400) break;
    }
    return maxc;
}

static void bk_fast(CliqueCtx *c, uint64_t *stackP, int depth) {
    if (c->timed) return;
    if ((depth & 255) == 0 && c->limit_ms > 0 && now_ms_from(c->t0) > c->limit_ms) {
        c->timed = 1;
        return;
    }
    uint64_t *P = stackP + depth * c->nwords;
    int pcount = 0;
    for (int w = 0; w < c->nwords; ++w) pcount += __builtin_popcountll(P[w]);
    if (pcount == 0) {
        if (c->cur_sz > c->best) {
            c->best = c->cur_sz;
            memcpy(c->best_clique, c->cur, sizeof(int) * c->cur_sz);
        }
        return;
    }
    if (c->cur_sz + pcount <= c->best) return;

    int order[512], colors[512];
    int norder = 0;
    /* rebuild order via coloring */
    int verts[512];
    int nv = 0;
    for (int i = 0; i < c->np; ++i)
        if ((P[i >> 6] >> (i & 63)) & 1u) verts[nv++] = i;
    for (int col = 1; nv > 0; ++col) {
        uint64_t forbidden[8] = {0};
        int kept = 0;
        for (int t = 0; t < nv; ++t) {
            int v = verts[t];
            if ((forbidden[v >> 6] >> (v & 63)) & 1u) {
                verts[kept++] = v;
                continue;
            }
            order[norder] = v;
            colors[norder] = col;
            norder++;
            for (int w = 0; w < c->nwords; ++w)
                forbidden[w] |= c->adj[v * c->nwords + w];
        }
        nv = kept;
    }
    if (c->cur_sz + colors[norder - 1] <= c->best) return;

    for (int idx = norder - 1; idx >= 0; --idx) {
        if (c->cur_sz + colors[idx] <= c->best) return;
        int v = order[idx];
        uint64_t *P2 = stackP + (depth + 1) * c->nwords;
        int any = 0;
        for (int w = 0; w < c->nwords; ++w) {
            P2[w] = P[w] & c->adj[v * c->nwords + w];
            if (P2[w]) any = 1;
        }
        c->cur[c->cur_sz++] = v;
        if (!any) {
            if (c->cur_sz > c->best) {
                c->best = c->cur_sz;
                memcpy(c->best_clique, c->cur, sizeof(int) * c->cur_sz);
            }
        } else {
            bk_fast(c, stackP, depth + 1);
        }
        c->cur_sz--;
        P[v >> 6] &= ~(1ull << (v & 63));
        if (c->timed) return;
    }
}

/* Bitset backtracking for n<=2 (NVEC<=36). */
static int BS_n, BS_best, BS_timed, BS_limit;
static clock_t BS_t0;
static uint64_t BS_usedU, BS_usedV;
static int BS_curU[64], BS_curV[64], BS_curM;
static int BS_bestU[64], BS_bestV[64];
static uint64_t BS_partner[64]; /* bit v set if u·v=0 and v nonzero */

static int bs_popcount(uint64_t x) { return __builtin_popcountll(x); }

static int bs_compatible(int u, int v) {
    for (int i = 0; i < BS_curM; ++i) {
        if (ip_idx(u, BS_curV[i]) == 0 || ip_idx(BS_curU[i], v) == 0) return 0;
    }
    return 1;
}

static void bs_rec(void) {
    if (BS_timed) return;
    if (BS_limit > 0 && now_ms_from(BS_t0) > BS_limit) {
        BS_timed = 1;
        return;
    }
    if (BS_curM > BS_best) {
        BS_best = BS_curM;
        memcpy(BS_bestU, BS_curU, sizeof(int) * BS_curM);
        memcpy(BS_bestV, BS_curV, sizeof(int) * BS_curM);
    }
    uint64_t all = (NVEC >= 64) ? ~0ull : ((1ull << NVEC) - 1ull);
    uint64_t freeU = all & ~BS_usedU & ~1ull; /* exclude 0 */
    uint64_t freeV = all & ~BS_usedV & ~1ull;
    int remain = bs_popcount(freeU);
    int remainV = bs_popcount(freeV);
    if (remainV < remain) remain = remainV;
    if (BS_curM + remain <= BS_best) return;

    /* MRV: unused u with fewest currently feasible partners */
    int best_u = -1, best_cnt = 99;
    uint64_t tmp = freeU;
    while (tmp) {
        int u = __builtin_ctzll(tmp);
        tmp &= tmp - 1;
        uint64_t cand = BS_partner[u] & freeV;
        int cnt = 0;
        uint64_t t2 = cand;
        while (t2) {
            int v = __builtin_ctzll(t2);
            t2 &= t2 - 1;
            if (bs_compatible(u, v)) cnt++;
        }
        if (cnt < best_cnt) {
            best_cnt = cnt;
            best_u = u;
            if (cnt == 0) break;
        }
    }
    if (best_u < 0) return;
    /* Branch: either skip this u, or pair it with a feasible v.
       Skipping is required because the maximum family need not use every u.
       To keep completeness with MRV, branch on the chosen u's options including skip. */
    /* First, try including best_u with each feasible v. */
    uint64_t cand = BS_partner[best_u] & freeV;
    while (cand) {
        int v = __builtin_ctzll(cand);
        cand &= cand - 1;
        if (!bs_compatible(best_u, v)) continue;
        BS_curU[BS_curM] = best_u;
        BS_curV[BS_curM] = v;
        BS_curM++;
        BS_usedU |= 1ull << best_u;
        BS_usedV |= 1ull << v;
        bs_rec();
        BS_curM--;
        BS_usedU &= ~(1ull << best_u);
        BS_usedV &= ~(1ull << v);
        if (BS_timed) return;
    }
    /* Skip best_u */
    BS_usedU |= 1ull << best_u;
    bs_rec();
    BS_usedU &= ~(1ull << best_u);
}

static int run_exact_bitset(int n, int limit_ms, const char *out_path) {
    NDIM = n;
    NVEC = 1;
    for (int i = 0; i < n; ++i) NVEC *= 6;
    BS_n = n;
    BS_best = 0;
    BS_curM = 0;
    BS_usedU = BS_usedV = 0;
    BS_timed = 0;
    BS_limit = limit_ms;
    BS_t0 = clock();
    for (int u = 0; u < NVEC; ++u) {
        BS_partner[u] = 0;
        for (int v = 1; v < NVEC; ++v)
            if (ip_idx(u, v) == 0) BS_partner[u] |= 1ull << v;
    }
    /* greedy seed */
    {
        int U[64 * 4], V[64 * 4], M = 0;
        for (int u = 1; u < NVEC; ++u) {
            for (int v = 1; v < NVEC; ++v) {
                if (ip_idx(u, v) != 0) continue;
                int uu[8], vv[8];
                decode(u, uu);
                decode(v, vv);
                int ok = 1;
                for (int i = 0; i < M; ++i) {
                    int s1 = 0, s2 = 0, sameU = 1, sameV = 1;
                    for (int k = 0; k < n; ++k) {
                        if (U[i * n + k] != uu[k]) sameU = 0;
                        if (V[i * n + k] != vv[k]) sameV = 0;
                        s1 += uu[k] * V[i * n + k];
                        s2 += U[i * n + k] * vv[k];
                    }
                    if (sameU || sameV || mod6(s1) == 0 || mod6(s2) == 0) {
                        ok = 0;
                        break;
                    }
                }
                if (!ok) continue;
                memcpy(U + M * n, uu, sizeof(int) * n);
                memcpy(V + M * n, vv, sizeof(int) * n);
                M++;
                break;
            }
        }
        if (M > BS_best) {
            BS_best = M;
            for (int i = 0; i < M; ++i) {
                BS_bestU[i] = encode(U + i * n);
                BS_bestV[i] = encode(V + i * n);
            }
        }
    }
    bs_rec();
    int M = BS_best;
    int *U = calloc((size_t)M * n, sizeof(int));
    int *V = calloc((size_t)M * n, sizeof(int));
    for (int i = 0; i < M; ++i) {
        decode(BS_bestU[i], U + i * n);
        decode(BS_bestV[i], V + i * n);
    }
    if (out_path && M) save_family(out_path, n, M, U, V);
    printf("EXACT n=%d M=%d timed_out=%d elapsed_ms=%d verified=%d method=bitset\n",
           n, M, BS_timed, now_ms_from(BS_t0), M ? check_family_uv(n, M, U, V) : 0);
    free(U); free(V);
    return 0;
}

static int run_exact(int n, int limit_ms, const char *out_path) {
    if (n <= 1) return run_exact_bitset(n, limit_ms, out_path);
    if (n > 2) {
        printf("EXACT n=%d skipped: ambient space too large for exhaustive search\n", n);
        return 0;
    }
    NDIM = n;
    NVEC = 1;
    for (int i = 0; i < n; ++i) NVEC *= 6;
    int cap = NVEC * NVEC;
    int *pu = malloc(sizeof(int) * cap);
    int *pv = malloc(sizeof(int) * cap);
    int np = 0;
    for (int u = 1; u < NVEC; ++u) {
        if (!in_alpha(u, ALPHA)) continue;
        for (int v = 1; v < NVEC; ++v) {
            if (!in_alpha(v, ALPHA)) continue;
            if (ip_idx(u, v) == 0) {
                pu[np] = u;
                pv[np] = v;
                np++;
            }
        }
    }
    CliqueCtx c;
    memset(&c, 0, sizeof(c));
    c.np = np;
    c.nwords = (np + 63) / 64;
    c.pu = pu;
    c.pv = pv;
    c.adj = calloc((size_t)np * c.nwords, sizeof(uint64_t));
    c.best_clique = calloc(np, sizeof(int));
    c.cur = calloc(np, sizeof(int));
    c.limit_ms = limit_ms;
    c.t0 = clock();
    for (int i = 0; i < np; ++i) {
        for (int j = i + 1; j < np; ++j) {
            if (compat_pairs(pu[i], pv[i], pu[j], pv[j])) {
                adj_set(&c, i, j);
                adj_set(&c, j, i);
            }
        }
    }
    /* greedy clique seed */
    for (int s = 0; s < np && s < 64; ++s) {
        int clique[4096];
        int sz = 0;
        clique[sz++] = s;
        for (int i = 0; i < np; ++i) {
            if (i == s) continue;
            int ok = 1;
            for (int k = 0; k < sz; ++k)
                if (!adj_test(&c, i, clique[k])) {
                    ok = 0;
                    break;
                }
            if (ok) clique[sz++] = i;
        }
        if (sz > c.best) {
            c.best = sz;
            memcpy(c.best_clique, clique, sizeof(int) * sz);
        }
    }
    int maxdepth = np + 2;
    uint64_t *stackP = calloc((size_t)maxdepth * c.nwords, sizeof(uint64_t));
    for (int i = 0; i < np; ++i) stackP[i >> 6] |= 1ull << (i & 63);
    bk_fast(&c, stackP, 0);
    free(stackP);
    int M = c.best;
    int *U = calloc((size_t)M * n, sizeof(int));
    int *V = calloc((size_t)M * n, sizeof(int));
    for (int i = 0; i < M; ++i) {
        decode(pu[c.best_clique[i]], U + i * n);
        decode(pv[c.best_clique[i]], V + i * n);
    }
    if (out_path && M) save_family(out_path, n, M, U, V);
    printf("EXACT n=%d pairs=%d M=%d timed_out=%d elapsed_ms=%d verified=%d\n",
           n, np, M, c.timed, now_ms_from(c.t0), M ? check_family_uv(n, M, U, V) : 0);
    free(pu); free(pv); free(c.adj); free(c.best_clique); free(c.cur);
    free(U); free(V);
    return 0;
}

/* ---------- greedy / anneal for moderate n, sampling the ambient space ---------- */
static int sample_vec(int *v, int alpha) {
    for (int tries = 0; tries < 64; ++tries) {
        int z = 1;
        for (int i = 0; i < NDIM; ++i) {
            v[i] = rng_int(alpha);
            if (v[i]) z = 0;
        }
        if (!z) return 1;
    }
    return 0;
}

static int greedy_once(int alpha, int trials, int *U, int *V, int maxM) {
    int M = 0;
    int u[32], v[32];
    for (int t = 0; t < trials && M < maxM; ++t) {
        if (!sample_vec(u, alpha) || !sample_vec(v, alpha)) continue;
        if (ip_vec(u, v) != 0) continue;
        int ok = 1;
        for (int i = 0; i < M; ++i) {
            int sameU = 1, sameV = 1;
            for (int k = 0; k < NDIM; ++k) {
                if (U[i * NDIM + k] != u[k]) sameU = 0;
                if (V[i * NDIM + k] != v[k]) sameV = 0;
            }
            if (sameU || sameV) {
                ok = 0;
                break;
            }
            int s1 = 0, s2 = 0;
            for (int k = 0; k < NDIM; ++k) {
                s1 += u[k] * V[i * NDIM + k];
                s2 += U[i * NDIM + k] * v[k];
            }
            if (mod6(s1) == 0 || mod6(s2) == 0) {
                ok = 0;
                break;
            }
        }
        if (!ok) continue;
        memcpy(U + M * NDIM, u, sizeof(int) * NDIM);
        memcpy(V + M * NDIM, v, sizeof(int) * NDIM);
        M++;
    }
    return M;
}

static int run_greedy(int n, int restarts, uint64_t seed, int alpha, const char *out_path) {
    NDIM = n;
    ALPHA = alpha;
    rng_state = seed ? seed : 1;
    int maxM = 4096;
    int *U = calloc((size_t)maxM * n, sizeof(int));
    int *V = calloc((size_t)maxM * n, sizeof(int));
    int *bU = calloc((size_t)maxM * n, sizeof(int));
    int *bV = calloc((size_t)maxM * n, sizeof(int));
    int best = 0;
    int trials = 80 * n * n * (alpha >= 6 ? 6 : alpha);
    if (trials < 2000) trials = 2000;
    for (int r = 0; r < restarts; ++r) {
        int M = greedy_once(alpha, trials, U, V, maxM);
        if (M > best && check_family_uv(n, M, U, V)) {
            best = M;
            memcpy(bU, U, sizeof(int) * M * n);
            memcpy(bV, V, sizeof(int) * M * n);
        }
    }
    if (out_path && best) save_family(out_path, n, best, bU, bV);
    printf("GREEDY n=%d alpha=%d restarts=%d M=%d verified=%d\n",
           n, alpha, restarts, best, best ? check_family_uv(n, best, bU, bV) : 0);
    free(U); free(V); free(bU); free(bV);
    return 0;
}

static int try_insert(int n, int alpha, int *U, int *V, int M, int maxM, int trials) {
    int u[32], v[32];
    int added = 0;
    for (int t = 0; t < trials && M < maxM; ++t) {
        if (!sample_vec(u, alpha) || !sample_vec(v, alpha)) continue;
        if (ip_vec(u, v) != 0) continue;
        int ok = 1;
        for (int i = 0; i < M; ++i) {
            int sameU = 1, sameV = 1, s1 = 0, s2 = 0;
            for (int k = 0; k < n; ++k) {
                if (U[i * n + k] != u[k]) sameU = 0;
                if (V[i * n + k] != v[k]) sameV = 0;
                s1 += u[k] * V[i * n + k];
                s2 += U[i * n + k] * v[k];
            }
            if (sameU || sameV || mod6(s1) == 0 || mod6(s2) == 0) {
                ok = 0;
                break;
            }
        }
        if (!ok) continue;
        memcpy(U + M * n, u, sizeof(int) * n);
        memcpy(V + M * n, v, sizeof(int) * n);
        M++;
        added++;
    }
    return M;
}

static int run_anneal(int n, int steps, uint64_t seed, int alpha, const char *out_path) {
    NDIM = n;
    ALPHA = alpha;
    rng_state = seed ? seed : 1;
    int maxM = 4096;
    int *U = calloc((size_t)maxM * n, sizeof(int));
    int *V = calloc((size_t)maxM * n, sizeof(int));
    int *bU = calloc((size_t)maxM * n, sizeof(int));
    int *bV = calloc((size_t)maxM * n, sizeof(int));
    int M = greedy_once(alpha, 80 * n * n * 6, U, V, maxM);
    int best = M;
    memcpy(bU, U, sizeof(int) * M * n);
    memcpy(bV, V, sizeof(int) * M * n);
    for (int s = 0; s < steps && M > 0; ++s) {
        int drop = 1 + rng_int(M < 6 ? M : 6);
        /* delete drop random pairs */
        for (int d = 0; d < drop && M > 0; ++d) {
            int i = rng_int(M);
            M--;
            if (i != M) {
                memcpy(U + i * n, U + M * n, sizeof(int) * n);
                memcpy(V + i * n, V + M * n, sizeof(int) * n);
            }
        }
        M = try_insert(n, alpha, U, V, M, maxM, 40 * n * n);
        if (M > best && check_family_uv(n, M, U, V)) {
            best = M;
            memcpy(bU, U, sizeof(int) * M * n);
            memcpy(bV, V, sizeof(int) * M * n);
        }
        /* if collapsed, restart */
        if (M < best / 3) {
            M = greedy_once(alpha, 40 * n * n * 4, U, V, maxM);
        }
    }
    if (out_path && best) save_family(out_path, n, best, bU, bV);
    printf("ANNEAL n=%d alpha=%d steps=%d M=%d verified=%d\n",
           n, alpha, steps, best, best ? check_family_uv(n, best, bU, bV) : 0);
    free(U); free(V); free(bU); free(bV);
    return 0;
}

/* Exhaustive insertion for n<=6: scan all left vectors, sample/solve right. */
static int run_insert_file(const char *path, int alpha, int sample_right) {
    Family f;
    if (!load_family(path, &f)) {
        fprintf(stderr, "cannot load %s\n", path);
        return 1;
    }
    NDIM = f.m;
    int n = f.m;
    int maxM = f.M + 256;
    int *U = calloc((size_t)maxM * n, sizeof(int));
    int *V = calloc((size_t)maxM * n, sizeof(int));
    memcpy(U, f.U, sizeof(int) * f.M * n);
    memcpy(V, f.V, sizeof(int) * f.M * n);
    int M = f.M;
    int N = 1;
    for (int i = 0; i < n; ++i) N *= 6;
    int added = 0;
    int u[32], v[32];
    if (n <= 6 && !sample_right) {
        for (int ui = 1; ui < N; ++ui) {
            if (!in_alpha(ui, alpha)) continue;
            decode(ui, u);
            int dup = 0;
            for (int i = 0; i < M; ++i) {
                int same = 1;
                for (int k = 0; k < n; ++k)
                    if (U[i * n + k] != u[k]) same = 0;
                if (same) {
                    dup = 1;
                    break;
                }
            }
            if (dup) continue;
            for (int vi = 1; vi < N; ++vi) {
                if (!in_alpha(vi, alpha)) continue;
                decode(vi, v);
                if (ip_vec(u, v) != 0) continue;
                int dupv = 0, ok = 1;
                for (int i = 0; i < M; ++i) {
                    int same = 1, s1 = 0, s2 = 0;
                    for (int k = 0; k < n; ++k) {
                        if (V[i * n + k] != v[k]) same = 0;
                        s1 += u[k] * V[i * n + k];
                        s2 += U[i * n + k] * v[k];
                    }
                    if (same || mod6(s1) == 0 || mod6(s2) == 0) {
                        ok = 0;
                        break;
                    }
                    (void)dupv;
                }
                if (!ok) continue;
                memcpy(U + M * n, u, sizeof(int) * n);
                memcpy(V + M * n, v, sizeof(int) * n);
                M++;
                added++;
                break;
            }
        }
    } else {
        rng_state = 12345;
        M = try_insert(n, alpha, U, V, M, maxM, sample_right > 0 ? sample_right : 200000);
        added = M - f.M;
    }
    int ok = check_family_uv(n, M, U, V);
    char out[512];
    snprintf(out, sizeof(out), "%s.inserted", path);
    save_family(out, n, M, U, V);
    printf("INSERT n=%d start=%d M=%d added=%d verified=%d\n", n, f.M, M, added, ok);
    family_free(&f);
    free(U); free(V);
    return ok ? 0 : 1;
}

static int run_check(const char *path) {
    Family f;
    if (!load_family(path, &f)) return 1;
    int ok = check_family_uv(f.m, f.M, f.U, f.V);
    printf("CHECK n=%d M=%d ok=%d\n", f.m, f.M, ok);
    family_free(&f);
    return ok ? 0 : 1;
}

int main(int argc, char **argv) {
    if (argc < 2) {
        fprintf(stderr, "usage: engine MODE ...\n");
        return 1;
    }
    if (!strcmp(argv[1], "exact") && argc >= 4) {
        const char *out = argc >= 5 ? argv[4] : NULL;
        if (argc >= 6) ALPHA = atoi(argv[5]);
        return run_exact(atoi(argv[2]), atoi(argv[3]), out);
    }
    if (!strcmp(argv[1], "greedy") && argc >= 6) {
        const char *out = argc >= 7 ? argv[6] : NULL;
        return run_greedy(atoi(argv[2]), atoi(argv[3]), strtoull(argv[4], NULL, 10),
                          atoi(argv[5]), out);
    }
    if (!strcmp(argv[1], "anneal") && argc >= 6) {
        const char *out = argc >= 7 ? argv[6] : NULL;
        return run_anneal(atoi(argv[2]), atoi(argv[3]), strtoull(argv[4], NULL, 10),
                          atoi(argv[5]), out);
    }
    if (!strcmp(argv[1], "insert") && argc >= 3) {
        int alpha = argc >= 4 ? atoi(argv[3]) : 6;
        int sample = argc >= 5 ? atoi(argv[4]) : 0;
        return run_insert_file(argv[2], alpha, sample);
    }
    if (!strcmp(argv[1], "check") && argc >= 3) return run_check(argv[2]);
    fprintf(stderr, "bad args\n");
    return 1;
}
