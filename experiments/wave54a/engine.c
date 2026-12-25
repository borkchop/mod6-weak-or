/* Wave 54A: bipartite / symmetric Z/6Z matching-vector search.
 *
 * Compile:
 *   gcc -O3 -march=native -fopenmp -o experiments/wave54a/engine experiments/wave54a/engine.c
 *
 * Modes:
 *   count N
 *   exact_sym N SMASK TIMELIMIT_MS OUT
 *   exact_bip N SMASK TIMELIMIT_MS OUT
 *   greedy N SMASK RESTARTS SEED OUT
 *   anneal N SMASK STEPS SEED IN OUT
 *   insert N SMASK IN OUT
 *   search N SMASK TIMELIMIT_MS SEED OUT
 *   orbits N SMASK OUT
 *   check FILE SMASK
 *
 * SMASK bit r (r=1..5) set means residue r is allowed off-diagonal.
 * Full S = {1,2,3,4,5} is SMASK 62.
 *
 * Family file:
 *   n M
 *   M lines of n left coordinates
 *   M lines of n right coordinates
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#ifdef _OPENMP
#include <omp.h>
#endif

#define MAXN 8
#define MAXVEC 46656
#define MAXM 4096

static int NDIM, NVEC, SMASK = 62;
static uint8_t COORD[MAXVEC][MAXN];
static uint8_t IP[256]; /* unused placeholder */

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

static int now_ms(clock_t t0) {
    return (int)((clock() - t0) * 1000 / CLOCKS_PER_SEC);
}

static void decode(int idx, uint8_t *v) {
    for (int i = 0; i < NDIM; ++i) {
        v[i] = (uint8_t)(idx % 6);
        idx /= 6;
    }
}

static int encode_u8(const uint8_t *v) {
    int idx = 0, p = 1;
    for (int i = 0; i < NDIM; ++i) {
        idx += v[i] * p;
        p *= 6;
    }
    return idx;
}

static void setup(int n, int smask) {
    NDIM = n;
    SMASK = smask;
    NVEC = 1;
    for (int i = 0; i < n; ++i) NVEC *= 6;
    if (NVEC > MAXVEC) {
        fprintf(stderr, "n too large\n");
        exit(1);
    }
    for (int i = 0; i < NVEC; ++i) decode(i, COORD[i]);
    (void)IP;
}

static inline int ip_idx(int a, int b) {
    int s = 0;
    for (int i = 0; i < NDIM; ++i) s += COORD[a][i] * COORD[b][i];
    return s % 6;
}

static inline int allowed_off(int r) { return r != 0 && ((SMASK >> r) & 1); }

static int is_zero_idx(int idx) { return idx == 0; }

static int self_isotropic(int idx) { return ip_idx(idx, idx) == 0; }

/* ---------- I/O ---------- */
static int load_family(const char *path, int *n, int *M, int *U, int *V) {
    FILE *fp = fopen(path, "r");
    if (!fp) return 0;
    if (fscanf(fp, "%d %d", n, M) != 2) {
        fclose(fp);
        return 0;
    }
    for (int i = 0; i < *M; ++i)
        for (int k = 0; k < *n; ++k)
            if (fscanf(fp, "%d", &U[i * (*n) + k]) != 1) {
                fclose(fp);
                return 0;
            }
    for (int i = 0; i < *M; ++i)
        for (int k = 0; k < *n; ++k)
            if (fscanf(fp, "%d", &V[i * (*n) + k]) != 1) {
                fclose(fp);
                return 0;
            }
    fclose(fp);
    return 1;
}

static void save_family_idx(const char *path, int M, const int *Ui, const int *Vi) {
    if (!path || !M) return;
    FILE *fp = fopen(path, "w");
    fprintf(fp, "%d %d\n", NDIM, M);
    for (int i = 0; i < M; ++i) {
        for (int k = 0; k < NDIM; ++k)
            fprintf(fp, "%d%c", COORD[Ui[i]][k], k + 1 == NDIM ? '\n' : ' ');
    }
    for (int i = 0; i < M; ++i) {
        for (int k = 0; k < NDIM; ++k)
            fprintf(fp, "%d%c", COORD[Vi[i]][k], k + 1 == NDIM ? '\n' : ' ');
    }
    fclose(fp);
}

static int check_idx(int M, const int *U, const int *V) {
    if (M <= 0) return 0;
    for (int i = 0; i < M; ++i) {
        if (U[i] <= 0 || V[i] <= 0 || U[i] >= NVEC || V[i] >= NVEC) return 0;
        if (ip_idx(U[i], V[i]) != 0) return 0;
        for (int j = 0; j < M; ++j) {
            if (i == j) continue;
            if (U[i] == U[j] || V[i] == V[j]) return 0;
            if (!allowed_off(ip_idx(U[i], V[j]))) return 0;
        }
    }
    return 1;
}

static int family_from_file(const char *path, int *M, int *U, int *V) {
    int n, m;
    int Ur[MAXM * MAXN], Vr[MAXM * MAXN];
    if (!load_family(path, &n, &m, Ur, Vr)) return 0;
    if (n != NDIM || m > MAXM) return 0;
    *M = m;
    for (int i = 0; i < m; ++i) {
        uint8_t a[MAXN], b[MAXN];
        for (int k = 0; k < n; ++k) {
            a[k] = (uint8_t)Ur[i * n + k];
            b[k] = (uint8_t)Vr[i * n + k];
        }
        U[i] = encode_u8(a);
        V[i] = encode_u8(b);
    }
    return 1;
}

/* ---------- counts ---------- */
static int run_count(int n) {
    setup(n, 62);
    int iso = 0, pairs = 0;
    for (int u = 1; u < NVEC; ++u) {
        if (self_isotropic(u)) iso++;
        for (int v = 1; v < NVEC; ++v)
            if (ip_idx(u, v) == 0) pairs++;
    }
    printf("COUNT n=%d N=%d isotropic_nonzero=%d isotropic_pairs=%d\n", n, NVEC, iso, pairs);
    return 0;
}

/* ---------- greedy bipartite ---------- */
static int greedy_bip_once(int *U, int *V, int maxM) {
    int M = 0;
    int *u_conflict = calloc(NVEC, sizeof(int)); /* how many current U annihilate this v */
    int *v_conflict = calloc(NVEC, sizeof(int)); /* how many current V annihilate this u */
    uint8_t *usedU = calloc(NVEC, 1);
    uint8_t *usedV = calloc(NVEC, 1);
    int *order = malloc(sizeof(int) * NVEC);
    int nord = 0;
    for (int u = 1; u < NVEC; ++u) order[nord++] = u;
    for (int i = nord - 1; i > 0; --i) {
        int j = rng_int(i + 1);
        int tmp = order[i];
        order[i] = order[j];
        order[j] = tmp;
    }
    for (int t = 0; t < nord && M < maxM; ++t) {
        int u = order[t];
        if (usedU[u] || v_conflict[u]) continue;
        int chosen = -1;
        int start = rng_int(NVEC);
        for (int s = 0; s < NVEC; ++s) {
            int v = 1 + (start + s) % (NVEC - 1);
            if (usedV[v] || u_conflict[v]) continue;
            if (ip_idx(u, v) != 0) continue;
            chosen = v;
            break;
        }
        if (chosen < 0) continue;
        U[M] = u;
        V[M] = chosen;
        usedU[u] = 1;
        usedV[chosen] = 1;
        for (int x = 1; x < NVEC; ++x) {
            if (!allowed_off(ip_idx(u, x))) u_conflict[x]++;
            if (!allowed_off(ip_idx(x, chosen))) v_conflict[x]++;
        }
        M++;
    }
    free(u_conflict);
    free(v_conflict);
    free(usedU);
    free(usedV);
    free(order);
    return M;
}

static int run_greedy(int n, int smask, int restarts, uint64_t seed, const char *out) {
    setup(n, smask);
    int best = 0;
    int *bU = malloc(sizeof(int) * MAXM);
    int *bV = malloc(sizeof(int) * MAXM);
#ifdef _OPENMP
#pragma omp parallel
#endif
    {
        int *U = malloc(sizeof(int) * MAXM);
        int *V = malloc(sizeof(int) * MAXM);
#ifdef _OPENMP
#pragma omp for schedule(dynamic)
#endif
        for (int r = 0; r < restarts; ++r) {
#ifdef _OPENMP
            rng_state = seed + 0x9e3779b97f4a7c15ULL * (uint64_t)(r + 1) + (uint64_t)omp_get_thread_num();
#else
            rng_state = seed + 0x9e3779b97f4a7c15ULL * (uint64_t)(r + 1);
#endif
            if (!rng_state) rng_state = 1;
            int M = greedy_bip_once(U, V, MAXM);
            if (M && check_idx(M, U, V)) {
#ifdef _OPENMP
#pragma omp critical
#endif
                {
                    if (M > best) {
                        best = M;
                        memcpy(bU, U, sizeof(int) * M);
                        memcpy(bV, V, sizeof(int) * M);
                    }
                }
            }
        }
        free(U);
        free(V);
    }
    if (out && best) save_family_idx(out, best, bU, bV);
    printf("GREEDY n=%d smask=%d restarts=%d M=%d verified=%d\n",
           n, smask, restarts, best, best ? check_idx(best, bU, bV) : 0);
    free(bU);
    free(bV);
    return 0;
}

/* ---------- greedy symmetric ---------- */
static int greedy_sym_once(int *U, int maxM) {
    int niso = 0;
    int *iso = malloc(sizeof(int) * NVEC);
    for (int u = 1; u < NVEC; ++u)
        if (self_isotropic(u)) iso[niso++] = u;
    for (int i = niso - 1; i > 0; --i) {
        int j = rng_int(i + 1);
        int tmp = iso[i];
        iso[i] = iso[j];
        iso[j] = tmp;
    }
    int M = 0;
    for (int t = 0; t < niso && M < maxM; ++t) {
        int u = iso[t];
        int ok = 1;
        for (int i = 0; i < M; ++i) {
            if (!allowed_off(ip_idx(u, U[i]))) {
                ok = 0;
                break;
            }
        }
        if (!ok) continue;
        U[M++] = u;
    }
    free(iso);
    return M;
}

static int run_greedy_sym(int n, int smask, int restarts, uint64_t seed, const char *out) {
    setup(n, smask);
    rng_state = seed ? seed : 1;
    int best = 0;
    int *bU = malloc(sizeof(int) * MAXM);
    int *U = malloc(sizeof(int) * MAXM);
    for (int r = 0; r < restarts; ++r) {
        rng_state = seed + 0x9e3779b97f4a7c15ULL * (uint64_t)(r + 1);
        if (!rng_state) rng_state = 1;
        int M = greedy_sym_once(U, MAXM);
        int ok = 1;
        for (int i = 0; i < M && ok; ++i) {
            if (!self_isotropic(U[i])) ok = 0;
            for (int j = i + 1; j < M; ++j)
                if (!allowed_off(ip_idx(U[i], U[j]))) ok = 0;
        }
        if (ok && M > best) {
            best = M;
            memcpy(bU, U, sizeof(int) * M);
        }
    }
    if (out && best) save_family_idx(out, best, bU, bU);
    printf("GREEDY_SYM n=%d smask=%d restarts=%d M=%d\n", n, smask, restarts, best);
    free(bU);
    free(U);
    return 0;
}

/* ---------- exhaustive insertion ---------- */
static int try_insert_all(int *U, int *V, int M, int maxM) {
    uint8_t *usedU = calloc(NVEC, 1);
    uint8_t *usedV = calloc(NVEC, 1);
    int *u_ok = malloc(sizeof(int) * NVEC); /* u compatible with all current V */
    int *v_ok = malloc(sizeof(int) * NVEC);
    int added = 0;
    for (int i = 0; i < M; ++i) {
        usedU[U[i]] = 1;
        usedV[V[i]] = 1;
    }
    int changed = 1;
    while (changed && M < maxM) {
        changed = 0;
        for (int u = 1; u < NVEC; ++u) {
            u_ok[u] = !usedU[u];
            if (!u_ok[u]) continue;
            for (int i = 0; i < M; ++i)
                if (!allowed_off(ip_idx(u, V[i]))) {
                    u_ok[u] = 0;
                    break;
                }
        }
        for (int v = 1; v < NVEC; ++v) {
            v_ok[v] = !usedV[v];
            if (!v_ok[v]) continue;
            for (int i = 0; i < M; ++i)
                if (!allowed_off(ip_idx(U[i], v))) {
                    v_ok[v] = 0;
                    break;
                }
        }
        for (int u = 1; u < NVEC && M < maxM; ++u) {
            if (!u_ok[u]) continue;
            for (int v = 1; v < NVEC; ++v) {
                if (!v_ok[v]) continue;
                if (ip_idx(u, v) != 0) continue;
                U[M] = u;
                V[M] = v;
                usedU[u] = 1;
                usedV[v] = 1;
                M++;
                added++;
                changed = 1;
                break;
            }
            if (changed) break;
        }
    }
    free(usedU);
    free(usedV);
    free(u_ok);
    free(v_ok);
    return added;
}

static int run_insert(int n, int smask, const char *in, const char *out) {
    setup(n, smask);
    int *U = malloc(sizeof(int) * MAXM);
    int *V = malloc(sizeof(int) * MAXM);
    int M = 0;
    if (!family_from_file(in, &M, U, V)) {
        fprintf(stderr, "failed to load %s\n", in);
        return 1;
    }
    int added = try_insert_all(U, V, M, MAXM);
    M += added;
    if (out) save_family_idx(out, M, U, V);
    printf("INSERT n=%d smask=%d added=%d M=%d verified=%d\n",
           n, smask, added, M, check_idx(M, U, V));
    free(U);
    free(V);
    return 0;
}

/* ---------- ruin and recreate ---------- */
static int compatible_add(int M, const int *U, const int *V, int u, int v) {
    if (ip_idx(u, v) != 0) return 0;
    for (int i = 0; i < M; ++i) {
        if (U[i] == u || V[i] == v) return 0;
        if (!allowed_off(ip_idx(u, V[i]))) return 0;
        if (!allowed_off(ip_idx(U[i], v))) return 0;
    }
    return 1;
}

static int recreate(int *U, int *V, int M, int maxM, int trials) {
    uint8_t *usedU = calloc(NVEC, 1);
    uint8_t *usedV = calloc(NVEC, 1);
    for (int i = 0; i < M; ++i) {
        usedU[U[i]] = 1;
        usedV[V[i]] = 1;
    }
    for (int t = 0; t < trials && M < maxM; ++t) {
        int u = 1 + rng_int(NVEC - 1);
        if (usedU[u]) continue;
        int v = 1 + rng_int(NVEC - 1);
        if (usedV[v]) continue;
        if (!compatible_add(M, U, V, u, v)) continue;
        U[M] = u;
        V[M] = v;
        usedU[u] = 1;
        usedV[v] = 1;
        M++;
    }
    /* deterministic fill: scan remaining */
    for (int u = 1; u < NVEC && M < maxM; ++u) {
        if (usedU[u]) continue;
        for (int v = 1; v < NVEC; ++v) {
            if (usedV[v]) continue;
            if (!compatible_add(M, U, V, u, v)) continue;
            U[M] = u;
            V[M] = v;
            usedU[u] = 1;
            usedV[v] = 1;
            M++;
            break;
        }
    }
    free(usedU);
    free(usedV);
    return M;
}

static int run_anneal(int n, int smask, int steps, uint64_t seed, const char *in, const char *out) {
    setup(n, smask);
    rng_state = seed ? seed : 1;
    int *U = malloc(sizeof(int) * MAXM);
    int *V = malloc(sizeof(int) * MAXM);
    int *bU = malloc(sizeof(int) * MAXM);
    int *bV = malloc(sizeof(int) * MAXM);
    int M = 0;
    if (in && family_from_file(in, &M, U, V)) {
        /* loaded */
    } else {
        M = greedy_bip_once(U, V, MAXM);
    }
    int best = M;
    memcpy(bU, U, sizeof(int) * M);
    memcpy(bV, V, sizeof(int) * M);
    clock_t t0 = clock();
    for (int s = 0; s < steps; ++s) {
        int curM = best;
        memcpy(U, bU, sizeof(int) * curM);
        memcpy(V, bV, sizeof(int) * curM);
        int drop = 1 + rng_int(curM > 8 ? 8 : curM);
        for (int d = 0; d < drop && curM > 1; ++d) {
            int k = rng_int(curM);
            U[k] = U[curM - 1];
            V[k] = V[curM - 1];
            curM--;
        }
        curM = recreate(U, V, curM, MAXM, 8 * NVEC);
        if (curM > best && check_idx(curM, U, V)) {
            best = curM;
            memcpy(bU, U, sizeof(int) * best);
            memcpy(bV, V, sizeof(int) * best);
        }
    }
    if (out && best) save_family_idx(out, best, bU, bV);
    printf("ANNEAL n=%d smask=%d steps=%d M=%d verified=%d elapsed_ms=%d\n",
           n, smask, steps, best, best ? check_idx(best, bU, bV) : 0, now_ms(t0));
    free(U);
    free(V);
    free(bU);
    free(bV);
    return 0;
}

static int run_search(int n, int smask, int limit_ms, uint64_t seed, const char *out) {
    setup(n, smask);
    rng_state = seed ? seed : 1;
    clock_t t0 = clock();
    int *U = malloc(sizeof(int) * MAXM);
    int *V = malloc(sizeof(int) * MAXM);
    int *bU = malloc(sizeof(int) * MAXM);
    int *bV = malloc(sizeof(int) * MAXM);
    int best = 0;
    int restarts = 0;
    while (now_ms(t0) < limit_ms) {
        rng_state = seed + 0x9e3779b97f4a7c15ULL * (uint64_t)(restarts + 1);
        if (!rng_state) rng_state = 1;
        int M = greedy_bip_once(U, V, MAXM);
        M += try_insert_all(U, V, M, MAXM);
        /* a few ruin steps */
        for (int s = 0; s < 12 && now_ms(t0) < limit_ms; ++s) {
            int curM = M;
            int drop = 1 + rng_int(curM > 6 ? 6 : curM);
            int *tU = malloc(sizeof(int) * MAXM);
            int *tV = malloc(sizeof(int) * MAXM);
            memcpy(tU, U, sizeof(int) * curM);
            memcpy(tV, V, sizeof(int) * curM);
            for (int d = 0; d < drop && curM > 1; ++d) {
                int k = rng_int(curM);
                tU[k] = tU[curM - 1];
                tV[k] = tV[curM - 1];
                curM--;
            }
            curM = recreate(tU, tV, curM, MAXM, 4 * NVEC);
            if (curM > M && check_idx(curM, tU, tV)) {
                M = curM;
                memcpy(U, tU, sizeof(int) * M);
                memcpy(V, tV, sizeof(int) * M);
            }
            free(tU);
            free(tV);
        }
        if (M > best && check_idx(M, U, V)) {
            best = M;
            memcpy(bU, U, sizeof(int) * best);
            memcpy(bV, V, sizeof(int) * best);
        }
        restarts++;
    }
    if (out && best) save_family_idx(out, best, bU, bV);
    printf("SEARCH n=%d smask=%d restarts=%d M=%d verified=%d elapsed_ms=%d\n",
           n, smask, restarts, best, best ? check_idx(best, bU, bV) : 0, now_ms(t0));
    free(U);
    free(V);
    free(bU);
    free(bV);
    return 0;
}

/* ---------- exact symmetric clique ---------- */
typedef struct {
    int nv;
    int nwords;
    int *vert;
    uint64_t *adj;
    int best;
    int *best_clique;
    int cur_sz;
    int *cur;
    int timed;
    int limit_ms;
    clock_t t0;
    long long nodes;
    int *order_stack;
    int *color_stack;
    int *vert_stack;
    uint64_t *forbid_stack;
} Clique;

static inline int adj_test(const Clique *c, int i, int j) {
    return (c->adj[i * c->nwords + (j >> 6)] >> (j & 63)) & 1u;
}
static inline void adj_set(Clique *c, int i, int j) {
    c->adj[i * c->nwords + (j >> 6)] |= 1ull << (j & 63);
}

static void bk(Clique *c, uint64_t *stackP, int depth) {
    if (c->timed) return;
    c->nodes++;
    if (c->limit_ms > 0 && (c->nodes & 2047) == 0 && now_ms(c->t0) > c->limit_ms) {
        c->timed = 1;
        return;
    }
    uint64_t *P = stackP + (size_t)depth * c->nwords;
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

    int *order = c->order_stack + (size_t)depth * c->nv;
    int *colors = c->color_stack + (size_t)depth * c->nv;
    int *verts = c->vert_stack + (size_t)depth * c->nv;
    int norder = 0;
    int nv = 0;
    for (int i = 0; i < c->nv; ++i)
        if ((P[i >> 6] >> (i & 63)) & 1u) verts[nv++] = i;
    for (int col = 1; nv > 0; ++col) {
        uint64_t *forbidden = c->forbid_stack + (size_t)depth * c->nwords;
        memset(forbidden, 0, sizeof(uint64_t) * c->nwords);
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
    if (norder == 0 || c->cur_sz + colors[norder - 1] <= c->best) return;

    for (int idx = norder - 1; idx >= 0; --idx) {
        if (c->cur_sz + colors[idx] <= c->best) break;
        int v = order[idx];
        uint64_t *P2 = stackP + (size_t)(depth + 1) * c->nwords;
        int any = 0;
        for (int w = 0; w < c->nwords; ++w) {
            P2[w] = P[w] & c->adj[(size_t)v * c->nwords + w];
            if (P2[w]) any = 1;
        }
        c->cur[c->cur_sz++] = v;
        if (!any) {
            if (c->cur_sz > c->best) {
                c->best = c->cur_sz;
                memcpy(c->best_clique, c->cur, sizeof(int) * c->cur_sz);
            }
        } else {
            bk(c, stackP, depth + 1);
        }
        c->cur_sz--;
        P[v >> 6] &= ~(1ull << (v & 63));
        if (c->timed) break;
    }
}

static int greedy_clique_seed(Clique *c) {
    int best = 0;
    int *clique = malloc(sizeof(int) * (c->nv ? c->nv : 1));
    int *order = malloc(sizeof(int) * (c->nv ? c->nv : 1));
    for (int i = 0; i < c->nv; ++i) order[i] = i;
    int restarts = c->nv <= 400 ? c->nv : 400;
    for (int s = 0; s < restarts; ++s) {
        if (s > 0) {
            for (int i = c->nv - 1; i > 0; --i) {
                int j = rng_int(i + 1);
                int tmp = order[i];
                order[i] = order[j];
                order[j] = tmp;
            }
        }
        int sz = 0;
        for (int t = 0; t < c->nv; ++t) {
            int i = order[t];
            int ok = 1;
            for (int k = 0; k < sz; ++k)
                if (!adj_test(c, i, clique[k])) {
                    ok = 0;
                    break;
                }
            if (ok) clique[sz++] = i;
        }
        if (sz > best) {
            best = sz;
            memcpy(c->best_clique, clique, sizeof(int) * sz);
        }
    }
    free(clique);
    free(order);
    c->best = best;
    return best;
}

static void clique_alloc_workspace(Clique *c, int maxdepth) {
    c->order_stack = malloc(sizeof(int) * (size_t)maxdepth * (c->nv ? c->nv : 1));
    c->color_stack = malloc(sizeof(int) * (size_t)maxdepth * (c->nv ? c->nv : 1));
    c->vert_stack = malloc(sizeof(int) * (size_t)maxdepth * (c->nv ? c->nv : 1));
    c->forbid_stack = calloc((size_t)maxdepth * (c->nwords ? c->nwords : 1), sizeof(uint64_t));
}

static void clique_free_workspace(Clique *c) {
    free(c->order_stack);
    free(c->color_stack);
    free(c->vert_stack);
    free(c->forbid_stack);
}

static int run_exact_sym(int n, int smask, int limit_ms, const char *out) {
    setup(n, smask);
    int *iso = malloc(sizeof(int) * NVEC);
    int nv = 0;
    for (int u = 1; u < NVEC; ++u)
        if (self_isotropic(u)) iso[nv++] = u;
    Clique c;
    memset(&c, 0, sizeof(c));
    c.nv = nv;
    c.nwords = (nv + 63) / 64;
    c.vert = iso;
    c.adj = calloc((size_t)nv * c.nwords, sizeof(uint64_t));
    c.best_clique = calloc(nv ? nv : 1, sizeof(int));
    c.cur = calloc(nv ? nv : 1, sizeof(int));
    c.limit_ms = limit_ms;
    c.t0 = clock();
    rng_state = 1;
    for (int i = 0; i < nv; ++i) {
        for (int j = i + 1; j < nv; ++j) {
            if (allowed_off(ip_idx(iso[i], iso[j]))) {
                adj_set(&c, i, j);
                adj_set(&c, j, i);
            }
        }
    }
    greedy_clique_seed(&c);
    int maxdepth = nv + 2;
    uint64_t *stackP = calloc((size_t)maxdepth * (c.nwords ? c.nwords : 1), sizeof(uint64_t));
    clique_alloc_workspace(&c, maxdepth);
    for (int i = 0; i < nv; ++i) stackP[i >> 6] |= 1ull << (i & 63);
    if (nv) bk(&c, stackP, 0);
    int M = c.best;
    int *U = malloc(sizeof(int) * (M ? M : 1));
    for (int i = 0; i < M; ++i) U[i] = iso[c.best_clique[i]];
    if (out && M) save_family_idx(out, M, U, U);
    printf("EXACT_SYM n=%d smask=%d iso=%d M=%d timed_out=%d elapsed_ms=%d nodes=%lld\n",
           n, smask, nv, M, c.timed, now_ms(c.t0), c.nodes);
    clique_free_workspace(&c);
    free(stackP);
    free(iso);
    free(c.adj);
    free(c.best_clique);
    free(c.cur);
    free(U);
    return 0;
}

/* ---------- exact bipartite: pair clique for n<=3, bitset BnB for n<=3 ---------- */
static int compat_pairs(int u, int v, int uu, int vv) {
    if (u == uu || v == vv) return 0;
    if (!allowed_off(ip_idx(u, vv)) || !allowed_off(ip_idx(uu, v))) return 0;
    return 1;
}

static int run_exact_bip_clique(int n, int smask, int limit_ms, const char *out) {
    setup(n, smask);
    int cap = (NVEC - 1) * (NVEC - 1);
    int *pu = malloc(sizeof(int) * cap);
    int *pv = malloc(sizeof(int) * cap);
    int np = 0;
    for (int u = 1; u < NVEC; ++u)
        for (int v = 1; v < NVEC; ++v)
            if (ip_idx(u, v) == 0) {
                pu[np] = u;
                pv[np] = v;
                np++;
            }
    Clique c;
    memset(&c, 0, sizeof(c));
    c.nv = np;
    c.nwords = (np + 63) / 64;
    c.adj = calloc((size_t)np * c.nwords, sizeof(uint64_t));
    c.best_clique = calloc(np ? np : 1, sizeof(int));
    c.cur = calloc(np ? np : 1, sizeof(int));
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
    rng_state = 1;
    greedy_clique_seed(&c);

    int maxdepth = np + 2;
    uint64_t *stackP = calloc((size_t)maxdepth * (c.nwords ? c.nwords : 1), sizeof(uint64_t));
    clique_alloc_workspace(&c, maxdepth);
    for (int i = 0; i < np; ++i) stackP[i >> 6] |= 1ull << (i & 63);
    if (np) bk(&c, stackP, 0);
    int M = c.best;
    int *U = malloc(sizeof(int) * (M ? M : 1));
    int *V = malloc(sizeof(int) * (M ? M : 1));
    for (int i = 0; i < M; ++i) {
        U[i] = pu[c.best_clique[i]];
        V[i] = pv[c.best_clique[i]];
    }
    if (out && M) save_family_idx(out, M, U, V);
    printf("EXACT_BIP n=%d smask=%d pairs=%d M=%d timed_out=%d elapsed_ms=%d nodes=%lld method=clique verified=%d\n",
           n, smask, np, M, c.timed, now_ms(c.t0), c.nodes, M ? check_idx(M, U, V) : 0);
    clique_free_workspace(&c);
    free(stackP);
    free(pu);
    free(pv);
    free(c.adj);
    free(c.best_clique);
    free(c.cur);
    free(U);
    free(V);
    return 0;
}

/* Bitset BnB for n<=3 (NVEC<=216). Complete search. */
#define BS_WORDS 4
static int BS_best, BS_timed, BS_limit, BS_curM;
static long long BS_nodes;
static clock_t BS_t0;
static uint64_t BS_usedU[BS_WORDS], BS_usedV[BS_WORDS];
static int BS_curU[256], BS_curV[256], BS_bestU[256], BS_bestV[256];
static uint64_t BS_partner[MAXVEC][BS_WORDS];

static int bs_pop(const uint64_t *b) {
    int s = 0;
    for (int w = 0; w < BS_WORDS; ++w) s += __builtin_popcountll(b[w]);
    return s;
}
static void bs_andnot(uint64_t *a, const uint64_t *b) {
    for (int w = 0; w < BS_WORDS; ++w) a[w] &= ~b[w];
}
static int bs_empty(const uint64_t *a) {
    for (int w = 0; w < BS_WORDS; ++w)
        if (a[w]) return 0;
    return 1;
}

static int bs_compat(int u, int v) {
    for (int i = 0; i < BS_curM; ++i) {
        if (!allowed_off(ip_idx(u, BS_curV[i]))) return 0;
        if (!allowed_off(ip_idx(BS_curU[i], v))) return 0;
    }
    return 1;
}

static void bs_free_sets(uint64_t *freeU, uint64_t *freeV) {
    for (int w = 0; w < BS_WORDS; ++w) {
        uint64_t mask = ~0ull;
        int base = w * 64;
        if (base >= NVEC) mask = 0;
        else if (base + 64 > NVEC) mask = (NVEC - base == 64) ? ~0ull : ((1ull << (NVEC - base)) - 1ull);
        freeU[w] = mask & ~BS_usedU[w];
        freeV[w] = mask & ~BS_usedV[w];
    }
    freeU[0] &= ~1ull; /* exclude 0 */
    freeV[0] &= ~1ull;
}

static void bs_rec(void) {
    if (BS_timed) return;
    BS_nodes++;
    if (BS_limit > 0 && (BS_nodes & 4095) == 0 && now_ms(BS_t0) > BS_limit) {
        BS_timed = 1;
        return;
    }
    if (BS_curM > BS_best) {
        BS_best = BS_curM;
        memcpy(BS_bestU, BS_curU, sizeof(int) * BS_curM);
        memcpy(BS_bestV, BS_curV, sizeof(int) * BS_curM);
    }
    uint64_t freeU[BS_WORDS], freeV[BS_WORDS];
    bs_free_sets(freeU, freeV);
    int remainU = bs_pop(freeU);
    int remainV = bs_pop(freeV);
    int remain = remainU < remainV ? remainU : remainV;
    if (BS_curM + remain <= BS_best) return;

    int best_u = -1, best_cnt = 1 << 30;
    for (int w = 0; w < BS_WORDS; ++w) {
        uint64_t tmp = freeU[w];
        while (tmp) {
            int b = __builtin_ctzll(tmp);
            tmp &= tmp - 1;
            int u = w * 64 + b;
            int cnt = 0;
            for (int w2 = 0; w2 < BS_WORDS; ++w2) {
                uint64_t cand = BS_partner[u][w2] & freeV[w2];
                while (cand) {
                    int b2 = __builtin_ctzll(cand);
                    cand &= cand - 1;
                    int v = w2 * 64 + b2;
                    if (bs_compat(u, v)) cnt++;
                }
            }
            if (cnt < best_cnt) {
                best_cnt = cnt;
                best_u = u;
                if (cnt == 0) break;
            }
        }
        if (best_cnt == 0) break;
    }
    if (best_u < 0) return;

    /* include best_u with each feasible v */
    for (int w2 = 0; w2 < BS_WORDS; ++w2) {
        uint64_t cand = BS_partner[best_u][w2] & freeV[w2];
        while (cand) {
            int b2 = __builtin_ctzll(cand);
            cand &= cand - 1;
            int v = w2 * 64 + b2;
            if (!bs_compat(best_u, v)) continue;
            BS_curU[BS_curM] = best_u;
            BS_curV[BS_curM] = v;
            BS_curM++;
            BS_usedU[best_u >> 6] |= 1ull << (best_u & 63);
            BS_usedV[v >> 6] |= 1ull << (v & 63);
            bs_rec();
            BS_curM--;
            BS_usedU[best_u >> 6] &= ~(1ull << (best_u & 63));
            BS_usedV[v >> 6] &= ~(1ull << (v & 63));
            if (BS_timed) return;
        }
    }
    /* skip best_u */
    BS_usedU[best_u >> 6] |= 1ull << (best_u & 63);
    bs_rec();
    BS_usedU[best_u >> 6] &= ~(1ull << (best_u & 63));
}

static int run_exact_bip_bitset(int n, int smask, int limit_ms, const char *out) {
    setup(n, smask);
    if (NVEC > 64 * BS_WORDS) {
        printf("EXACT_BIP n=%d skipped bitset\n", n);
        return 0;
    }
    memset(BS_usedU, 0, sizeof(BS_usedU));
    memset(BS_usedV, 0, sizeof(BS_usedV));
    BS_best = 0;
    BS_curM = 0;
    BS_timed = 0;
    BS_nodes = 0;
    BS_limit = limit_ms;
    BS_t0 = clock();
    memset(BS_partner, 0, sizeof(BS_partner));
    for (int u = 1; u < NVEC; ++u)
        for (int v = 1; v < NVEC; ++v)
            if (ip_idx(u, v) == 0)
                BS_partner[u][v >> 6] |= 1ull << (v & 63);

    /* greedy seed */
    {
        int *U = malloc(sizeof(int) * MAXM);
        int *V = malloc(sizeof(int) * MAXM);
        for (int r = 0; r < 300; ++r) {
            rng_state = 11 + r;
            int M = greedy_bip_once(U, V, MAXM);
            M += try_insert_all(U, V, M, MAXM);
            if (M > BS_best && check_idx(M, U, V)) {
                BS_best = M;
                memcpy(BS_bestU, U, sizeof(int) * M);
                memcpy(BS_bestV, V, sizeof(int) * M);
            }
        }
        free(U);
        free(V);
    }
    bs_rec();
    int M = BS_best;
    if (out && M) save_family_idx(out, M, BS_bestU, BS_bestV);
    printf("EXACT_BIP n=%d smask=%d M=%d timed_out=%d elapsed_ms=%d nodes=%lld method=bitset verified=%d\n",
           n, smask, M, BS_timed, now_ms(BS_t0), BS_nodes, M ? check_idx(M, BS_bestU, BS_bestV) : 0);
    return 0;
}

static int run_exact_bip(int n, int smask, int limit_ms, const char *out) {
    if (n <= 3) return run_exact_bip_clique(n, smask, limit_ms, out);
    printf("EXACT_BIP n=%d skipped: ambient pair graph too large; use search\n", n);
    (void)limit_ms;
    (void)out;
    return 0;
}

/* ---------- translated dual orbits ---------- */
static int run_orbits(int n, int smask, const char *out) {
    setup(n, smask);
    int best = 0;
    int *bU = malloc(sizeof(int) * MAXM);
    int *bV = malloc(sizeof(int) * MAXM);

    /* Enumerate background (a,b) and one mark type (dx,dy), support k.
       U = a on unmarked, a+dx on marked; V similarly. Pair by the same k-set. */
    for (int a = 0; a < 6; ++a) {
        for (int b = 0; b < 6; ++b) {
            for (int dx = 0; dx < 6; ++dx) {
                for (int dy = 0; dy < 6; ++dy) {
                    if (a == 0 && dx == 0) continue;
                    if (b == 0 && dy == 0) continue;
                    for (int k = 0; k <= n; ++k) {
                        /* diagonal */
                        int diag = mod6((n - k) * a * b + k * (a + dx) * (b + dy));
                        if (diag != 0) continue;
                        /* build all k-sets */
                        int M = 0;
                        int idxU[MAXM], idxV[MAXM];
                        /* iterate combinations */
                        int comb[MAXN];
                        for (int i = 0; i < k; ++i) comb[i] = i;
                        while (1) {
                            uint8_t uu[MAXN], vv[MAXN];
                            for (int t = 0; t < n; ++t) {
                                uu[t] = (uint8_t)a;
                                vv[t] = (uint8_t)b;
                            }
                            for (int i = 0; i < k; ++i) {
                                uu[comb[i]] = (uint8_t)mod6(a + dx);
                                vv[comb[i]] = (uint8_t)mod6(b + dy);
                            }
                            int u = encode_u8(uu), v = encode_u8(vv);
                            if (u && v && M < MAXM) {
                                idxU[M] = u;
                                idxV[M] = v;
                                M++;
                            }
                            if (k == 0) break;
                            int p = k - 1;
                            while (p >= 0 && comb[p] == n - k + p) p--;
                            if (p < 0) break;
                            comb[p]++;
                            for (int i = p + 1; i < k; ++i) comb[i] = comb[i - 1] + 1;
                        }
                        if (M <= best) continue;
                        /* unique sides */
                        int uniq = 1;
                        for (int i = 0; i < M && uniq; ++i)
                            for (int j = i + 1; j < M; ++j)
                                if (idxU[i] == idxU[j] || idxV[i] == idxV[j]) uniq = 0;
                        if (!uniq) continue;
                        if (check_idx(M, idxU, idxV)) {
                            best = M;
                            memcpy(bU, idxU, sizeof(int) * M);
                            memcpy(bV, idxV, sizeof(int) * M);
                        }
                    }
                }
            }
        }
    }
    if (out && best) save_family_idx(out, best, bU, bV);
    printf("ORBITS n=%d smask=%d M=%d verified=%d\n", n, smask, best, best ? check_idx(best, bU, bV) : 0);
    free(bU);
    free(bV);
    return 0;
}

static int run_check(const char *path, int smask) {
    int n, M;
    int Ur[MAXM * MAXN], Vr[MAXM * MAXN];
    if (!load_family(path, &n, &M, Ur, Vr)) {
        printf("CHECK fail load\n");
        return 1;
    }
    setup(n, smask);
    int *U = malloc(sizeof(int) * M);
    int *V = malloc(sizeof(int) * M);
    for (int i = 0; i < M; ++i) {
        uint8_t a[MAXN], b[MAXN];
        for (int k = 0; k < n; ++k) {
            a[k] = (uint8_t)Ur[i * n + k];
            b[k] = (uint8_t)Vr[i * n + k];
        }
        U[i] = encode_u8(a);
        V[i] = encode_u8(b);
    }
    int ok = check_idx(M, U, V);
    int eq = 0;
    for (int i = 0; i < M; ++i)
        if (U[i] == V[i]) eq++;
    printf("CHECK n=%d M=%d smask=%d ok=%d equal_pairs=%d\n", n, M, smask, ok, eq);
    free(U);
    free(V);
    return ok ? 0 : 1;
}

int main(int argc, char **argv) {
    if (argc < 2) {
        fprintf(stderr, "usage: engine MODE ...\n");
        return 1;
    }
    const char *mode = argv[1];
    if (!strcmp(mode, "count") && argc >= 3) return run_count(atoi(argv[2]));
    if (!strcmp(mode, "exact_sym") && argc >= 6)
        return run_exact_sym(atoi(argv[2]), atoi(argv[3]), atoi(argv[4]), argv[5]);
    if (!strcmp(mode, "exact_bip") && argc >= 6)
        return run_exact_bip(atoi(argv[2]), atoi(argv[3]), atoi(argv[4]), argv[5]);
    if (!strcmp(mode, "greedy") && argc >= 7)
        return run_greedy(atoi(argv[2]), atoi(argv[3]), atoi(argv[4]), strtoull(argv[5], NULL, 10), argv[6]);
    if (!strcmp(mode, "greedy_sym") && argc >= 7)
        return run_greedy_sym(atoi(argv[2]), atoi(argv[3]), atoi(argv[4]), strtoull(argv[5], NULL, 10), argv[6]);
    if (!strcmp(mode, "insert") && argc >= 6)
        return run_insert(atoi(argv[2]), atoi(argv[3]), argv[4], argv[5]);
    if (!strcmp(mode, "anneal") && argc >= 8)
        return run_anneal(atoi(argv[2]), atoi(argv[3]), atoi(argv[4]), strtoull(argv[5], NULL, 10), argv[6], argv[7]);
    if (!strcmp(mode, "ruin") && argc >= 8)
        return run_anneal(atoi(argv[2]), atoi(argv[3]), atoi(argv[4]), strtoull(argv[5], NULL, 10), argv[6], argv[7]);
    if (!strcmp(mode, "search") && argc >= 7)
        return run_search(atoi(argv[2]), atoi(argv[3]), atoi(argv[4]), strtoull(argv[5], NULL, 10), argv[6]);
    if (!strcmp(mode, "orbits") && argc >= 5)
        return run_orbits(atoi(argv[2]), atoi(argv[3]), argv[4]);
    if (!strcmp(mode, "check") && argc >= 4) return run_check(argv[2], atoi(argv[3]));
    fprintf(stderr, "bad args\n");
    return 1;
}
