/* Wave 57 engine: quadratic Cayley graphs, GL orbits, exact MIS, strong products. */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>
#include <math.h>

#define MAXR 6
#define MAXP 243
#define MAXW 4
#define MAXS 7776
#define MAXSW 122
#define MAXC 21
#define MAXGEN 80
#define HASHCAP (1 << 24)

static int P, R, N, W, NC;
static int16_t vec[MAXP][MAXR];
static int mono[MAXP][MAXC];
static uint64_t adj[MAXP][MAXW];
static uint64_t cadj[MAXP][MAXW];

static uint64_t sadj[MAXS][MAXSW];
static int SN, SW, N2, N3, Rsp;
static int16_t v2[64][MAXR];
static int16_t v3[MAXP][MAXR];
static int q2tab[64];
static int q3tab[MAXP];

static int best;
static uint64_t bestset_p[MAXW];
static uint64_t bestset_s[MAXSW];
static long long nodes;
static int timed_out;
static clock_t t0;
static double tlimit;

static int ncoeff(int r) { return r * (r + 1) / 2; }

static double elapsed(void) {
    return (double)(clock() - t0) / (double)CLOCKS_PER_SEC;
}

static int pop64(uint64_t x) { return __builtin_popcountll(x); }

static int popw(const uint64_t *a, int w) {
    int s = 0;
    for (int i = 0; i < w; ++i) s += pop64(a[i]);
    return s;
}

static void setbit(uint64_t *a, int i) { a[i >> 6] |= 1ULL << (i & 63); }
static void clrbit(uint64_t *a, int i) { a[i >> 6] &= ~(1ULL << (i & 63)); }
static int getbit(const uint64_t *a, int i) {
    return (int)((a[i >> 6] >> (i & 63)) & 1ULL);
}

static int firstbit(const uint64_t *a, int w) {
    for (int i = 0; i < w; ++i) {
        if (a[i]) return i * 64 + __builtin_ctzll(a[i]);
    }
    return -1;
}

static void build_prime_vertices(int p, int r) {
    P = p;
    R = r;
    NC = ncoeff(r);
    N = 1;
    for (int i = 0; i < r; ++i) N *= p;
    if (N > MAXP) {
        fprintf(stderr, "prime N too big\n");
        exit(1);
    }
    W = (N + 63) / 64;
    for (int id = 0; id < N; ++id) {
        int x = id;
        for (int i = r - 1; i >= 0; --i) {
            vec[id][i] = (int16_t)(x % p);
            x /= p;
        }
        int t = 0;
        for (int i = 0; i < r; ++i)
            for (int j = i; j < r; ++j)
                mono[id][t++] = (vec[id][i] * vec[id][j]) % p;
    }
}

static int Qmono(int id, const int *a) {
    int s = 0;
    for (int t = 0; t < NC; ++t) s += a[t] * mono[id][t];
    s %= P;
    if (s < 0) s += P;
    return s;
}

static int find_vec(const int16_t *v) {
    int id = 0;
    for (int i = 0; i < R; ++i) id = id * P + v[i];
    return id;
}

static void zero_mask(const int *a, uint64_t *mask) {
    memset(mask, 0, (size_t)W * sizeof(uint64_t));
    for (int id = 1; id < N; ++id) {
        if (Qmono(id, a) == 0) setbit(mask, id);
    }
}

static void build_prime_graph_from_mask(const uint64_t *zmask) {
    memset(adj, 0, sizeof(adj));
    memset(cadj, 0, sizeof(cadj));
    for (int i = 0; i < N; ++i) {
        for (int j = i + 1; j < N; ++j) {
            int16_t d[MAXR];
            for (int k = 0; k < R; ++k) {
                int t = vec[i][k] - vec[j][k];
                if (t < 0) t += P;
                d[k] = (int16_t)t;
            }
            int id = find_vec(d);
            if (getbit(zmask, id)) {
                setbit(adj[i], j);
                setbit(adj[j], i);
            } else {
                setbit(cadj[i], j);
                setbit(cadj[j], i);
            }
        }
    }
}

static void build_prime_graph(const int *a) {
    uint64_t mask[MAXW];
    zero_mask(a, mask);
    build_prime_graph_from_mask(mask);
}

static int greedy_clique_cover_bound(const uint64_t *cand, const uint64_t graph[][MAXW]) {
    int order[MAXP], m = 0;
    uint64_t left[MAXW];
    memcpy(left, cand, (size_t)W * sizeof(uint64_t));
    while (1) {
        int v = firstbit(left, W);
        if (v < 0) break;
        order[m++] = v;
        clrbit(left, v);
    }
    int color[MAXP];
    int ncolors = 0;
    for (int ii = 0; ii < m; ++ii) {
        int v = order[ii];
        uint64_t used = 0;
        for (int jj = 0; jj < ii; ++jj) {
            int u = order[jj];
            if (!getbit(graph[v], u)) {
                int c = color[u];
                if (c < 64) used |= 1ULL << c;
            }
        }
        int c = 0;
        while (c < 64 && ((used >> c) & 1ULL)) ++c;
        color[v] = c;
        if (c + 1 > ncolors) ncolors = c + 1;
    }
    return ncolors;
}

static int choose_branch_vertex(const uint64_t *cand, const uint64_t graph[][MAXW]) {
    int bestv = -1, bestd = -1;
    uint64_t left[MAXW];
    memcpy(left, cand, (size_t)W * sizeof(uint64_t));
    while (1) {
        int v = firstbit(left, W);
        if (v < 0) break;
        clrbit(left, v);
        int d = 0;
        for (int i = 0; i < W; ++i) d += pop64(cand[i] & graph[v][i]);
        if (d > bestd) {
            bestd = d;
            bestv = v;
        }
    }
    return bestv;
}

static void mis_rec(uint64_t *cand, int size, uint64_t *cur, const uint64_t graph[][MAXW]) {
    if (timed_out) return;
    if ((nodes & 4095LL) == 0 && tlimit > 0 && elapsed() > tlimit) {
        timed_out = 1;
        return;
    }
    ++nodes;
    int pc = popw(cand, W);
    if (size + pc <= best) return;
    if (pc == 0) {
        if (size > best) {
            best = size;
            memcpy(bestset_p, cur, (size_t)W * sizeof(uint64_t));
        }
        return;
    }
    if (pc <= 64) {
        int cb = greedy_clique_cover_bound(cand, graph);
        if (size + cb <= best) return;
    }
    int v = choose_branch_vertex(cand, graph);
    uint64_t cand_ex[MAXW];
    memcpy(cand_ex, cand, (size_t)W * sizeof(uint64_t));
    clrbit(cand_ex, v);
    mis_rec(cand_ex, size, cur, graph);

    setbit(cur, v);
    uint64_t cand_in[MAXW];
    for (int i = 0; i < W; ++i) cand_in[i] = cand_ex[i] & ~graph[v][i];
    mis_rec(cand_in, size + 1, cur, graph);
    clrbit(cur, v);
}

static int solve_mis_prime(const uint64_t graph[][MAXW], double limit, uint64_t *outset, int *exact) {
    best = 0;
    nodes = 0;
    timed_out = 0;
    tlimit = limit;
    t0 = clock();
    memset(bestset_p, 0, sizeof(bestset_p));

    uint64_t cand[MAXW], cur[MAXW], greedy[MAXW], left[MAXW];
    memset(cand, 0, sizeof(cand));
    memset(cur, 0, sizeof(cur));
    memset(greedy, 0, sizeof(greedy));
    for (int v = 0; v < N; ++v) setbit(cand, v);

    memcpy(left, cand, (size_t)W * sizeof(uint64_t));
    int gsz = 0;
    while (1) {
        int v = firstbit(left, W);
        if (v < 0) break;
        setbit(greedy, v);
        ++gsz;
        for (int i = 0; i < W; ++i) left[i] &= ~graph[v][i];
        clrbit(left, v);
    }
    best = gsz;
    memcpy(bestset_p, greedy, (size_t)W * sizeof(uint64_t));
    mis_rec(cand, 0, cur, graph);
    memcpy(outset, bestset_p, (size_t)W * sizeof(uint64_t));
    *exact = timed_out ? 0 : 1;
    return best;
}

typedef struct {
    int perm[MAXP];
} Gen;

static Gen gens[MAXGEN];
static int ngens;

static void apply_linear(const int16_t *x, int16_t *y, int kind, int i, int j, int scalar) {
    for (int k = 0; k < R; ++k) y[k] = x[k];
    if (kind == 0) {
        int16_t t = y[i];
        y[i] = y[j];
        y[j] = t;
    } else if (kind == 1) {
        y[i] = (int16_t)((y[i] + y[j]) % P);
    } else if (kind == 2) {
        y[i] = (int16_t)((y[i] * scalar) % P);
    }
}

static void add_gen(int kind, int i, int j, int scalar) {
    if (ngens >= MAXGEN) {
        fprintf(stderr, "too many generators\n");
        exit(1);
    }
    Gen *g = &gens[ngens++];
    for (int id = 0; id < N; ++id) {
        int16_t y[MAXR];
        apply_linear(vec[id], y, kind, i, j, scalar);
        g->perm[id] = find_vec(y);
    }
}

static void build_gens(void) {
    ngens = 0;
    for (int i = 0; i < R; ++i)
        for (int j = i + 1; j < R; ++j) add_gen(0, i, j, 0);
    for (int i = 0; i < R; ++i)
        for (int j = 0; j < R; ++j)
            if (i != j) add_gen(1, i, j, 0);
    if (P == 3) {
        for (int i = 0; i < R; ++i) add_gen(2, i, 0, 2);
    }
}

static void transform_mask(const uint64_t *in, uint64_t *out, const int *perm) {
    memset(out, 0, (size_t)W * sizeof(uint64_t));
    for (int id = 1; id < N; ++id) {
        if (getbit(in, id)) setbit(out, perm[id]);
    }
}

static int mask_cmp(const uint64_t *a, const uint64_t *b) {
    for (int i = 0; i < W; ++i) {
        if (a[i] < b[i]) return -1;
        if (a[i] > b[i]) return 1;
    }
    return 0;
}

static uint64_t mask_hash(const uint64_t *a) {
    uint64_t h = 1469598103934665603ULL;
    for (int i = 0; i < W; ++i) {
        h ^= a[i];
        h *= 1099511628211ULL;
    }
    return h;
}

typedef struct {
    uint64_t mask[MAXW];
    int coeffs[MAXC];
    unsigned char used;
} HEnt;

static HEnt *htable;
static int hcount;

static void hash_init(void) {
    htable = (HEnt *)calloc(HASHCAP, sizeof(HEnt));
    if (!htable) {
        fprintf(stderr, "oom hash\n");
        exit(1);
    }
    hcount = 0;
}

static HEnt *hash_get(const uint64_t *mask, int insert, const int *coeffs) {
    uint64_t h = mask_hash(mask);
    for (int k = 0; k < HASHCAP; ++k) {
        int idx = (int)((h + (uint64_t)k) & (HASHCAP - 1));
        HEnt *e = &htable[idx];
        if (!e->used) {
            if (!insert) return NULL;
            e->used = 1;
            memcpy(e->mask, mask, (size_t)W * sizeof(uint64_t));
            if (coeffs) memcpy(e->coeffs, coeffs, (size_t)NC * sizeof(int));
            ++hcount;
            return e;
        }
        if (mask_cmp(e->mask, mask) == 0) return e;
    }
    fprintf(stderr, "hash full\n");
    exit(1);
}

static void decode_coeffs(long long code, int p, int *a) {
    for (int t = NC - 1; t >= 0; --t) {
        a[t] = (int)(code % p);
        code /= p;
    }
}

static uint64_t (*g_masks)[MAXW] = NULL;

static int cmp_idx(const void *A, const void *B) {
    int ia = *(const int *)A;
    int ib = *(const int *)B;
    return mask_cmp(g_masks[ia], g_masks[ib]);
}

static int find_sorted_mask(uint64_t (*masks)[MAXW], int *ord, int mcount, const uint64_t *m) {
    int lo = 0, hi = mcount - 1;
    while (lo <= hi) {
        int mid = (lo + hi) >> 1;
        int c = mask_cmp(masks[ord[mid]], m);
        if (c == 0) return ord[mid];
        if (c < 0) lo = mid + 1;
        else hi = mid - 1;
    }
    return -1;
}

static void cmd_classify(int p, int r) {
    build_prime_vertices(p, r);
    build_gens();
    hash_init();
    long long total = 1;
    for (int t = 0; t < NC; ++t) total *= p;

    int a[MAXC];
    uint64_t mask[MAXW];
    for (long long code = 0; code < total; ++code) {
        decode_coeffs(code, p, a);
        zero_mask(a, mask);
        hash_get(mask, 1, a);
    }

    int mcount = hcount;
    uint64_t (*masks)[MAXW] = malloc((size_t)mcount * sizeof(*masks));
    int (*crep)[MAXC] = malloc((size_t)mcount * sizeof(*crep));
    int *ord = malloc((size_t)mcount * sizeof(int));
    char *seen = calloc((size_t)mcount, 1);
    if (!masks || !crep || !ord || !seen) {
        fprintf(stderr, "oom classify\n");
        exit(1);
    }
    int filled = 0;
    for (int i = 0; i < HASHCAP; ++i) {
        if (!htable[i].used) continue;
        memcpy(masks[filled], htable[i].mask, (size_t)W * sizeof(uint64_t));
        memcpy(crep[filled], htable[i].coeffs, (size_t)NC * sizeof(int));
        ord[filled] = filled;
        ++filled;
    }
    g_masks = masks;
    qsort(ord, (size_t)mcount, sizeof(int), cmp_idx);

    uint64_t (*orbit)[MAXW] = malloc((size_t)(mcount + 8) * sizeof(*orbit));
    if (!orbit) {
        fprintf(stderr, "oom orbit\n");
        exit(1);
    }

    printf("{\"p\":%d,\"r\":%d,\"n_forms\":%lld,\"n_zero_sets\":%d,\"classes\":[",
           p, r, total, mcount);
    int nclasses = 0;
    int first = 1;
    for (int si = 0; si < mcount; ++si) {
        int s = ord[si];
        if (seen[s]) continue;
        int qt = 0;
        memcpy(orbit[qt++], masks[s], (size_t)W * sizeof(uint64_t));
        seen[s] = 1;
        int canon_i = s;
        for (int qh = 0; qh < qt; ++qh) {
            for (int g = 0; g < ngens; ++g) {
                uint64_t nxt[MAXW];
                transform_mask(orbit[qh], nxt, gens[g].perm);
                int idx = find_sorted_mask(masks, ord, mcount, nxt);
                if (idx < 0) {
                    fprintf(stderr, "orbit left the quadratic zero-set family\n");
                    exit(1);
                }
                if (!seen[idx]) {
                    seen[idx] = 1;
                    memcpy(orbit[qt++], masks[idx], (size_t)W * sizeof(uint64_t));
                }
                if (mask_cmp(masks[idx], masks[canon_i]) < 0) canon_i = idx;
            }
        }
        if (!first) printf(",");
        first = 0;
        int z = popw(masks[canon_i], W);
        printf("{\"id\":%d,\"zeros\":%d,\"orbit\":%d,\"coeffs\":[", nclasses, z, qt);
        for (int t = 0; t < NC; ++t) {
            if (t) printf(",");
            printf("%d", crep[canon_i][t]);
        }
        printf("]}");
        ++nclasses;
    }
    printf("],\"n_classes\":%d}\n", nclasses);

    free(orbit);
    free(seen);
    free(masks);
    free(crep);
    free(ord);
    free(htable);
}

static int crt6(int a2, int a3) {
    for (int x = 0; x < 6; ++x)
        if ((x % 2) == a2 && (x % 3) == a3) return x;
    return 0;
}

static void build_strong(int r, const int *a2, const int *a3) {
    Rsp = r;
    N2 = 1;
    N3 = 1;
    for (int i = 0; i < r; ++i) {
        N2 *= 2;
        N3 *= 3;
    }
    SN = N2 * N3;
    SW = (SN + 63) / 64;
    if (SN > MAXS || SW > MAXSW) {
        fprintf(stderr, "strong N too big\n");
        exit(1);
    }
    for (int id = 0; id < N2; ++id) {
        int x = id;
        for (int i = r - 1; i >= 0; --i) {
            v2[id][i] = (int16_t)(x % 2);
            x /= 2;
        }
        int s = 0, t = 0;
        for (int i = 0; i < r; ++i)
            for (int j = i; j < r; ++j) {
                s += a2[t] * v2[id][i] * v2[id][j];
                ++t;
            }
        q2tab[id] = s & 1;
    }
    for (int id = 0; id < N3; ++id) {
        int x = id;
        for (int i = r - 1; i >= 0; --i) {
            v3[id][i] = (int16_t)(x % 3);
            x /= 3;
        }
        int s = 0, t = 0;
        for (int i = 0; i < r; ++i)
            for (int j = i; j < r; ++j) {
                s += a3[t] * v3[id][i] * v3[id][j];
                ++t;
            }
        q3tab[id] = s % 3;
        if (q3tab[id] < 0) q3tab[id] += 3;
    }
    for (int i = 0; i < SN; ++i) memset(sadj[i], 0, (size_t)SW * sizeof(uint64_t));
    for (int i = 0; i < SN; ++i) {
        int x2 = i / N3, x3 = i % N3;
        for (int j = i + 1; j < SN; ++j) {
            int y2 = j / N3, y3 = j % N3;
            int id2 = 0, id3 = 0;
            for (int k = 0; k < r; ++k) {
                int t2 = v2[x2][k] - v2[y2][k];
                if (t2 < 0) t2 += 2;
                int t3 = v3[x3][k] - v3[y3][k];
                if (t3 < 0) t3 += 3;
                id2 = id2 * 2 + t2;
                id3 = id3 * 3 + t3;
            }
            int ok2 = (id2 == 0) || (q2tab[id2] == 0);
            int ok3 = (id3 == 0) || (q3tab[id3] == 0);
            if ((id2 != 0 || id3 != 0) && ok2 && ok3) {
                sadj[i][j >> 6] |= 1ULL << (j & 63);
                sadj[j][i >> 6] |= 1ULL << (i & 63);
            }
        }
    }
}

static int iso_check(int r, const int *a6) {
    int a2[MAXC], a3[MAXC];
    int nc = ncoeff(r);
    for (int t = 0; t < nc; ++t) {
        a2[t] = a6[t] & 1;
        a3[t] = a6[t] % 3;
        if (a3[t] < 0) a3[t] += 3;
    }
    build_strong(r, a2, a3);
    int mismatches = 0, edges_h = 0, edges_s = 0;
    for (int i = 0; i < SN; ++i) {
        int x2 = i / N3, x3 = i % N3;
        int xi[MAXR];
        for (int k = 0; k < r; ++k) xi[k] = crt6(v2[x2][k], v3[x3][k]);
        for (int j = i + 1; j < SN; ++j) {
            int y2 = j / N3, y3 = j % N3;
            int d[MAXR];
            for (int k = 0; k < r; ++k) {
                int yk = crt6(v2[y2][k], v3[y3][k]);
                d[k] = xi[k] - yk;
                if (d[k] < 0) d[k] += 6;
            }
            int s = 0, t = 0;
            for (int u = 0; u < r; ++u)
                for (int v = u; v < r; ++v) {
                    s += a6[t] * d[u] * d[v];
                    ++t;
                }
            s %= 6;
            if (s < 0) s += 6;
            int edge_h = (s == 0);
            int edge_s = (int)((sadj[i][j >> 6] >> (j & 63)) & 1ULL);
            edges_h += edge_h;
            edges_s += edge_s;
            if (edge_h != edge_s) ++mismatches;
        }
    }
    printf("{\"r\":%d,\"vertices\":%d,\"edges_H\":%d,\"edges_strong\":%d,\"mismatches\":%d,\"iso\":%s}\n",
           r, SN, edges_h, edges_s, mismatches, mismatches == 0 ? "true" : "false");
    return mismatches == 0;
}

static void strong_mis_rec(uint64_t *cand, int size, uint64_t *cur) {
    if (timed_out) return;
    if ((nodes & 2047LL) == 0 && tlimit > 0 && elapsed() > tlimit) {
        timed_out = 1;
        return;
    }
    ++nodes;
    int pc = popw(cand, SW);
    if (size + pc <= best) return;
    if (pc == 0) {
        if (size > best) {
            best = size;
            memcpy(bestset_s, cur, (size_t)SW * sizeof(uint64_t));
        }
        return;
    }
    int v = -1, bestd = -1;
    uint64_t left[MAXSW];
    memcpy(left, cand, (size_t)SW * sizeof(uint64_t));
    while (1) {
        int b = firstbit(left, SW);
        if (b < 0) break;
        clrbit(left, b);
        int d = 0;
        for (int i = 0; i < SW; ++i) d += pop64(cand[i] & sadj[b][i]);
        if (d > bestd) {
            bestd = d;
            v = b;
        }
    }
    uint64_t cand_ex[MAXSW];
    memcpy(cand_ex, cand, (size_t)SW * sizeof(uint64_t));
    clrbit(cand_ex, v);
    strong_mis_rec(cand_ex, size, cur);
    if (timed_out) return;
    setbit(cur, v);
    uint64_t cand_in[MAXSW];
    for (int i = 0; i < SW; ++i) cand_in[i] = cand_ex[i] & ~sadj[v][i];
    strong_mis_rec(cand_in, size + 1, cur);
    clrbit(cur, v);
}

static void greedy_strong(uint64_t *out, int *sz) {
    uint64_t left[MAXSW], got[MAXSW];
    memset(got, 0, sizeof(got));
    memset(left, 0, sizeof(left));
    for (int v = 0; v < SN; ++v) setbit(left, v);
    int s = 0;
    while (1) {
        int v = firstbit(left, SW);
        if (v < 0) break;
        setbit(got, v);
        ++s;
        for (int i = 0; i < SW; ++i) left[i] &= ~sadj[v][i];
        clrbit(left, v);
    }
    memcpy(out, got, (size_t)SW * sizeof(uint64_t));
    *sz = s;
}

static int conflicts_with(const uint64_t *S, int v) {
    for (int i = 0; i < SW; ++i)
        if (S[i] & sadj[v][i]) return 1;
    return 0;
}

static int set_size_s(const uint64_t *S) { return popw(S, SW); }

static int rect_best;
static long long rect_nodes;
static int rect_timeout;
static int rect_N2, rect_WT;
static uint64_t rect_row[64][4];
static int rect_order[64];
static clock_t rect_t0;
static double rect_limit;

static void fill_rows(const uint64_t *S) {
    memset(rect_row, 0, sizeof(rect_row));
    for (int i = 0; i < SN; ++i) {
        if (!getbit(S, i)) continue;
        int x2 = i / N3, x3 = i % N3;
        rect_row[x2][x3 >> 6] |= 1ULL << (x3 & 63);
    }
}

static int max_rectangle_enum(const uint64_t *S) {
    int WT = (N3 + 63) / 64;
    fill_rows(S);
    int best_area = 0;
    int lim = 1 << N2;
    for (int m = 1; m < lim; ++m) {
        uint64_t inter[4];
        memset(inter, 0, sizeof(inter));
        for (int c = 0; c < N3; ++c) inter[c >> 6] |= 1ULL << (c & 63);
        int rows = 0;
        for (int r = 0; r < N2; ++r) {
            if (((m >> r) & 1) == 0) continue;
            ++rows;
            for (int w = 0; w < WT; ++w) inter[w] &= rect_row[r][w];
        }
        int cols = popw(inter, WT);
        int area = rows * cols;
        if (area > best_area) best_area = area;
    }
    return best_area;
}

static void rect_dfs(int pos, int rows, const uint64_t *inter) {
    if (rect_timeout) return;
    if ((rect_nodes & 8191LL) == 0 && rect_limit > 0 &&
        (double)(clock() - rect_t0) / CLOCKS_PER_SEC > rect_limit) {
        rect_timeout = 1;
        return;
    }
    ++rect_nodes;
    int cols = popw(inter, rect_WT);
    if (rows > 0 && rows * cols > rect_best) rect_best = rows * cols;
    if (pos >= rect_N2) return;
    int remain = rect_N2 - pos;
    if (rows > 0 && (rows + remain) * cols <= rect_best) return;
    for (int i = pos; i < rect_N2; ++i) {
        uint64_t nxt[4];
        int r = rect_order[i];
        if (rows == 0) memcpy(nxt, rect_row[r], (size_t)rect_WT * sizeof(uint64_t));
        else
            for (int w = 0; w < rect_WT; ++w) nxt[w] = inter[w] & rect_row[r][w];
        int c2 = popw(nxt, rect_WT);
        if (c2 == 0) continue;
        rect_dfs(i + 1, rows + 1, nxt);
        if (rect_timeout) return;
    }
}

static int max_rectangle_exact(const uint64_t *S, double limit, int *exact_out) {
    if (N2 <= 16) {
        *exact_out = 1;
        return max_rectangle_enum(S);
    }
    int WT = (N3 + 63) / 64;
    fill_rows(S);
    rect_N2 = N2;
    rect_WT = WT;
    rect_best = 0;
    rect_nodes = 0;
    rect_timeout = 0;
    rect_limit = limit;
    rect_t0 = clock();
    int wt[64];
    for (int r = 0; r < N2; ++r) {
        rect_order[r] = r;
        wt[r] = popw(rect_row[r], WT);
    }
    for (int i = 0; i < N2; ++i)
        for (int j = i + 1; j < N2; ++j)
            if (wt[rect_order[j]] > wt[rect_order[i]]) {
                int t = rect_order[i];
                rect_order[i] = rect_order[j];
                rect_order[j] = t;
            }
    uint64_t zero[4] = {0, 0, 0, 0};
    rect_dfs(0, 0, zero);
    *exact_out = rect_timeout ? 0 : 1;
    return rect_best;
}

static unsigned rng_state = 1;
static unsigned rnd(void) {
    rng_state = rng_state * 1664525u + 1013904223u;
    return rng_state;
}

static void print_set_pairs(const uint64_t *S) {
    printf("[");
    int first = 1;
    for (int i = 0; i < SN; ++i) {
        if (!getbit(S, i)) continue;
        if (!first) printf(",");
        first = 0;
        int x2 = i / N3, x3 = i % N3;
        printf("[");
        for (int k = 0; k < Rsp; ++k) {
            if (k) printf(",");
            printf("%d", crt6(v2[x2][k], v3[x3][k]));
        }
        printf("]");
    }
    printf("]");
}

static void cmd_search(int r, const int *a2, const int *a3, int steps, unsigned seed, double lambda) {
    build_strong(r, a2, a3);
    rng_state = seed ? seed : 1u;
    uint64_t S[MAXSW], bestS[MAXSW];
    memset(S, 0, sizeof(S));
    int gsz = 0;
    greedy_strong(S, &gsz);
    memcpy(bestS, S, (size_t)SW * sizeof(uint64_t));
    int best_sz = gsz;
    double best_score = (double)gsz;

    for (int step = 0; step < steps; ++step) {
        int v = (int)(rnd() % (unsigned)SN);
        uint64_t T[MAXSW];
        memcpy(T, S, (size_t)SW * sizeof(uint64_t));
        if (getbit(T, v)) {
            if ((rnd() & 3u) == 0) clrbit(T, v);
        } else if (!conflicts_with(T, v)) {
            setbit(T, v);
        } else {
            int conf[64], nc = 0;
            for (int u = 0; u < SN && nc < 64; ++u) {
                if (getbit(T, u) && ((sadj[v][u >> 6] >> (u & 63)) & 1ULL)) conf[nc++] = u;
            }
            if (nc) {
                int u = conf[rnd() % (unsigned)nc];
                clrbit(T, u);
                if (!conflicts_with(T, v)) setbit(T, v);
            }
        }
        int sz = set_size_s(T);
        double score = (double)sz;
        if (lambda > 0.0 && (step % 64 == 0 || sz >= best_sz)) {
            int rect_exact = 0;
            int rect = max_rectangle_exact(T, 0.005, &rect_exact);
            int defect = sz - rect;
            if (defect < 0) defect = 0;
            score = (double)sz + lambda * (double)defect;
        }
        if (sz > best_sz || (sz == best_sz && score > best_score)) {
            best_sz = sz;
            best_score = score;
            memcpy(bestS, T, (size_t)SW * sizeof(uint64_t));
        }
        int accept = (score + 1e-12 >= best_score) || (sz >= set_size_s(S));
        if (!accept) {
            double temp = 1.0 - (double)step / (double)(steps + 1);
            if ((rnd() % 1000u) < (unsigned)(30.0 * temp + 1.0)) accept = 1;
        }
        if (accept) memcpy(S, T, (size_t)SW * sizeof(uint64_t));
        if (step > 0 && step % (steps / 8 + 1) == 0)
            memcpy(S, bestS, (size_t)SW * sizeof(uint64_t));
    }
    int rect_exact = 0;
    int rect = max_rectangle_exact(bestS, 2.0, &rect_exact);
    printf("{\"r\":%d,\"size\":%d,\"rect\":%d,\"rect_exact\":%s,\"defect\":%d,\"set\":",
           r, best_sz, rect, rect_exact ? "true" : "false", best_sz - rect);
    print_set_pairs(bestS);
    printf("}\n");
}

static void cmd_strong_mis(int r, const int *a2, const int *a3, double limit) {
    build_strong(r, a2, a3);
    best = 0;
    nodes = 0;
    timed_out = 0;
    tlimit = limit;
    t0 = clock();
    memset(bestset_s, 0, sizeof(bestset_s));
    uint64_t greedy[MAXSW];
    int gsz = 0;
    greedy_strong(greedy, &gsz);
    best = gsz;
    memcpy(bestset_s, greedy, (size_t)SW * sizeof(uint64_t));

    if (SN <= 1296) {
        uint64_t cand[MAXSW], cur[MAXSW], cand0[MAXSW];
        memset(cand, 0, sizeof(cand));
        memset(cur, 0, sizeof(cur));
        for (int v = 0; v < SN; ++v) setbit(cand, v);
        /* Vertex-transitivity: some maximum independent set contains 0. */
        setbit(cur, 0);
        for (int i = 0; i < SW; ++i) cand0[i] = cand[i] & ~sadj[0][i];
        clrbit(cand0, 0);
        strong_mis_rec(cand0, 1, cur);
    } else {
        timed_out = 1;
    }
    int exact = timed_out ? 0 : 1;
    int rect_exact = 0;
    int rect = max_rectangle_exact(bestset_s, 2.0, &rect_exact);
    printf("{\"r\":%d,\"vertices\":%d,\"alpha\":%d,\"exact\":%s,\"nodes\":%lld,\"rect\":%d,\"rect_exact\":%s,\"defect\":%d,\"set\":",
           r, SN, best, exact ? "true" : "false", nodes, rect, rect_exact ? "true" : "false", best - rect);
    print_set_pairs(bestset_s);
    printf("}\n");
}

static void print_witness_prime(const uint64_t *S) {
    printf("[");
    int first = 1;
    for (int i = 0; i < N; ++i) {
        if (!getbit(S, i)) continue;
        if (!first) printf(",");
        first = 0;
        printf("[");
        for (int k = 0; k < R; ++k) {
            if (k) printf(",");
            printf("%d", vec[i][k]);
        }
        printf("]");
    }
    printf("]");
}

static void cmd_mis(int p, int r, const int *a, double limit, int complement) {
    build_prime_vertices(p, r);
    build_prime_graph(a);
    uint64_t outset[MAXW];
    int exact = 0;
    int val = solve_mis_prime(complement ? cadj : adj, limit, outset, &exact);
    int deg = 0;
    for (int j = 1; j < N; ++j)
        if (getbit(adj[0], j)) ++deg;
    printf("{\"p\":%d,\"r\":%d,\"value\":%d,\"exact\":%s,\"nodes\":%lld,\"degree\":%d,\"complement\":%s,\"witness\":",
           p, r, val, exact ? "true" : "false", nodes, deg, complement ? "true" : "false");
    print_witness_prime(outset);
    printf("}\n");
}

static int parse_coeffs(int argc, char **argv, int start, int nc, int *a) {
    if (start + nc > argc) return 0;
    for (int i = 0; i < nc; ++i) a[i] = atoi(argv[start + i]);
    return 1;
}

int main(int argc, char **argv) {
    if (argc < 2) {
        fprintf(stderr, "usage: engine classify|mis|omega|iso|strong_mis|search ...\n");
        return 1;
    }
    if (strcmp(argv[1], "classify") == 0) {
        cmd_classify(atoi(argv[2]), atoi(argv[3]));
        return 0;
    }
    if (strcmp(argv[1], "mis") == 0 || strcmp(argv[1], "omega") == 0) {
        int p = atoi(argv[2]), r = atoi(argv[3]);
        double limit = atof(argv[4]);
        int nc = ncoeff(r);
        int a[MAXC];
        if (!parse_coeffs(argc, argv, 5, nc, a)) return 1;
        cmd_mis(p, r, a, limit, strcmp(argv[1], "omega") == 0);
        return 0;
    }
    if (strcmp(argv[1], "iso") == 0) {
        int r = atoi(argv[2]);
        int nc = ncoeff(r);
        int a[MAXC];
        if (!parse_coeffs(argc, argv, 3, nc, a)) return 1;
        return iso_check(r, a) ? 0 : 2;
    }
    if (strcmp(argv[1], "strong_mis") == 0) {
        int r = atoi(argv[2]);
        double limit = atof(argv[3]);
        int nc = ncoeff(r);
        int a2[MAXC], a3[MAXC];
        if (!parse_coeffs(argc, argv, 4, nc, a2)) return 1;
        if (!parse_coeffs(argc, argv, 4 + nc, nc, a3)) return 1;
        cmd_strong_mis(r, a2, a3, limit);
        return 0;
    }
    if (strcmp(argv[1], "search") == 0) {
        int r = atoi(argv[2]);
        int steps = atoi(argv[3]);
        unsigned seed = (unsigned)atoi(argv[4]);
        double lambda = atof(argv[5]);
        int nc = ncoeff(r);
        int a2[MAXC], a3[MAXC];
        if (!parse_coeffs(argc, argv, 6, nc, a2)) return 1;
        if (!parse_coeffs(argc, argv, 6 + nc, nc, a3)) return 1;
        cmd_search(r, a2, a3, steps, seed, lambda);
        return 0;
    }
    fprintf(stderr, "unknown command\n");
    return 1;
}
