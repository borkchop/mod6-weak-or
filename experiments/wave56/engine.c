/* Wave 56 engine: quadratic Cayley graphs on (Z/6Z)^r, MIS, ranks, spectra. */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <time.h>

#define MAXR 6
#define MAXN 46656
#define MAXM 64 /* upper-tri coeffs + linear: r(r+1)/2 + r <= 27 */

static int R;
static int N; /* 6^r */
static int NV; /* number of vertices in current graph */
static int16_t vec[MAXN][MAXR];
static int16_t Qtab[MAXN]; /* Q on each vector index */
static int idx_of[6][6][6][6][6][6];

static int ncoeff(int r) { return r * (r + 1) / 2; }

static void decode(int r, int id, int16_t *v) {
    for (int i = r - 1; i >= 0; --i) {
        v[i] = (int16_t)(id % 6);
        id /= 6;
    }
}

static int encode(int r, const int16_t *v) {
    int id = 0;
    for (int i = 0; i < r; ++i) id = id * 6 + v[i];
    return id;
}

static void build_index(int r) {
    R = r;
    N = 1;
    for (int i = 0; i < r; ++i) N *= 6;
    for (int id = 0; id < N; ++id) {
        decode(r, id, vec[id]);
        int16_t *v = vec[id];
        int a0 = r > 0 ? v[0] : 0, a1 = r > 1 ? v[1] : 0, a2 = r > 2 ? v[2] : 0;
        int a3 = r > 3 ? v[3] : 0, a4 = r > 4 ? v[4] : 0, a5 = r > 5 ? v[5] : 0;
        idx_of[a0][a1][a2][a3][a4][a5] = id;
    }
}

static int vid(const int16_t *v) {
    return idx_of[R > 0 ? v[0] : 0][R > 1 ? v[1] : 0][R > 2 ? v[2] : 0]
                 [R > 3 ? v[3] : 0][R > 4 ? v[4] : 0][R > 5 ? v[5] : 0];
}

/* Upper-triangular Q, optional linear terms stored after quadratic coeffs. */
static int Q_eval(const int16_t *v, const int *a, int r, int nlin) {
    int s = 0, t = 0;
    for (int i = 0; i < r; ++i) {
        for (int j = i; j < r; ++j) {
            s += a[t++] * v[i] * v[j];
        }
    }
    if (nlin) {
        for (int i = 0; i < r; ++i) s += a[t++] * v[i];
    }
    s %= 6;
    if (s < 0) s += 6;
    return s;
}

static int Q_sym_eval(const int16_t *v, const int *A, int r) {
    /* A stored row-major r*r symmetric */
    int s = 0;
    for (int i = 0; i < r; ++i) {
        s += A[i * r + i] * v[i] * v[i];
        for (int j = i + 1; j < r; ++j)
            s += 2 * A[i * r + j] * v[i] * v[j];
    }
    s %= 6;
    if (s < 0) s += 6;
    return s;
}

static void fill_Qtab_upper(const int *a, int r, int nlin) {
    for (int id = 0; id < N; ++id) Qtab[id] = (int16_t)Q_eval(vec[id], a, r, nlin);
}

static void fill_Qtab_sym(const int *A, int r) {
    for (int id = 0; id < N; ++id) Qtab[id] = (int16_t)Q_sym_eval(vec[id], A, r);
}

static int zero_count(void) {
    int z = 0;
    for (int i = 0; i < N; ++i) if (Qtab[i] == 0) ++z;
    return z;
}

/* Difference index of vec[i]-vec[j] */
static int diff_id(int i, int j) {
    int16_t d[MAXR];
    for (int k = 0; k < R; ++k) {
        int t = vec[i][k] - vec[j][k];
        if (t < 0) t += 6;
        d[k] = (int16_t)t;
    }
    return vid(d);
}

/* ---------- bitset helpers ---------- */
static int W; /* number of 64-bit words */
static uint64_t *neigh; /* NV * W */

static inline int popcnt64(uint64_t x) { return __builtin_popcountll(x); }

static int bit_count_andnot(const uint64_t *a, const uint64_t *b) {
    int s = 0;
    for (int w = 0; w < W; ++w) s += popcnt64(a[w] & ~b[w]);
    return s;
}

static int bit_count(const uint64_t *a) {
    int s = 0;
    for (int w = 0; w < W; ++w) s += popcnt64(a[w]);
    return s;
}

static void build_graph_full(void) {
    NV = N;
    W = (NV + 63) / 64;
    free(neigh);
    neigh = (uint64_t *)calloc((size_t)NV * (size_t)W, sizeof(uint64_t));
    if (!neigh) { fprintf(stderr, "oom neigh\n"); exit(1); }
    for (int i = 0; i < NV; ++i) {
        for (int j = i + 1; j < NV; ++j) {
            /* Undirected compatibility: both ordered differences must be nonzero.
               Pure quadratic forms are even, so the two tests agree. Linear terms
               can make Q odd, and a matching Gram needs every ordered pair. */
            if (Qtab[diff_id(i, j)] == 0 || Qtab[diff_id(j, i)] == 0) {
                neigh[(size_t)i * W + (j >> 6)] |= 1ULL << (j & 63);
                neigh[(size_t)j * W + (i >> 6)] |= 1ULL << (i & 63);
            }
        }
    }
}

/* ---------- exact MIS: Tomita-style with greedy coloring bound ---------- */
static int best_mis;
static uint64_t *best_mask;
static long long nodes;
static long long node_limit;
static int timed_out;
static clock_t t0;
static double time_limit_sec;

static int time_up(void) {
    if (node_limit && nodes >= node_limit) return 1;
    if (time_limit_sec > 0 && (nodes & 4095) == 0) {
        double dt = (double)(clock() - t0) / CLOCKS_PER_SEC;
        if (dt >= time_limit_sec) return 1;
    }
    return 0;
}

/* Clique-cover coloring of the candidate set in H: each color class is a clique,
   so alpha <= number of colors. Also fills order[] with vertices in reverse color
   order (Tomita). */
static int color_sort(const uint64_t *cand, int *order, int *colors) {
    uint64_t remain[128];
    memcpy(remain, cand, (size_t)W * sizeof(uint64_t));
    int nleft = bit_count(remain);
    int color = 0;
    int nord = 0;
    int *tmp_order = (int *)malloc((size_t)NV * sizeof(int));
    int *tmp_col = (int *)malloc((size_t)NV * sizeof(int));
    if (!tmp_order || !tmp_col) { fprintf(stderr, "oom color\n"); exit(1); }
    while (nleft > 0) {
        ++color;
        uint64_t forbidden[128];
        memset(forbidden, 0, (size_t)W * sizeof(uint64_t));
        uint64_t avail[128];
        for (int w = 0; w < W; ++w) avail[w] = remain[w];
        int placed = 0;
        for (int w = 0; w < W; ++w) {
            uint64_t bits = avail[w];
            while (bits) {
                int b = __builtin_ctzll(bits);
                int v = (w << 6) + b;
                bits &= bits - 1;
                if ((remain[v >> 6] >> (v & 63)) & 1ULL) {
                    if (((forbidden[v >> 6] >> (v & 63)) & 1ULL) == 0) {
                        tmp_order[nord] = v;
                        tmp_col[nord] = color;
                        ++nord;
                        ++placed;
                        remain[v >> 6] &= ~(1ULL << (v & 63));
                        /* clique class: forbid vertices that are not adjacent to v */
                        const uint64_t *nv = neigh + (size_t)v * W;
                        for (int t = 0; t < W; ++t) forbidden[t] |= ~nv[t];
                        forbidden[v >> 6] |= 1ULL << (v & 63);
                    }
                }
            }
        }
        nleft -= placed;
        if (placed == 0) break; /* safety */
    }
    /* reverse: Tomita expands high colors first */
    for (int i = 0; i < nord; ++i) {
        order[i] = tmp_order[nord - 1 - i];
        colors[i] = tmp_col[nord - 1 - i];
    }
    free(tmp_order);
    free(tmp_col);
    return color;
}

static int *color_order_stack;
static int *color_cols_stack;
static int color_stack_nv;

static void ensure_color_stack(void) {
    if (color_stack_nv == NV && color_order_stack) return;
    free(color_order_stack);
    free(color_cols_stack);
    color_order_stack = (int *)malloc((size_t)(NV + 2) * (size_t)NV * sizeof(int));
    color_cols_stack = (int *)malloc((size_t)(NV + 2) * (size_t)NV * sizeof(int));
    if (!color_order_stack || !color_cols_stack) { fprintf(stderr, "oom color stack\n"); exit(1); }
    color_stack_nv = NV;
}

static void mis_rec_d(uint64_t *cand, int size, uint64_t *cur, int depth) {
    if (timed_out) return;
    ++nodes;
    if (time_up()) { timed_out = 1; return; }
    int nc = bit_count(cand);
    if (size + nc <= best_mis) return;
    if (nc == 0) {
        if (size > best_mis) {
            best_mis = size;
            memcpy(best_mask, cur, (size_t)W * sizeof(uint64_t));
        }
        return;
    }
    int *order = color_order_stack + (size_t)depth * (size_t)NV;
    int *cols = color_cols_stack + (size_t)depth * (size_t)NV;
    int ncol = color_sort(cand, order, cols);
    if (size + ncol <= best_mis) return;
    for (int k = 0; k < nc; ++k) {
        if (size + cols[k] <= best_mis) return;
        int v = order[k];
        if (((cand[v >> 6] >> (v & 63)) & 1ULL) == 0) continue;
        uint64_t next[128];
        const uint64_t *nv = neigh + (size_t)v * W;
        for (int w = 0; w < W; ++w) next[w] = cand[w] & ~nv[w];
        next[v >> 6] &= ~(1ULL << (v & 63));
        cur[v >> 6] |= 1ULL << (v & 63);
        mis_rec_d(next, size + 1, cur, depth + 1);
        cur[v >> 6] &= ~(1ULL << (v & 63));
        cand[v >> 6] &= ~(1ULL << (v & 63));
        if (timed_out) return;
        if (size + bit_count(cand) <= best_mis) return;
    }
}

static void mis_rec(uint64_t *cand, int size, uint64_t *cur) {
    ensure_color_stack();
    mis_rec_d(cand, size, cur, 0);
}

static void set_to_mask(const int *S, int m, uint64_t *mask) {
    memset(mask, 0, (size_t)W * sizeof(uint64_t));
    for (int i = 0; i < m; ++i) mask[S[i] >> 6] |= 1ULL << (S[i] & 63);
}

static int exact_mis(int greedy_seed, const int *seedS) {
    best_mis = greedy_seed;
    nodes = 0;
    timed_out = 0;
    t0 = clock();
    uint64_t cand[128];
    uint64_t cur[128];
    memset(cand, 0, sizeof(cand));
    memset(cur, 0, sizeof(cur));
    if (seedS && greedy_seed > 0) set_to_mask(seedS, greedy_seed, best_mask);
    else memset(best_mask, 0, (size_t)W * sizeof(uint64_t));
    for (int i = 0; i < NV; ++i) cand[i >> 6] |= 1ULL << (i & 63);
    mis_rec(cand, 0, cur);
    return best_mis;
}

/* ---------- greedy / local search ---------- */
static uint64_t rng_state = 0x9e3779b97f4a7c15ULL;
static uint64_t rnd(void) {
    rng_state ^= rng_state << 7;
    rng_state ^= rng_state >> 9;
    return rng_state;
}

static int greedy_once(int *outS) {
    int *perm = (int *)malloc((size_t)NV * sizeof(int));
    for (int i = 0; i < NV; ++i) perm[i] = i;
    for (int i = NV - 1; i > 0; --i) {
        int j = (int)(rnd() % (uint64_t)(i + 1));
        int tmp = perm[i]; perm[i] = perm[j]; perm[j] = tmp;
    }
    uint64_t blocked[128];
    memset(blocked, 0, (size_t)W * sizeof(uint64_t));
    int m = 0;
    for (int t = 0; t < NV; ++t) {
        int v = perm[t];
        if (((blocked[v >> 6] >> (v & 63)) & 1ULL) == 0) {
            outS[m++] = v;
            blocked[v >> 6] |= 1ULL << (v & 63);
            const uint64_t *nv = neigh + (size_t)v * W;
            for (int w = 0; w < W; ++w) blocked[w] |= nv[w];
        }
    }
    free(perm);
    return m;
}

static int greedy_best(int trials, int *outS) {
    int *tmp = (int *)malloc((size_t)NV * sizeof(int));
    int best = 0;
    for (int t = 0; t < trials; ++t) {
        int m = greedy_once(tmp);
        if (m > best) {
            best = m;
            memcpy(outS, tmp, (size_t)m * sizeof(int));
        }
    }
    free(tmp);
    return best;
}

/* Check independent */
static int is_independent(const int *S, int m) {
    for (int a = 0; a < m; ++a)
        for (int b = a + 1; b < m; ++b)
            if (Qtab[diff_id(S[a], S[b])] == 0 || Qtab[diff_id(S[b], S[a])] == 0) return 0;
    return 1;
}

/* Local search: try add, swap 1-for-2, random kicks. */
static int local_search(int *S, int m, int steps) {
    uint8_t inS[MAXN];
    int conflict[MAXN]; /* number of neighbors in S */
    memset(inS, 0, (size_t)NV);
    memset(conflict, 0, (size_t)NV * sizeof(int));
    for (int i = 0; i < m; ++i) inS[S[i]] = 1;
    for (int v = 0; v < NV; ++v) {
        int c = 0;
        const uint64_t *nv = neigh + (size_t)v * W;
        for (int i = 0; i < m; ++i) {
            int u = S[i];
            if ((nv[u >> 6] >> (u & 63)) & 1ULL) ++c;
        }
        conflict[v] = c;
    }
    int best = m;
    int *bestS = (int *)malloc((size_t)NV * sizeof(int));
    memcpy(bestS, S, (size_t)m * sizeof(int));

    for (int step = 0; step < steps; ++step) {
        /* try to add a free vertex */
        int added = 0;
        int start = (int)(rnd() % (uint64_t)NV);
        for (int k = 0; k < NV; ++k) {
            int v = (start + k) % NV;
            if (!inS[v] && conflict[v] == 0) {
                inS[v] = 1;
                S[m++] = v;
                const uint64_t *nv = neigh + (size_t)v * W;
                for (int u = 0; u < NV; ++u)
                    if ((nv[u >> 6] >> (u & 63)) & 1ULL) conflict[u]++;
                added = 1;
                break;
            }
        }
        if (added) {
            if (m > best) {
                best = m;
                memcpy(bestS, S, (size_t)m * sizeof(int));
            }
            continue;
        }
        /* 1-2 swap: pick a vertex with conflict 1? or random remove + add two */
        if (m == 0) break;
        int ri = (int)(rnd() % (uint64_t)m);
        int rem = S[ri];
        /* remove rem */
        inS[rem] = 0;
        S[ri] = S[m - 1];
        --m;
        const uint64_t *nv = neigh + (size_t)rem * W;
        for (int u = 0; u < NV; ++u)
            if ((nv[u >> 6] >> (u & 63)) & 1ULL) conflict[u]--;
        /* add all free */
        int added2 = 0;
        start = (int)(rnd() % (uint64_t)NV);
        for (int k = 0; k < NV; ++k) {
            int v = (start + k) % NV;
            if (!inS[v] && conflict[v] == 0) {
                inS[v] = 1;
                S[m++] = v;
                const uint64_t *nw = neigh + (size_t)v * W;
                for (int u = 0; u < NV; ++u)
                    if ((nw[u >> 6] >> (u & 63)) & 1ULL) conflict[u]++;
                ++added2;
            }
        }
        if (m > best) {
            best = m;
            memcpy(bestS, S, (size_t)m * sizeof(int));
        }
        /* if we only added 0 or 1, we didn't improve; occasionally keep anyway */
        (void)added2;
    }
    memcpy(S, bestS, (size_t)best * sizeof(int));
    free(bestS);
    return best;
}

/* Simulated annealing on independent sets, bit-parallel free-vertex tests. */
static int anneal(int *S, int m, int steps, double t0, double t1) {
    uint8_t inS[MAXN];
    int conflict[MAXN];
    memset(inS, 0, (size_t)NV);
    memset(conflict, 0, (size_t)NV * sizeof(int));
    for (int i = 0; i < m; ++i) inS[S[i]] = 1;
    for (int v = 0; v < NV; ++v) {
        int c = 0;
        const uint64_t *nv = neigh + (size_t)v * W;
        for (int i = 0; i < m; ++i) {
            int u = S[i];
            if ((nv[u >> 6] >> (u & 63)) & 1ULL) ++c;
        }
        conflict[v] = c;
    }
    int best = m;
    int *bestS = (int *)malloc((size_t)NV * sizeof(int));
    memcpy(bestS, S, (size_t)m * sizeof(int));

    for (int step = 0; step < steps; ++step) {
        double temp = t0 + (t1 - t0) * ((double)step / (double)(steps > 1 ? steps - 1 : 1));
        /* Always absorb free vertices. */
        int progressed = 1;
        while (progressed) {
            progressed = 0;
            for (int v = 0; v < NV; ++v) {
                if (!inS[v] && conflict[v] == 0) {
                    inS[v] = 1;
                    S[m++] = v;
                    const uint64_t *nv = neigh + (size_t)v * W;
                    for (int u = 0; u < NV; ++u)
                        if ((nv[u >> 6] >> (u & 63)) & 1ULL) conflict[u]++;
                    progressed = 1;
                }
            }
        }
        if (m > best) {
            best = m;
            memcpy(bestS, S, (size_t)m * sizeof(int));
        }
        if (m == 0) break;
        /* Remove a random vertex, then try to add a vertex of conflict 0 or 1. */
        int ri = (int)(rnd() % (uint64_t)m);
        int rem = S[ri];
        inS[rem] = 0;
        S[ri] = S[m - 1];
        --m;
        const uint64_t *nv = neigh + (size_t)rem * W;
        for (int u = 0; u < NV; ++u)
            if ((nv[u >> 6] >> (u & 63)) & 1ULL) conflict[u]--;

        int cand = -1;
        int start = (int)(rnd() % (uint64_t)NV);
        for (int k = 0; k < NV; ++k) {
            int v = (start + k) % NV;
            if (!inS[v] && conflict[v] <= 1) { cand = v; break; }
        }
        if (cand < 0) continue;
        if (conflict[cand] == 1) {
            /* remove the unique blocker if temperature accepts */
            int blocker = -1;
            const uint64_t *nc = neigh + (size_t)cand * W;
            for (int i = 0; i < m; ++i) {
                int u = S[i];
                if ((nc[u >> 6] >> (u & 63)) & 1ULL) { blocker = i; break; }
            }
            double accept = (temp <= 0) ? 0.0 : exp(-1.0 / temp);
            if (blocker >= 0 && ((rnd() >> 11) * (1.0 / 9007199254740992.0)) < accept) {
                int b = S[blocker];
                inS[b] = 0;
                S[blocker] = S[m - 1];
                --m;
                const uint64_t *nb = neigh + (size_t)b * W;
                for (int u = 0; u < NV; ++u)
                    if ((nb[u >> 6] >> (u & 63)) & 1ULL) conflict[u]--;
            } else {
                continue;
            }
        }
        if (!inS[cand] && conflict[cand] == 0) {
            inS[cand] = 1;
            S[m++] = cand;
            const uint64_t *nw = neigh + (size_t)cand * W;
            for (int u = 0; u < NV; ++u)
                if ((nw[u >> 6] >> (u & 63)) & 1ULL) conflict[u]++;
        }
    }
    memcpy(S, bestS, (size_t)best * sizeof(int));
    free(bestS);
    return best;
}

/* ---------- ranks over F2 / F3 of Gram on S ---------- */
static int rank_mod_gram(const int *S, int m, int p) {
    /* Gaussian elimination on m x m Gram G_ab = Q(S_a - S_b) */
    int *A = (int *)malloc((size_t)m * (size_t)m * sizeof(int));
    for (int i = 0; i < m; ++i)
        for (int j = 0; j < m; ++j)
            A[i * m + j] = Qtab[diff_id(S[i], S[j])] % p;
    int rank = 0, row = 0;
    for (int col = 0; col < m && row < m; ++col) {
        int piv = -1;
        for (int i = row; i < m; ++i) if (A[i * m + col] % p) { piv = i; break; }
        if (piv < 0) continue;
        if (piv != row) {
            for (int j = 0; j < m; ++j) {
                int tmp = A[row * m + j];
                A[row * m + j] = A[piv * m + j];
                A[piv * m + j] = tmp;
            }
        }
        int inv = 1;
        if (p == 3) {
            int v = A[row * m + col] % 3;
            inv = (v == 1) ? 1 : 2; /* 2*2=4=1 mod 3 */
        }
        for (int j = 0; j < m; ++j) A[row * m + j] = (A[row * m + j] * inv) % p;
        for (int i = 0; i < m; ++i) if (i != row && A[i * m + col]) {
            int f = A[i * m + col];
            for (int j = 0; j < m; ++j) {
                int val = A[i * m + j] - f * A[row * m + j];
                val %= p; if (val < 0) val += p;
                A[i * m + j] = val;
            }
        }
        ++rank; ++row;
    }
    free(A);
    return rank;
}

static void print_set(const int *S, int m) {
    for (int i = 0; i < m; ++i) {
        for (int k = 0; k < R; ++k) {
            if (k) putchar(' ');
            printf("%d", vec[S[i]][k]);
        }
        putchar('\n');
    }
}

static void mask_to_set(const uint64_t *mask, int *S, int *m) {
    int c = 0;
    for (int i = 0; i < NV; ++i)
        if ((mask[i >> 6] >> (i & 63)) & 1ULL) S[c++] = i;
    *m = c;
}

/* ---------- spectrum via characters (small r) ---------- */
static void spectrum_stats(double *lam_min, double *lam_max, int *degree) {
    int d = zero_count() - 1;
    *degree = d;
    /* For each character chi in (Z/6Z)^r, eigenvalue sum_{c in C} exp(2 pi i <chi,c>/6) */
    double lmin = 1e100, lmax = -1e100;
    double two_pi_over_6 = 2.0 * M_PI / 6.0;
    /* Precompute connection set ids */
    int *C = (int *)malloc((size_t)N * sizeof(int));
    int nc = 0;
    for (int i = 0; i < N; ++i) {
        int is0 = 1;
        for (int k = 0; k < R; ++k) if (vec[i][k]) { is0 = 0; break; }
        if (!is0 && Qtab[i] == 0) C[nc++] = i;
    }
    for (int cid = 0; cid < N; ++cid) {
        double re = 0.0, im = 0.0;
        for (int t = 0; t < nc; ++t) {
            int ip = 0;
            for (int k = 0; k < R; ++k) ip += vec[cid][k] * vec[C[t]][k];
            ip %= 6;
            double ang = two_pi_over_6 * ip;
            re += cos(ang);
            im += sin(ang);
        }
        (void)im;
        if (re < lmin) lmin = re;
        if (re > lmax) lmax = re;
    }
    free(C);
    *lam_min = lmin;
    *lam_max = lmax;
}

/* ---------- CLI ---------- */
static void usage(void) {
    fprintf(stderr,
        "usage:\n"
        "  engine zeros r a0 a1 ...\n"
        "  engine greedy r trials seed a0 a1 ...\n"
        "  engine localsearch r trials steps seed a0 ...\n"
        "  engine anneal r trials steps seed a0 ...\n"
        "  engine randscan r nforms trials steps seed\n"
        "  engine exact r seed_limit time_limit a0 ...\n"
        "  engine ranks r m  then m lines of vectors   (reads Q coeffs after m?)\n"
        "  engine scan_r2\n"
        "  engine scan_r3_greedy trials\n"
        "  engine spectrum r a0 ...\n"
        "  engine sym_scan r trials\n");
}

int main(int argc, char **argv) {
    if (argc < 2) { usage(); return 1; }
    const char *cmd = argv[1];
    best_mask = (uint64_t *)calloc(128, sizeof(uint64_t));

    if (!strcmp(cmd, "scan_r2")) {
        build_index(2);
        int a[3];
        int best_alpha = 0;
        int best_a[3] = {0};
        int hist[40];
        memset(hist, 0, sizeof(hist));
        int *S = (int *)malloc(64 * sizeof(int));
        for (a[0] = 0; a[0] < 6; ++a[0])
        for (a[1] = 0; a[1] < 6; ++a[1])
        for (a[2] = 0; a[2] < 6; ++a[2]) {
            fill_Qtab_upper(a, 2, 0);
            build_graph_full();
            node_limit = 0; time_limit_sec = 0;
            int g = greedy_best(20, S);
            int alpha = exact_mis(g, S);
            if (timed_out) { fprintf(stderr, "timeout r2\n"); return 2; }
            if (alpha < 40) hist[alpha]++;
            int r2 = 0, r3 = 0, ncmp = 0;
            if (alpha > 0) {
                mask_to_set(best_mask, S, &alpha);
                r2 = rank_mod_gram(S, alpha, 2);
                r3 = rank_mod_gram(S, alpha, 3);
                ncmp = r2 > r3 ? r2 : r3;
            }
            printf("FORM %d %d %d zeros %d alpha %d rank2 %d rank3 %d n %d\n",
                   a[0], a[1], a[2], zero_count(), alpha, r2, r3, ncmp);
            if (alpha > best_alpha || (alpha == best_alpha && ncmp < (best_a[0]+1))) {
                /* keep max alpha, then we'll rescan */
            }
            if (alpha > best_alpha) {
                best_alpha = alpha;
                best_a[0] = a[0]; best_a[1] = a[1]; best_a[2] = a[2];
            }
        }
        printf("BEST_ALPHA %d FORM %d %d %d\n", best_alpha, best_a[0], best_a[1], best_a[2]);
        free(S);
        return 0;
    }

    if (!strcmp(cmd, "scan_r3_exact")) {
        double tlim = argc > 2 ? atof(argv[2]) : 0.05;
        build_index(3);
        int a[6];
        int *S = (int *)malloc((size_t)N * sizeof(int));
        int nforms = 0, ntimeout = 0, global_best = 0;
        int best_form[6] = {0};
        int best_n = 0, best_z = 0, best_r2 = 0, best_r3 = 0;
        int hist[80];
        memset(hist, 0, sizeof(hist));
        for (a[0]=0;a[0]<6;++a[0])
        for (a[1]=0;a[1]<6;++a[1])
        for (a[2]=0;a[2]<6;++a[2])
        for (a[3]=0;a[3]<6;++a[3])
        for (a[4]=0;a[4]<6;++a[4])
        for (a[5]=0;a[5]<6;++a[5]) {
            fill_Qtab_upper(a, 3, 0);
            int z = zero_count();
            build_graph_full();
            rng_state = 0x123456789ULL ^ (uint64_t)nforms;
            int m = greedy_best(12, S);
            m = local_search(S, m, 80);
            time_limit_sec = tlim;
            node_limit = 0;
            int alpha = exact_mis(m, S);
            if (timed_out) {
                ++ntimeout;
                printf("TIMEOUT");
                for (int i = 0; i < 6; ++i) printf(" %d", a[i]);
                printf(" zeros %d ls %d partial %d nodes %lld\n", z, m, alpha, nodes);
                alpha = m; /* keep certified lower bound from LS if timeout */
                /* recompute set from LS: S still holds LS set only if exact didn't overwrite.
                   exact_mis writes best_mask; if timeout, best_mask is best found. */
                mask_to_set(best_mask, S, &alpha);
            } else {
                mask_to_set(best_mask, S, &alpha);
                if (alpha < 80) hist[alpha]++;
            }
            int r2 = rank_mod_gram(S, alpha, 2);
            int r3 = rank_mod_gram(S, alpha, 3);
            int ncmp = r2 > r3 ? r2 : r3;
            if (!timed_out && (alpha > global_best || (alpha == global_best && ncmp && ncmp < best_n))) {
                global_best = alpha; best_n = ncmp; best_z = z; best_r2 = r2; best_r3 = r3;
                memcpy(best_form, a, sizeof(a));
            }
            ++nforms;
            if ((nforms % 2000) == 0)
                fprintf(stderr, "exact scanned %d timeouts %d best %d\n", nforms, ntimeout, global_best);
        }
        printf("SCANNED %d TIMEOUTS %d BEST_CERTIFIED_M %d n %d zeros %d rank2 %d rank3 %d FORM",
               nforms, ntimeout, global_best, best_n, best_z, best_r2, best_r3);
        for (int i = 0; i < 6; ++i) printf(" %d", best_form[i]);
        printf("\nHIST");
        for (int m = 0; m < 80; ++m) if (hist[m]) printf(" %d:%d", m, hist[m]);
        printf("\n");
        free(S);
        return 0;
    }

    if (!strcmp(cmd, "scan_r3_ls")) {
        int trials = argc > 2 ? atoi(argv[2]) : 8;
        int steps = argc > 3 ? atoi(argv[3]) : 60;
        build_index(3);
        int a[6];
        int *S = (int *)malloc((size_t)N * sizeof(int));
        int best_by_n[20];
        int best_form[20][6];
        int best_z[20], best_r2[20], best_r3[20];
        int global_best = 0, global_form[6], global_n = 0, global_z = 0, global_r2 = 0, global_r3 = 0;
        for (int i = 0; i < 20; ++i) best_by_n[i] = 0;
        int nforms = 0;
        int hist[80];
        memset(hist, 0, sizeof(hist));
        for (a[0]=0;a[0]<6;++a[0])
        for (a[1]=0;a[1]<6;++a[1])
        for (a[2]=0;a[2]<6;++a[2])
        for (a[3]=0;a[3]<6;++a[3])
        for (a[4]=0;a[4]<6;++a[4])
        for (a[5]=0;a[5]<6;++a[5]) {
            fill_Qtab_upper(a, 3, 0);
            int z = zero_count();
            build_graph_full();
            rng_state = 0x9e3779b97f4a7c15ULL ^ ((uint64_t)nforms * 0x9e3779b97f4a7c15ULL);
            int m = greedy_best(trials, S);
            m = local_search(S, m, steps);
            if (m < 80) hist[m]++;
            int r2 = rank_mod_gram(S, m, 2);
            int r3 = rank_mod_gram(S, m, 3);
            int ncmp = r2 > r3 ? r2 : r3;
            if (ncmp < 20 && m > best_by_n[ncmp]) {
                best_by_n[ncmp] = m;
                best_z[ncmp] = z;
                best_r2[ncmp] = r2;
                best_r3[ncmp] = r3;
                memcpy(best_form[ncmp], a, sizeof(a));
            }
            if (m > global_best || (m == global_best && ncmp < global_n)) {
                global_best = m; global_n = ncmp; global_z = z; global_r2 = r2; global_r3 = r3;
                memcpy(global_form, a, sizeof(a));
            }
            ++nforms;
            if ((nforms % 4000) == 0) fprintf(stderr, "scanned %d bestM %d\n", nforms, global_best);
        }
        printf("SCANNED %d GLOBAL_BEST M %d n %d zeros %d rank2 %d rank3 %d FORM",
               nforms, global_best, global_n, global_z, global_r2, global_r3);
        for (int i = 0; i < 6; ++i) printf(" %d", global_form[i]);
        printf("\n");
        for (int n = 0; n < 20; ++n) if (best_by_n[n]) {
            printf("BEST n %d M %d zeros %d rank2 %d rank3 %d FORM",
                   n, best_by_n[n], best_z[n], best_r2[n], best_r3[n]);
            for (int i = 0; i < 6; ++i) printf(" %d", best_form[n][i]);
            printf("\n");
        }
        printf("HIST");
        for (int m = 0; m < 80; ++m) if (hist[m]) printf(" %d:%d", m, hist[m]);
        printf("\n");
        free(S);
        return 0;
    }

    if (!strcmp(cmd, "scan_r3_greedy")) {
        int trials = argc > 2 ? atoi(argv[2]) : 12;
        build_index(3);
        int a[6];
        int *S = (int *)malloc((size_t)N * sizeof(int));
        int best_by_n[16];
        int best_form[16][6];
        int best_z[16], best_r2[16], best_r3[16];
        for (int i = 0; i < 16; ++i) best_by_n[i] = 0;
        int nforms = 0;
        for (a[0]=0;a[0]<6;++a[0])
        for (a[1]=0;a[1]<6;++a[1])
        for (a[2]=0;a[2]<6;++a[2])
        for (a[3]=0;a[3]<6;++a[3])
        for (a[4]=0;a[4]<6;++a[4])
        for (a[5]=0;a[5]<6;++a[5]) {
            fill_Qtab_upper(a, 3, 0);
            int z = zero_count();
            /* denser graphs have smaller independent sets; still scan all with modest greedy */
            build_graph_full();
            rng_state = 0x9e3779b97f4a7c15ULL ^ (uint64_t)nforms * 0x100000001b3ULL;
            int m = greedy_best(trials, S);
            /* light local search */
            m = local_search(S, m, 40);
            int r2 = rank_mod_gram(S, m, 2);
            int r3 = rank_mod_gram(S, m, 3);
            int ncmp = r2 > r3 ? r2 : r3;
            if (ncmp < 16 && m > best_by_n[ncmp]) {
                best_by_n[ncmp] = m;
                best_z[ncmp] = z;
                best_r2[ncmp] = r2;
                best_r3[ncmp] = r3;
                memcpy(best_form[ncmp], a, sizeof(a));
            }
            ++nforms;
            if ((nforms % 2000) == 0) fprintf(stderr, "scanned %d\n", nforms);
        }
        printf("SCANNED %d\n", nforms);
        for (int n = 0; n < 16; ++n) if (best_by_n[n]) {
            printf("BEST n %d M %d zeros %d rank2 %d rank3 %d FORM",
                   n, best_by_n[n], best_z[n], best_r2[n], best_r3[n]);
            for (int i = 0; i < 6; ++i) printf(" %d", best_form[n][i]);
            printf("\n");
        }
        free(S);
        return 0;
    }

    if (!strcmp(cmd, "randscan")) {
        int r = atoi(argv[2]);
        int nforms = atoi(argv[3]);
        int trials = atoi(argv[4]);
        int steps = atoi(argv[5]);
        int seed = atoi(argv[6]);
        if (r < 1 || r > 6) { fprintf(stderr, "bad r\n"); return 1; }
        build_index(r);
        int nc = ncoeff(r);
        int *S = (int *)malloc((size_t)N * sizeof(int));
        int bestM = 0, bestn = 99, bestz = 0, bestr2 = 0, bestr3 = 0;
        int besta[MAXM];
        rng_state = 0x9e3779b97f4a7c15ULL ^ (uint64_t)seed;
        for (int t = 0; t < nforms; ++t) {
            int a[MAXM];
            for (int i = 0; i < nc; ++i) a[i] = (int)(rnd() % 6);
            fill_Qtab_upper(a, r, 0);
            int z = zero_count();
            build_graph_full();
            int m = greedy_best(trials, S);
            m = local_search(S, m, steps / 4 > 40 ? steps / 4 : 40);
            m = anneal(S, m, steps, 1.2, 0.02);
            int r2 = rank_mod_gram(S, m, 2);
            int r3 = rank_mod_gram(S, m, 3);
            int ncmp = r2 > r3 ? r2 : r3;
            if (m > bestM || (m == bestM && ncmp < bestn)) {
                bestM = m; bestn = ncmp; bestz = z; bestr2 = r2; bestr3 = r3;
                memcpy(besta, a, sizeof(int) * nc);
                printf("NEW r %d M %d n %d zeros %d rank2 %d rank3 %d FORM", r, m, ncmp, z, r2, r3);
                for (int i = 0; i < nc; ++i) printf(" %d", a[i]);
                printf("\n");
                fflush(stdout);
            }
        }
        /* structured seeds: diagonal 1, and all-ones */
        for (int kind = 0; kind < 3; ++kind) {
            int a[MAXM];
            memset(a, 0, sizeof(a));
            int t = 0;
            for (int i = 0; i < r; ++i) {
                for (int j = i; j < r; ++j) {
                    if (kind == 0) a[t] = (i == j) ? 1 : 0;
                    else if (kind == 1) a[t] = 1;
                    else a[t] = (i == j) ? 1 : 3;
                    ++t;
                }
            }
            fill_Qtab_upper(a, r, 0);
            build_graph_full();
            int m = greedy_best(trials, S);
            m = local_search(S, m, 80);
            m = anneal(S, m, steps, 1.2, 0.02);
            int r2 = rank_mod_gram(S, m, 2);
            int r3 = rank_mod_gram(S, m, 3);
            int ncmp = r2 > r3 ? r2 : r3;
            printf("STRUCT kind %d M %d n %d zeros %d rank2 %d rank3 %d\n", kind, m, ncmp, zero_count(), r2, r3);
            if (m > bestM || (m == bestM && ncmp < bestn)) {
                bestM = m; bestn = ncmp; bestz = zero_count(); bestr2 = r2; bestr3 = r3;
                memcpy(besta, a, sizeof(int) * nc);
            }
        }
        printf("RAND_BEST r %d M %d n %d zeros %d rank2 %d rank3 %d FORM", r, bestM, bestn, bestz, bestr2, bestr3);
        for (int i = 0; i < nc; ++i) printf(" %d", besta[i]);
        printf("\n");
        free(S);
        return 0;
    }

    if (!strcmp(cmd, "sym_scan")) {
        int r = atoi(argv[2]);
        int trials = atoi(argv[3]);
        build_index(r);
        int *S = (int *)malloc((size_t)N * sizeof(int));
        int best = 0;
        int bestA[MAXR * MAXR];
        int bestz = 0, bestr2 = 0, bestr3 = 0;
        rng_state = 1234567;
        int nA = (r == 2) ? 0 : trials;
        if (r == 2) {
            int A[4];
            for (A[0]=0;A[0]<6;++A[0])
            for (A[3]=0;A[3]<6;++A[3])
            for (A[1]=0;A[1]<6;++A[1]) {
                A[2] = A[1];
                fill_Qtab_sym(A, 2);
                build_graph_full();
                int g = greedy_best(8, S);
                node_limit = 0; time_limit_sec = 0;
                int alpha = exact_mis(g, S);
                mask_to_set(best_mask, S, &alpha);
                int r2 = rank_mod_gram(S, alpha, 2);
                int r3 = rank_mod_gram(S, alpha, 3);
                printf("SYM %d %d %d zeros %d alpha %d rank2 %d rank3 %d\n",
                       A[0], A[1], A[3], zero_count(), alpha, r2, r3);
                if (alpha > best) {
                    best = alpha; bestz = zero_count(); bestr2 = r2; bestr3 = r3;
                    memcpy(bestA, A, sizeof(int)*4);
                }
            }
            printf("SYM_BEST alpha %d zeros %d rank2 %d rank3 %d\n", best, bestz, bestr2, bestr3);
        } else {
            for (int t = 0; t < nA; ++t) {
                int A[MAXR * MAXR];
                memset(A, 0, sizeof(A));
                for (int i = 0; i < r; ++i) {
                    A[i*r+i] = (int)(rnd() % 6);
                    for (int j = i+1; j < r; ++j) {
                        int v = (int)(rnd() % 6);
                        A[i*r+j] = A[j*r+i] = v;
                    }
                }
                fill_Qtab_sym(A, r);
                build_graph_full();
                int m = greedy_best(10, S);
                m = local_search(S, m, 80);
                int r2 = rank_mod_gram(S, m, 2);
                int r3 = rank_mod_gram(S, m, 3);
                if (m > best) {
                    best = m; bestz = zero_count(); bestr2 = r2; bestr3 = r3;
                    memcpy(bestA, A, sizeof(int)*r*r);
                    printf("SYM_NEW r %d M %d zeros %d rank2 %d rank3 %d A", r, m, bestz, r2, r3);
                    for (int i = 0; i < r*r; ++i) printf(" %d", A[i]);
                    printf("\n");
                    fflush(stdout);
                }
            }
            /* also diagonal forms */
            for (int d = 0; d < 6; ++d) {
                int A[MAXR * MAXR];
                memset(A, 0, sizeof(A));
                for (int i = 0; i < r; ++i) A[i*r+i] = d ? d : 1;
                fill_Qtab_sym(A, r);
                build_graph_full();
                int m = greedy_best(20, S);
                m = local_search(S, m, 200);
                if (m > best) {
                    best = m;
                    printf("SYM_DIAG M %d zeros %d\n", m, zero_count());
                }
            }
            printf("SYM_BEST r %d alpha %d zeros %d rank2 %d rank3 %d\n", r, best, bestz, bestr2, bestr3);
        }
        free(S);
        return 0;
    }

    if (argc < 3) { usage(); return 1; }
    int r = atoi(argv[2]);
    if (r < 1 || r > 6) { fprintf(stderr, "bad r\n"); return 1; }
    build_index(r);
    int nc = ncoeff(r);

    if (!strcmp(cmd, "zeros") || !strcmp(cmd, "spectrum") || !strcmp(cmd, "greedy")
        || !strcmp(cmd, "localsearch") || !strcmp(cmd, "anneal") || !strcmp(cmd, "exact")) {
        int argi = 3;
        int trials = 40, steps = 200, seed = 1;
        double tlim = 0;
        if (!strcmp(cmd, "greedy")) {
            trials = atoi(argv[argi++]);
            seed = atoi(argv[argi++]);
        } else         if (!strcmp(cmd, "localsearch") || !strcmp(cmd, "anneal")) {
            trials = atoi(argv[argi++]);
            steps = atoi(argv[argi++]);
            seed = atoi(argv[argi++]);
        } else if (!strcmp(cmd, "exact")) {
            seed = atoi(argv[argi++]);
            tlim = atof(argv[argi++]);
        }
        int a[MAXM];
        memset(a, 0, sizeof(a));
        int nlin = 0;
        int expect = nc;
        if (argc - argi == nc + r) { nlin = 1; expect = nc + r; }
        if (argc - argi != expect) {
            fprintf(stderr, "expected %d coeffs, got %d\n", expect, argc - argi);
            return 1;
        }
        for (int i = 0; i < expect; ++i) a[i] = atoi(argv[argi++]) % 6;
        fill_Qtab_upper(a, r, nlin);
        int z = zero_count();
        if (!strcmp(cmd, "zeros")) {
            printf("ZEROS %d DEG %d\n", z, z - 1);
            return 0;
        }
        if (!strcmp(cmd, "spectrum")) {
            double lmin, lmax; int d;
            spectrum_stats(&lmin, &lmax, &d);
            double hoff = (d == lmin) ? N : (N * (-lmin) / (d - lmin));
            printf("SPECTRUM N %d zeros %d deg %d lam_min %.10f lam_max %.10f hoffman %.6f\n",
                   N, z, d, lmin, lmax, hoff);
            return 0;
        }
        build_graph_full();
        rng_state = 0x9e3779b97f4a7c15ULL ^ (uint64_t)seed;
        int *S = (int *)malloc((size_t)N * sizeof(int));
        int m = greedy_best(trials > 0 ? trials : 20, S);
        if (!strcmp(cmd, "localsearch") || !strcmp(cmd, "exact")) {
            m = local_search(S, m, steps > 0 ? steps : 200);
        }
        if (!strcmp(cmd, "anneal")) {
            m = local_search(S, m, 80);
            m = anneal(S, m, steps > 0 ? steps : 2000, 1.2, 0.02);
        }
        if (!strcmp(cmd, "exact")) {
            node_limit = 0;
            time_limit_sec = tlim;
            int alpha = exact_mis(m, S);
            mask_to_set(best_mask, S, &m);
            if (timed_out) {
                fprintf(stderr, "EXACT_TIMEOUT nodes %lld best_so_far %d\n", nodes, best_mis);
            }
            (void)alpha;
            printf("EXACT r %d zeros %d M %d timeout %d nodes %lld\n", r, z, m, timed_out, nodes);
        } else {
            printf("SEARCH r %d zeros %d M %d\n", r, z, m);
        }
        int r2 = rank_mod_gram(S, m, 2);
        int r3 = rank_mod_gram(S, m, 3);
        printf("RANKS rank2 %d rank3 %d n %d independent %d\n", r2, r3, r2 > r3 ? r2 : r3, is_independent(S, m));
        printf("SET\n");
        print_set(S, m);
        free(S);
        return 0;
    }

    usage();
    return 1;
}
