/* Exact slice search for alpha(G2 ⊠ G3) when |V(G2)| <= 16. */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>

#define MAXR 5
#define MAX2 16
#define MAX3 81
#define MAXSETS 512

static int R, N2, N3, NC;
static int C2[32], C3[32];
static int V2[MAX2][MAXR], V3[MAX3][MAXR];
static unsigned char adj3[MAX3][MAX3];
static uint16_t isets[MAXSETS];
static unsigned char isize[MAXSETS];
static uint16_t forbid[MAXSETS];
static unsigned char compat[MAXSETS][MAXSETS];
static int nsets;
static int order[MAX3];
static int assigned_set[MAX3];
static int best, target;
static long long nodes;
static int timed_out;
static clock_t t0;
static double tlimit;

/* feasible[pos][s] = 1 if set s remains legal for the vertex in that order slot */
static unsigned char feasible[MAX3][MAXSETS];
static int maxfeas[MAX3];

static int ncoeff(int r) { return r * (r + 1) / 2; }

static int qeval(const int *v, const int *c, int p) {
    int s = 0, t = 0;
    for (int i = 0; i < R; ++i)
        for (int j = i; j < R; ++j) s += c[t++] * v[i] * v[j];
    s %= p;
    if (s < 0) s += p;
    return s;
}

static void build_vertices(void) {
    N2 = N3 = 1;
    for (int i = 0; i < R; ++i) { N2 *= 2; N3 *= 3; }
    for (int id = 0; id < N2; ++id) {
        int x = id;
        for (int i = R - 1; i >= 0; --i) { V2[id][i] = x % 2; x /= 2; }
    }
    for (int id = 0; id < N3; ++id) {
        int x = id;
        for (int i = R - 1; i >= 0; --i) { V3[id][i] = x % 3; x /= 3; }
    }
}

static int edge2(int i, int j) {
    if (i == j) return 0;
    int d[MAXR];
    for (int k = 0; k < R; ++k) {
        int t = V2[i][k] - V2[j][k];
        if (t < 0) t += 2;
        d[k] = t;
    }
    return qeval(d, C2, 2) == 0;
}

static int edge3(int i, int j) {
    if (i == j) return 0;
    int d[MAXR];
    for (int k = 0; k < R; ++k) {
        int t = V3[i][k] - V3[j][k];
        if (t < 0) t += 3;
        d[k] = t;
    }
    return qeval(d, C3, 3) == 0;
}

static void build_g3(void) {
    memset(adj3, 0, sizeof(adj3));
    for (int i = 0; i < N3; ++i)
        for (int j = i + 1; j < N3; ++j)
            if (edge3(i, j)) adj3[i][j] = adj3[j][i] = 1;
}

static int mask_independent(uint16_t m) {
    for (int i = 0; i < N2; ++i) if ((m >> i) & 1)
        for (int j = i + 1; j < N2; ++j) if (((m >> j) & 1) && edge2(i, j)) return 0;
    return 1;
}

static uint16_t conflict_mask(uint16_t m) {
    uint16_t f = m;
    for (int i = 0; i < N2; ++i) if ((m >> i) & 1)
        for (int j = 0; j < N2; ++j) if (edge2(i, j)) f |= (uint16_t)(1u << j);
    return f;
}

static void build_isets(void) {
    nsets = 0;
    for (int m = 0; m < (1 << N2); ++m) {
        if (!mask_independent((uint16_t)m)) continue;
        isets[nsets] = (uint16_t)m;
        isize[nsets] = (unsigned char)__builtin_popcount((unsigned)m);
        forbid[nsets] = conflict_mask((uint16_t)m);
        ++nsets;
    }
    for (int a = 0; a < nsets; ++a)
        for (int b = 0; b < nsets; ++b)
            compat[a][b] = (unsigned char)(((isets[b] & forbid[a]) == 0) ? 1 : 0);
}

static void choose_order(void) {
    int used[MAX3];
    memset(used, 0, sizeof(used));
    order[0] = 0;
    used[0] = 1;
    for (int k = 1; k < N3; ++k) {
        int bestv = -1, bestscore = -1, bestdeg = -1;
        for (int v = 0; v < N3; ++v) if (!used[v]) {
            int score = 0, deg = 0;
            for (int u = 0; u < N3; ++u) deg += adj3[v][u];
            for (int t = 0; t < k; ++t) if (adj3[v][order[t]]) ++score;
            if (score > bestscore || (score == bestscore && deg > bestdeg)) {
                bestscore = score; bestdeg = deg; bestv = v;
            }
        }
        order[k] = bestv;
        used[bestv] = 1;
    }
}

static double elapsed(void) { return (double)(clock() - t0) / (double)CLOCKS_PER_SEC; }

static void recompute_max(int pos) {
    int vslot = pos;
    int mx = -1;
    for (int s = 0; s < nsets; ++s)
        if (feasible[vslot][s] && isize[s] > mx) mx = isize[s];
    maxfeas[vslot] = mx;
}

static int bound_from(int pos, int sum) {
    int b = sum;
    for (int p = pos; p < N3; ++p) {
        if (maxfeas[p] < 0) return -1;
        b += maxfeas[p];
    }
    /* Tighten with a greedy clique cover of the unassigned suffix. */
    int rem = N3 - pos;
    char live[MAX3];
    for (int i = 0; i < rem; ++i) live[i] = 1;
    int left = rem;
    int cover = 0;
    int alpha2 = 0;
    for (int s = 0; s < nsets; ++s) if (isize[s] > alpha2) alpha2 = isize[s];
    while (left) {
        int start = -1, ssz = -1;
        for (int i = 0; i < rem; ++i) if (live[i] && maxfeas[pos + i] > ssz) {
            ssz = maxfeas[pos + i]; start = i;
        }
        if (start < 0) break;
        int cap = ssz;
        live[start] = 0; --left;
        int memb[MAX3], mc = 1; memb[0] = start;
        int grew = 1;
        while (grew) {
            grew = 0;
            for (int i = 0; i < rem; ++i) if (live[i]) {
                int ok = 1;
                for (int t = 0; t < mc; ++t)
                    if (!adj3[order[pos + i]][order[pos + memb[t]]]) { ok = 0; break; }
                if (ok) {
                    live[i] = 0; --left; memb[mc++] = i;
                    if (maxfeas[pos + i] < cap) cap = maxfeas[pos + i];
                    grew = 1;
                }
            }
        }
        if (mc >= 2 && cap > alpha2) cap = alpha2;
        if (mc >= 2) cap = alpha2 < cap ? alpha2 : cap;
        /* clique union is independent in G2, so contribution <= alpha2 */
        if (mc >= 2) cap = alpha2;
        cover += cap;
    }
    int b2 = sum + cover;
    return b < b2 ? b : b2;
}

static void dfs(int pos, int sum) {
    if (timed_out) return;
    if ((nodes & 2047LL) == 0 && tlimit > 0 && elapsed() > tlimit) { timed_out = 1; return; }
    ++nodes;
    if (sum > best) best = sum;
    if (target > 0 && best >= target) return;
    if (pos == N3) return;

    int ub = bound_from(pos, sum);
    if (ub <= best) return;
    if (target > 0 && ub < target) return;

    int v = order[pos];
    int cand[MAXSETS], nc = 0;
    for (int s = 0; s < nsets; ++s) if (feasible[pos][s]) cand[nc++] = s;
    for (int i = 0; i < nc; ++i)
        for (int j = i + 1; j < nc; ++j)
            if (isize[cand[j]] > isize[cand[i]]) {
                int tmp = cand[i]; cand[i] = cand[j]; cand[j] = tmp;
            }

    for (int ci = 0; ci < nc; ++ci) {
        int s = cand[ci];
        /* Save and filter future feasible sets. */
        static unsigned char saved_feas[MAX3][MAX3][MAXSETS];
        static int saved_max[MAX3][MAX3];
        for (int p = pos + 1; p < N3; ++p) {
            memcpy(saved_feas[pos][p], feasible[p], (size_t)nsets);
            saved_max[pos][p] = maxfeas[p];
        }
        int dead = 0;
        for (int p = pos + 1; p < N3; ++p) {
            int u = order[p];
            if (!adj3[v][u]) continue;
            for (int t = 0; t < nsets; ++t)
                if (feasible[p][t] && !compat[s][t]) feasible[p][t] = 0;
            recompute_max(p);
            if (maxfeas[p] < 0) { dead = 1; break; }
        }
        if (!dead) {
            assigned_set[v] = s;
            dfs(pos + 1, sum + isize[s]);
        }
        for (int p = pos + 1; p < N3; ++p) {
            memcpy(feasible[p], saved_feas[pos][p], (size_t)nsets);
            maxfeas[p] = saved_max[pos][p];
        }
        if (timed_out) return;
        if (target > 0 && best >= target) return;
    }
}

int main(int argc, char **argv) {
    if (argc < 6) {
        fprintf(stderr, "usage: slice_bnb R TSEC TARGET c2... c3...\n");
        return 1;
    }
    R = atoi(argv[1]);
    tlimit = atof(argv[2]);
    target = atoi(argv[3]);
    NC = ncoeff(R);
    if (R < 1 || R > 4 || argc < 4 + 2 * NC) return 1;
    for (int i = 0; i < NC; ++i) C2[i] = atoi(argv[4 + i]);
    for (int i = 0; i < NC; ++i) C3[i] = atoi(argv[4 + NC + i]);
    build_vertices();
    build_g3();
    build_isets();
    choose_order();

    for (int p = 0; p < N3; ++p) {
        for (int s = 0; s < nsets; ++s) feasible[p][s] = 1;
        maxfeas[p] = 0;
        for (int s = 0; s < nsets; ++s) if (isize[s] > maxfeas[p]) maxfeas[p] = isize[s];
    }
    /* Vertex-transitivity of the strong product: some maximum independent set
       contains the origin, so the fibre of ternary vertex 0 contains binary 0. */
    for (int s = 0; s < nsets; ++s)
        if ((isets[s] & 1u) == 0) feasible[0][s] = 0;
    recompute_max(0);

    best = 0;
    nodes = 0;
    timed_out = 0;
    t0 = clock();
    dfs(0, 0);
    printf("{\"r\":%d,\"nsets\":%d,\"best\":%d,\"exact\":%s,\"nodes\":%lld,\"target\":%d,\"reached_target\":%s}\n",
           R, nsets, best, timed_out ? "false" : "true", nodes, target,
           (target > 0 && best >= target) ? "true" : "false");
    return 0;
}
