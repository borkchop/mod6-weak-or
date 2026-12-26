/* Exact independence numbers for quadratic Cayley graphs on F_p^r, p=2 or 3. */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>

#define MAXR 6
#define MAXN 729
#define MAXW 12

static int P, R, N, W;
static int16_t vec[MAXN][MAXR];
static uint64_t neigh[MAXN][MAXW];
static int best;
static long long nodes;
static int timed_out;
static clock_t t0;
static double time_limit_sec;

static int ncoeff(int r) { return r * (r + 1) / 2; }

static int Qp(const int16_t *v, const int *a) {
    int s = 0, t = 0;
    for (int i = 0; i < R; ++i)
        for (int j = i; j < R; ++j)
            s += a[t++] * v[i] * v[j];
    s %= P;
    if (s < 0) s += P;
    return s;
}

static void build_vertices(void) {
    N = 1;
    for (int i = 0; i < R; ++i) N *= P;
    if (N > MAXN) { fprintf(stderr, "N too big\n"); exit(1); }
    for (int id = 0; id < N; ++id) {
        int x = id;
        for (int i = R - 1; i >= 0; --i) {
            vec[id][i] = (int16_t)(x % P);
            x /= P;
        }
    }
    W = (N + 63) / 64;
}

static void build_graph(const int *a) {
    memset(neigh, 0, sizeof(neigh));
    for (int i = 0; i < N; ++i) {
        for (int j = i + 1; j < N; ++j) {
            int16_t d[MAXR];
            for (int k = 0; k < R; ++k) {
                int t = vec[i][k] - vec[j][k];
                if (t < 0) t += P;
                d[k] = (int16_t)t;
            }
            if (Qp(d, a) == 0) {
                neigh[i][j >> 6] |= 1ULL << (j & 63);
                neigh[j][i >> 6] |= 1ULL << (i & 63);
            }
        }
    }
}

static int bit_count(const uint64_t *a) {
    int s = 0;
    for (int w = 0; w < W; ++w) s += __builtin_popcountll(a[w]);
    return s;
}

static int time_up(void) {
    if (time_limit_sec <= 0) return 0;
    if ((nodes & 2047) != 0) return 0;
    return ((double)(clock() - t0) / CLOCKS_PER_SEC) >= time_limit_sec;
}

static int greedy_alpha(void) {
    uint64_t cand[MAXW];
    memset(cand, 0, sizeof(cand));
    for (int i = 0; i < N; ++i) cand[i >> 6] |= 1ULL << (i & 63);
    int size = 0;
    while (bit_count(cand)) {
        int v = -1;
        for (int w = 0; w < W; ++w) if (cand[w]) { v = (w << 6) + __builtin_ctzll(cand[w]); break; }
        ++size;
        for (int w = 0; w < W; ++w) cand[w] &= ~neigh[v][w];
        cand[v >> 6] &= ~(1ULL << (v & 63));
    }
    return size;
}

/* Clique-cover coloring: each color class is a clique, so alpha <= colors. */
static int color_sort(const uint64_t *cand, int *order, int *cols) {
    uint64_t remain[MAXW];
    memcpy(remain, cand, (size_t)W * sizeof(uint64_t));
    int nleft = bit_count(remain);
    int color = 0, nord = 0;
    int tmp_order[MAXN], tmp_col[MAXN];
    while (nleft > 0) {
        ++color;
        uint64_t forbidden[MAXW];
        memset(forbidden, 0, sizeof(forbidden));
        int placed = 0;
        for (int w = 0; w < W; ++w) {
            uint64_t bits = remain[w];
            while (bits) {
                int b = __builtin_ctzll(bits);
                int v = (w << 6) + b;
                bits &= bits - 1;
                if (((remain[v >> 6] >> (v & 63)) & 1ULL) == 0) continue;
                if ((forbidden[v >> 6] >> (v & 63)) & 1ULL) continue;
                tmp_order[nord] = v;
                tmp_col[nord] = color;
                ++nord; ++placed;
                remain[v >> 6] &= ~(1ULL << (v & 63));
                for (int t = 0; t < W; ++t) forbidden[t] |= ~neigh[v][t];
                forbidden[v >> 6] |= 1ULL << (v & 63);
            }
        }
        nleft -= placed;
        if (placed == 0) break;
    }
    for (int i = 0; i < nord; ++i) {
        order[i] = tmp_order[nord - 1 - i];
        cols[i] = tmp_col[nord - 1 - i];
    }
    return color;
}

static int order_stack[MAXN][MAXN];
static int cols_stack[MAXN][MAXN];

static void rec(uint64_t *cand, int size, int depth) {
    if (timed_out) return;
    ++nodes;
    if (time_up()) { timed_out = 1; return; }
    int nc = bit_count(cand);
    if (size + nc <= best) return;
    if (nc == 0) { if (size > best) best = size; return; }
    int *order = order_stack[depth];
    int *cols = cols_stack[depth];
    int ncol = color_sort(cand, order, cols);
    if (size + ncol <= best) return;
    for (int k = 0; k < nc; ++k) {
        if (size + cols[k] <= best) return;
        int v = order[k];
        if (((cand[v >> 6] >> (v & 63)) & 1ULL) == 0) continue;
        uint64_t next[MAXW];
        for (int w = 0; w < W; ++w) next[w] = cand[w] & ~neigh[v][w];
        next[v >> 6] &= ~(1ULL << (v & 63));
        rec(next, size + 1, depth + 1);
        cand[v >> 6] &= ~(1ULL << (v & 63));
        if (timed_out) return;
        if (size + bit_count(cand) <= best) return;
    }
}

static int exact_alpha(void) {
    best = greedy_alpha();
    nodes = 0;
    timed_out = 0;
    t0 = clock();
    uint64_t cand[MAXW];
    memset(cand, 0, sizeof(cand));
    for (int i = 0; i < N; ++i) cand[i >> 6] |= 1ULL << (i & 63);
    rec(cand, 0, 0);
    return best;
}

static void scan_max(void) {
    int nc = ncoeff(R);
    int a[32];
    int maxa = 0, timeouts = 0;
    int besta[32];
    long long total = 1;
    for (int i = 0; i < nc; ++i) total *= P;
    long long seen = 0;
    memset(a, 0, sizeof(a));
    memset(besta, 0, sizeof(besta));
    while (1) {
        build_graph(a);
        int al = exact_alpha();
        if (timed_out) {
            ++timeouts;
            printf("TIMEOUT");
            for (int i = 0; i < nc; ++i) printf(" %d", a[i]);
            printf(" partial %d\n", al);
        }
        if (al > maxa) {
            maxa = al;
            memcpy(besta, a, sizeof(int) * nc);
            printf("NEW p %d r %d alpha %d FORM", P, R, al);
            for (int i = 0; i < nc; ++i) printf(" %d", a[i]);
            printf("\n");
            fflush(stdout);
        }
        ++seen;
        if ((seen % 1000) == 0) fprintf(stderr, "seen %lld / %lld max %d timeouts %d\n", seen, total, maxa, timeouts);
        int k = nc - 1;
        while (k >= 0) {
            a[k]++;
            if (a[k] < P) break;
            a[k] = 0;
            --k;
        }
        if (k < 0) break;
    }
    printf("MAX p %d r %d alpha %d timeouts %d FORM", P, R, maxa, timeouts);
    for (int i = 0; i < nc; ++i) printf(" %d", besta[i]);
    printf("\n");
}

int main(int argc, char **argv) {
    if (argc < 4) {
        fprintf(stderr, "usage: prime_mis alpha p r a0.. | prime_mis scan p r [tlim]\n");
        return 1;
    }
    time_limit_sec = 0;
    if (!strcmp(argv[1], "scan")) {
        P = atoi(argv[2]); R = atoi(argv[3]);
        if (argc > 4) time_limit_sec = atof(argv[4]);
        build_vertices();
        scan_max();
        return 0;
    }
    if (!strcmp(argv[1], "alpha")) {
        P = atoi(argv[2]); R = atoi(argv[3]);
        build_vertices();
        int nc = ncoeff(R);
        int argi = 4;
        if (argc == 5 + nc) { time_limit_sec = atof(argv[4]); argi = 5; }
        if (argc != argi + nc) { fprintf(stderr, "need %d coeffs\n", nc); return 1; }
        int a[32];
        for (int i = 0; i < nc; ++i) a[i] = atoi(argv[argi + i]) % P;
        build_graph(a);
        int al = exact_alpha();
        printf("ALPHA p %d r %d alpha %d timeout %d nodes %lld\n", P, R, al, timed_out, nodes);
        return 0;
    }
    return 1;
}
