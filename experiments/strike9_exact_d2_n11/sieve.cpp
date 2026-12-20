// Independent N=10 sieve: list linear parts whose zero set admits an F3
// origin separator of degree <= 4. Bit-sliced F3 elimination, W-coset grouping.
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
using namespace std;
using U = uint64_t;

static constexpr int N = 10, M = 1 << N, MAXW = 16;
static int low[400], nl;
static int A[M], Q[M];

struct Slice {
    U p[MAXW], n[MAXW];
};

static int nwords;
static Slice rowbuf[400];

static int dot(int x, int y) { return __builtin_parity(x & y); }
static int wt(int x) { return __builtin_popcount(x); }

static void slice_zero(Slice& s) {
    memset(s.p, 0, sizeof(U) * nwords);
    memset(s.n, 0, sizeof(U) * nwords);
}
static void slice_set(Slice& s, int i, int v) {
    int w = i >> 6, b = i & 63;
    s.p[w] &= ~(1ULL << b);
    s.n[w] &= ~(1ULL << b);
    if (v == 1) s.p[w] |= 1ULL << b;
    else if (v == 2) s.n[w] |= 1ULL << b;
}
static int slice_get(const Slice& s, int i) {
    int w = i >> 6, b = i & 63;
    if ((s.p[w] >> b) & 1) return 1;
    if ((s.n[w] >> b) & 1) return 2;
    return 0;
}
static void slice_scale2(Slice& s) {
    for (int w = 0; w < nwords; ++w) swap(s.p[w], s.n[w]);
}
static void slice_addmul(Slice& a, const Slice& b, int coef) {
    for (int w = 0; w < nwords; ++w) {
        U bp = b.p[w], bn = b.n[w];
        if (coef == 2) swap(bp, bn);
        U a1 = a.p[w], a2 = a.n[w];
        U both1 = a1 & bp, both2 = a2 & bn;
        U mix = (a1 & bn) | (a2 & bp);
        U only = (a1 | a2 | bp | bn) & ~(both1 | both2 | mix);
        a.p[w] = (only & (a1 | bp)) | both2;
        a.n[w] = (only & (a2 | bn)) | both1;
    }
}

// Forward elimination on rowbuf[0..nr). Unit e_c is in the row span iff it is
// orthogonal to every kernel vector of the row matrix.
static void units_in_rowspan(int nr, int nc, char* inspan) {
    if (nc < 0 || nc > M) return;
    memset(inspan, 0, nc);
    if (!nc) return;
    static int pivrow[M];
    fill(pivrow, pivrow + nc, -1);
    int rank = 0;
    for (int c = 0; c < nc && rank < nr; ++c) {
        int piv = -1;
        for (int i = rank; i < nr; ++i)
            if (slice_get(rowbuf[i], c)) { piv = i; break; }
        if (piv < 0) continue;
        swap(rowbuf[rank], rowbuf[piv]);
        if (slice_get(rowbuf[rank], c) == 2) slice_scale2(rowbuf[rank]);
        for (int i = rank + 1; i < nr; ++i)
            if (slice_get(rowbuf[i], c)) {
                int f = slice_get(rowbuf[i], c);
                slice_addmul(rowbuf[i], rowbuf[rank], f == 1 ? 2 : 1);
            }
        pivrow[c] = rank++;
    }
    int free[M], nf = 0;
    for (int c = 0; c < nc; ++c)
        if (pivrow[c] < 0) free[nf++] = c;
    if (!nf) {
        memset(inspan, 1, nc);
        return;
    }
    // Back-solve each free column to a kernel vector of the original rows.
    // After forward elimination the pivot rows still determine the kernel of
    // the echelon form only after clearing above pivots. Do that now.
    for (int c = nc - 1; c >= 0; --c) {
        int r = pivrow[c];
        if (r < 0) continue;
        for (int i = 0; i < r; ++i)
            if (slice_get(rowbuf[i], c)) {
                int f = slice_get(rowbuf[i], c);
                slice_addmul(rowbuf[i], rowbuf[r], f == 1 ? 2 : 1);
            }
    }
    for (int c = 0; c < nc; ++c) inspan[c] = 1;
    for (int t = 0; t < nf; ++t) {
        int f = free[t];
        inspan[f] = 0;
        for (int c = 0; c < nc; ++c)
            if (pivrow[c] >= 0 && slice_get(rowbuf[pivrow[c]], f))
                inspan[c] = 0;
    }
}

static int scan(U code) {
    int k = 0;
    fill(A, A + M, 0);
    Q[0] = 0;
    for (int j = 0; j < N; ++j)
        for (int i = 0; i < j; ++i, ++k)
            if ((code >> k) & 1) {
                A[1 << i] |= 1 << j;
                A[1 << j] |= 1 << i;
            }
    int axes = 0, rad[N], dim = 0, lead[N] = {}, rep[N] = {};
    for (int i = 0; i < N; ++i) {
        int v = 1 << i, t = A[v];
        while (t && lead[__builtin_ctz(t)]) {
            int b = __builtin_ctz(t);
            t ^= lead[b];
            v ^= rep[b];
        }
        if (t) {
            lead[__builtin_ctz(t)] = t;
            rep[__builtin_ctz(t)] = v;
            axes |= 1 << i;
        } else
            rad[dim++] = v;
    }
    int tr[M], nt = 0;
    for (int x = 0; x < M; ++x) {
        if (x) {
            int y = x & (x - 1), z = x ^ y;
            Q[x] = Q[y] ^ dot(A[z], y);
            A[x] = A[y] ^ A[z];
        }
        if (!(x & ~axes)) tr[nt++] = x;
    }
    int good = 0;
    for (int L = 0; L < M; ++L)
        if (!(L & axes)) {
            int wbas[N], nw = 0, flip = 0;
            for (int j = 0; j < dim; ++j) {
                int r = rad[j];
                if (!(Q[r] ^ dot(r, L)))
                    wbas[nw++] = r;
                else if (!flip)
                    flip = r;
                else
                    wbas[nw++] = r ^ flip;
            }
            int size = 1 << nw;
            static int keys[400];
            for (int j = 0; j < nl; ++j) {
                int key = 0;
                for (int b = 0; b < nw; ++b)
                    key = 2 * key + dot(wbas[b], low[j]);
                keys[j] = key;
            }
            for (int side = 0; side <= (flip == 0); ++side) {
                int points[M], nc = 0;
                for (int j = 0; j < nt; ++j) {
                    int x = tr[j];
                    int fx = Q[x] ^ dot(L, x);
                    if (fx != side) {
                        if (!flip) continue;
                        x ^= flip;
                    }
                    points[nc++] = x;
                }
                if (!nc) continue;
                nwords = (nc + 63) / 64;
                static Slice chslice[400];
                for (int i = 0; i < nl; ++i) {
                    slice_zero(chslice[i]);
                    for (int p = 0; p < nc; ++p)
                        slice_set(chslice[i], p, dot(low[i], points[p]) ? 2 : 1);
                }
                char alive[M];
                memset(alive, 1, nc);
                bool any = true;
                for (int key = 0; key < size && any; ++key) {
                    int nr = 0;
                    for (int i = 0; i < nl; ++i)
                        if (keys[i] == key) rowbuf[nr++] = chslice[i];
                    char inspan[M];
                    units_in_rowspan(nr, nc, inspan);
                    any = false;
                    for (int p = 0; p < nc; ++p) {
                        if (alive[p] && !inspan[p]) alive[p] = 0;
                        any |= alive[p];
                    }
                }
                if (any)
                    for (int p = 0; p < nc; ++p)
                        if (alive[p]) {
                            printf("%llu %d\n", (unsigned long long)code, L ^ A[points[p]]);
                            ++good;
                        }
            }
        }
    return good;
}

int main(int argc, char** argv) {
    for (int x = 0; x < M; ++x)
        if (wt(x) <= 4) low[nl++] = x;
    int which = argc > 1 ? atoi(argv[1]) : 0;
    int stride = argc > 2 ? atoi(argv[2]) : 1;
    if (which < 0 || which >= stride) return 1;
    unsigned long long code;
    int n = 0, live = 0, total = 0;
    while (scanf("%llu", &code) == 1) {
        if (n++ % stride != which) continue;
        int count = scan(code);
        live += count > 0;
        total += count;
        if (((n - 1) / stride) % 5000 == 4999) {
            fprintf(stderr, "%d polar graphs, %d live, %d linear parts\n",
                    (n - 1) / stride + 1, live, total);
            fflush(stdout);
        }
    }
    fprintf(stderr, "%d input graphs, %d live, %d linear parts\n",
            (n - 1) / stride + (n % stride > which), live, total);
    return 0;
}
