// Necessary separator test for all linear parts of a given polar form.
// The columns of the row space below are points of a level set.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std;
using U = unsigned long long;
constexpr int N = 10, M = 1 << N;
int low[M], nl;
int dot(int x, int y) { return __builtin_parity(x & y); }
int wt(int x) { return __builtin_popcount(x); }
int lsb(int x) { return __builtin_ctz(x); }
struct Word {
    U pos, neg;
    inline void add(Word b) {
        U zero = ~(pos | neg), z = ~(b.pos | b.neg);
        U p = (pos & z) | (zero & b.pos) | (neg & b.neg);
        neg = (neg & z) | (zero & b.neg) | (pos & b.pos);
        pos = p;
    }
};
Word mat[400][16], ch[M][16];
int pivot[M];
#ifdef AUDIT
#include "audit.hpp"
#endif

// Return all unit vectors in the span. Forward elimination uses any
// available pivot, then substitute back to the remaining free columns.
template <int D> bool units(int nr, int nc, const int *freq, const int *points, bool *ok) {
    fill_n(pivot, nc, -1);
    U freebits[D];
    fill_n(freebits, D, ~0ULL);
    int rank = 0;
    for (int r = 0; r < nr; ++r) {
        auto a = mat[rank];
        for (int j = 0; j < D; ++j)
            a[j] = ch[freq[r]][j];
        for (int j = 0; j < D; ++j) {
            while (U m = a[j].pos | a[j].neg) {
                int bit = __builtin_ctzll(m), i = j * 64 + bit;
                if (pivot[i] < 0) {
                    pivot[i] = rank++;
                    freebits[j] ^= 1ULL << bit;
                    if ((a[j].neg >> bit) & 1)
                        for (int k = j; k < D; ++k)
                            swap(a[k].pos, a[k].neg);
                    goto next;
                }
                auto b = mat[pivot[i]];
                if ((a[j].neg >> bit) & 1) {
                    for (int k = j; k < D; ++k)
                        a[k].add(b[k]);
                } else {
                    for (int k = j; k < D; ++k)
                        a[k].add({b[k].neg, b[k].pos});
                }
            }
        }
    next:;
    }
    bool any = false;
    int first = D;
    for (int i = 0; i < D; ++i)
        if (freebits[i]) {
            first = i;
            break;
        }
    for (int i = nc - 1; i >= 0; --i) {
        if (pivot[i] < 0) {
            ok[points[i]] = false;
            continue;
        }
        auto a = mat[pivot[i]];
        for (int j = i / 64; j < D; ++j) {
            U p = a[j].pos, m = (p | a[j].neg) & ~freebits[j];
            a[j].pos &= freebits[j];
            a[j].neg &= freebits[j];
            if (j == i / 64)
                m &= ~(1ULL << (i % 64));
            for (; m; m &= m - 1) {
                int bit = __builtin_ctzll(m);
                auto b = mat[pivot[j * 64 + bit]];
                if ((p >> bit) & 1) {
                    for (int k = max(j, first); k < D; ++k)
                        a[k].add({b[k].neg, b[k].pos});
                } else {
                    for (int k = max(j, first); k < D; ++k)
                        a[k].add(b[k]);
                }
            }
        }
        U nz = 0;
        for (int j = first; j < D; ++j)
            nz |= a[j].pos | a[j].neg;
        if (nz)
            ok[points[i]] = false;
        any |= ok[points[i]];
    }
    return any;
}

bool sector(int nr, int nc, const int *freq, const int *points, bool *ok) {
    if (!nr) {
        fill_n(pivot, nc, -1);
        return false;
    }
    int d = (nc + 63) / 64;
    // Split characters on the quotient into the low and high five bits.
    Word lo[32][16], hi[32][16];
    for (int j = 0; j < d; ++j) {
        U var[N] = {};
        int count = min(64, nc - 64 * j);
        for (int k = 0; k < count; ++k) {
            int x = points[64 * j + k];
            for (int b = 0; b < N; ++b)
                var[b] |= U(x >> b & 1) << k;
        }
        U mask = ~0ULL >> (64 - count);
        lo[0][j] = hi[0][j] = {mask, 0};
        for (int a = 1; a < 32; ++a) {
            int b = lsb(a);
            U x = lo[a & (a - 1)][j].neg ^ var[b], y = hi[a & (a - 1)][j].neg ^ var[b + 5];
            lo[a][j] = {mask ^ x, x};
            hi[a][j] = {mask ^ y, y};
        }
    }
    for (int k = 0; k < nr; ++k) {
        int f = freq[k];
        for (int j = 0; j < d; ++j) {
            U sign = lo[f & 31][j].neg ^ hi[f >> 5][j].neg;
            ch[f][j] = {lo[0][j].pos ^ sign, sign};
        }
    }
#define CASE(d)                                                                                \
    case d:                                                                                    \
        return units<d>(nr, nc, freq, points, ok)
    switch (d) {
        CASE(1);
        CASE(2);
        CASE(3);
        CASE(4);
        CASE(5);
        CASE(6);
        CASE(7);
        CASE(8);
        CASE(9);
        CASE(10);
        CASE(11);
        CASE(12);
        CASE(13);
        CASE(14);
        CASE(15);
        CASE(16);
    default:
        abort();
    }
}

int A[M], Q[M];
int scan(U code) {
#ifdef AUDIT
    audit::start(code);
#endif
    int k = 0;
    fill_n(A, M, 0);
    for (int j = 0; j < N; ++j)
        for (int i = 0; i < j; ++i, ++k)
            if (code >> k & 1) {
                A[1 << i] |= 1 << j;
                A[1 << j] |= 1 << i;
            }
    // A transversal for the polar radical and a basis for the radical.
    int axes = 0, rad[N], dim = 0, lead[N] = {}, rep[N] = {};
    for (int i = 0; i < N; ++i) {
        int v = 1 << i, t = A[v];
        while (t && lead[lsb(t)]) {
            int b = lsb(t);
            t ^= lead[b];
            v ^= rep[b];
        }
        if (t) {
            lead[lsb(t)] = t;
            rep[lsb(t)] = v;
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
        if (!(x & ~axes))
            tr[nt++] = x;
    }
    int good = 0;
    // Pick one linear form L per possible restriction of Q+L to the radical.
    for (int L = 0; L < M; L++)
        if (!(L & axes)) {
            int w[N], nw = 0, flip = 0;
            for (int j = 0; j < dim; ++j) {
                int r = rad[j];
                if (!(Q[r] ^ dot(r, L)))
                    w[nw++] = r;
                else if (!flip)
                    flip = r;
                else
                    w[nw++] = r ^ flip;
            }
            int size = 1 << nw, keys[400], order[M], cnt[M] = {};
            for (int j = 0; j < nl; ++j) {
                int key = 0;
                for (int b = 0; b < nw; ++b)
                    key = 2 * key + dot(w[b], low[j]);
                keys[j] = key;
                cnt[key]++;
            }
            for (int j = 0; j < size; ++j)
                order[j] = j;
            sort(order, order + size, [&](int i, int j) { return cnt[i] < cnt[j]; });

            // If flip exists the two levels differ by a radical translation.
            for (int side = 0; side <= (flip == 0); ++side) {
                int points[M], nc = 0;
                bool ok[M];
                for (int j = 0; j < nt; ++j) {
                    int x = tr[j];
                    if (Q[x] ^ dot(L, x) ^ side) {
                        if (!flip)
                            continue;
                        x ^= flip;
                    }
                    ok[x] = true;
                    points[nc++] = x;
                }
                if (!nc)
                    continue;
                bool any = true;
                for (int j = 0; j < size && any; ++j) {
                    int f[400], nr = 0;
                    for (int i = 0; i < nl; ++i)
                        if (keys[i] == order[j])
                            f[nr++] = low[i];
                    any = sector(nr, nc, f, points, ok);
#ifdef AUDIT
                    audit::check(L, side, order[j], w, nw, points, nc);
#endif
                }
                if (any)
                    for (int j = 0; j < nc; ++j)
                        if (ok[points[j]]) {
                            printf("%llu %d\n", code, L ^ A[points[j]]);
#ifdef AUDIT
                            audit::covered[L ^ A[points[j]]] = true;
#endif
                            ++good;
                        }
            }
        }
#ifdef AUDIT
    audit::finish(code);
#endif
    return good;
}

int main(int argc, char **argv) {
    for (int x = 0; x < M; ++x)
        if (wt(x) <= 4)
            low[nl++] = x;
    U code;
    int n = 0, live = 0, total = 0;
    int which = argc > 1 ? atoi(argv[1]) : 0, stride = argc > 2 ? atoi(argv[2]) : 1;
    if (which < 0 || which >= stride)
        return 1;
    while (scanf("%llu", &code) == 1) {
        if (n++ % stride != which)
            continue;
        int count = scan(code);
        live += count > 0;
        total += count;
        if ((n - 1) / stride % 10000 == 9999) {
            fprintf(stderr, "%d polar graphs, %d live, %d linear parts\n", (n - 1) / stride + 1,
                    live, total);
            fflush(stdout);
        }
    }
    fprintf(stderr, "%d input graphs, %d live, %d linear parts\n", n, live, total);
}
