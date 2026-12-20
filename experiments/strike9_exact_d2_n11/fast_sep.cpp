// Fast F3 test: does Z(q) admit a degree-<=K origin separator?
// Bit-sliced rows, two bits per F3 entry. Independent of origin.cpp.
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std;
using U = uint64_t;

static int N, K, C, W;
static vector<int> cols;

struct Row {
    vector<U> p, n; // pos/neg bits: 1 = pos, 2 = neg, 0 = zero
    void init(int words) { p.assign(words, 0); n.assign(words, 0); }
    void set(int i, int v) {
        v %= 3;
        if (v < 0) v += 3;
        int w = i >> 6, b = i & 63;
        p[w] &= ~(1ULL << b);
        n[w] &= ~(1ULL << b);
        if (v == 1) p[w] |= 1ULL << b;
        if (v == 2) n[w] |= 1ULL << b;
    }
    int get(int i) const {
        int w = i >> 6, b = i & 63;
        if ((p[w] >> b) & 1) return 1;
        if ((n[w] >> b) & 1) return 2;
        return 0;
    }
    void add(const Row& o, int coef) { // this += coef * o, coef=1 or 2
        for (int w = 0; w < (int)p.size(); ++w) {
            U op = o.p[w], on = o.n[w];
            if (coef == 2) swap(op, on);
            // F3 add: 0+x=x, 1+1=2, 2+2=1, 1+2=0
            U a1 = p[w], a2 = n[w];
            U both1 = a1 & op, both2 = a2 & on;
            U mix = (a1 & on) | (a2 & op);
            U only = (a1 | a2 | op | on) & ~(both1 | both2 | mix);
            U new1 = (only & (a1 | op)) | both2;
            U new2 = (only & (a2 | on)) | both1;
            p[w] = new1;
            n[w] = new2;
        }
    }
    void scale2() { swap(p, n); }
    bool zero() const {
        for (U x : p) if (x) return false;
        for (U x : n) if (x) return false;
        return true;
    }
};

static int eval_q(U code, int lin, int x) {
    int v = __builtin_popcount(lin & x) & 1, k = 0;
    for (int j = 0; j < N; ++j)
        for (int i = 0; i < j; ++i, ++k)
            if ((code >> k) & 1 && ((x >> i) & 1) && ((x >> j) & 1)) v ^= 1;
    return v;
}

static bool has_separator(U code, int lin, int* zsize) {
    int M = 1 << N;
    vector<int> Z;
    Z.push_back(0);
    for (int x = 1; x < M; ++x)
        if (!eval_q(code, lin, x)) Z.push_back(x);
    if (zsize) *zsize = (int)Z.size();
    int words = (C + 1 + 63) / 64;
    vector<Row> A(Z.size());
    for (size_t i = 0; i < Z.size(); ++i) {
        A[i].init(words);
        int x = Z[i];
        for (int j = 0; j < C; ++j)
            if ((x & cols[j]) == cols[j]) A[i].set(j, 1);
        A[i].set(C, x == 0 ? 1 : 0);
    }
    // Rank of coefficient matrix vs augmented.
    auto rank_upto = [&](int cols_used) {
        vector<Row> B = A;
        int r = 0, R = (int)B.size();
        for (int c = 0; c < cols_used && r < R; ++c) {
            int piv = -1;
            for (int i = r; i < R; ++i)
                if (B[i].get(c)) { piv = i; break; }
            if (piv < 0) continue;
            swap(B[r], B[piv]);
            if (B[r].get(c) == 2) B[r].scale2();
            for (int i = 0; i < R; ++i)
                if (i != r && B[i].get(c)) {
                    int f = B[i].get(c);
                    B[i].add(B[r], f == 1 ? 2 : 1); // subtract f: add 2f? f=1 -> add 2; f=2 -> add 1
                }
            ++r;
        }
        return r;
    };
    int rB = rank_upto(C);
    int rA = rank_upto(C + 1);
    return rA == rB;
}

int main(int argc, char** argv) {
    N = argc > 1 ? atoi(argv[1]) : 11;
    K = argc > 2 ? atoi(argv[2]) : 4;
    cols.clear();
    for (int m = 0; m < (1 << N); ++m)
        if (__builtin_popcount(m) <= K) cols.push_back(m);
    C = (int)cols.size();
    unsigned long long code;
    int lin, n = 0, yes = 0, no = 0;
    while (scanf("%llu%d", &code, &lin) == 2) {
        int zs = 0;
        bool sep = has_separator(code, lin, &zs);
        printf("%llu %d sep=%d |Z|=%d\n", code, lin, sep ? 1 : 0, zs);
        if (sep) ++yes; else ++no;
        ++n;
    }
    fprintf(stderr, "forms=%d sep_yes=%d sep_no=%d C=%d\n", n, yes, no, C);
    return 0;
}
