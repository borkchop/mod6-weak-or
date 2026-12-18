// Exact contraction counts for quartic polarizations in at most 15 variables.
// Input per line is N followed by the binary degree-four coefficient table
// in subset-mask order. Output is the number of zero contractions.
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>

using Rows = std::array<uint16_t, 16>;
using Tensor = std::array<Rows, 16>;

static inline int rank_alt(Rows r, int n) {
    int todo = (1 << n) - 1, rank = 0;
    while (todo) {
        int i = __builtin_ctz(todo);
        todo &= todo - 1;
        int u = r[i] & todo;
        if (!u) continue;
        int j = __builtin_ctz(u);
        todo ^= 1 << j;
        u &= todo;
        int v = r[j] & todo;
        // Eliminate the invertible alternating 2 by 2 principal block.
        for (int m = u; m; m &= m-1) r[__builtin_ctz(m)] ^= v;
        for (int m = v; m; m &= m-1) r[__builtin_ctz(m)] ^= u;
        rank += 2;
    }
    return rank;
}

static uint64_t count(int n, const std::string &c) {
    int size = 1 << n;
    assert(4 <= n && n <= 15 && int(c.size()) == size);
    std::vector<Tensor> contractions(size);
    for (int z = 0; z < size; ++z) {
        if (c[z] != '1') continue;
        assert(__builtin_popcount(z) == 4);
        for (int a = z; a; a &= a-1) {
            int i = __builtin_ctz(a), other = z ^ (1 << i);
            for (int b = other; b; b &= b-1) {
                int j = __builtin_ctz(b), pair = other ^ (1 << j);
                for (int m = pair; m; m &= m-1) {
                    int k = __builtin_ctz(m);
                    contractions[1 << i][j][k] ^= pair ^ (1 << k);
                }
            }
        }
    }
    for (int a = 1; a < size; ++a) {
        int bit = a & -a;
        if (a == bit) continue;
        for (int j = 0; j < n; ++j)
            for (int k = 0; k < n; ++k)
                contractions[a][j][k] = contractions[bit][j][k] ^ contractions[a ^ bit][j][k];
    }
    uint64_t pairs = 0, radical = 0;
    // Each independent plane has one a < b < (a xor b). The leading
    // bit of b exceeds that of a and b is zero at a's leading bit.
    for (int a = 1; a < size/2; ++a) {
        int h = 31 - __builtin_clz(a);
        auto &T = contractions[a];
        for (int j = h+1; j < n; ++j) {
            Rows rows = T[j];
            for (int t = 0; t < 1 << (j-1); ++t) {
                if (t) {
                    int l = __builtin_ctz(t);
                    l += l >= h;  // Gray code on the other j-1 bits
                    for (int r = 0; r < 16; ++r) rows[r] ^= T[l][r];
                }
                radical += uint64_t(1) << (n - rank_alt(rows, n));
                ++pairs;
            }
        }
    }
    assert(6*pairs == uint64_t(size-1)*(size-2));
    return 6*radical + uint64_t(3*size-2)*size;
}

int main() {
    int n;
    std::string c;
    while (std::cin >> n >> c) std::cout << count(n, c) << std::endl;
}
