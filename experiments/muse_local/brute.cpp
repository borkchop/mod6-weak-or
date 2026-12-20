// Literal primal check for the calibration matrices, in Gray order.
#include <array>
#include <cstdint>
#include <iostream>
#include <vector>

int main() {
    int n, s;
    if (!(std::cin >> n >> s) || n < 1 || n > 26 || s < 1 || s > 256)
        return 2;
    using Word = std::array<uint64_t, 4>;
    std::vector<Word> basis(n);
    for (int j = 0; j < s; ++j) {
        unsigned row;
        if (!(std::cin >> row) || row >> n)
            return 2;
        for (int i = 0; i < n; ++i)
            if (row >> i & 1)
                basis[i][j / 64] |= uint64_t{1} << (j % 64);
    }
    std::vector<int> a(s + 1);
    Word y{};
    a[0] = 1;
    for (unsigned x = 1; x < (1u << n); ++x) {
        const Word &toggle = basis[__builtin_ctz(x)];
        int w = 0;
        for (int j = 0; j < 4; ++j)
            w += __builtin_popcountll(y[j] ^= toggle[j]);
        ++a[w];
    }
    for (int i : a)
        std::cout << i << " ";
    std::cout << "\n";
}
