// Exact F2 Gaussian elimination for the ternary inequality kernel.
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>

static int binom_int(int n, int k) {
    if (k < 0 || k > n || n < 0) return 0;
    if (k > n - k) k = n - k;
    long long r = 1;
    for (int i = 1; i <= k; ++i) r = r * (n - k + i) / i;
    return (int)r;
}

int main(int argc, char** argv) {
    int r = 9;
    if (argc >= 2) r = std::atoi(argv[1]);
    // degree-3 cover of weights 1..9 and 1..12 from the builder search
    std::vector<int> Q = {0,1,3,1,2,1,5,3,2,3,1,3,4};
    if ((int)Q.size() <= r) {
        std::cerr << "cover too short\n";
        return 2;
    }
    int M = 1;
    for (int i = 0; i < r; ++i) M *= 3;
    std::vector<int> pts((size_t)M * r);
    for (int i = 0; i < M; ++i) {
        int x = i;
        for (int t = 0; t < r; ++t) {
            pts[(size_t)i * r + t] = x % 3;
            x /= 3;
        }
    }
    int words = (M + 63) / 64;
    std::vector<uint64_t> A((size_t)M * words, 0);
    for (int i = 0; i < M; ++i) {
        for (int j = 0; j < M; ++j) {
            int d = 0;
            for (int t = 0; t < r; ++t)
                if (pts[(size_t)i * r + t] != pts[(size_t)j * r + t]) ++d;
            if (Q[d] & 1) A[(size_t)i * words + (j >> 6)] |= 1ULL << (j & 63);
        }
    }
    int rank = 0, row = 0;
    for (int col = 0; col < M && row < M; ++col) {
        int piv = -1;
        for (int i = row; i < M; ++i) {
            if ((A[(size_t)i * words + (col >> 6)] >> (col & 63)) & 1ULL) {
                piv = i;
                break;
            }
        }
        if (piv < 0) continue;
        if (piv != row) {
            for (int w = 0; w < words; ++w)
                std::swap(A[(size_t)piv * words + w], A[(size_t)row * words + w]);
        }
        const uint64_t* src = &A[(size_t)row * words];
        for (int i = 0; i < M; ++i) {
            if (i == row) continue;
            if ((A[(size_t)i * words + (col >> 6)] >> (col & 63)) & 1ULL) {
                uint64_t* dst = &A[(size_t)i * words];
                for (int w = col >> 6; w < words; ++w) dst[w] ^= src[w];
            }
        }
        ++rank;
        ++row;
    }
    std::cout << "F2_RANK ternary_r" << r << " M=" << M << " rank2=" << rank << "\n";
    return 0;
}
