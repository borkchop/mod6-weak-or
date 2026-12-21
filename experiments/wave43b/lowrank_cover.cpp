// Exact ranks for a selected low-rank covering polynomial on {0,1,2}^r.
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

static int mod6(int x) {
    x %= 6;
    if (x < 0) x += 6;
    return x;
}

static int rank_f2(const std::vector<uint8_t>& K, int M) {
    int words = (M + 63) / 64;
    std::vector<uint64_t> A((size_t)M * words, 0);
    for (int i = 0; i < M; ++i)
        for (int j = 0; j < M; ++j)
            if (K[(size_t)i * M + j] & 1)
                A[(size_t)i * words + (j >> 6)] |= 1ULL << (j & 63);
    int rank = 0, row = 0;
    for (int col = 0; col < M && row < M; ++col) {
        int piv = -1;
        for (int i = row; i < M; ++i)
            if ((A[(size_t)i * words + (col >> 6)] >> (col & 63)) & 1ULL) { piv = i; break; }
        if (piv < 0) continue;
        if (piv != row)
            for (int w = 0; w < words; ++w)
                std::swap(A[(size_t)piv * words + w], A[(size_t)row * words + w]);
        for (int i = 0; i < M; ++i) {
            if (i == row) continue;
            if ((A[(size_t)i * words + (col >> 6)] >> (col & 63)) & 1ULL)
                for (int w = col >> 6; w < words; ++w)
                    A[(size_t)i * words + w] ^= A[(size_t)row * words + w];
        }
        ++rank; ++row;
    }
    return rank;
}

static int rank_f3(std::vector<uint8_t> A, int M) {
    for (auto& x : A) x %= 3;
    int rank = 0, row = 0;
    for (int col = 0; col < M && row < M; ++col) {
        int piv = -1;
        for (int i = row; i < M; ++i) if (A[(size_t)i * M + col]) { piv = i; break; }
        if (piv < 0) continue;
        if (piv != row)
            for (int j = col; j < M; ++j)
                std::swap(A[(size_t)piv * M + j], A[(size_t)row * M + j]);
        if (A[(size_t)row * M + col] == 2)
            for (int j = col; j < M; ++j)
                A[(size_t)row * M + j] = (uint8_t)((2 * A[(size_t)row * M + j]) % 3);
        for (int i = row + 1; i < M; ++i) {
            uint8_t f = A[(size_t)i * M + col];
            if (!f) continue;
            for (int j = col; j < M; ++j) {
                int v = (int)A[(size_t)i * M + j] - (int)f * (int)A[(size_t)row * M + j];
                v %= 3; if (v < 0) v += 3;
                A[(size_t)i * M + j] = (uint8_t)v;
            }
        }
        ++rank; ++row;
    }
    return rank;
}

int main(int argc, char** argv) {
    int r = argc >= 2 ? std::atoi(argv[1]) : 8;
    // Q(w) = 2*w + 3*binom(w,2) mod 6.
    std::vector<int> coeff = {0, 2, 3, 0};
    int M = 1;
    for (int i = 0; i < r; ++i) M *= 3;
    std::vector<int> Q(r + 1);
    for (int w = 0; w <= r; ++w) {
        int s = 0;
        for (int k = 0; k < (int)coeff.size(); ++k) s += coeff[k] * binom_int(w, k);
        Q[w] = mod6(s);
    }
    std::cout << "COVER";
    for (int w = 0; w <= r; ++w) std::cout << " " << Q[w];
    std::cout << "\n";
    bool cover_ok = Q[0] == 0;
    for (int w = 1; w <= r; ++w) if (Q[w] == 0) cover_ok = false;
    std::vector<int> pts((size_t)M * r);
    for (int i = 0; i < M; ++i) {
        int x = i;
        for (int t = 0; t < r; ++t) {
            pts[(size_t)i * r + t] = x % 3;
            x /= 3;
        }
    }
    std::vector<uint8_t> K((size_t)M * M);
    bool matching = cover_ok;
    for (int i = 0; i < M; ++i) {
        for (int j = 0; j < M; ++j) {
            int d = 0;
            for (int t = 0; t < r; ++t)
                if (pts[(size_t)i * r + t] != pts[(size_t)j * r + t]) ++d;
            K[(size_t)i * M + j] = (uint8_t)Q[d];
            if (i == j && Q[d] != 0) matching = false;
            if (i != j && Q[d] == 0) matching = false;
        }
    }
    int r2 = rank_f2(K, M);
    std::cout << "ternary_lowrank_r" << r << " M=" << M
              << " matching=" << (matching ? "yes" : "no")
              << " rank2=" << r2 << std::flush;
    int r3 = rank_f3(K, M);
    std::cout << " rank3=" << r3 << " m=" << (r2 + r3) << "\n";
    return matching ? 0 : 1;
}
