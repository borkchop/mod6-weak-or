// Exact disjoint zero-sum peeling for N<=28 columns in F_3^R via MITM.
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <random>
#include <unordered_map>
#include <vector>

static int mod3(int x) {
    x %= 3;
    return x < 0 ? x + 3 : x;
}

struct Solver {
    int N, R, Q;
    std::vector<uint8_t> cols; // N*R

    int pack(const uint8_t* y) const {
        int id = 0, mul = 1;
        for (int k = 0; k < R; ++k) {
            id += y[k] * mul;
            mul *= 3;
        }
        return id;
    }

    void add_col(uint8_t* y, int i, int sgn) const {
        for (int k = 0; k < R; ++k) y[k] = (uint8_t)mod3(y[k] + sgn * cols[i * R + k]);
    }

    // Find a nonempty zero-sum subset of the alive mask. Exact MITM.
    bool find_block(uint32_t alive, uint32_t& block) const {
        std::vector<int> idx;
        for (int i = 0; i < N; ++i)
            if (alive & (1u << i)) idx.push_back(i);
        int n = (int)idx.size();
        if (n == 0) return false;
        int n1 = n / 2, n2 = n - n1;
        // map sum -> subset bits of right half; keep a nonempty example for 0 as well
        std::unordered_map<int, uint32_t> right;
        right.reserve(1 << n2);
        uint32_t lim2 = 1u << n2;
        for (uint32_t m = 0; m < lim2; ++m) {
            uint8_t y[5] = {0, 0, 0, 0, 0};
            uint32_t bits = 0;
            for (int t = 0; t < n2; ++t)
                if (m & (1u << t)) {
                    add_col(y, idx[n1 + t], 1);
                    bits |= 1u << idx[n1 + t];
                }
            int s = pack(y);
            if (!right.count(s) || (bits && !right[s])) right[s] = bits;
            else if (bits && right[s] == 0) right[s] = bits;
        }
        uint32_t lim1 = 1u << n1;
        for (uint32_t m = 0; m < lim1; ++m) {
            uint8_t y[5] = {0, 0, 0, 0, 0};
            uint32_t bits = 0;
            for (int t = 0; t < n1; ++t)
                if (m & (1u << t)) {
                    add_col(y, idx[t], 1);
                    bits |= 1u << idx[t];
                }
            // need right sum = -left
            uint8_t need[5];
            for (int k = 0; k < R; ++k) need[k] = (uint8_t)mod3(-(int)y[k]);
            int ns = pack(need);
            auto it = right.find(ns);
            if (it == right.end()) continue;
            uint32_t b = bits | it->second;
            if (b) {
                block = b;
                return true;
            }
        }
        return false;
    }

    int max_disjoint(int* leftover = nullptr) const {
        uint32_t alive = (N == 32) ? 0xffffffffu : ((1u << N) - 1u);
        int k = 0;
        uint32_t block = 0;
        while (find_block(alive, block)) {
            alive ^= block;
            ++k;
        }
        if (leftover) *leftover = __builtin_popcount(alive);
        return k;
    }
};

int main(int argc, char** argv) {
    int N = 28, R = 4, trials = 50;
    unsigned seed = 1;
    int mode_search = 0; // if 1, try to minimise k by mutation
    if (argc >= 2) N = std::atoi(argv[1]);
    if (argc >= 3) R = std::atoi(argv[2]);
    if (argc >= 4) trials = std::atoi(argv[3]);
    if (argc >= 5) seed = (unsigned)std::atoi(argv[4]);
    if (argc >= 6) mode_search = std::atoi(argv[5]);
    Solver S;
    S.N = N;
    S.R = R;
    S.Q = 1;
    for (int i = 0; i < R; ++i) S.Q *= 3;
    std::mt19937 rng(seed);
    auto rand_cols = [&](std::vector<uint8_t>& cols) {
        cols.assign(N * R, 0);
        for (int i = 0; i < N; ++i) {
            int id = 1 + (int)(rng() % (S.Q - 1));
            int t = id;
            for (int k = 0; k < R; ++k) {
                cols[i * R + k] = (uint8_t)(t % 3);
                t /= 3;
            }
        }
    };

    int hist[16] = {0};
    int min_k = 100, max_k = 0, avoid4 = 0;
    std::vector<uint8_t> best_cols;
    for (int t = 0; t < trials; ++t) {
        rand_cols(S.cols);
        int left = 0;
        int k = S.max_disjoint(&left);
        if (mode_search) {
            // mutate to reduce k
            int cur = k;
            for (int it = 0; it < 400; ++it) {
                int i = rng() % N;
                uint8_t old[5];
                for (int c = 0; c < R; ++c) old[c] = S.cols[i * R + c];
                int id = 1 + (int)(rng() % (S.Q - 1));
                int tmp = id;
                for (int c = 0; c < R; ++c) {
                    S.cols[i * R + c] = (uint8_t)(tmp % 3);
                    tmp /= 3;
                }
                int k2 = S.max_disjoint();
                if (k2 <= cur) cur = k2;
                else
                    for (int c = 0; c < R; ++c) S.cols[i * R + c] = old[c];
            }
            k = cur;
            left = 0;
        }
        if (k < 16) hist[k]++;
        min_k = std::min(min_k, k);
        max_k = std::max(max_k, k);
        if (k < 4) {
            ++avoid4;
            best_cols = S.cols;
        }
        if (t < 8 || k < 4)
            std::printf("trial %d k=%d leftover=%d\n", t, k, left);
    }
    std::printf("EXACT N=%d R=%d trials=%d search=%d min_k=%d max_k=%d avoid4=%d\n", N, R, trials,
                mode_search, min_k, max_k, avoid4);
    for (int k = 0; k < 16; ++k)
        if (hist[k]) std::printf("  k=%d : %d\n", k, hist[k]);
    if (avoid4) {
        std::printf("example avoiding 4 blocks:\n");
        for (int i = 0; i < N; ++i) {
            for (int c = 0; c < R; ++c) std::printf("%d%s", best_cols[i * R + c], c + 1 == R ? "" : " ");
            std::printf("\n");
        }
    }
    return 0;
}
