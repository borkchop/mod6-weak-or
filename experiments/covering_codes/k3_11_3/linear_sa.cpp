// Simulated annealing over ternary [11,5] parity-check matrices for covering radius 3.
// Build: g++ -O3 -march=native -std=c++17 linear_sa.cpp -o linear_sa

#include <algorithm>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <random>
#include <vector>

static constexpr int Q = 3, N = 11, RDIM = 6, NS = 729;  // 3^6 syndromes

static int POW3[RDIM + 1];

static int synd_index(const int* s) {
    int x = 0;
    for (int i = RDIM - 1; i >= 0; --i) x = x * Q + s[i];
    return x;
}

static void add_scaled(int* dst, const int* col, int scale) {
    for (int i = 0; i < RDIM; ++i) dst[i] = (dst[i] + scale * col[i]) % Q;
}

// Count uncovered syndromes for parity-check H[RDIM][N].
static int uncovered(const int H[RDIM][N]) {
    uint8_t seen[NS] = {0};
    int col[N][RDIM];
    for (int j = 0; j < N; ++j)
        for (int i = 0; i < RDIM; ++i) col[j][i] = H[i][j];
    int s[RDIM] = {0};
    seen[0] = 1;
    // weight 1
    for (int a = 0; a < N; ++a)
        for (int sa = 1; sa <= 2; ++sa) {
            int t[RDIM] = {0};
            add_scaled(t, col[a], sa);
            seen[synd_index(t)] = 1;
        }
    // weight 2
    for (int a = 0; a < N; ++a)
        for (int b = a + 1; b < N; ++b)
            for (int sa = 1; sa <= 2; ++sa)
                for (int sb = 1; sb <= 2; ++sb) {
                    int t[RDIM] = {0};
                    add_scaled(t, col[a], sa);
                    add_scaled(t, col[b], sb);
                    seen[synd_index(t)] = 1;
                }
    // weight 3
    for (int a = 0; a < N; ++a)
        for (int b = a + 1; b < N; ++b)
            for (int c = b + 1; c < N; ++c)
                for (int sa = 1; sa <= 2; ++sa)
                    for (int sb = 1; sb <= 2; ++sb)
                        for (int sc = 1; sc <= 2; ++sc) {
                            int t[RDIM] = {0};
                            add_scaled(t, col[a], sa);
                            add_scaled(t, col[b], sb);
                            add_scaled(t, col[c], sc);
                            seen[synd_index(t)] = 1;
                        }
    int miss = 0;
    for (int i = 0; i < NS; ++i) miss += !seen[i];
    (void)s;
    return miss;
}

int main(int argc, char** argv) {
    POW3[0] = 1;
    for (int i = 1; i <= RDIM; ++i) POW3[i] = POW3[i - 1] * Q;
    double seconds = argc >= 2 ? atof(argv[1]) : 30;
    uint64_t seed = argc >= 3 ? strtoull(argv[2], nullptr, 10) : 1;
    std::mt19937 rng((uint32_t)seed);
    int H[RDIM][N];
    for (int i = 0; i < RDIM; ++i)
        for (int j = 0; j < N; ++j) H[i][j] = rng() % Q;
    int cur = uncovered(H);
    int best = cur;
    int bestH[RDIM][N];
    for (int i = 0; i < RDIM; ++i)
        for (int j = 0; j < N; ++j) bestH[i][j] = H[i][j];
    auto t0 = std::chrono::steady_clock::now();
    auto elapsed = [&]() {
        return std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    };
    std::uniform_real_distribution<double> U(0, 1);
    long long iter = 0;
    int found = 0;
    std::printf("INIT miss=%d\n", cur);
    while (elapsed() < seconds) {
        ++iter;
        double T = 3.0 * std::pow(0.02 / 3.0, std::min(1.0, elapsed() / seconds));
        int i = rng() % RDIM, j = rng() % N;
        int old = H[i][j];
        int neu = (old + 1 + rng() % 2) % Q;
        H[i][j] = neu;
        int nxt = uncovered(H);
        int d = nxt - cur;
        bool accept = d <= 0 || U(rng) < std::exp(-(double)d / std::max(T, 1e-9));
        if (accept) {
            cur = nxt;
            if (cur < best) {
                best = cur;
                for (int a = 0; a < RDIM; ++a)
                    for (int b = 0; b < N; ++b) bestH[a][b] = H[a][b];
                std::printf("iter=%lld miss=%d t=%.2f\n", iter, best, elapsed());
                if (best == 0) {
                    ++found;
                    std::printf("FOUND covering matrix #%d\n", found);
                    for (int a = 0; a < RDIM; ++a) {
                        for (int b = 0; b < N; ++b) std::printf("%d", bestH[a][b]);
                        std::printf("\n");
                    }
                    // randomize a bit to search for another
                    for (int k = 0; k < 8; ++k) H[rng() % RDIM][rng() % N] = rng() % Q;
                    cur = uncovered(H);
                }
            }
        } else {
            H[i][j] = old;
        }
        if (iter % 20000 == 0) {
            std::printf("iter=%lld cur=%d best=%d t=%.1f\n", iter, cur, best, elapsed());
        }
    }
    std::printf("DONE best_miss=%d found=%d iters=%lld\n", best, found, iter);
    return best == 0 ? 0 : 2;
}
