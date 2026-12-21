// Search covering polynomials for minimal exact rank2+rank3 on {0,1,2}^r.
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
static int mod6(int x) { x %= 6; if (x < 0) x += 6; return x; }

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
    int r = argc >= 2 ? std::atoi(argv[1]) : 7;
    int deg = argc >= 3 ? std::atoi(argv[2]) : 3;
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
    std::vector<int> dist((size_t)M * M);
    for (int i = 0; i < M; ++i)
        for (int j = 0; j < M; ++j) {
            int d = 0;
            for (int t = 0; t < r; ++t)
                if (pts[(size_t)i * r + t] != pts[(size_t)j * r + t]) ++d;
            dist[(size_t)i * M + j] = d;
        }

    int best_m = 1e9, best_r2 = 0, best_r3 = 0;
    std::vector<int> best_c;
    int checked = 0;
    long long total = 1;
    for (int k = 0; k < deg; ++k) total *= 6;
    std::vector<int> coeff(deg + 1, 0);
    for (long long mask = 1; mask < total; ++mask) {
        long long x = mask;
        for (int k = 1; k <= deg; ++k) { coeff[k] = (int)(x % 6); x /= 6; }
        std::vector<int> Q(r + 1);
        bool ok = true;
        for (int w = 0; w <= r; ++w) {
            int s = 0;
            for (int k = 0; k <= deg; ++k) s += coeff[k] * binom_int(w, k);
            Q[w] = mod6(s);
            if (w == 0 && Q[w] != 0) ok = false;
            if (w > 0 && Q[w] == 0) ok = false;
        }
        if (!ok) continue;
        ++checked;
        std::vector<uint8_t> K((size_t)M * M);
        for (size_t t = 0; t < K.size(); ++t) K[t] = (uint8_t)Q[dist[t]];
        int r2 = rank_f2(K, M);
        int r3 = rank_f3(K, M);
        int m = r2 + r3;
        if (m < best_m) {
            best_m = m; best_r2 = r2; best_r3 = r3; best_c = coeff;
            std::cout << "NEW r=" << r << " m=" << m << " rank2=" << r2
                      << " rank3=" << r3 << " coeff=";
            for (int k = 1; k <= deg; ++k) std::cout << coeff[k] << (k==deg?'\n':',');
        }
    }
    std::cout << "BEST r=" << r << " checked=" << checked
              << " m=" << best_m << " rank2=" << best_r2 << " rank3=" << best_r3
              << " coeff=";
    for (int k = 1; k <= deg; ++k) std::cout << best_c[k] << (k==deg?'\n':',');
    return 0;
}
