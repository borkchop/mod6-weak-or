// Exact F2/F3 ranks of mixed-radix inequality kernels.
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>

using std::vector;

static int mod6(int x) {
    x %= 6;
    if (x < 0) x += 6;
    return x;
}

static int binom_int(int n, int k) {
    if (k < 0 || k > n || n < 0) return 0;
    if (k > n - k) k = n - k;
    long long r = 1;
    for (int i = 1; i <= k; ++i) r = r * (n - k + i) / i;
    return (int)r;
}

static int eval_elem(const vector<int>& c, int w) {
    int s = 0;
    for (int k = 0; k < (int)c.size(); ++k) s += c[k] * binom_int(w, k);
    return mod6(s);
}

// Covers copied from the exhaustive search in build_kernels.cpp.
static vector<int> cover_values(int W) {
    // Return Q(0..W) for the stored cover of range W.
    static const vector<vector<int>> table = {
        {},
        {0,1},
        {0,1,2},
        {0,1,2,3},
        {0,1,2,3,4},
        {0,1,2,3,4,5},
        {0,2,5,3,2,2,3},
        {0,2,5,3,2,2,3,5},
        {0,2,5,3,2,2,3,5,2},
        {0,1,3,1,2,1,5,3,2,3},
        {0,1,3,1,2,1,5,3,2,3,1},
        {0,1,3,1,2,1,5,3,2,3,1,3},
        {0,1,3,1,2,1,5,3,2,3,1,3,4},
    };
    if (W < 1 || W >= (int)table.size()) return {};
    return table[W];
}

static int rank_f2_mat(const vector<uint8_t>& K, int M) {
    int words = (M + 63) / 64;
    vector<uint64_t> A((size_t)M * words, 0);
    for (int i = 0; i < M; ++i) {
        for (int j = 0; j < M; ++j) {
            if (K[(size_t)i * M + j] & 1)
                A[(size_t)i * words + (j >> 6)] |= 1ULL << (j & 63);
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
        for (int i = 0; i < M; ++i) {
            if (i == row) continue;
            if ((A[(size_t)i * words + (col >> 6)] >> (col & 63)) & 1ULL) {
                for (int w = col >> 6; w < words; ++w)
                    A[(size_t)i * words + w] ^= A[(size_t)row * words + w];
            }
        }
        ++rank;
        ++row;
    }
    return rank;
}

static int rank_f3_mat(vector<uint8_t> A, int M) {
    for (auto& x : A) x %= 3;
    int rank = 0, row = 0;
    for (int col = 0; col < M && row < M; ++col) {
        int piv = -1;
        for (int i = row; i < M; ++i) {
            if (A[(size_t)i * M + col]) { piv = i; break; }
        }
        if (piv < 0) continue;
        if (piv != row) {
            for (int j = col; j < M; ++j)
                std::swap(A[(size_t)piv * M + j], A[(size_t)row * M + j]);
        }
        if (A[(size_t)row * M + col] == 2) {
            for (int j = col; j < M; ++j)
                A[(size_t)row * M + j] = (uint8_t)((2 * A[(size_t)row * M + j]) % 3);
        }
        for (int i = row + 1; i < M; ++i) {
            uint8_t f = A[(size_t)i * M + col];
            if (!f) continue;
            for (int j = col; j < M; ++j) {
                int v = (int)A[(size_t)i * M + j] - (int)f * (int)A[(size_t)row * M + j];
                v %= 3;
                if (v < 0) v += 3;
                A[(size_t)i * M + j] = (uint8_t)v;
            }
        }
        ++rank;
        ++row;
    }
    return rank;
}

static void report(const std::string& name, int M, int r2, int r3) {
    int m = r2 + r3;
    double log2M = std::log2((double)M);
    double csqrt = log2M / std::sqrt((double)m);
    double ratio = (double)m / (log2M * log2M);
    std::cout << "RANK " << name << " M=" << M
              << " rank2=" << r2 << " rank3=" << r3 << " m=" << m
              << " c_sqrt=" << csqrt
              << " m_over_log2M_sq=" << ratio << "\n";
}

static vector<uint8_t> ternary_kernel(int r, const vector<int>& Q) {
    int M = 1;
    for (int i = 0; i < r; ++i) M *= 3;
    vector<int> pts((size_t)M * r);
    for (int i = 0; i < M; ++i) {
        int x = i;
        for (int t = 0; t < r; ++t) {
            pts[(size_t)i * r + t] = x % 3;
            x /= 3;
        }
    }
    vector<uint8_t> K((size_t)M * M);
    for (int i = 0; i < M; ++i) {
        for (int j = 0; j < M; ++j) {
            int d = 0;
            for (int t = 0; t < r; ++t)
                if (pts[(size_t)i * r + t] != pts[(size_t)j * r + t]) ++d;
            K[(size_t)i * M + j] = (uint8_t)Q[d];
        }
    }
    return K;
}

static vector<uint8_t> mixed_kernel(int a, int b, const vector<int>& Q) {
    int Mb = 1;
    for (int i = 0; i < b; ++i) Mb *= 3;
    int M = (1 << a) * Mb;
    int dim = a + b;
    vector<int> pts((size_t)M * dim);
    for (int i = 0; i < M; ++i) {
        int x = i;
        for (int t = 0; t < a; ++t) {
            pts[(size_t)i * dim + t] = x & 1;
            x >>= 1;
        }
        for (int t = 0; t < b; ++t) {
            pts[(size_t)i * dim + a + t] = x % 3;
            x /= 3;
        }
    }
    vector<uint8_t> K((size_t)M * M);
    for (int i = 0; i < M; ++i) {
        for (int j = 0; j < M; ++j) {
            int d = 0;
            for (int t = 0; t < dim; ++t)
                if (pts[(size_t)i * dim + t] != pts[(size_t)j * dim + t]) ++d;
            K[(size_t)i * M + j] = (uint8_t)Q[d];
        }
    }
    return K;
}

static bool matching(const vector<uint8_t>& K, int M) {
    for (int i = 0; i < M; ++i) {
        if (K[(size_t)i * M + i] % 6) return false;
        for (int j = 0; j < M; ++j) {
            if (i != j && K[(size_t)i * M + j] % 6 == 0) return false;
        }
    }
    return true;
}

int main() {
    for (int r = 2; r <= 8; ++r) {
        auto Q = cover_values(r);
        if (Q.empty() || (int)Q.size() != r + 1) {
            std::cout << "NO_COVER ternary r=" << r << "\n";
            continue;
        }
        int M = 1;
        for (int i = 0; i < r; ++i) M *= 3;
        auto K = ternary_kernel(r, Q);
        bool ok = matching(K, M);
        int r2 = rank_f2_mat(K, M);
        int r3 = rank_f3_mat(K, M);
        std::cout << "MATCH ternary_r" << r << " " << (ok ? "yes" : "no") << "\n";
        report("ternary_r" + std::to_string(r), M, r2, r3);
    }
    // Mixed families whose difference range needs a higher cover.
    for (int a = 3; a <= 7; ++a) {
        for (int b = 2; b <= 5; ++b) {
            int W = a + b;
            auto Q = cover_values(W);
            if (Q.empty()) continue;
            int Mb = 1;
            for (int i = 0; i < b; ++i) Mb *= 3;
            int M = (1 << a) * Mb;
            if (M > 7000) continue;
            auto K = mixed_kernel(a, b, Q);
            bool ok = matching(K, M);
            int r2 = rank_f2_mat(K, M);
            int r3 = rank_f3_mat(K, M);
            std::string name = "mixed_a" + std::to_string(a) + "_b" + std::to_string(b);
            std::cout << "MATCH " << name << " " << (ok ? "yes" : "no") << "\n";
            report(name, M, r2, r3);
        }
    }
    return 0;
}
