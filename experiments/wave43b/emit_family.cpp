// Emit the CRT-lifted Z/6Z family for the ternary kernel
// Q(w) = 2*w + 3*binom(w,2) mod 6 on {0,1,2}^r.
#include <cstdint>
#include <cstdlib>
#include <fstream>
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

struct Factor {
    int rank = 0;
    std::vector<std::vector<uint8_t>> left, right;
};

static Factor factor_f2(const std::vector<uint8_t>& K, int M) {
    Factor F;
    std::vector<std::vector<uint8_t>> basis;
    std::vector<int> pivots;
    for (int j = 0; j < M; ++j) {
        std::vector<uint8_t> v(M);
        for (int i = 0; i < M; ++i) v[i] = K[(size_t)i * M + j] & 1;
        for (size_t b = 0; b < basis.size(); ++b) {
            int pr = -1;
            for (int i = 0; i < M; ++i) if (basis[b][i]) { pr = i; break; }
            if (pr >= 0 && v[pr]) for (int i = 0; i < M; ++i) v[i] ^= basis[b][i];
        }
        int pr = -1;
        for (int i = 0; i < M; ++i) if (v[i]) { pr = i; break; }
        if (pr < 0) continue;
        for (size_t b = 0; b < basis.size(); ++b)
            if (basis[b][pr]) for (int i = 0; i < M; ++i) basis[b][i] ^= v[i];
        basis.push_back(v);
        pivots.push_back(j);
    }
    int r = (int)basis.size();
    F.rank = r;
    F.left.assign(M, std::vector<uint8_t>(r));
    F.right.assign(M, std::vector<uint8_t>(r));
    for (int t = 0; t < r; ++t)
        for (int i = 0; i < M; ++i) F.left[i][t] = K[(size_t)i * M + pivots[t]] & 1;
    for (int j = 0; j < M; ++j) {
        std::vector<std::vector<uint8_t>> A = F.left;
        std::vector<uint8_t> b(M);
        for (int i = 0; i < M; ++i) b[i] = K[(size_t)i * M + j] & 1;
        int rr = 0;
        std::vector<int> pivrow(r, -1);
        for (int col = 0; col < r; ++col) {
            int piv = -1;
            for (int i = rr; i < M; ++i) if (A[i][col]) { piv = i; break; }
            if (piv < 0) continue;
            std::swap(A[piv], A[rr]); std::swap(b[piv], b[rr]);
            for (int i = 0; i < M; ++i) if (i != rr && A[i][col]) {
                for (int c = col; c < r; ++c) A[i][c] ^= A[rr][c];
                b[i] ^= b[rr];
            }
            pivrow[col] = rr++;
        }
        for (int col = r - 1; col >= 0; --col) {
            uint8_t s = b[pivrow[col]];
            for (int c = col + 1; c < r; ++c) s ^= (uint8_t)(A[pivrow[col]][c] & F.right[j][c]);
            F.right[j][col] = s;
        }
    }
    return F;
}

static Factor factor_f3(const std::vector<uint8_t>& K, int M) {
    Factor F;
    std::vector<std::vector<uint8_t>> basis;
    std::vector<int> pivots;
    for (int j = 0; j < M; ++j) {
        std::vector<uint8_t> v(M);
        for (int i = 0; i < M; ++i) v[i] = K[(size_t)i * M + j] % 3;
        for (size_t b = 0; b < basis.size(); ++b) {
            int pr = -1;
            for (int i = 0; i < M; ++i) if (basis[b][i]) { pr = i; break; }
            if (pr >= 0 && v[pr]) {
                uint8_t f = v[pr];
                for (int i = 0; i < M; ++i) {
                    int val = (int)v[i] - (int)f * (int)basis[b][i];
                    val %= 3; if (val < 0) val += 3;
                    v[i] = (uint8_t)val;
                }
            }
        }
        int pr = -1;
        for (int i = 0; i < M; ++i) if (v[i]) { pr = i; break; }
        if (pr < 0) continue;
        if (v[pr] == 2) for (int i = 0; i < M; ++i) v[i] = (uint8_t)((2 * v[i]) % 3);
        for (size_t b = 0; b < basis.size(); ++b) if (basis[b][pr]) {
            uint8_t f = basis[b][pr];
            for (int i = 0; i < M; ++i) {
                int val = (int)basis[b][i] - (int)f * (int)v[i];
                val %= 3; if (val < 0) val += 3;
                basis[b][i] = (uint8_t)val;
            }
        }
        basis.push_back(v);
        pivots.push_back(j);
    }
    int r = (int)basis.size();
    F.rank = r;
    F.left.assign(M, std::vector<uint8_t>(r));
    F.right.assign(M, std::vector<uint8_t>(r));
    for (int t = 0; t < r; ++t)
        for (int i = 0; i < M; ++i) F.left[i][t] = K[(size_t)i * M + pivots[t]] % 3;
    for (int j = 0; j < M; ++j) {
        std::vector<std::vector<uint8_t>> A = F.left;
        std::vector<uint8_t> b(M);
        for (int i = 0; i < M; ++i) b[i] = K[(size_t)i * M + j] % 3;
        int rr = 0;
        std::vector<int> pivrow(r, -1);
        for (int col = 0; col < r; ++col) {
            int piv = -1;
            for (int i = rr; i < M; ++i) if (A[i][col]) { piv = i; break; }
            if (piv < 0) continue;
            std::swap(A[piv], A[rr]); std::swap(b[piv], b[rr]);
            if (A[rr][col] == 2) {
                for (int c = col; c < r; ++c) A[rr][c] = (uint8_t)((2 * A[rr][c]) % 3);
                b[rr] = (uint8_t)((2 * b[rr]) % 3);
            }
            for (int i = 0; i < M; ++i) if (i != rr && A[i][col]) {
                uint8_t f = A[i][col];
                for (int c = col; c < r; ++c) {
                    int val = (int)A[i][c] - (int)f * (int)A[rr][c];
                    val %= 3; if (val < 0) val += 3;
                    A[i][c] = (uint8_t)val;
                }
                int val = (int)b[i] - (int)f * (int)b[rr];
                val %= 3; if (val < 0) val += 3;
                b[i] = (uint8_t)val;
            }
            pivrow[col] = rr++;
        }
        for (int col = r - 1; col >= 0; --col) {
            int s = b[pivrow[col]];
            for (int c = col + 1; c < r; ++c) s -= (int)A[pivrow[col]][c] * (int)F.right[j][c];
            s %= 3; if (s < 0) s += 3;
            F.right[j][col] = (uint8_t)s;
        }
    }
    return F;
}

int main(int argc, char** argv) {
    int r = argc >= 2 ? std::atoi(argv[1]) : 8;
    const char* path = argc >= 3 ? argv[2] : "data/wave43b/ternary_lowrank_r8.txt";
    int M = 1;
    for (int i = 0; i < r; ++i) M *= 3;
    std::vector<int> Q(r + 1);
    for (int w = 0; w <= r; ++w) Q[w] = mod6(2 * w + 3 * binom_int(w, 2));
    for (int w = 1; w <= r; ++w) if (Q[w] == 0) {
        std::cerr << "cover fails at " << w << "\n";
        return 1;
    }
    std::vector<int> pts((size_t)M * r);
    for (int i = 0; i < M; ++i) {
        int x = i;
        for (int t = 0; t < r; ++t) { pts[(size_t)i * r + t] = x % 3; x /= 3; }
    }
    std::vector<uint8_t> K((size_t)M * M);
    for (int i = 0; i < M; ++i) for (int j = 0; j < M; ++j) {
        int d = 0;
        for (int t = 0; t < r; ++t)
            if (pts[(size_t)i * r + t] != pts[(size_t)j * r + t]) ++d;
        K[(size_t)i * M + j] = (uint8_t)Q[d];
    }
    Factor f2 = factor_f2(K, M);
    Factor f3 = factor_f3(K, M);
    int m = f2.rank + f3.rank;
    std::ofstream out(path);
    out << m << " " << M << "\n";
    for (int i = 0; i < M; ++i) {
        for (int t = 0; t < f2.rank; ++t) {
            if (t) out << " ";
            out << 3 * (f2.left[i][t] & 1);
        }
        for (int t = 0; t < f3.rank; ++t) out << " " << 2 * (f3.left[i][t] % 3);
        out << "\n";
        for (int t = 0; t < f2.rank; ++t) {
            if (t) out << " ";
            out << 3 * (f2.right[i][t] & 1);
        }
        for (int t = 0; t < f3.rank; ++t) out << " " << 2 * (f3.right[i][t] % 3);
        out << "\n";
    }
    // sanity: one diagonal and one off-diagonal inner product
    auto ip = [&](int i, int j) {
        int s = 0;
        for (int t = 0; t < f2.rank; ++t)
            s += (3 * (f2.left[i][t] & 1)) * (3 * (f2.right[j][t] & 1));
        for (int t = 0; t < f3.rank; ++t)
            s += (2 * (f3.left[i][t] % 3)) * (2 * (f3.right[j][t] % 3));
        return mod6(s);
    };
    if (ip(0, 0) != 0 || ip(0, 1) != Q[/*d*/ 0]) {
        // d between point 0 and 1 is 1 if r>=1
    }
    if (ip(0, 0) != K[0] || ip(0, 1) != K[1]) {
        std::cerr << "lift mismatch\n";
        return 1;
    }
    std::cout << "WROTE " << path << " m=" << m << " M=" << M
              << " rank2=" << f2.rank << " rank3=" << f3.rank << "\n";
    return 0;
}
