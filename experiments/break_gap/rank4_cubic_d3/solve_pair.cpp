// Exact checker / q-solver for rank-r cubic weak-OR pairs.
// Input (stdin or args):
//   N R
//   then 3^R values of B on F_3^R in lex order (y1 fastest)
//   then N columns, each R entries in {0,1,2}
//
// Computes b(x) = B(H x) on the Boolean cube, then decides whether a
// degree-<=3 polynomial q over F_2 exists with q=1 on Z(b)\{0}.
// Optionally dumps a witness polynomial.
//
// Compile: g++ -O3 -std=c++17 -Wall -Wextra -pedantic solve_pair.cpp -o solve_pair

#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <iostream>
#include <string>
#include <vector>

static int mod3(int x) {
    x %= 3;
    return x < 0 ? x + 3 : x;
}

struct Solver {
    int N = 0, R = 0, Q = 0;
    std::vector<uint8_t> Btab;          // Q
    std::vector<uint8_t> cols;          // N * R
    std::vector<int> mons;              // bitmasks of monomials deg 1..3
    int M = 0;

    void build_mons() {
        mons.clear();
        for (int i = 0; i < N; ++i) mons.push_back(1 << i);
        for (int i = 0; i < N; ++i)
            for (int j = i + 1; j < N; ++j) mons.push_back((1 << i) | (1 << j));
        for (int i = 0; i < N; ++i)
            for (int j = i + 1; j < N; ++j)
                for (int k = j + 1; k < N; ++k)
                    mons.push_back((1 << i) | (1 << j) | (1 << k));
        M = (int)mons.size();
    }

    int href_index(const uint8_t* y) const {
        int id = 0, mul = 1;
        for (int k = 0; k < R; ++k) {
            id += y[k] * mul;
            mul *= 3;
        }
        return id;
    }

    // Evaluate b on all 2^N points. Returns number of nonzero zeros of b.
    int eval_b(std::vector<uint8_t>& bval) const {
        int LIM = 1 << N;
        bval.assign(LIM, 0);
        std::vector<uint8_t> y(R, 0);
        bval[0] = Btab[0];
        int zcount = 0;
        for (int mask = 1; mask < LIM; ++mask) {
            int bit = __builtin_ctz(mask);
            int prev = mask & (mask - 1); // not used
            (void)prev;
            // Gray-code would be faster; binary increment: recompute from parent
            // Use Gosper-like: mask from mask-1 by flipping a suffix. Simpler:
            // maintain y by XOR-style but F_3: when moving from mask-1 to mask,
            // bits that change: standard increment flips trailing 1s to 0 and
            // first 0 to 1. We'll just rebuild y from the lowest set-bit parent.
        }
        // Reliable O(N 2^N) rebuild from mask without parent bit tricks:
        for (int mask = 0; mask < LIM; ++mask) {
            std::fill(y.begin(), y.end(), 0);
            for (int i = 0; i < N; ++i)
                if (mask & (1 << i))
                    for (int k = 0; k < R; ++k)
                        y[k] = (uint8_t)mod3(y[k] + cols[i * R + k]);
            bval[mask] = Btab[href_index(y.data())];
            if (mask && bval[mask] == 0) ++zcount;
        }
        return zcount;
    }

    // Faster Gray-code evaluation.
    int eval_b_gray(std::vector<uint8_t>& bval) const {
        int LIM = 1 << N;
        bval.assign(LIM, 0);
        std::vector<uint8_t> y(R, 0);
        bval[0] = Btab[href_index(y.data())];
        int zcount = 0;
        int prev = 0;
        for (int i = 1; i < LIM; ++i) {
            int g = i ^ (i >> 1);
            int diff = g ^ prev;
            int bit = __builtin_ctz(diff);
            if (g & diff) {
                for (int k = 0; k < R; ++k)
                    y[k] = (uint8_t)mod3(y[k] + cols[bit * R + k]);
            } else {
                for (int k = 0; k < R; ++k)
                    y[k] = (uint8_t)mod3(y[k] + 2 * cols[bit * R + k]); // subtract
            }
            bval[g] = Btab[href_index(y.data())];
            if (bval[g] == 0) ++zcount;
            prev = g;
        }
        return zcount;
    }

    // Row of RM evaluations at point `mask`: bit j set iff monomial j divides mask.
    void eval_row(int mask, std::vector<uint64_t>& row) const {
        int W = (M + 63) / 64;
        row.assign(W, 0);
        for (int j = 0; j < M; ++j)
            if ((mask & mons[j]) == mons[j]) row[j >> 6] |= 1ULL << (j & 63);
    }

    // Solve q = 1 on zeros. Returns true if SAT. Optionally fill coeff bits.
    bool solve_q(const std::vector<uint8_t>& bval, std::vector<uint8_t>* qcoeff,
                 int* rank_out, int* zeros_out) const {
        int W = (M + 63) / 64;
        std::vector<std::vector<uint64_t>> basis(M); // basis[p] row with pivot p, or empty
        std::vector<uint8_t> rhs(M, 0);
        std::vector<char> has(M, 0);
        int rank = 0, zeros = 0;
        int LIM = 1 << N;
        std::vector<uint64_t> row, aug;
        for (int mask = 1; mask < LIM; ++mask) {
            if (bval[mask] != 0) continue;
            ++zeros;
            eval_row(mask, row);
            uint8_t r = 1; // target q=1
            for (int p = 0; p < M; ++p) {
                if (!((row[p >> 6] >> (p & 63)) & 1ULL)) continue;
                if (!has[p]) {
                    basis[p] = row;
                    rhs[p] = r;
                    has[p] = 1;
                    ++rank;
                    r = 2; // mark consumed
                    break;
                }
                // xor basis[p]
                for (int w = 0; w < W; ++w) row[w] ^= basis[p][w];
                r ^= rhs[p];
            }
            if (r == 1) {
                // leftover 0 = 1
                if (rank_out) *rank_out = rank;
                if (zeros_out) *zeros_out = zeros;
                return false;
            }
        }
        if (rank_out) *rank_out = rank;
        if (zeros_out) *zeros_out = zeros;
        if (qcoeff) {
            qcoeff->assign(M, 0);
            for (int p = M - 1; p >= 0; --p) {
                if (!has[p]) continue;
                uint8_t v = rhs[p];
                for (int j = p + 1; j < M; ++j)
                    if ((basis[p][j >> 6] >> (j & 63)) & 1ULL) v ^= (*qcoeff)[j];
                (*qcoeff)[p] = v;
            }
        }
        return true;
    }

    // Evaluate q at mask from coefficients.
    int eval_q(int mask, const std::vector<uint8_t>& qcoeff) const {
        int s = 0;
        for (int j = 0; j < M; ++j)
            if ((mask & mons[j]) == mons[j]) s ^= qcoeff[j];
        return s;
    }

    int count_violations(const std::vector<uint8_t>& bval, const std::vector<uint8_t>& qcoeff) const {
        int LIM = 1 << N, bad = 0;
        for (int mask = 1; mask < LIM; ++mask) {
            int q = eval_q(mask, qcoeff);
            if (q == 0 && bval[mask] == 0) ++bad;
        }
        return bad;
    }
};

static int ipow(int a, int e) {
    int r = 1;
    while (e--) r *= a;
    return r;
}

int main(int argc, char** argv) {
    Solver S;
    bool dump = false;
    if (argc >= 2 && std::string(argv[1]) == "--dump") dump = true;

    if (!(std::cin >> S.N >> S.R) || S.N < 1 || S.N > 28 || S.R < 1 || S.R > 5) {
        std::fprintf(stderr, "bad N R\n");
        return 2;
    }
    S.Q = ipow(3, S.R);
    S.Btab.resize(S.Q);
    for (int i = 0; i < S.Q; ++i) {
        int v;
        if (!(std::cin >> v) || v < 0 || v > 2) return 2;
        S.Btab[i] = (uint8_t)v;
    }
    if (S.Btab[0] != 0) {
        std::fprintf(stderr, "B(0) must be 0\n");
        return 2;
    }
    S.cols.resize(S.N * S.R);
    for (int i = 0; i < S.N * S.R; ++i) {
        int v;
        if (!(std::cin >> v) || v < 0 || v > 2) return 2;
        S.cols[i] = (uint8_t)v;
    }
    S.build_mons();
    std::vector<uint8_t> bval;
    int z = S.eval_b_gray(bval);
    if (bval[0] != 0) {
        std::fprintf(stderr, "b(0) != 0\n");
        return 2;
    }
    int rank = 0, zeros = 0;
    std::vector<uint8_t> qcoeff;
    bool ok = S.solve_q(bval, dump ? &qcoeff : nullptr, &rank, &zeros);
    std::printf("N=%d R=%d M=%d zeros_b=%d rank=%d q_exists=%d\n", S.N, S.R, S.M, z, rank,
                (int)ok);
    if (ok && dump) {
        int bad = S.count_violations(bval, qcoeff);
        std::printf("violations=%d\n", bad);
        std::printf("q_terms");
        for (int j = 0; j < S.M; ++j)
            if (qcoeff[j]) std::printf(" %d", S.mons[j]);
        std::printf("\n");
        // also dump b coefficients? b is determined by B and columns; dump table of b
        std::printf("b_zeros");
        int LIM = 1 << S.N;
        for (int mask = 1; mask < LIM; ++mask)
            if (!bval[mask]) std::printf(" %d", mask);
        std::printf("\n");
    }
    return ok ? 0 : 1;
}
