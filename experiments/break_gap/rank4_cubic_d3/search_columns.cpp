// Search column sets H in F_3^{R x N} for a fixed cubic template B, asking
// whether some degree-<=3 q over F_2 completes a weak-OR pair.
//
// Modes:
//   anneal  : simulated annealing on columns
//   random  : random restarts
//   grow    : grow N from a valid smaller instance
//
// Compile: g++ -O3 -std=c++17 -Wall -Wextra -pedantic search_columns.cpp -o search_columns

#include "f3cube.hpp"

#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <vector>

static uint32_t rng_state = 123456789;
static uint32_t rnd() {
    rng_state = rng_state * 1664525u + 1013904223u;
    return rng_state;
}

struct PairSolver {
    int N, R, Q, M;
    std::vector<uint8_t> Btab;
    std::vector<int> mons;

    void init_mons() {
        mons.clear();
        for (int i = 0; i < N; ++i) mons.push_back(1 << i);
        for (int i = 0; i < N; ++i)
            for (int j = i + 1; j < N; ++j) mons.push_back((1 << i) | (1 << j));
        if (N <= 30) {
            for (int i = 0; i < N; ++i)
                for (int j = i + 1; j < N; ++j)
                    for (int k = j + 1; k < N; ++k)
                        mons.push_back((1 << i) | (1 << j) | (1 << k));
        }
        M = (int)mons.size();
    }

    int yindex(const uint8_t* y) const {
        int id = 0, mul = 1;
        for (int k = 0; k < R; ++k) {
            id += y[k] * mul;
            mul *= 3;
        }
        return id;
    }

    void eval_b(const std::vector<uint8_t>& cols, std::vector<uint8_t>& bval) const {
        int LIM = 1 << N;
        bval.assign(LIM, 0);
        uint8_t y[5] = {0, 0, 0, 0, 0};
        bval[0] = Btab[0];
        int prev = 0;
        for (int i = 1; i < LIM; ++i) {
            int g = i ^ (i >> 1);
            int diff = g ^ prev;
            int bit = __builtin_ctz((unsigned)diff);
            int sgn = (g & diff) ? 1 : 2;
            for (int k = 0; k < R; ++k)
                y[k] = (uint8_t)F3Cube::mod3(y[k] + sgn * cols[bit * R + k]);
            bval[g] = Btab[yindex(y)];
            prev = g;
        }
    }

    bool solve_q(const std::vector<uint8_t>& bval, int* zeros_out, int* rank_out,
                 std::vector<uint8_t>* qcoeff, int* depth_out = nullptr) const {
        int W = (M + 63) / 64;
        std::vector<std::vector<uint64_t>> basis(M);
        std::vector<uint8_t> rhs(M, 0);
        std::vector<char> has(M, 0);
        int rank = 0, zeros = 0;
        int LIM = 1 << N;
        std::vector<uint64_t> row(W);
        for (int mask = 1; mask < LIM; ++mask) {
            if (bval[mask]) continue;
            ++zeros;
            std::fill(row.begin(), row.end(), 0);
            for (int j = 0; j < M; ++j)
                if ((mask & mons[j]) == mons[j]) row[j >> 6] |= 1ULL << (j & 63);
            uint8_t r = 1;
            bool placed = false;
            for (int p = 0; p < M; ++p) {
                if (!((row[p >> 6] >> (p & 63)) & 1ULL)) continue;
                if (!has[p]) {
                    basis[p] = row;
                    rhs[p] = r;
                    has[p] = 1;
                    ++rank;
                    placed = true;
                    break;
                }
                for (int w = 0; w < W; ++w) row[w] ^= basis[p][w];
                r ^= rhs[p];
            }
            if (!placed && r == 1) {
                if (zeros_out) *zeros_out = zeros;
                if (rank_out) *rank_out = rank;
                if (depth_out) *depth_out = zeros;
                return false;
            }
        }
        if (zeros_out) *zeros_out = zeros;
        if (rank_out) *rank_out = rank;
        if (depth_out) *depth_out = zeros;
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
};

static void random_cols(int N, int R, int Q, std::vector<uint8_t>& cols, bool nonzero) {
    cols.resize(N * R);
    for (int i = 0; i < N; ++i) {
        int id;
        do {
            id = rnd() % Q;
        } while (nonzero && id == 0);
        int t = id;
        for (int k = 0; k < R; ++k) {
            cols[i * R + k] = (uint8_t)(t % 3);
            t /= 3;
        }
    }
}

static void dump_instance(int N, int R, const std::vector<uint8_t>& Btab,
                          const std::vector<uint8_t>& cols) {
    std::printf("%d %d\n", N, R);
    for (size_t i = 0; i < Btab.size(); ++i) std::printf("%d%c", Btab[i], i + 1 == Btab.size() ? '\n' : ' ');
    for (int i = 0; i < N; ++i) {
        for (int k = 0; k < R; ++k) std::printf("%d%c", cols[i * R + k], k + 1 == R ? '\n' : ' ');
    }
}

int main(int argc, char** argv) {
    int N = 12, R = 4, iters = 2000, restarts = 20;
    std::string mode = "anneal";
    unsigned seed = 1;
    const char* bfile = nullptr;
    for (int i = 1; i < argc; ++i) {
        std::string a = argv[i];
        if (a == "--N" && i + 1 < argc) N = std::atoi(argv[++i]);
        else if (a == "--R" && i + 1 < argc) R = std::atoi(argv[++i]);
        else if (a == "--iters" && i + 1 < argc) iters = std::atoi(argv[++i]);
        else if (a == "--restarts" && i + 1 < argc) restarts = std::atoi(argv[++i]);
        else if (a == "--mode" && i + 1 < argc) mode = argv[++i];
        else if (a == "--seed" && i + 1 < argc) seed = (unsigned)std::atoi(argv[++i]);
        else if (a == "--B" && i + 1 < argc) bfile = argv[++i];
        else {
            std::fprintf(stderr, "unknown arg %s\n", argv[i]);
            return 2;
        }
    }
    rng_state = seed ? seed : 1;
    F3Cube F;
    F.init(R);
    std::vector<uint8_t> Btab(F.Q, 0);
    if (bfile) {
        FILE* fp = std::fopen(bfile, "r");
        if (!fp) {
            std::perror(bfile);
            return 2;
        }
        for (int i = 0; i < F.Q; ++i) {
            int v;
            if (std::fscanf(fp, "%d", &v) != 1) {
                std::fprintf(stderr, "short B file\n");
                return 2;
            }
            Btab[i] = (uint8_t)v;
        }
        std::fclose(fp);
    } else {
        // default: a rank-4 9-zero homogeneous example is filled later; use N+y4^2*y1
        for (int p = 0; p < F.Q; ++p) {
            int nrm = 0;
            if (R >= 3) nrm = norm_f27(F.pt(p, 0), F.pt(p, 1), F.pt(p, 2));
            int extra = 0;
            if (R >= 4) extra = F3Cube::mod3(F.pt(p, 3) * F.pt(p, 3) * F.pt(p, 0));
            Btab[p] = (uint8_t)F3Cube::mod3(nrm + extra);
        }
    }
    if (Btab[0] != 0) {
        std::fprintf(stderr, "B(0)!=0\n");
        return 2;
    }
    int zB = 0;
    for (auto v : Btab) zB += v == 0;
    std::printf("search N=%d R=%d |Z(B)|=%d fullrankB=%d mode=%s iters=%d restarts=%d seed=%u\n", N,
                R, zB, (int)F.full_rank(Btab), mode.c_str(), iters, restarts, seed);
    std::fflush(stdout);

    PairSolver S;
    S.N = N;
    S.R = R;
    S.Q = F.Q;
    S.Btab = Btab;
    S.init_mons();

    int best_zeros = 1 << 30;
    int found = 0;
    std::vector<uint8_t> cols, bval, best_cols;

    auto col_rank = [&](const std::vector<uint8_t>& c) {
        // Gaussian rank of the R x N matrix over F_3.
        std::vector<uint8_t> A = c;
        int rank = 0;
        std::vector<int> pivot_col(R, -1);
        for (int col = 0; col < N && rank < R; ++col) {
            int piv = -1;
            for (int r = rank; r < R; ++r)
                if (A[col * R + r]) {
                    piv = r;
                    break;
                }
            if (piv < 0) continue;
            if (piv != rank) {
                for (int j = 0; j < N; ++j) std::swap(A[j * R + piv], A[j * R + rank]);
            }
            int inv = A[col * R + rank] == 1 ? 1 : 2;
            for (int j = 0; j < N; ++j) A[j * R + rank] = (uint8_t)F3Cube::mod3(A[j * R + rank] * inv);
            for (int r = 0; r < R; ++r)
                if (r != rank && A[col * R + r]) {
                    int f = A[col * R + r];
                    for (int j = 0; j < N; ++j)
                        A[j * R + r] = (uint8_t)F3Cube::mod3(A[j * R + r] - f * A[j * R + rank]);
                }
            pivot_col[rank] = col;
            ++rank;
        }
        return rank;
    };

    auto score_cols = [&](const std::vector<uint8_t>& c, int* zeros, int* rank, bool* ok, int* depth) {
        S.eval_b(c, bval);
        *ok = S.solve_q(bval, zeros, rank, nullptr, depth);
    };

    for (int rs = 0; rs < restarts && !found; ++rs) {
        random_cols(N, R, F.Q, cols, true);
        if (col_rank(cols) < R) {
            std::printf("restart %d skipped rank-deficient columns\n", rs);
            continue;
        }
        int zeros = 0, rank = 0, depth = 0;
        bool ok = false;
        score_cols(cols, &zeros, &rank, &ok, &depth);
        if (ok) {
            found = 1;
            best_cols = cols;
            best_zeros = zeros;
            std::printf("FOUND restart=%d zeros=%d rank=%d\n", rs, zeros, rank);
            break;
        }
        int best_depth = depth;
        if (zeros < best_zeros) best_zeros = zeros;
        best_cols = cols;
        if (mode == "random") {
            std::printf("restart %d zeros=%d depth=%d q=0\n", rs, zeros, depth);
            continue;
        }

        // Anneal on contradiction depth: later inconsistency means closer to a
        // feasible q. Do NOT minimise |Z(b)|; that collapses the column set.
        int cur_depth = depth;
        double temp = 8.0;
        for (int it = 0; it < iters; ++it) {
            int i = rnd() % N;
            uint8_t old[5];
            for (int k = 0; k < R; ++k) old[k] = cols[i * R + k];
            int id;
            do {
                id = rnd() % F.Q;
            } while (id == 0);
            int t = id;
            for (int k = 0; k < R; ++k) {
                cols[i * R + k] = (uint8_t)(t % 3);
                t /= 3;
            }
            if (col_rank(cols) < R) {
                for (int k = 0; k < R; ++k) cols[i * R + k] = old[k];
                continue;
            }
            int z2 = 0, r2 = 0, d2 = 0;
            bool ok2 = false;
            score_cols(cols, &z2, &r2, &ok2, &d2);
            if (ok2) {
                found = 1;
                best_cols = cols;
                best_zeros = z2;
                std::printf("FOUND restart=%d iter=%d zeros=%d rank=%d\n", rs, it, z2, r2);
                break;
            }
            int delta = cur_depth - d2; // positive if worse
            bool accept = delta <= 0 || ((rnd() % 10000) / 10000.0) < std::exp(-delta / temp);
            if (accept) {
                cur_depth = d2;
                if (d2 > best_depth) {
                    best_depth = d2;
                    best_cols = cols;
                    best_zeros = z2;
                }
            } else {
                for (int k = 0; k < R; ++k) cols[i * R + k] = old[k];
            }
            temp *= 0.9995;
            if (temp < 0.2) temp = 0.2;
        }
        std::printf("restart %d best_depth=%d best_zeros=%d\n", rs, best_depth, best_zeros);
        std::fflush(stdout);
    }

    std::printf("RESULT found=%d best_zeros=%d\n", found, best_zeros);
    if (found) {
        std::printf("WITNESS\n");
        dump_instance(N, R, Btab, best_cols);
        S.eval_b(best_cols, bval);
        std::vector<uint8_t> qcoeff;
        int z = 0, rk = 0;
        S.solve_q(bval, &z, &rk, &qcoeff);
        std::printf("q_terms");
        for (int j = 0; j < S.M; ++j)
            if (qcoeff[j]) std::printf(" %d", S.mons[j]);
        std::printf("\n");
    }
    return found ? 0 : 1;
}
