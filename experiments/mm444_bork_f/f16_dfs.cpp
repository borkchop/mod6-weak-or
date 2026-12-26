// Enumerate exact decompositions of F_16 multiplication over GF(2).
// Terms are rank-1 tensors (u,v,w) with nonzero 4-bit functionals and output.
#include "f16.hpp"

#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>

using namespace f16;

struct Term { int u, v, w; uint64_t mask; };

static std::vector<Term> TERMS;
static uint64_t TARGET;
static int NEED;
static long long nodes = 0;
static long long solutions = 0;
static FILE* out;
static int store_limit;
static long long stored = 0;

static int rank16_rows(uint16_t rows[4]) {
    uint16_t b[4];
    int r = 0;
    for (int i = 0; i < 4; i++) b[i] = rows[i];
    for (int col = 0; col < 16; col++) {
        int piv = -1;
        for (int i = r; i < 4; i++)
            if ((b[i] >> col) & 1) { piv = i; break; }
        if (piv < 0) continue;
        std::swap(b[r], b[piv]);
        for (int i = 0; i < 4; i++)
            if (i != r && ((b[i] >> col) & 1)) b[i] ^= b[r];
        r++;
    }
    return r;
}

static int flat_rank(uint64_t tensor) {
    uint16_t rows[4] = {};
    for (int a = 0; a < 4; a++)
        for (int bc = 0; bc < 16; bc++)
            if ((tensor >> (16 * a + bc)) & 1) rows[a] |= (uint16_t)(1u << bc);
    return rank16_rows(rows);
}

static int slice_rank(uint64_t tensor, int a) {
    // 4x4 slice for fixed first index a, rows b, columns c.
    uint16_t rows[4] = {};
    for (int b = 0; b < 4; b++)
        for (int c = 0; c < 4; c++)
            if ((tensor >> (16 * a + 4 * b + c)) & 1) rows[b] |= (uint16_t)(1u << c);
    // rank of 4x4
    int r = 0;
    for (int col = 0; col < 4; col++) {
        int piv = -1;
        for (int i = r; i < 4; i++)
            if ((rows[i] >> col) & 1) { piv = i; break; }
        if (piv < 0) continue;
        std::swap(rows[r], rows[piv]);
        for (int i = 0; i < 4; i++)
            if (i != r && ((rows[i] >> col) & 1)) rows[i] ^= rows[r];
        r++;
    }
    return r;
}

static bool prune(uint64_t residual, int left) {
    if (flat_rank(residual) > left) return true;
    for (int a = 0; a < 4; a++)
        if (slice_rank(residual, a) > left) return true;
    // Also the other two flattenings.
    uint16_t rowsb[4] = {}, rowsc[4] = {};
    for (int b = 0; b < 4; b++)
        for (int ac = 0; ac < 16; ac++) {
            int a = ac >> 2, c = ac & 3;
            if ((residual >> (16 * a + 4 * b + c)) & 1) rowsb[b] |= (uint16_t)(1u << ac);
        }
    for (int c = 0; c < 4; c++)
        for (int ab = 0; ab < 16; ab++) {
            int a = ab >> 2, b = ab & 3;
            if ((residual >> (16 * a + 4 * b + c)) & 1) rowsc[c] |= (uint16_t)(1u << ab);
        }
    if (rank16_rows(rowsb) > left) return true;
    if (rank16_rows(rowsc) > left) return true;
    return false;
}

static void dfs(int start, int left, uint64_t residual, int* chosen) {
    nodes++;
    if (left == 0) {
        if (residual == 0) {
            solutions++;
            if (stored < store_limit) {
                for (int i = 0; i < NEED; i++) {
                    Term t = TERMS[chosen[i]];
                    fprintf(out, "%d %d %d%s", t.u, t.v, t.w, i + 1 == NEED ? "" : " ");
                }
                fprintf(out, "\n");
                stored++;
            }
        }
        return;
    }
    if (prune(residual, left)) return;
    int last = (int)TERMS.size() - left;
    for (int i = start; i <= last; i++) {
        chosen[NEED - left] = i;
        dfs(i + 1, left - 1, residual ^ TERMS[i].mask, chosen);
    }
}

static uint16_t mul_T(uint16_t a, uint16_t bmat) {
    return mmul(a, bmat);
}

int main(int argc, char** argv) {
    NEED = argc > 1 ? atoi(argv[1]) : 9;
    const char* path = argc > 2 ? argv[2] : "data/f16_dec.txt";
    store_limit = argc > 3 ? atoi(argv[3]) : 1000000;

    Action A;
    // Field multiply via matrices in K, coordinates in the power basis of T.
    auto coords = [&](uint16_t M) {
        for (int mask = 0; mask < 16; mask++)
            if (A.K[mask] == M) return mask;
        return -1;
    };
    TARGET = 0;
    for (int i = 0; i < 4; i++)
        for (int j = 0; j < 4; j++) {
            int prod = coords(mul_T(A.K[1 << i], A.K[1 << j]));
            for (int k = 0; k < 4; k++)
                if ((prod >> k) & 1) TARGET |= 1ULL << (16 * i + 4 * j + k);
        }

    for (int u = 1; u < 16; u++)
        for (int v = 1; v < 16; v++)
            for (int w = 1; w < 16; w++) {
                uint64_t mask = 0;
                for (int i = 0; i < 4; i++) if ((u >> i) & 1)
                    for (int j = 0; j < 4; j++) if ((v >> j) & 1)
                        for (int k = 0; k < 4; k++) if ((w >> k) & 1)
                            mask |= 1ULL << (16 * i + 4 * j + k);
                TERMS.push_back({u, v, w, mask});
            }

    out = fopen(path, "w");
    int chosen[16];
    dfs(0, NEED, TARGET, chosen);
    fclose(out);
    printf("need %d terms %zu nodes %lld solutions %lld stored %lld\n",
           NEED, TERMS.size(), nodes, solutions, stored);
    return 0;
}
