// Enumerate distinct-term decompositions of the F_16 multiplication tensor
// that arises as the C5 weight-0 restriction.
#include "f16.hpp"

#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>

using namespace f16;

struct Term {
    uint8_t u, v, w;     // coordinates / functionals in 1..15
    uint16_t slice_bit;  // unused
};

static Action A;
static Term TERMS[3375];
static int NTERM = 0;
// slice_of[a] for a=1..15: contribution of each term to the map B -> a*B,
// encoded only when the term is selected by a. We store nothing global beyond terms.

static int TRACE[16];  // Tr(x) for coordinate x, via pairing with identity? set later

static uint16_t RANK1[16][16];  // outer contribution of (v,w) to a slice, as 4x4 matrix bits
// We build slice residual as 16-bit matrices.

struct Search {
    int nneed;
    long long solutions = 0;
    long long nodes = 0;
    int store_limit;
    FILE* out;
    int chosen[16];
    // residual[a] for a=1..15, 16-bit matrix
    uint16_t residual[16];
    int selected[16];

    void apply(int ti, int sign_unused) {
        const Term& t = TERMS[ti];
        for (int a = 1; a < 16; a++) {
            // selected if functional u pairs with K[a]
            if (pair(A.UV[t.u], A.K[a])) {
                residual[a] ^= RANK1[t.v][t.w];
                selected[a]++;
            }
        }
        (void)sign_unused;
    }

    bool prune(int depth) {
        int remain = nneed - depth;
        for (int a = 1; a < 16; a++) {
            int rk = mrank(residual[a]);
            if (rk > remain) return false;
            // each nonzero slice needs at least 4 selecting terms in a full decomposition,
            // but partial residual rank is the safe prune.
            (void)rk;
        }
        return true;
    }

    void dfs(int start, int depth) {
        nodes++;
        if (depth == nneed) {
            for (int a = 1; a < 16; a++)
                if (residual[a] != 0) return;
            solutions++;
            if (out && solutions <= store_limit) {
                for (int i = 0; i < depth; i++) {
                    if (i) fputc(' ', out);
                    fprintf(out, "%d", chosen[i]);
                }
                fputc('\n', out);
            }
            return;
        }
        if (!prune(depth)) return;
        // Choose the nonzero residual slice of currently largest rank, then a set bit.
        int best_a = -1, best_r = -1;
        for (int a = 1; a < 16; a++) {
            int rk = mrank(residual[a]);
            if (rk > best_r) {
                best_r = rk;
                best_a = a;
            }
        }
        if (best_a < 0 || best_r == 0) return;
        // lowest set bit of that residual matrix
        int bit = __builtin_ctz(residual[best_a]);
        for (int i = start; i < NTERM; i++) {
            const Term& t = TERMS[i];
            if (!pair(A.UV[t.u], A.K[best_a])) continue;
            if (((RANK1[t.v][t.w] >> bit) & 1) == 0) continue;
            chosen[depth] = i;
            apply(i, 1);
            dfs(i + 1, depth + 1);
            apply(i, 1);
        }
    }
};

static void build_terms() {
    // RANK1[v][w] : matrix whose pairing reproduces functional v and output w.
    // We define the slice equation directly from the Brent restriction:
    // for inputs A,B in K, term contributes pair(U,A)*pair(V,B)*W.
    // Encode the map B |-> pair(V,B) * W as a 4x4 matrix on K-coordinates.
    for (int v = 1; v < 16; v++) {
        for (int w = 1; w < 16; w++) {
            uint16_t M = 0;
            for (int ib = 0; ib < 4; ib++) {
                if (!pair(A.UV[v], A.K[1 << ib])) continue;
                // output coordinate bits of K[w]
                for (int ic = 0; ic < 4; ic++) {
                    // K[w] coordinate ic: recover by solving; store matrix columns as images of basis B.
                }
            }
            // column ib is the coordinate vector of (pair(V, basis_ib) ? W : 0)
            for (int ib = 0; ib < 4; ib++) {
                if (!pair(A.UV[v], A.K[1 << ib])) continue;
                int wc = A.coord_K(A.K[w]);
                for (int ic = 0; ic < 4; ic++)
                    if ((wc >> ic) & 1) M |= (uint16_t)(1u << (4 * ic + ib));  // row ic, col ib
            }
            RANK1[v][w] = M;
        }
    }
    NTERM = 0;
    for (int u = 1; u < 16; u++)
        for (int v = 1; v < 16; v++)
            for (int w = 1; w < 16; w++) {
                TERMS[NTERM++] = Term{(uint8_t)u, (uint8_t)v, (uint8_t)w, 0};
            }
}

static void init_residual(uint16_t* residual) {
    for (int a = 1; a < 16; a++) {
        uint16_t M = 0;
        for (int ib = 0; ib < 4; ib++) {
            uint16_t prod = mmul(A.K[a], A.K[1 << ib]);
            int wc = A.coord_K(prod);
            if (wc < 0) {
                fprintf(stderr, "product left K\n");
                std::exit(1);
            }
            for (int ic = 0; ic < 4; ic++)
                if ((wc >> ic) & 1) M |= (uint16_t)(1u << (4 * ic + ib));
        }
        residual[a] = M;
    }
}

int main(int argc, char** argv) {
    int nneed = argc > 1 ? atoi(argv[1]) : 9;
    int store = argc > 2 ? atoi(argv[2]) : 0;
    const char* outpath = argc > 3 ? argv[3] : nullptr;
    build_terms();
    // sanity: identity multiplication slices have rank 4
    uint16_t tmp[16];
    init_residual(tmp);
    int minrk = 4, maxrk = 0;
    for (int a = 1; a < 16; a++) {
        int rk = mrank(tmp[a]);
        minrk = std::min(minrk, rk);
        maxrk = std::max(maxrk, rk);
    }
    fprintf(stderr, "slice ranks %d..%d terms %d\n", minrk, maxrk, NTERM);

    Search s;
    s.nneed = nneed;
    s.store_limit = store;
    s.out = nullptr;
    if (outpath && store > 0) s.out = fopen(outpath, "w");
    init_residual(s.residual);
    for (int a = 0; a < 16; a++) s.selected[a] = 0;
    s.dfs(0, 0);
    printf("nneed %d solutions %lld nodes %lld\n", nneed, s.solutions, s.nodes);
    if (s.out) fclose(s.out);
    return 0;
}
