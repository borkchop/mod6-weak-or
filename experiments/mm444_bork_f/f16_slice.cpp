// Enumerate F_16 multiplication decompositions by slicing on a field element
// whose selection set has minimum size.
#include "f16.hpp"

#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <unordered_set>
#include <vector>

using namespace f16;

struct Term { int u, v, w; uint64_t mask; };

static Term ALL[3375];
static int ID[16][16][16];
static int NALL = 0;
static uint64_t TARGET;
static int MUL[16][16];
static long long nodes = 0;
static std::unordered_set<uint64_t> seen;
static FILE* out;
static int NEED;
static long long solutions = 0;

static uint64_t hash_terms(const int* ids, int n) {
    int tmp[16];
    memcpy(tmp, ids, n * sizeof(int));
    for (int i = 0; i < n; i++)
        for (int j = i + 1; j < n; j++)
            if (tmp[j] < tmp[i]) std::swap(tmp[i], tmp[j]);
    uint64_t h = 1469598103934665603ULL;
    for (int i = 0; i < n; i++) {
        h ^= (uint64_t)(tmp[i] + 1) * 0x9e3779b97f4a7c15ULL;
        h *= 1099511628211ULL;
    }
    return h;
}

static int rank4(uint16_t rows[4]) {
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

static int slice_rank_x(uint64_t tensor, int x) {
    uint16_t rows[4] = {};
    for (int i = 0; i < 4; i++) if ((x >> i) & 1)
        for (int b = 0; b < 4; b++)
            for (int c = 0; c < 4; c++)
                if ((tensor >> (16 * i + 4 * b + c)) & 1) rows[b] ^= (uint16_t)(1u << c);
    return rank4(rows);
}

static bool prune(uint64_t residual, int left) {
    for (int x = 1; x < 16; x++)
        if (slice_rank_x(residual, x) > left) return true;
    return false;
}

static void emit(const int* ids, int n) {
    uint64_t h = hash_terms(ids, n);
    if (!seen.insert(h).second) return;
    solutions++;
    for (int i = 0; i < n; i++) {
        Term t = ALL[ids[i]];
        fprintf(out, "%d %d %d%s", t.u, t.v, t.w, i + 1 == n ? "" : " ");
    }
    fprintf(out, "\n");
}

static void dfs(const std::vector<int>& pool, int start, int left, uint64_t residual, int* ids, int filled) {
    nodes++;
    if (left == 0) {
        if (residual == 0) emit(ids, filled);
        return;
    }
    if (prune(residual, left)) return;
    int last = (int)pool.size() - left;
    for (int p = start; p <= last; p++) {
        ids[filled] = pool[p];
        dfs(pool, p + 1, left - 1, residual ^ ALL[pool[p]].mask, ids, filled + 1);
    }
}

static uint16_t outer(int v, int w) {
    uint16_t m = 0;
    for (int i = 0; i < 4; i++) if ((v >> i) & 1)
        for (int j = 0; j < 4; j++) if ((w >> j) & 1)
            m |= (uint16_t)(1u << (4 * i + j));
    return m;
}

static void decode_outer(uint16_t m, int& v, int& w) {
    for (int vv = 1; vv < 16; vv++)
        for (int ww = 1; ww < 16; ww++)
            if (outer(vv, ww) == m) { v = vv; w = ww; return; }
}

static void enum_rank1_sum4(uint16_t target, std::vector<std::vector<uint16_t>>& outsets) {
    std::vector<uint16_t> mats;
    for (int v = 1; v < 16; v++)
        for (int w = 1; w < 16; w++) {
            uint16_t m = outer(v, w);
            bool have = false;
            for (uint16_t x : mats) if (x == m) { have = true; break; }
            if (!have) mats.push_back(m);
        }
    int n = (int)mats.size();
    for (int a = 0; a < n; a++)
        for (int b = a + 1; b < n; b++)
            for (int c = b + 1; c < n; c++) {
                uint16_t need = target ^ mats[a] ^ mats[b] ^ mats[c];
                for (int d = c + 1; d < n; d++)
                    if (mats[d] == need) {
                        outsets.push_back({mats[a], mats[b], mats[c], mats[d]});
                        break;
                    }
            }
}

int main(int argc, char** argv) {
    NEED = argc > 1 ? atoi(argv[1]) : 9;
    const char* path = argc > 2 ? argv[2] : "data/f16_dec.txt";
    int only_x = argc > 3 ? atoi(argv[3]) : 0;
    Action A;
    auto coords = [&](uint16_t M) {
        for (int mask = 0; mask < 16; mask++)
            if (A.K[mask] == M) return mask;
        return -1;
    };
    for (int i = 0; i < 16; i++)
        for (int j = 0; j < 16; j++)
            MUL[i][j] = coords(mmul(A.K[i], A.K[j]));

    TARGET = 0;
    for (int i = 0; i < 4; i++)
        for (int j = 0; j < 4; j++) {
            int prod = MUL[1 << i][1 << j];
            for (int k = 0; k < 4; k++)
                if ((prod >> k) & 1) TARGET |= 1ULL << (16 * i + 4 * j + k);
        }

    memset(ID, -1, sizeof(ID));
    for (int u = 1; u < 16; u++)
        for (int v = 1; v < 16; v++)
            for (int w = 1; w < 16; w++) {
                uint64_t mask = 0;
                for (int i = 0; i < 4; i++) if ((u >> i) & 1)
                    for (int j = 0; j < 4; j++) if ((v >> j) & 1)
                        for (int k = 0; k < 4; k++) if ((w >> k) & 1)
                            mask |= 1ULL << (16 * i + 4 * j + k);
                ID[u][v][w] = NALL;
                ALL[NALL++] = {u, v, w, mask};
            }

    out = fopen(path, "w");
    for (int x = 1; x < 16; x++) {
        if (only_x && x != only_x) continue;
        uint16_t Mx = 0;
        for (int b = 0; b < 4; b++) {
            int prod = MUL[x][1 << b];
            for (int c = 0; c < 4; c++)
                if ((prod >> c) & 1) Mx |= (uint16_t)(1u << (4 * b + c));
        }
        std::vector<std::vector<uint16_t>> sets;
        enum_rank1_sum4(Mx, sets);
        std::vector<int> u_on;
        std::vector<int> pool;
        for (int u = 1; u < 16; u++)
            if (__builtin_parity((unsigned)(u & x))) u_on.push_back(u);
        for (int t = 0; t < NALL; t++)
            if (!__builtin_parity((unsigned)(ALL[t].u & x))) pool.push_back(t);
        fprintf(stderr, "x %d slice4 %zu pool %zu\n", x, sets.size(), pool.size());

        long long roots = 0;
        for (size_t si = 0; si < sets.size(); si++) {
            int vv[4], ww[4];
            for (int i = 0; i < 4; i++) decode_outer(sets[si][i], vv[i], ww[i]);
            int idx[4] = {0, 0, 0, 0};
            while (true) {
                int ids[16];
                uint64_t residual = TARGET;
                bool distinct = true;
                for (int i = 0; i < 4; i++) {
                    int id = ID[u_on[idx[i]]][vv[i]][ww[i]];
                    for (int j = 0; j < i; j++) if (ids[j] == id) distinct = false;
                    ids[i] = id;
                    residual ^= ALL[id].mask;
                }
                if (distinct) {
                    roots++;
                    dfs(pool, 0, NEED - 4, residual, ids, 4);
                }
                int k = 3;
                while (k >= 0) {
                    if (++idx[k] < (int)u_on.size()) break;
                    idx[k] = 0;
                    k--;
                }
                if (k < 0) break;
            }
            if ((si & 63) == 0)
                fprintf(stderr, "x %d set %zu roots %lld nodes %lld sols %lld\n",
                        x, si, roots, nodes, solutions);
        }
        fprintf(stderr, "x %d done roots %lld nodes %lld sols %lld\n", x, roots, nodes, solutions);
    }
    fclose(out);
    printf("need %d nodes %lld unique_solutions %lld\n", NEED, nodes, solutions);
    return 0;
}
