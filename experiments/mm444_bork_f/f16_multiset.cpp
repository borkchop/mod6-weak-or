// Enumerate F_16 multiplication decompositions.
// Every feasible U-multiset has a slice of size exactly 4. Those four terms
// are filled from the rank-1 decompositions of that slice; the rest are
// searched with slice-rank pruning.
#include "f16.hpp"

#include <algorithm>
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
static uint64_t TARGET;
static int MUL[16][16];
static long long nodes = 0, solutions = 0, multisets_tried = 0, multisets_hit = 0;
static FILE* out;
static int NEED;
static int MULTISET_CAP = -1;
static std::unordered_set<uint64_t> seen;
static std::vector<std::vector<std::pair<int,int>>> SLICE4[16];  // decomps of M_x as (v,w) pairs

static int rank4(uint16_t rows[4]) {
    int r = 0;
    for (int col = 0; col < 4; col++) {
        int piv = -1;
        for (int i = r; i < 4; i++) if ((rows[i] >> col) & 1) { piv = i; break; }
        if (piv < 0) continue;
        std::swap(rows[r], rows[piv]);
        for (int i = 0; i < 4; i++)
            if (i != r && ((rows[i] >> col) & 1)) rows[i] ^= rows[r];
        r++;
    }
    return r;
}

static uint16_t outer(int v, int w) {
    uint16_t m = 0;
    for (int i = 0; i < 4; i++) if ((v >> i) & 1)
        for (int j = 0; j < 4; j++) if ((w >> j) & 1)
            m |= (uint16_t)(1u << (4 * i + j));
    return m;
}

static int slice_rank_x(uint64_t tensor, int x) {
    uint16_t rows[4] = {};
    for (int i = 0; i < 4; i++) if ((x >> i) & 1)
        for (int b = 0; b < 4; b++)
            for (int c = 0; c < 4; c++)
                if ((tensor >> (16 * i + 4 * b + c)) & 1) rows[b] ^= (uint16_t)(1u << c);
    return rank4(rows);
}

static int max_slice(uint64_t residual) {
    int m = 0;
    for (int x = 1; x < 16; x++) {
        int r = slice_rank_x(residual, x);
        if (r > m) m = r;
    }
    return m;
}

static uint64_t hash_ids(const int* ids, int n) {
    int tmp[16];
    memcpy(tmp, ids, n * sizeof(int));
    std::sort(tmp, tmp + n);
    uint64_t h = 1469598103934665603ULL;
    for (int i = 0; i < n; i++) {
        h ^= (uint64_t)(tmp[i] + 1) * 0x9e3779b97f4a7c15ULL;
        h *= 1099511628211ULL;
    }
    return h;
}

static void emit(const int* ids, int n) {
    uint64_t h = hash_ids(ids, n);
    if (!seen.insert(h).second) return;
    solutions++;
    int tmp[16];
    memcpy(tmp, ids, n * sizeof(int));
    std::sort(tmp, tmp + n);
    for (int i = 0; i < n; i++) {
        Term t = ALL[tmp[i]];
        fprintf(out, "%d %d %d%s", t.u, t.v, t.w, i + 1 == n ? "" : " ");
    }
    fprintf(out, "\n");
}

static void dfs_rest(const int* us, int pos, uint64_t residual, int* ids) {
    nodes++;
    int left = NEED - pos;
    if (left == 0) {
        if (residual == 0) emit(ids, NEED);
        return;
    }
    if (max_slice(residual) > left) return;
    int u = us[pos];
    for (int v = 1; v < 16; v++)
        for (int w = 1; w < 16; w++) {
            int id = ID[u][v][w];
            bool dup = false;
            for (int i = 0; i < pos; i++) if (ids[i] == id) { dup = true; break; }
            if (dup) continue;
            ids[pos] = id;
            dfs_rest(us, pos + 1, residual ^ ALL[id].mask, ids);
        }
}

static int slice_size(const int* us, int n, int th) {
    int s = 0;
    for (int i = 0; i < n; i++) s += __builtin_parity((unsigned)(us[i] & th));
    return s;
}

static void solve_multiset(int* us) {
    // canonical: smallest theta with slice size 4, and U sequence sorted
    // with the four selected terms first, each side sorted.
    int theta = 0;
    for (int th = 1; th < 16; th++)
        if (slice_size(us, NEED, th) == 4) { theta = th; break; }
    if (!theta) return;
    int sel[16], rest[16], ns = 0, nr = 0;
    for (int i = 0; i < NEED; i++) {
        if (__builtin_parity((unsigned)(us[i] & theta))) sel[ns++] = us[i];
        else rest[nr++] = us[i];
    }
    std::sort(sel, sel + ns);
    std::sort(rest, rest + nr);
    int ordered[16];
    for (int i = 0; i < ns; i++) ordered[i] = sel[i];
    for (int i = 0; i < nr; i++) ordered[ns + i] = rest[i];

    long long before = solutions;
    for (const auto& dec : SLICE4[theta]) {
        // assign the 4 slice pairs to the 4 selected terms, permutations
        int perm[4] = {0, 1, 2, 3};
        do {
            int ids[16];
            uint64_t residual = TARGET;
            bool dup = false;
            for (int i = 0; i < 4; i++) {
                int v = dec[perm[i]].first, w = dec[perm[i]].second;
                int id = ID[ordered[i]][v][w];
                for (int j = 0; j < i; j++) if (ids[j] == id) dup = true;
                ids[i] = id;
                residual ^= ALL[id].mask;
            }
            if (dup) continue;
            if (max_slice(residual) > NEED - 4) continue;
            dfs_rest(ordered, 4, residual, ids);
        } while (std::next_permutation(perm, perm + 4));
    }
    if (solutions > before) multisets_hit++;
}

static void rec_multiset(int* us, int pos, int start) {
    if (pos == NEED) {
        for (int th = 1; th < 16; th++)
            if (slice_size(us, NEED, th) < 4) return;
        multisets_tried++;
        solve_multiset(us);
        if ((multisets_tried & 15) == 0 || multisets_tried <= 3)
            fprintf(stderr, "multisets %lld hit %lld nodes %lld sols %lld\n",
                    multisets_tried, multisets_hit, nodes, solutions);
        return;
    }
    for (int u = start; u < 16; u++) {
        if (MULTISET_CAP >= 0 && multisets_tried >= MULTISET_CAP) return;
        us[pos] = u;
        rec_multiset(us, pos + 1, u);
    }
}

static void build_slice4() {
    std::vector<std::pair<int,int>> rw;
    std::vector<uint16_t> mats;
    for (int v = 1; v < 16; v++)
        for (int w = 1; w < 16; w++) {
            uint16_t m = outer(v, w);
            bool have = false;
            for (auto z : mats) if (z == m) { have = true; break; }
            if (!have) { mats.push_back(m); rw.push_back({v, w}); }
        }
    // mats and rw are parallel only if outer is unique. It is: rank-1 matrix determines factors up to...
    // over GF(2), outer(v,w) determines v and w uniquely for nonzero. Good.
    int n = (int)mats.size();
    for (int x = 1; x < 16; x++) {
        uint16_t Mx = 0;
        for (int b = 0; b < 4; b++) {
            int prod = MUL[x][1 << b];
            for (int c = 0; c < 4; c++)
                if ((prod >> c) & 1) Mx |= (uint16_t)(1u << (4 * b + c));
        }
        for (int a = 0; a < n; a++)
            for (int b = a + 1; b < n; b++)
                for (int c = b + 1; c < n; c++) {
                    uint16_t need = Mx ^ mats[a] ^ mats[b] ^ mats[c];
                    for (int d = c + 1; d < n; d++)
                        if (mats[d] == need) {
                            SLICE4[x].push_back({rw[a], rw[b], rw[c], rw[d]});
                            break;
                        }
                }
        fprintf(stderr, "slice4 x=%d count %zu\n", x, SLICE4[x].size());
    }
}

int main(int argc, char** argv) {
    NEED = argc > 1 ? atoi(argv[1]) : 9;
    const char* path = argc > 2 ? argv[2] : "data/f16_dec.txt";
    if (argc > 3) MULTISET_CAP = atoi(argv[3]);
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
    int nall = 0;
    for (int u = 1; u < 16; u++)
        for (int v = 1; v < 16; v++)
            for (int w = 1; w < 16; w++) {
                uint64_t mask = 0;
                for (int i = 0; i < 4; i++) if ((u >> i) & 1)
                    for (int j = 0; j < 4; j++) if ((v >> j) & 1)
                        for (int k = 0; k < 4; k++) if ((w >> k) & 1)
                            mask |= 1ULL << (16 * i + 4 * j + k);
                ID[u][v][w] = nall;
                ALL[nall++] = {u, v, w, mask};
            }
    build_slice4();
    out = fopen(path, "w");
    int us[16];
    rec_multiset(us, 0, 1);
    fclose(out);
    printf("need %d multisets %lld hit %lld nodes %lld unique %lld\n",
           NEED, multisets_tried, multisets_hit, nodes, solutions);
    return 0;
}
