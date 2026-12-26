// Exact enumeration of F_16 multiplication decompositions by recursive
// tight-slice filling. A slice is tight when the number of remaining selected
// terms equals the residual slice rank; those terms are then fixed by a
// rank-1 decomposition of the slice matrix.
#include "f16.hpp"

#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <unordered_map>
#include <unordered_set>
#include <vector>

using namespace f16;

static int MUL[16][16];
static uint64_t MASK[16][16][16];
static uint64_t TARGET;
static int NEED;
static int SHARD = 0, SHARDS = 1;
static long long nodes = 0, solutions = 0, multisets = 0, fallbacks = 0;
static FILE* out;
static std::unordered_set<uint64_t> seen;
static std::vector<std::pair<int, int>> RW;     // rank-1 factors
static std::vector<uint16_t> RMAT;              // parallel rank-1 matrices
static std::unordered_map<uint16_t, int> RINDEX;

struct Used { int u, v, w; };

static int rank_rows(uint16_t rows[4]) {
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

static uint16_t slice_matrix(uint64_t tensor, int x) {
    uint16_t rows[4] = {};
    for (int i = 0; i < 4; i++) if ((x >> i) & 1)
        for (int b = 0; b < 4; b++)
            for (int c = 0; c < 4; c++)
                if ((tensor >> (16 * i + 4 * b + c)) & 1) rows[b] ^= (uint16_t)(1u << c);
    // pack rows into 16-bit matrix, row b, col c
    uint16_t m = 0;
    for (int b = 0; b < 4; b++) m |= (uint16_t)(rows[b] << (4 * b));
    return m;
}

static int mat_rank(uint16_t m) {
    uint16_t rows[4];
    for (int i = 0; i < 4; i++) rows[i] = (m >> (4 * i)) & 0xF;
    return rank_rows(rows);
}

static uint16_t outer(int v, int w) {
    uint16_t m = 0;
    for (int i = 0; i < 4; i++) if ((v >> i) & 1)
        for (int j = 0; j < 4; j++) if ((w >> j) & 1)
            m |= (uint16_t)(1u << (4 * i + j));
    return m;
}

static uint64_t hash_used(const std::vector<Used>& terms) {
    std::vector<int> ids;
    ids.reserve(terms.size());
    for (auto t : terms) ids.push_back(((t.u * 16) + t.v) * 16 + t.w);
    std::sort(ids.begin(), ids.end());
    uint64_t h = 1469598103934665603ULL;
    for (int id : ids) {
        h ^= (uint64_t)(id + 1) * 0x9e3779b97f4a7c15ULL;
        h *= 1099511628211ULL;
    }
    return h;
}

static void emit(const std::vector<Used>& terms) {
    uint64_t h = hash_used(terms);
    if (!seen.insert(h).second) return;
    solutions++;
    std::vector<Used> tmp = terms;
    std::sort(tmp.begin(), tmp.end(), [](Used a, Used b) {
        if (a.u != b.u) return a.u < b.u;
        if (a.v != b.v) return a.v < b.v;
        return a.w < b.w;
    });
    for (size_t i = 0; i < tmp.size(); i++)
        fprintf(out, "%d %d %d%s", tmp[i].u, tmp[i].v, tmp[i].w, i + 1 == tmp.size() ? "" : " ");
    fprintf(out, "\n");
}

static bool already(const std::vector<Used>& have, int u, int v, int w) {
    for (auto t : have) if (t.u == u && t.v == v && t.w == w) return true;
    return false;
}

// Enumerate unordered decompositions of matrix m into exactly k distinct rank-1 matrices.
static void decompositions(uint16_t m, int k, std::vector<std::vector<int>>& outd) {
    outd.clear();
    int n = (int)RMAT.size();
    if (k == 0) {
        if (m == 0) outd.push_back({});
        return;
    }
    if (mat_rank(m) > k) return;
    if (k == 1) {
        auto it = RINDEX.find(m);
        if (it != RINDEX.end()) outd.push_back({it->second});
        return;
    }
    if (k == 2) {
        for (int a = 0; a < n; a++) {
            uint16_t need = m ^ RMAT[a];
            auto it = RINDEX.find(need);
            if (it != RINDEX.end() && it->second > a) outd.push_back({a, it->second});
        }
        return;
    }
    if (k == 3) {
        for (int a = 0; a < n; a++)
            for (int b = a + 1; b < n; b++) {
                uint16_t need = m ^ RMAT[a] ^ RMAT[b];
                auto it = RINDEX.find(need);
                if (it != RINDEX.end() && it->second > b) outd.push_back({a, b, it->second});
            }
        return;
    }
    if (k == 4) {
        for (int a = 0; a < n; a++)
            for (int b = a + 1; b < n; b++)
                for (int c = b + 1; c < n; c++) {
                    uint16_t need = m ^ RMAT[a] ^ RMAT[b] ^ RMAT[c];
                    auto it = RINDEX.find(need);
                    if (it != RINDEX.end() && it->second > c) outd.push_back({a, b, c, it->second});
                }
        return;
    }
    // k >= 5: meet in the middle, 2 + (k-2) for k=5, 3+3 for k=6, else bounded DFS
    if (k == 5 || k == 6) {
        int left = k / 2;
        int right = k - left;
        std::unordered_map<uint16_t, std::vector<std::vector<int>>> side;
        std::vector<int> cur;
        std::vector<std::vector<int>> lefts;
        // generate combinations of size `left`
        std::vector<int> idx(left);
        for (int i = 0; i < left; i++) idx[i] = i;
        while (true) {
            uint16_t x = 0;
            std::vector<int> comb;
            for (int i = 0; i < left; i++) { x ^= RMAT[idx[i]]; comb.push_back(idx[i]); }
            side[x].push_back(comb);
            int p = left - 1;
            while (p >= 0) {
                if (idx[p] != n - left + p) break;
                p--;
            }
            if (p < 0) break;
            idx[p]++;
            for (int q = p + 1; q < left; q++) idx[q] = idx[q - 1] + 1;
        }
        // right combinations
        for (int i = 0; i < right; i++) idx[i] = i;
        // idx sized right; reuse carefully
        std::vector<int> ridx(right);
        for (int i = 0; i < right; i++) ridx[i] = i;
        while (true) {
            uint16_t x = 0;
            for (int i = 0; i < right; i++) x ^= RMAT[ridx[i]];
            uint16_t need = m ^ x;
            auto it = side.find(need);
            if (it != side.end()) {
                for (const auto& L : it->second) {
                    // disjoint and canonical order: max(L) < min(R) to avoid double count
                    if (L.back() < ridx[0]) {
                        std::vector<int> comb = L;
                        for (int i = 0; i < right; i++) comb.push_back(ridx[i]);
                        outd.push_back(comb);
                    }
                }
            }
            int p = right - 1;
            while (p >= 0) {
                if (ridx[p] != n - right + p) break;
                p--;
            }
            if (p < 0) break;
            ridx[p]++;
            for (int q = p + 1; q < right; q++) ridx[q] = ridx[q - 1] + 1;
        }
        return;
    }
    fprintf(stderr, "decomposition size %d unsupported\n", k);
}

static void solve(uint64_t residual, std::vector<int> rem, std::vector<Used>& have);

static void fallback(uint64_t residual, std::vector<int> rem, std::vector<Used>& have) {
    fallbacks++;
    if (rem.empty()) {
        if (residual == 0) emit(have);
        return;
    }
    int u = rem.back();
    rem.pop_back();
    for (int v = 1; v < 16; v++)
        for (int w = 1; w < 16; w++) {
            if (already(have, u, v, w)) continue;
            have.push_back({u, v, w});
            solve(residual ^ MASK[u][v][w], rem, have);
            have.pop_back();
        }
}

static void solve(uint64_t residual, std::vector<int> rem, std::vector<Used>& have) {
    nodes++;
    if (rem.empty()) {
        if (residual == 0) emit(have);
        return;
    }
    int tight_th = 0, tight_s = 99;
    for (int th = 1; th < 16; th++) {
        int s = 0;
        for (int u : rem) s += __builtin_parity((unsigned)(u & th));
        uint16_t sm = slice_matrix(residual, th);
        int r = mat_rank(sm);
        if (s < r) return;
        if (s == r && s > 0 && s < tight_s) {
            tight_s = s;
            tight_th = th;
        }
    }
    if (!tight_th) {
        fallback(residual, rem, have);
        return;
    }
    // split selected / unselected
    std::vector<int> sel, rest;
    for (int u : rem) {
        if (__builtin_parity((unsigned)(u & tight_th))) sel.push_back(u);
        else rest.push_back(u);
    }
    uint16_t sm = slice_matrix(residual, tight_th);
    std::vector<std::vector<int>> decs;
    decompositions(sm, (int)sel.size(), decs);
    std::sort(sel.begin(), sel.end());
    for (const auto& dec : decs) {
        std::vector<int> perm = dec;
        std::sort(perm.begin(), perm.end());
        do {
            std::vector<Used> add;
            uint64_t next = residual;
            bool bad = false;
            for (size_t i = 0; i < sel.size(); i++) {
                int v = RW[perm[i]].first, w = RW[perm[i]].second;
                if (already(have, sel[i], v, w)) { bad = true; break; }
                for (auto t : add) if (t.u == sel[i] && t.v == v && t.w == w) bad = true;
                if (bad) break;
                add.push_back({sel[i], v, w});
                next ^= MASK[sel[i]][v][w];
            }
            if (bad) continue;
            for (auto t : add) have.push_back(t);
            solve(next, rest, have);
            for (size_t i = 0; i < add.size(); i++) have.pop_back();
        } while (std::next_permutation(perm.begin(), perm.end()));
    }
}

static int slice_size(const int* us, int n, int th) {
    int s = 0;
    for (int i = 0; i < n; i++) s += __builtin_parity((unsigned)(us[i] & th));
    return s;
}

static void rec_multiset(int* us, int pos, int start, int cap) {
    if (cap >= 0 && multisets >= cap) return;
    if (pos == NEED) {
        for (int th = 1; th < 16; th++)
            if (slice_size(us, NEED, th) < 4) return;
        multisets++;
        if (((multisets - 1) % SHARDS) != SHARD) return;
        std::vector<int> rem(us, us + NEED);
        std::vector<Used> have;
        long long before = solutions;
        solve(TARGET, rem, have);
        if ((multisets & 31) == 0 || solutions > before)
            fprintf(stderr, "multisets %lld sols %lld nodes %lld fallbacks %lld\n",
                    multisets, solutions, nodes, fallbacks);
        return;
    }
    for (int u = start; u < 16; u++) {
        us[pos] = u;
        rec_multiset(us, pos + 1, u, cap);
        if (cap >= 0 && multisets >= cap) return;
    }
}

int main(int argc, char** argv) {
    NEED = argc > 1 ? atoi(argv[1]) : 9;
    const char* path = argc > 2 ? argv[2] : "data/f16_dec.txt";
    int cap = argc > 3 ? atoi(argv[3]) : -1;
    SHARD = argc > 4 ? atoi(argv[4]) : 0;
    SHARDS = argc > 5 ? atoi(argv[5]) : 1;
    if (SHARDS < 1) SHARDS = 1;
    if (SHARD < 0 || SHARD >= SHARDS) return 2;
    Action A;
    auto coords = [&](uint16_t M) {
        for (int mask = 0; mask < 16; mask++) if (A.K[mask] == M) return mask;
        return -1;
    };
    for (int i = 0; i < 16; i++)
        for (int j = 0; j < 16; j++) MUL[i][j] = coords(mmul(A.K[i], A.K[j]));
    TARGET = 0;
    for (int i = 0; i < 4; i++)
        for (int j = 0; j < 4; j++) {
            int prod = MUL[1 << i][1 << j];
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
                MASK[u][v][w] = mask;
            }
    for (int v = 1; v < 16; v++)
        for (int w = 1; w < 16; w++) {
            uint16_t m = outer(v, w);
            if (!RINDEX.count(m)) {
                RINDEX[m] = (int)RMAT.size();
                RMAT.push_back(m);
                RW.push_back({v, w});
            }
        }
    out = fopen(path, "w");
    int us[16];
    rec_multiset(us, 0, 1, cap);
    fclose(out);
    printf("need %d multisets %lld nodes %lld fallbacks %lld unique %lld\n",
           NEED, multisets, nodes, fallbacks, solutions);
    return 0;
}
