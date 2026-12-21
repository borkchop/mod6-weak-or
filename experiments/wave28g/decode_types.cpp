// Print human-readable invariants of each S_v type for d<=4.
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <functional>
#include <iostream>
#include <unordered_map>
#include <vector>
using namespace std;

static int V, D, N;
static int EU[64], EV[64];

static void build_edges(int v) {
    V = v; N = v * (v - 1) / 2;
    int e = 0;
    for (int i = 0; i < v; ++i)
        for (int j = i + 1; j < v; ++j) { EU[e] = i; EV[e] = j; ++e; }
}

static uint64_t canon_key(const int* es, int k) {
    int nv = 0, used[16]; memset(used, -1, sizeof(used));
    for (int i = 0; i < k; ++i) {
        int a = EU[es[i]], b = EV[es[i]];
        if (used[a] < 0) used[a] = nv++;
        if (used[b] < 0) used[b] = nv++;
    }
    int perm[8]; for (int i = 0; i < nv; ++i) perm[i] = i;
    uint64_t best = ~0ULL;
    do {
        int mapped[8];
        for (int i = 0; i < k; ++i) {
            int a = perm[used[EU[es[i]]]], b = perm[used[EV[es[i]]]];
            if (a > b) swap(a, b);
            mapped[i] = a * 16 + b;
        }
        sort(mapped, mapped + k);
        uint64_t key = (uint64_t)nv << 56 | (uint64_t)k << 48;
        for (int i = 0; i < k; ++i) key |= (uint64_t)mapped[i] << (8 * i);
        if (key < best) best = key;
    } while (next_permutation(perm, perm + nv));
    return best;
}

int main(int argc, char** argv) {
    int v = argc > 1 ? atoi(argv[1]) : 8;
    D = argc > 2 ? atoi(argv[2]) : 4;
    build_edges(v);
    unordered_map<uint64_t, int> seen;
    vector<int> comb;
    int id = 0;
    function<void(int, int)> rec = [&](int start, int left) {
        if (left == 0) {
            int k = (int)comb.size();
            uint64_t key = canon_key(comb.data(), k);
            if (seen.count(key)) return;
            seen[key] = id;
            int nv = key >> 56;
            int deg[8] = {};
            int adj[8][8] = {};
            for (int i = 0; i < k; ++i) {
                int m = (key >> (8 * i)) & 255;
                int a = m / 16, b = m % 16;
                adj[a][b] = adj[b][a] = 1;
                deg[a]++; deg[b]++;
            }
            int tri = 0, cyc4 = 0;
            for (int a = 0; a < nv; ++a)
                for (int b = a + 1; b < nv; ++b)
                    for (int c = b + 1; c < nv; ++c)
                        if (adj[a][b] && adj[a][c] && adj[b][c]) ++tri;
            // components
            int parent[8]; for (int i = 0; i < nv; ++i) parent[i] = i;
            function<int(int)> find = [&](int x) { return parent[x] == x ? x : parent[x] = find(parent[x]); };
            for (int a = 0; a < nv; ++a) for (int b = a + 1; b < nv; ++b) if (adj[a][b]) parent[find(a)] = find(b);
            int comps = 0; for (int i = 0; i < nv; ++i) if (find(i) == i) ++comps;
            vector<int> ds(deg, deg + nv); sort(ds.begin(), ds.end(), greater<int>());
            printf("id=%d size=%d verts=%d comps=%d tri=%d deg=", id, k, nv, comps, tri);
            for (int x : ds) printf("%d", x);
            printf(" edges=");
            for (int i = 0; i < k; ++i) {
                int m = (key >> (8 * i)) & 255;
                printf("%s%d-%d", i ? "," : "", m / 16, m % 16);
            }
            printf("\n");
            ++id;
            return;
        }
        for (int i = start; i <= N - left; ++i) { comb.push_back(i); rec(i + 1, left - 1); comb.pop_back(); }
    };
    for (int k = 1; k <= D; ++k) rec(0, k);
}
