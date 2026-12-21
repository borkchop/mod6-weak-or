// Verify O(v^4) subgraph-type counts against exhaustive enumeration.
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <functional>
#include <iostream>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;

static int V, N, D = 4, NT = 19;
static int EU[64], EV[64], EID[16][16];

static void build_edges(int v) {
    V = v; N = v * (v - 1) / 2;
    int e = 0; memset(EID, -1, sizeof(EID));
    for (int i = 0; i < v; ++i)
        for (int j = i + 1; j < v; ++j) {
            EU[e] = i; EV[e] = j; EID[i][j] = EID[j][i] = e; ++e;
        }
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

static unordered_map<uint64_t, int> KEY2ID, SMALL;
static uint64_t cmask(const int* es, int k) {
    uint64_t m = 0; for (int i = 0; i < k; ++i) m |= 1ULL << es[i]; return m;
}
static void enum_types() {
    KEY2ID.clear(); SMALL.clear();
    vector<int> comb;
    function<void(int, int)> rec = [&](int start, int left) {
        if (!left) {
            int k = (int)comb.size();
            uint64_t key = canon_key(comb.data(), k);
            if (!KEY2ID.count(key)) KEY2ID[key] = (int)KEY2ID.size();
            SMALL[cmask(comb.data(), k)] = KEY2ID[key];
            return;
        }
        for (int i = start; i <= N - left; ++i) { comb.push_back(i); rec(i + 1, left - 1); comb.pop_back(); }
    };
    for (int k = 1; k <= 4; ++k) rec(0, k);
    NT = (int)KEY2ID.size();
}

static void count_enum(uint64_t mask, int* cnt) {
    memset(cnt, 0, NT * sizeof(int));
    int edges[64], m = 0;
    for (int e = 0; e < N; ++e) if (mask >> e & 1) edges[m++] = e;
    int sel[8];
    function<void(int, int, int)> rec = [&](int start, int left, int k) {
        if (!left) { cnt[SMALL[cmask(sel, k)]]++; return; }
        for (int i = start; i <= m - left; ++i) { sel[k - left] = edges[i]; rec(i + 1, left - 1, k); }
    };
    for (int k = 1; k <= 4; ++k) if (m >= k) rec(0, k, k);
}

static int C2(int x) { return x < 2 ? 0 : x * (x - 1) / 2; }
static int C3(int x) { return x < 3 ? 0 : x * (x - 1) * (x - 2) / 6; }
static int C4(int x) { return x < 4 ? 0 : x * (x - 1) * (x - 2) * (x - 3) / 24; }

static void count_fast(uint64_t mask, int* cnt) {
    memset(cnt, 0, 19 * sizeof(int));
    int adj[16][16] = {};
    int deg[16] = {};
    int edges_u[64], edges_v[64], m = 0;
    for (int e = 0; e < N; ++e) if (mask >> e & 1) {
        int u = EU[e], v = EV[e];
        adj[u][v] = adj[v][u] = 1;
        deg[u]++; deg[v]++;
        edges_u[m] = u; edges_v[m] = v; ++m;
    }
    auto has = [&](int a, int b) { return a != b && adj[a][b]; };

    cnt[0] = m;
    for (int i = 0; i < V; ++i) {
        cnt[1] += C2(deg[i]);
        cnt[3] += C3(deg[i]);
        cnt[8] += C4(deg[i]);
    }
    cnt[2] = C2(m) - cnt[1];

    // triangles and paws
    for (int a = 0; a < V; ++a)
        for (int b = a + 1; b < V; ++b) if (adj[a][b])
            for (int c = b + 1; c < V; ++c) if (adj[a][c] && adj[b][c]) {
                cnt[4]++;
                for (int y = 0; y < V; ++y) if (y != a && y != b && y != c) {
                    if (adj[a][y]) cnt[9]++;
                    if (adj[b][y]) cnt[9]++;
                    if (adj[c][y]) cnt[9]++;
                }
            }

    // P4: 3-edge paths
    long long p4 = 0;
    for (int b = 0; b < V; ++b)
        for (int c = 0; c < V; ++c) if (adj[b][c])
            for (int a = 0; a < V; ++a) if (adj[b][a] && a != c)
                for (int d = 0; d < V; ++d) if (adj[c][d] && d != b && d != a && d != c && a != b)
                    p4++;
    cnt[5] = (int)(p4 / 2);

    // P3 + K2
    for (int v = 0; v < V; ++v)
        for (int u = 0; u < V; ++u) if (adj[v][u])
            for (int w = u + 1; w < V; ++w) if (adj[v][w]) {
                int touch = deg[u] + deg[v] + deg[w] - adj[u][v] - adj[u][w] - adj[v][w];
                cnt[6] += m - touch;
            }

    // 3K2 and 4K2 via remaining edges after removing endpoints
    auto matching_counts_after = [&](int banmask_verts, int& k2, int& k3, int& k4) {
        int eu[64], ev[64], mm = 0;
        for (int i = 0; i < m; ++i) {
            int u = edges_u[i], v = edges_v[i];
            if (((banmask_verts >> u) & 1) || ((banmask_verts >> v) & 1)) continue;
            eu[mm] = u; ev[mm] = v; ++mm;
        }
        k2 = mm;
        long long two = 0, three = 0, four = 0;
        for (int i = 0; i < mm; ++i)
            for (int j = i + 1; j < mm; ++j) {
                if (eu[i] == eu[j] || eu[i] == ev[j] || ev[i] == eu[j] || ev[i] == ev[j]) continue;
                two++;
                for (int k = j + 1; k < mm; ++k) {
                    if (eu[i] == eu[k] || eu[i] == ev[k] || ev[i] == eu[k] || ev[i] == ev[k]) continue;
                    if (eu[j] == eu[k] || eu[j] == ev[k] || ev[j] == eu[k] || ev[j] == ev[k]) continue;
                    three++;
                    for (int t = k + 1; t < mm; ++t) {
                        if (eu[i] == eu[t] || eu[i] == ev[t] || ev[i] == eu[t] || ev[i] == ev[t]) continue;
                        if (eu[j] == eu[t] || eu[j] == ev[t] || ev[j] == eu[t] || ev[j] == ev[t]) continue;
                        if (eu[k] == eu[t] || eu[k] == ev[t] || ev[k] == eu[t] || ev[k] == ev[t]) continue;
                        four++;
                    }
                }
            }
        k3 = (int)two; // actually 2-matchings
        (void)k3;
        // return via k2 unused; we'll compute globally instead
        (void)three; (void)four;
    };
    (void)matching_counts_after;

    long long m3 = 0, m4 = 0;
    for (int i = 0; i < m; ++i)
        for (int j = i + 1; j < m; ++j) {
            if (edges_u[i] == edges_u[j] || edges_u[i] == edges_v[j] ||
                edges_v[i] == edges_u[j] || edges_v[i] == edges_v[j]) continue;
            for (int k = j + 1; k < m; ++k) {
                if (edges_u[i] == edges_u[k] || edges_u[i] == edges_v[k] ||
                    edges_v[i] == edges_u[k] || edges_v[i] == edges_v[k]) continue;
                if (edges_u[j] == edges_u[k] || edges_u[j] == edges_v[k] ||
                    edges_v[j] == edges_u[k] || edges_v[j] == edges_v[k]) continue;
                m3++;
                for (int t = k + 1; t < m; ++t) {
                    if (edges_u[i] == edges_u[t] || edges_u[i] == edges_v[t] ||
                        edges_v[i] == edges_u[t] || edges_v[i] == edges_v[t]) continue;
                    if (edges_u[j] == edges_u[t] || edges_u[j] == edges_v[t] ||
                        edges_v[j] == edges_u[t] || edges_v[j] == edges_v[t]) continue;
                    if (edges_u[k] == edges_u[t] || edges_u[k] == edges_v[t] ||
                        edges_v[k] == edges_u[t] || edges_v[k] == edges_v[t]) continue;
                    m4++;
                }
            }
        }
    cnt[7] = (int)m3;
    cnt[18] = (int)m4;

    // K3 + K2
    for (int a = 0; a < V; ++a)
        for (int b = a + 1; b < V; ++b) if (adj[a][b])
            for (int c = b + 1; c < V; ++c) if (adj[a][c] && adj[b][c]) {
                int touch = deg[a] + deg[b] + deg[c] - 3; // 3 triangle edges, degrees count them
                // deg sum counts each internal edge twice, so internal edges = 3, touch_edges = deg[a]+deg[b]+deg[c] - 3
                cnt[12] += m - touch;
            }

    // C4: each C4 counted twice by opposite pairs? use vertex quadruples
    for (int a = 0; a < V; ++a)
        for (int b = a + 1; b < V; ++b)
            for (int c = b + 1; c < V; ++c)
                for (int d = c + 1; d < V; ++d) {
                    int ecount = adj[a][b] + adj[a][c] + adj[a][d] + adj[b][c] + adj[b][d] + adj[c][d];
                    // C4 subgraph: a 4-cycle using these 4 vertices, i.e. a 2-regular spanning subgraph
                    // number of C4s on 4 labeled verts: 3 possible pairings, each needs 4 edges
                    int verts[4] = {a, b, c, d};
                    // three perfect matchings of the complement? cycle types:
                    // cycle a-b-c-d-a, a-b-d-c-a, a-c-b-d-a
                    int cyc[3][4][2] = {
                        {{a, b}, {b, c}, {c, d}, {d, a}},
                        {{a, b}, {b, d}, {d, c}, {c, a}},
                        {{a, c}, {c, b}, {b, d}, {d, a}},
                    };
                    for (int t = 0; t < 3; ++t) {
                        int ok = 1;
                        for (int e = 0; e < 4; ++e) if (!adj[cyc[t][e][0]][cyc[t][e][1]]) ok = 0;
                        cnt[13] += ok;
                    }
                    (void)ecount; (void)verts;
                }

    // K1,3 + K2 (type 11)
    for (int v = 0; v < V; ++v)
        for (int x = 0; x < V; ++x) if (adj[v][x])
            for (int y = x + 1; y < V; ++y) if (adj[v][y])
                for (int z = y + 1; z < V; ++z) if (adj[v][z]) {
                    int touch = deg[v] + deg[x] + deg[y] + deg[z]
                        - adj[v][x] - adj[v][y] - adj[v][z] - adj[x][y] - adj[x][z] - adj[y][z];
                    cnt[11] += m - touch;
                }

    // P4 + K2 (type 15): each such subgraph has exactly one P4
    // Count P4s then add disjoint edges. Need unique P4 per subgraph: yes one component is P4.
    // Enumerate P4 as undirected.
    for (int b = 0; b < V; ++b)
        for (int c = b + 1; c < V; ++c) if (adj[b][c])
            for (int a = 0; a < V; ++a) if (a != b && a != c && adj[b][a])
                for (int d = 0; d < V; ++d) if (d != a && d != b && d != c && adj[c][d]) {
                    // undirected P4 a-b-c-d, count each once: require a < d? path can reverse.
                    // Count both directions then we will divide later? Easier count each undirected once:
                    // use ordered middle edge b<c already, and that's one direction b-c with ends a,d.
                    // The reverse path would have middle c-b, but we require b<c so only one orientation of middle.
                    // Ends a and d are distinguished by which middle endpoint. Good, each P4 once.
                    int touch = deg[a] + deg[b] + deg[c] + deg[d]
                        - adj[a][b] - adj[b][c] - adj[c][d]
                        - adj[a][c] - adj[a][d] - adj[b][d];
                    cnt[15] += m - touch;
                }

    // 2 P3 (type 16): two disjoint cherries
    // Enumerate unordered pairs of cherries with disjoint vertex sets.
    struct Cherry { int c, x, y; };
    vector<Cherry> ch;
    for (int v = 0; v < V; ++v)
        for (int u = 0; u < V; ++u) if (adj[v][u])
            for (int w = u + 1; w < V; ++w) if (adj[v][w])
                ch.push_back({v, u, w});
    for (size_t i = 0; i < ch.size(); ++i)
        for (size_t j = i + 1; j < ch.size(); ++j) {
            int A[3] = {ch[i].c, ch[i].x, ch[i].y};
            int B[3] = {ch[j].c, ch[j].x, ch[j].y};
            int disj = 1;
            for (int p = 0; p < 3; ++p) for (int q = 0; q < 3; ++q) if (A[p] == B[q]) disj = 0;
            if (disj) cnt[16]++;
        }

    // P3 + 2 K2 (type 17): cherry plus two disjoint edges, all vertex-disjoint
    for (auto& h : ch) {
        int ban = (1 << h.c) | (1 << h.x) | (1 << h.y);
        int eu[64], ev[64], mm = 0;
        for (int i = 0; i < m; ++i) {
            if ((ban >> edges_u[i]) & 1) continue;
            if ((ban >> edges_v[i]) & 1) continue;
            eu[mm] = edges_u[i]; ev[mm] = edges_v[i]; ++mm;
        }
        for (int i = 0; i < mm; ++i)
            for (int j = i + 1; j < mm; ++j) {
                if (eu[i] == eu[j] || eu[i] == ev[j] || ev[i] == eu[j] || ev[i] == ev[j]) continue;
                cnt[17]++;
            }
    }

    // P5 (type 14): paths with 4 edges, 5 distinct vertices. Count directed / 2
    long long p5 = 0;
    for (int a = 0; a < V; ++a)
        for (int b = 0; b < V; ++b) if (adj[a][b])
            for (int c = 0; c < V; ++c) if (adj[b][c] && c != a)
                for (int d = 0; d < V; ++d) if (adj[c][d] && d != a && d != b) {
                    int ext = 0;
                    for (int e = 0; e < V; ++e)
                        if (adj[d][e] && e != a && e != b && e != c) ++ext;
                    p5 += ext;
                }
    cnt[14] = (int)(p5 / 2);

    // fork type 10: deg 3,2,1,1,1 tree. Vertex of deg 3 adjacent to a deg 2, plus two leaves;
    // the deg 2 vertex has one further leaf.
    // Enumerate: center v of the star-like, neighbor u that continues, leaves x,y of v, leaf z of u.
    for (int v = 0; v < V; ++v)
        for (int u = 0; u < V; ++u) if (adj[v][u])
            for (int z = 0; z < V; ++z) if (z != v && adj[u][z])
                for (int x = 0; x < V; ++x) if (x != u && x != z && adj[v][x])
                    for (int y = x + 1; y < V; ++y) if (y != u && y != z && adj[v][y]) {
                        // vertices v,u,z,x,y distinct
                        if (x == v || y == v) continue;
                        cnt[10]++;
                    }
    // each fork counted: u is unique (the deg2), z unique, {x,y} unique. v unique. So once. Good.
}

static uint64_t graph6_to_mask(const string& s) {
    int idx = 0; int n = (int)(unsigned char)s[idx++] - 63;
    if (n != V) exit(1);
    uint64_t mask = 0; int got = 0;
    while (got < N) {
        unsigned char c = (unsigned char)s[idx++] - 63;
        for (int k = 5; k >= 0 && got < N; --k) {
            int b = (c >> k) & 1;
            int t = got, j = 1; while (j * (j - 1) / 2 <= t) ++j; --j;
            int i = t - j * (j - 1) / 2;
            if (b) mask |= 1ULL << EID[i][j];
            ++got;
        }
    }
    return mask;
}

int main(int argc, char** argv) {
    int v = atoi(argv[1]);
    build_edges(v);
    enum_types();
    string line;
    long long graphs = 0, mismatch = 0;
    int ce[32], cf[32];
    while (getline(cin, line)) {
        if (line.empty() || line[0] == '>') continue;
        uint64_t mask = graph6_to_mask(line);
        count_enum(mask, ce);
        count_fast(mask, cf);
        ++graphs;
        for (int i = 0; i < NT; ++i) if (ce[i] != cf[i]) {
            if (mismatch < 8) {
                fprintf(stderr, "mismatch type %d enum %d fast %d mask %llu\n",
                        i, ce[i], cf[i], (unsigned long long)mask);
            }
            ++mismatch;
            break;
        }
    }
    printf("FASTCHECK v=%d graphs=%lld mismatch=%lld types=%d\n", v, graphs, mismatch, NT);
    return mismatch ? 2 : 0;
}
