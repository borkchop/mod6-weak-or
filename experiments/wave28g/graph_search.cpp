// Exact S_v-invariant weak-OR search on the edges of K_v.
// Compile: g++ -O3 -std=c++17 -o /tmp/graph_search graph_search.cpp
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <functional>
#include <iostream>
#include <map>
#include <string>
#include <unordered_map>
#include <utility>
#include <vector>

using namespace std;

static int V, D, N;
static int EU[64], EV[64];
static int EID[16][16];

static void build_edges(int v) {
    V = v;
    N = v * (v - 1) / 2;
    int e = 0;
    memset(EID, -1, sizeof(EID));
    for (int i = 0; i < v; ++i)
        for (int j = i + 1; j < v; ++j) {
            EU[e] = i;
            EV[e] = j;
            EID[i][j] = EID[j][i] = e;
            ++e;
        }
}

// Canonical key of a small edge set: min over vertex permutations of the
// sorted mapped edge list, packed into a 64-bit word (at most 4 edges).
static uint64_t canon_key(const int* es, int k) {
    int verts[16], nv = 0;
    int used[16];
    memset(used, -1, sizeof(used));
    for (int i = 0; i < k; ++i) {
        int a = EU[es[i]], b = EV[es[i]];
        if (used[a] < 0) {
            used[a] = nv;
            verts[nv++] = a;
        }
        if (used[b] < 0) {
            used[b] = nv;
            verts[nv++] = b;
        }
    }
    int perm[8];
    for (int i = 0; i < nv; ++i) perm[i] = i;
    uint64_t best = ~0ULL;
    do {
        int mapped[8];
        for (int i = 0; i < k; ++i) {
            int a = perm[used[EU[es[i]]]];
            int b = perm[used[EV[es[i]]]];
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

struct TypeInfo {
    uint64_t key;
    int size;
    string name;
};

static vector<TypeInfo> TYPES;
static unordered_map<uint64_t, int> KEY2ID;

static string type_name(uint64_t key) {
    int nv = (int)(key >> 56);
    int k = (int)((key >> 48) & 255);
    string s = "n" + to_string(nv) + "e" + to_string(k) + ":";
    for (int i = 0; i < k; ++i) {
        int m = (int)((key >> (8 * i)) & 255);
        int a = m / 16, b = m % 16;
        if (i) s += ",";
        s += to_string(a) + "-" + to_string(b);
    }
    return s;
}

static void enumerate_types(int d) {
    TYPES.clear();
    KEY2ID.clear();
    vector<int> comb;
    function<void(int, int)> rec = [&](int start, int left) {
        if (left == 0) {
            uint64_t key = canon_key(comb.data(), (int)comb.size());
            if (!KEY2ID.count(key)) {
                int id = (int)TYPES.size();
                KEY2ID[key] = id;
                TYPES.push_back({key, (int)comb.size(), type_name(key)});
            }
            return;
        }
        for (int i = start; i <= N - left; ++i) {
            comb.push_back(i);
            rec(i + 1, left - 1);
            comb.pop_back();
        }
    };
    for (int k = 1; k <= d; ++k) rec(0, k);
}

// Count, for a host edge-mask, how many subsets of each type appear.
// Host mask uses bit e for edge e. N <= 45 so we use two uint64s if needed,
// but we keep N<=36 in the exhaustive path and use uint64_t throughout
// with N<=64.
static void count_types_u64(uint64_t mask, int* cnt) {
    int nT = (int)TYPES.size();
    memset(cnt, 0, nT * sizeof(int));
    int edges[64], m = 0;
    for (int e = 0; e < N; ++e)
        if (mask & (1ULL << e)) edges[m++] = e;
    int sel[8];
    function<void(int, int, int)> rec = [&](int start, int left, int k) {
        if (left == 0) {
            uint64_t key = canon_key(sel, k);
            cnt[KEY2ID[key]]++;
            return;
        }
        for (int i = start; i <= m - left; ++i) {
            sel[k - left] = edges[i];
            rec(i + 1, left - 1, k);
        }
    };
    for (int k = 1; k <= D; ++k)
        if (m >= k) rec(0, k, k);
}

static int parse_graph6_n(const string& s, int& idx) {
    unsigned char c = (unsigned char)s[idx++];
    if (c == 126) {
        // not needed for n<=10
        idx += 3;
        return -1;
    }
    return (int)c - 63;
}

static uint64_t graph6_to_mask(const string& s) {
    int idx = 0;
    int n = parse_graph6_n(s, idx);
    if (n != V) {
        cerr << "graph6 n mismatch " << n << " vs " << V << "\n";
        exit(1);
    }
    uint64_t mask = 0;
    int bit = 0;
    int need = N;
    int got = 0;
    while (got < need) {
        unsigned char c = (unsigned char)s[idx++] - 63;
        for (int k = 5; k >= 0 && got < need; --k) {
            int b = (c >> k) & 1;
            // nauty order: (0,1),(0,2),(1,2),(0,3),(1,3),(2,3),...
            // our order: (0,1),(0,2),(0,3),...,(1,2),(1,3),...
            // We'll set by decoding pair index.
            // Decode got-th nauty edge.
            int t = got; // 0-based nauty edge index
            int j = 1;
            while (j * (j - 1) / 2 <= t) ++j;
            --j;
            int i = t - j * (j - 1) / 2;
            if (b) mask |= 1ULL << EID[i][j];
            ++got;
        }
        (void)bit;
    }
    return mask;
}

static int eval_f2(const int* q, const int* cnt) {
    int s = 0;
    for (int i = 0; i < (int)TYPES.size(); ++i) s ^= (q[i] & (cnt[i] & 1));
    return s;
}
static int eval_f3(const int* F, const int* cnt) {
    int s = 0;
    for (int i = 0; i < (int)TYPES.size(); ++i) s += F[i] * (cnt[i] % 3);
    return s % 3;
}

struct GraphRec {
    uint64_t mask;
    vector<int> cnt;
};

static vector<GraphRec> GRAPHS;

static void load_graph6_stdin() {
    GRAPHS.clear();
    string line;
    int nT = (int)TYPES.size();
    while (getline(cin, line)) {
        if (line.empty() || line[0] == '>') continue;
        GraphRec g;
        g.mask = graph6_to_mask(line);
        g.cnt.assign(nT, 0);
        count_types_u64(g.mask, g.cnt.data());
        GRAPHS.push_back(move(g));
    }
}

static void add_empty_graph() {
    GraphRec g;
    g.mask = 0;
    g.cnt.assign(TYPES.size(), 0);
    GRAPHS.push_back(g);
}

// Decode base-3.
static void decode3(int x, int n, int* out) {
    for (int i = 0; i < n; ++i) {
        out[i] = x % 3;
        x /= 3;
    }
}

static bool pair_works(const int* q, const int* F, int* bad_idx) {
    for (int i = 0; i < (int)GRAPHS.size(); ++i) {
        if (GRAPHS[i].mask == 0) continue;
        int qv = eval_f2(q, GRAPHS[i].cnt.data());
        int fv = eval_f3(F, GRAPHS[i].cnt.data());
        if (qv == 0 && fv == 0) {
            if (bad_idx) *bad_idx = i;
            return false;
        }
    }
    return true;
}

static int ipow(int a, int b) {
    int r = 1;
    while (b--) r *= a;
    return r;
}

int main(int argc, char** argv) {
    if (argc < 4) {
        cerr << "usage: graph_search v d mode[count|search|eval] [qbits] [fbase3]\n";
        return 1;
    }
    int v = atoi(argv[1]);
    D = atoi(argv[2]);
    string mode = argv[3];
    build_edges(v);
    enumerate_types(D);
    int nT = (int)TYPES.size();
    fprintf(stderr, "v=%d d=%d N=%d types=%d\n", v, D, N, nT);
    for (int i = 0; i < nT; ++i)
        fprintf(stderr, "  type %d size %d %s\n", i, TYPES[i].size, TYPES[i].name.c_str());

    if (mode == "count") {
        printf("TYPES %d\n", nT);
        return 0;
    }

    load_graph6_stdin();
    // Ensure empty graph present.
    bool has_empty = false;
    for (auto& g : GRAPHS)
        if (g.mask == 0) has_empty = true;
    if (!has_empty) add_empty_graph();
    sort(GRAPHS.begin(), GRAPHS.end(), [](const GraphRec& a, const GraphRec& b) {
        int pa = __builtin_popcountll(a.mask), pb = __builtin_popcountll(b.mask);
        if (pa != pb) return pa < pb;
        return a.mask < b.mask;
    });
    fprintf(stderr, "graphs=%zu (incl empty if added)\n", GRAPHS.size());

    if (mode == "eval") {
        if (argc < 6) {
            cerr << "eval needs qbits fbase3\n";
            return 1;
        }
        unsigned qbits = (unsigned)strtoul(argv[4], nullptr, 10);
        int fcode = atoi(argv[5]);
        int q[64], F[64];
        for (int i = 0; i < nT; ++i) q[i] = (qbits >> i) & 1;
        decode3(fcode, nT, F);
        int bad = 0, first = -1;
        for (int i = 0; i < (int)GRAPHS.size(); ++i) {
            if (GRAPHS[i].mask == 0) continue;
            int qv = eval_f2(q, GRAPHS[i].cnt.data());
            int fv = eval_f3(F, GRAPHS[i].cnt.data());
            if (qv == 0 && fv == 0) {
                if (first < 0) first = i;
                ++bad;
            }
        }
        printf("BAD %d first %d graphs %zu\n", bad, first, GRAPHS.size());
        return bad ? 2 : 0;
    }

    if (mode != "search") {
        cerr << "unknown mode\n";
        return 1;
    }

    if (nT > 12) {
        cerr << "nT=" << nT << " too large for exhaustive 2^t*3^t\n";
        return 1;
    }
    int nQ = 1 << nT;
    int nF = ipow(3, nT);
    fprintf(stderr, "exhaustive q=%d F=%d pairs=%lld\n", nQ, nF, 1LL * nQ * nF);

    int q[64], F[64];
    long long checked = 0, survivors_low = 0;
    int found = 0;
    // Optional: skip the all-zero pair.
    for (int qb = 0; qb < nQ; ++qb) {
        for (int i = 0; i < nT; ++i) q[i] = (qb >> i) & 1;
        for (int fc = 0; fc < nF; ++fc) {
            decode3(fc, nT, F);
            ++checked;
            int bad_idx = -1;
            if (pair_works(q, F, &bad_idx)) {
                ++found;
                printf("WITNESS v=%d d=%d N=%d qbits=%d fcode=%d\n", v, D, N, qb, fc);
                printf("Q");
                for (int i = 0; i < nT; ++i) printf(" %d", q[i]);
                printf("\nF");
                for (int i = 0; i < nT; ++i) printf(" %d", F[i]);
                printf("\n");
                fflush(stdout);
                if (found >= 1) goto done;
            }
        }
        if ((qb & 31) == 0)
            fprintf(stderr, "  q %d/%d found=%d\n", qb, nQ, found);
    }
done:
    printf("SEARCH_DONE v=%d d=%d N=%d types=%d graphs=%zu checked=%lld found=%d\n",
           v, D, N, nT, GRAPHS.size(), checked, found);
    (void)survivors_low;
    return found ? 0 : 3;
}
