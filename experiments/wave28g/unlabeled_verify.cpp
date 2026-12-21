// Check an S_v-invariant pair on every unlabeled graph from graph6 stdin.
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

static int V, D, N, NT;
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

static unordered_map<uint64_t, int> KEY2ID, SMALL_TYPE;
static vector<uint64_t> KEYS;
static uint64_t comb_mask(const int* es, int k) {
    uint64_t m = 0; for (int i = 0; i < k; ++i) m |= 1ULL << es[i]; return m;
}
static void enumerate_types(int d) {
    KEY2ID.clear(); SMALL_TYPE.clear(); KEYS.clear();
    vector<int> comb;
    function<void(int, int)> rec = [&](int start, int left) {
        if (left == 0) {
            int k = (int)comb.size();
            uint64_t key = canon_key(comb.data(), k);
            if (!KEY2ID.count(key)) { KEY2ID[key] = (int)KEYS.size(); KEYS.push_back(key); }
            SMALL_TYPE[comb_mask(comb.data(), k)] = KEY2ID[key];
            return;
        }
        for (int i = start; i <= N - left; ++i) { comb.push_back(i); rec(i + 1, left - 1); comb.pop_back(); }
    };
    for (int k = 1; k <= d; ++k) rec(0, k);
    NT = (int)KEYS.size();
}
static void count_types(uint64_t mask, int* cnt) {
    memset(cnt, 0, NT * sizeof(int));
    int edges[64], m = 0;
    for (int e = 0; e < N; ++e) if (mask & (1ULL << e)) edges[m++] = e;
    int sel[8];
    function<void(int, int, int)> rec = [&](int start, int left, int k) {
        if (left == 0) { cnt[SMALL_TYPE[comb_mask(sel, k)]]++; return; }
        for (int i = start; i <= m - left; ++i) { sel[k - left] = edges[i]; rec(i + 1, left - 1, k); }
    };
    for (int k = 1; k <= D; ++k) if (m >= k) rec(0, k, k);
}
static uint64_t graph6_to_mask(const string& s) {
    int idx = 0; int n = (int)(unsigned char)s[idx++] - 63;
    if (n != V) { cerr << "n mismatch\n"; exit(1); }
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
    if (argc < 5) { cerr << "usage: unlabeled_verify v d qbits fcode\n"; return 1; }
    int v = atoi(argv[1]); D = atoi(argv[2]);
    unsigned qbits = (unsigned)strtoul(argv[3], nullptr, 10);
    int fcode = atoi(argv[4]);
    build_edges(v); enumerate_types(D);
    int q[64], F[64];
    for (int i = 0; i < NT; ++i) q[i] = (qbits >> i) & 1;
    int tmp = fcode; for (int i = 0; i < NT; ++i) { F[i] = tmp % 3; tmp /= 3; }
    string line; long long graphs = 0, bad = 0; uint64_t first = 0;
    int cnt[64];
    while (getline(cin, line)) {
        if (line.empty() || line[0] == '>') continue;
        uint64_t mask = graph6_to_mask(line);
        ++graphs;
        if (!mask) continue;
        count_types(mask, cnt);
        int qv = 0, fv = 0;
        for (int i = 0; i < NT; ++i) { qv ^= q[i] & (cnt[i] & 1); fv += F[i] * (cnt[i] % 3); }
        fv %= 3;
        if (qv == 0 && fv == 0) { if (!bad) first = mask; ++bad; }
    }
    printf("UNLABELED v=%d d=%d N=%d graphs=%lld bad=%lld first_bad=%llu types=%d\n",
           v, D, N, graphs, bad, (unsigned long long)first, NT);
    return bad ? 2 : 0;
}
