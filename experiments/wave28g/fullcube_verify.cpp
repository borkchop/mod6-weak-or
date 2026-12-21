// Independent full-cube check of an S_v-invariant pair on K_v edges.
// Reads the same type order as graph_search (canonical keys, size then
// discovery order). Evaluates every labeled graph in {0,1}^{C(v,2)}.
//
// usage: fullcube_verify v d qbits fcode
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

static uint64_t canon_key(const int* es, int k) {
    int nv = 0, used[16];
    memset(used, -1, sizeof(used));
    for (int i = 0; i < k; ++i) {
        int a = EU[es[i]], b = EV[es[i]];
        if (used[a] < 0) used[a] = nv++;
        if (used[b] < 0) used[b] = nv++;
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

static vector<uint64_t> KEYS;
static unordered_map<uint64_t, int> KEY2ID;
static unordered_map<uint64_t, int> SMALL_TYPE;

static uint64_t comb_mask(const int* es, int k) {
    uint64_t m = 0;
    for (int i = 0; i < k; ++i) m |= 1ULL << es[i];
    return m;
}

static void enumerate_types(int d) {
    KEYS.clear();
    KEY2ID.clear();
    SMALL_TYPE.clear();
    vector<int> comb;
    function<void(int, int)> rec = [&](int start, int left) {
        if (left == 0) {
            int k = (int)comb.size();
            uint64_t key = canon_key(comb.data(), k);
            if (!KEY2ID.count(key)) {
                KEY2ID[key] = (int)KEYS.size();
                KEYS.push_back(key);
            }
            SMALL_TYPE[comb_mask(comb.data(), k)] = KEY2ID[key];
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

static void count_types(uint64_t mask, int* cnt, int nT) {
    memset(cnt, 0, nT * sizeof(int));
    int edges[64], m = 0;
    for (int e = 0; e < N; ++e)
        if (mask & (1ULL << e)) edges[m++] = e;
    int sel[8];
    function<void(int, int, int)> rec = [&](int start, int left, int k) {
        if (left == 0) {
            cnt[SMALL_TYPE[comb_mask(sel, k)]]++;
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

int main(int argc, char** argv) {
    if (argc < 5) {
        cerr << "usage: fullcube_verify v d qbits fcode\n";
        return 1;
    }
    int v = atoi(argv[1]);
    D = atoi(argv[2]);
    unsigned qbits = (unsigned)strtoul(argv[3], nullptr, 10);
    int fcode = atoi(argv[4]);
    build_edges(v);
    enumerate_types(D);
    int nT = (int)KEYS.size();
    int q[64], F[64];
    for (int i = 0; i < nT; ++i) q[i] = (qbits >> i) & 1;
    int tmp = fcode;
    for (int i = 0; i < nT; ++i) {
        F[i] = tmp % 3;
        tmp /= 3;
    }
    if (N > 21) {
        cerr << "full cube only implemented for N<=21 in this binary; use unlabeled check for larger N\n";
        return 1;
    }
    uint64_t total = 1ULL << N;
    int cnt[64];
    long long bad = 0;
    uint64_t first_bad = 0;
    for (uint64_t mask = 1; mask < total; ++mask) {
        count_types(mask, cnt, nT);
        int qv = 0, fv = 0;
        for (int i = 0; i < nT; ++i) {
            qv ^= q[i] & (cnt[i] & 1);
            fv += F[i] * (cnt[i] % 3);
        }
        fv %= 3;
        if (qv == 0 && fv == 0) {
            if (!bad) first_bad = mask;
            ++bad;
        }
    }
    printf("FULLCUBE N=%d total_nonzero=%llu bad=%lld first_bad=%llu types=%d\n",
           N, (unsigned long long)(total - 1), bad, (unsigned long long)first_bad, nT);
    return bad ? 2 : 0;
}
