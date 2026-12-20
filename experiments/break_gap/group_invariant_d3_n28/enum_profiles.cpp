// Enumerate G-orbit representatives of nonempty subsets and emit one
// evaluation profile per orbit.  Profiles are unique (c2,c3) keys.
//
// Input (stdin or file):
//   n ngens M
//   then ngens lines of n integers (0-based images)
//   then M lines: orbit_id mask     for every monomial of weight 1..3
//     actually: nmon lines "mask orbit"
//
// Output:
//   nprofiles
//   mask  c2[0]..c2[M-1]  c3[0]..c3[M-1]
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using namespace std;

static uint32_t apply_perm(const vector<int> &p, uint32_t m) {
    uint32_t t = 0;
    while (m) {
        uint32_t b = m & -m;
        int i = __builtin_ctz(m);
        t |= 1u << p[i];
        m ^= b;
    }
    return t;
}

int main(int argc, char **argv) {
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    int n, ng, M, nmon;
    if (!(cin >> n >> ng >> M >> nmon)) return 2;
    if (n < 1 || n > 28) return 2;
    vector<vector<int>> gens(ng, vector<int>(n));
    vector<vector<int>> invs(ng, vector<int>(n));
    for (int g = 0; g < ng; g++) {
        for (int i = 0; i < n; i++) cin >> gens[g][i];
        for (int i = 0; i < n; i++) invs[g][gens[g][i]] = i;
    }
    unordered_map<uint32_t,int> orbit_of_mon;
    orbit_of_mon.reserve(nmon * 2);
    for (int i = 0; i < nmon; i++) {
        uint32_t mask; int oid;
        cin >> mask >> oid;
        orbit_of_mon[mask] = oid;
    }
    const uint32_t NP = 1u << n;
    vector<uint64_t> seen((NP + 63) / 64, 0);
    auto is_seen = [&](uint32_t x) { return (seen[x >> 6] >> (x & 63)) & 1ULL; };
    auto set_seen = [&](uint32_t x) { seen[x >> 6] |= 1ULL << (x & 63); };

    vector<vector<int>> steps = gens;
    steps.insert(steps.end(), invs.begin(), invs.end());

    struct Key {
        vector<uint8_t> c2, c3;
        bool operator==(const Key &o) const { return c2 == o.c2 && c3 == o.c3; }
    };
    struct KeyHash {
        size_t operator()(Key const &k) const {
            size_t h = 1469598103934665603ULL;
            for (uint8_t x : k.c2) { h ^= x; h *= 1099511628211ULL; }
            for (uint8_t x : k.c3) { h ^= x; h *= 1099511628211ULL; }
            return h;
        }
    };
    unordered_set<Key, KeyHash> uniq;
    vector<pair<uint32_t, Key>> profiles;

    auto profile = [&](uint32_t x) {
        Key k;
        k.c2.assign(M, 0);
        k.c3.assign(M, 0);
        int bits[28], w = 0;
        for (int i = 0; i < n; i++) if (x >> i & 1) bits[w++] = i;
        for (int a = 0; a < w; a++) {
            int o = orbit_of_mon.at(1u << bits[a]);
            k.c2[o] ^= 1;
            k.c3[o] = uint8_t((k.c3[o] + 1) % 3);
            for (int b = a + 1; b < w; b++) {
                o = orbit_of_mon.at((1u << bits[a]) | (1u << bits[b]));
                k.c2[o] ^= 1;
                k.c3[o] = uint8_t((k.c3[o] + 1) % 3);
                for (int c = b + 1; c < w; c++) {
                    o = orbit_of_mon.at((1u << bits[a]) | (1u << bits[b]) | (1u << bits[c]));
                    k.c2[o] ^= 1;
                    k.c3[o] = uint8_t((k.c3[o] + 1) % 3);
                }
            }
        }
        return k;
    };

    const bool forced_only = argc >= 2 && string(argv[1]) == "forced";
    const bool all_unique = argc >= 2 && string(argv[1]) == "all";
    const bool mix = argc >= 2 && string(argv[1]) == "mix";
    const int extra_cap = (mix && argc >= 3) ? atoi(argv[2]) : 0;
    int extra_kept = 0;
    uint64_t orbits = 0;
    for (uint32_t x = 1; x < NP; x++) {
        if (is_seen(x)) continue;
        // BFS the G-orbit of x
        vector<uint32_t> stack = {x};
        set_seen(x);
        while (!stack.empty()) {
            uint32_t cur = stack.back();
            stack.pop_back();
            for (auto &p : steps) {
                uint32_t y = apply_perm(p, cur);
                if (!is_seen(y)) {
                    set_seen(y);
                    stack.push_back(y);
                }
            }
        }
        orbits++;
        Key k = profile(x);
        bool q0 = true, b0 = true;
        for (int i = 0; i < M; i++) {
            q0 = q0 && (k.c2[i] % 2 == 0);
            b0 = b0 && (k.c3[i] % 3 == 0);
        }
        bool forced = q0 || b0;
        if (forced_only && !forced) continue;
        if (mix && !forced) {
            if (extra_kept >= extra_cap) continue;
        }
        if (uniq.insert(k).second) {
            profiles.push_back({x, k});
            if (mix && !forced) extra_kept++;
        }
    }

    cout << profiles.size() << "\n";
    for (auto &pr : profiles) {
        cout << pr.first;
        for (int i = 0; i < M; i++) cout << " " << int(pr.second.c2[i]);
        for (int i = 0; i < M; i++) cout << " " << int(pr.second.c3[i]);
        cout << "\n";
    }
    cerr << "subset_orbits=" << orbits << " unique_profiles=" << profiles.size() << "\n";
    return 0;
}
