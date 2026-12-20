// Necessary conditions for F(total weight) + nine arbitrary local functions.
// Each local function has eight inputs and linear parity. Nine other inputs
// contribute only to F. All residue masks are in Z/24.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <set>

using Mask = uint32_t;
using Grid = std::array<int, 82>;
constexpr Mask all = (1u << 24) - 1;

Mask shift(Mask mask, int offset) { return ((mask << offset) | (mask >> (24 - offset))) & all; }

int choose(int n, int k) {
    int a = 1;
    for (int i = 1; i <= k; ++i)
        a = a * (n - i + 1) / i;
    return a;
}

struct Bound {
    std::array<Mask, 73> forbidden{};
    int pick[9][9]{}; // one representative offset per plane and positive weight
    uint64_t nodes = 0, multisets = 0;

    explicit Bound(const Grid &f) {
        for (int t = 1; t <= 72; t++)
            for (int j = 0; j <= 9; j++)
                forbidden[t] |= 1u << ((24 - f[t + j]) % 24);
        for (auto &p : pick)
            for (int k = 1; k <= 8; ++k)
                p[k] = -1;
    }

    // Sort the nine full-plane offsets, retaining all subset sums by cardinality.
    bool full(int i, int last, std::array<Mask, 10> sums) {
        if (i == 9) {
            ++multisets;
            return solve();
        }
        for (int v = last; v < 24; ++v) {
            auto next = sums;
            bool ok = true;
            for (int k = 1; k <= i + 1; k++) {
                Mask extra = shift(sums[k - 1], v);
                if (extra & forbidden[8 * k]) {
                    ok = false;
                    break;
                }
                next[k] |= extra;
            }
            pick[i][8] = v;
            if (ok && full(i + 1, v, next))
                return true;
            pick[i][8] = -1;
        }
        return false;
    }

    bool solve() {
        ++nodes;
        int plane = -1, weight = 0;
        Mask best = all;
        for (int i = 0; i < 9; i++) {
            // Reachable sums when plane i is omitted, using all previously
            // fixed entries. Descending order prevents reusing a plane.
            std::array<Mask, 73> dp{1};
            int last = 0;
            for (int j = 0; j < 9; j++)
                if (i != j) {
                    for (int t = last; t >= 0; t--)
                        if (dp[t])
                            for (int k = 1; k <= 8; ++k)
                                if (pick[j][k] >= 0)
                                    dp[t + k] |= shift(dp[t], pick[j][k]);
                    last += 8;
                }
            for (int k = 7; k >= 1; k--)
                if (pick[i][k] < 0) {
                    // For k=2,4,6 choose k/2 same-parity pairs.
                    Mask available = k % 2 ? all : 0x555555u;
                    for (int t = 0; t <= last; t++) {
                        for (Mask m = dp[t]; m; m &= m - 1)
                            available &= ~shift(forbidden[t + k], (24 - __builtin_ctz(m)) % 24);
                        if (!available)
                            return false;
                    }
                    if (plane < 0 || __builtin_popcount(available) < __builtin_popcount(best)) {
                        plane = i;
                        weight = k;
                        best = available;
                    }
                }
        }
        if (plane < 0)
            return true;
        for (Mask b = best; b; b &= b - 1) {
            pick[plane][weight] = __builtin_ctz(b);
            if (solve())
                return true;
            pick[plane][weight] = -1;
        }
        return false;
    }
};

int main() {
    std::set<Grid> grids;
    for (int a = 0; a < 64; a++)
        for (int b = 0; b < 243; ++b) {
            Grid g{};
            for (int t = 1; t <= 81; t++) {
                int bi =
                    (a % 8 * t + 2 * (a / 8 % 4) * choose(t, 2) + 4 * (a / 32) * choose(t, 3)) %
                    8;
                int tr = 0;
                for (int j = 1, v = b; j <= 5; j++, v /= 3)
                    tr += (v % 3) * choose(t, j);
                g[t] = (9 * bi + 16 * (tr % 3)) % 24;
            }
            if (std::find(g.begin() + 1, g.begin() + 10, 0) != g.begin() + 10)
                continue;
            auto lowest = g;
            for (int unit : {5, 7, 11, 13, 17, 19, 23}) {
                Grid z = g;
                for (int &x : z)
                    x = x * unit % 24;
                lowest = std::min(z, lowest);
            }
            grids.insert(lowest);
        }
    // A synthetic relaxation with all nonempty global values equal to 1
    // admits all-zero offsets. Check that the recursion accepts it.
    Grid control{};
    control.fill(1);
    control[0] = 0;
    if (!Bound(control).full(0, 0, {1}))
        return 2;
    uint64_t hits = 0, nodes = 0, multisets = 0;
    for (const auto &g : grids) {
        Bound p(g);
        if (p.full(0, 0, {1}))
            ++hits;
        nodes += p.nodes;
        multisets += p.multisets;
    }
    std::cout << "Anchored bases=" << grids.size() << " full multisets=" << multisets
              << " nodes=" << nodes << " survivors=" << hits << "\n";
    return hits == 0 && grids.size() == 1078 ? 0 : 1;
}
