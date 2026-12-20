// Enumerate Eulerian graphs on 11 vertices by adjoining the parity vertex.
#include "nauty.h"
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <unordered_set>

using U = uint64_t;
int main() {
    static DEFAULTOPTIONS_GRAPH(options);
    options.getcanon = TRUE;
    std::unordered_set<U> seen;
    U mass = 0, count = 0;
    char buf[64];
    while (fgets(buf, sizeof buf, stdin)) {
        ++count;
        if (buf[0] != 'I')
            return 1;
        graph g[11] = {}, h[11];
        int k = 0, lab[11], ptn[11], orbits[11];
        statsblk stats;
        for (int j = 0; j < 10; ++j) {
            for (int i = 0; i < j; ++i, ++k)
                if ((buf[1 + k / 6] - 63) & (32 >> (k % 6)))
                    ADDONEEDGE(g, i, j, 1);
        }
        for (int i = 0; i < 10; ++i)
            if (__builtin_parityll(g[i]))
                ADDONEEDGE(g, i, 10, 1);
        bool ok = true;
        for (int i = 0; i < 10; ++i)
            if (__builtin_popcountll(g[i]) < __builtin_popcountll(g[10]))
                ok = false;
        if (!ok)
            continue;
        densenauty(g, lab, ptn, orbits, &options, &stats, 1, 11, h);
        U code = 0;
        k = 0;
        for (int j = 0; j < 10; ++j)
            for (int i = 0; i < j; ++i, ++k)
                if (ISELEMENT(&h[j], i))
                    code |= 1ULL << k;
        if (seen.insert(code).second) {
            U order = (U)stats.grpsize1;
            if (stats.grpsize2 || !order || 39916800 % order)
                return 1;
            mass += 39916800 / order;
            printf("%llu\n", (unsigned long long)code);
        }
    }
    fprintf(stderr, "%llu inputs, %zu polar graphs, orbit sum %llu\n",
            (unsigned long long)count, seen.size(), (unsigned long long)mass);
    if (mass != (1ULL << 45))
        return 1;
}
