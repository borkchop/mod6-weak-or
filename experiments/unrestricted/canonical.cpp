// Canonicalize the surviving colored 12-vertex graphs, using nauty.
#include "nauty.h"
#include <cstdio>
#include <set>
#include <utility>
using U = unsigned long long;

int main() {
    static DEFAULTOPTIONS_GRAPH(options);
    options.getcanon = TRUE;
    options.defaultptn = FALSE;
    U code;
    int c;
    std::set<std::pair<U, int>> seen;
    while (scanf("%llu%d", &code, &c) == 2) {
        graph g[12] = {}, h[12];
        int lab[12], ptn[12], orbits[12], k = 0;
        statsblk stats;
        for (int j = 0; j < 11; ++j)
            for (int i = 0; i < j; ++i, ++k)
                if (code >> k & 1)
                    ADDONEEDGE(g, i, j, 1);
        for (int i = 0; i < 11; ++i)
            if (__builtin_parityll(g[i]))
                ADDONEEDGE(g, i, 11, 1);
        if (__builtin_parity(c) ^ __builtin_parityll(code))
            c |= 2048;
        k = 0;
        for (int color = 0; color < 2; ++color) {
            for (int i = 0; i < 12; ++i)
                if (((c >> i) & 1) == color) {
                    lab[k] = i;
                    ptn[k++] = 1;
                }
            if (k)
                ptn[k - 1] = 0;
        }
        densenauty(g, lab, ptn, orbits, &options, &stats, 1, 12, h);
        U out = 0;
        k = 0;
        int lin = 0;
        for (int j = 0; j < 11; ++j) {
            lin |= ((c >> lab[j]) & 1) << j;
            for (int i = 0; i < j; ++i, ++k)
                if (ISELEMENT(&h[j], i))
                    out |= 1ULL << k;
        }
        seen.emplace(out, lin);
    }
    for (auto p : seen)
        printf("%llu %d\n", p.first, p.second);
}
