// Verify every listed F_16 multiplication decomposition.
#include "f16.hpp"

#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>

using namespace f16;

int main(int argc, char** argv) {
    if (argc < 3) return 2;
    int need = atoi(argv[1]);
    FILE* f = fopen(argv[2], "r");
    if (!f) return 2;
    Action A;
    auto coords = [&](uint16_t M) {
        for (int mask = 0; mask < 16; mask++)
            if (A.K[mask] == M) return mask;
        return -1;
    };
    int MUL[4][4];
    for (int i = 0; i < 4; i++)
        for (int j = 0; j < 4; j++)
            MUL[i][j] = coords(mmul(A.K[1 << i], A.K[1 << j]));

    long long lines = 0, bad = 0;
    while (true) {
        int vals[48];
        int got = 0;
        for (int i = 0; i < 3 * need; i++) {
            if (fscanf(f, "%d", &vals[i]) != 1) { got = -1; break; }
            got++;
        }
        if (got <= 0) break;
        if (got != 3 * need) { bad++; break; }
        lines++;
        uint64_t acc = 0;
        bool nonzero = true;
        for (int t = 0; t < need; t++) {
            int u = vals[3 * t], v = vals[3 * t + 1], w = vals[3 * t + 2];
            if (u < 1 || u > 15 || v < 1 || v > 15 || w < 1 || w > 15) nonzero = false;
            for (int i = 0; i < 4; i++) if ((u >> i) & 1)
                for (int j = 0; j < 4; j++) if ((v >> j) & 1)
                    for (int k = 0; k < 4; k++) if ((w >> k) & 1)
                        acc ^= 1ULL << (16 * i + 4 * j + k);
        }
        uint64_t target = 0;
        for (int i = 0; i < 4; i++)
            for (int j = 0; j < 4; j++)
                for (int k = 0; k < 4; k++)
                    if ((MUL[i][j] >> k) & 1) target |= 1ULL << (16 * i + 4 * j + k);
        if (!nonzero || acc != target) bad++;
    }
    fclose(f);
    printf("lines %lld bad %lld\n", lines, bad);
    return bad == 0 ? 0 : 1;
}
