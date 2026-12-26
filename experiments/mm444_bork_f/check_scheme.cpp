// Independent residual and flattening check for a scheme file of triples.
#include "f16.hpp"

#include <cstdint>
#include <cstdio>
#include <vector>

using namespace f16;

struct Term { uint16_t u, v, w; };

static int span_rank(const std::vector<uint16_t>& mats) {
    uint16_t basis[16] = {};
    int r = 0;
    for (uint16_t v : mats) {
        for (int b = 15; b >= 0 && v; b--) {
            if (((v >> b) & 1) == 0) continue;
            if (basis[b]) v ^= basis[b];
            else {
                basis[b] = v;
                r++;
                break;
            }
        }
    }
    return r;
}

int main(int argc, char** argv) {
    if (argc < 2) return 2;
    FILE* f = fopen(argv[1], "r");
    if (!f) return 2;
    std::vector<Term> terms;
    unsigned u, v, w;
    while (fscanf(f, "%u %u %u", &u, &v, &w) == 3)
        terms.push_back({(uint16_t)u, (uint16_t)v, (uint16_t)w});
    fclose(f);
    int bad = 0;
    for (int i = 0; i < 4; i++)
        for (int j = 0; j < 4; j++)
            for (int k = 0; k < 4; k++)
                for (int l = 0; l < 4; l++)
                    for (int p = 0; p < 4; p++)
                        for (int q = 0; q < 4; q++) {
                            int target = (j == k && i == p && l == q) ? 1 : 0;
                            int s = 0;
                            for (auto t : terms) {
                                int ub = (t.u >> (4 * i + j)) & 1;
                                int vb = (t.v >> (4 * k + l)) & 1;
                                int wb = (t.w >> (4 * p + q)) & 1;
                                s ^= ub & vb & wb;
                            }
                            if (s != target) bad++;
                        }
    std::vector<uint16_t> U, V, W;
    for (auto t : terms) {
        U.push_back(t.u);
        V.push_back(t.v);
        W.push_back(t.w);
    }
    printf("terms %zu residual %d flatU %d flatV %d flatW %d\n",
           terms.size(), bad, span_rank(U), span_rank(V), span_rank(W));
    return bad == 0 ? 0 : 1;
}
