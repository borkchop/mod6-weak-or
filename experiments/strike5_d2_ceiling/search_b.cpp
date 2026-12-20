// Local search + randomized restarts for a degree-2 F3 partner of a fixed q.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <random>
#include <vector>

static int N, NM, NP;
static std::vector<int> mons;          // monomial masks
static std::vector<int> zeros;         // Z(q) \ {0}
static std::vector<std::vector<int>> hit; // for each zero, list of monomial indices

static int eval_b(const std::vector<int>& c, int x) {
    int acc = 0;
    for (int i = 0; i < NM; ++i) if ((x & mons[i]) == mons[i]) acc += c[i];
    return acc % 3;
}

static int uncovered(const std::vector<int>& c) {
    int u = 0;
    for (int x : zeros) if (eval_b(c, x) == 0) ++u;
    return u;
}

int main(int argc, char** argv) {
    N = argc > 1 ? std::atoi(argv[1]) : 11;
    int mode_e2 = 1;
    uint64_t seed = argc > 2 ? std::strtoull(argv[2], nullptr, 10) : 1;
    int restarts = argc > 3 ? std::atoi(argv[3]) : 40;
    int steps = argc > 4 ? std::atoi(argv[4]) : 20000;

    mons.clear();
    for (int i = 0; i < N; ++i) mons.push_back(1 << i);
    for (int i = 0; i < N; ++i)
        for (int j = i + 1; j < N; ++j)
            mons.push_back((1 << i) | (1 << j));
    NM = (int)mons.size();

    zeros.clear();
    for (int x = 1; x < (1 << N); ++x) {
        int q;
        if (mode_e2) {
            int w = __builtin_popcount(x);
            q = ((w * (w - 1) / 2) & 1);
        } else q = 0;
        if (q == 0) zeros.push_back(x);
    }
    NP = (int)zeros.size();
    hit.assign(NP, {});
    for (int p = 0; p < NP; ++p)
        for (int i = 0; i < NM; ++i)
            if ((zeros[p] & mons[i]) == mons[i]) hit[p].push_back(i);

    std::mt19937_64 rng(seed);
    std::uniform_int_distribution<int> trit(0, 2);
    std::uniform_int_distribution<int> moni(0, NM - 1);

    int best = NP;
    std::vector<int> bestc(NM, 0);
    for (int r = 0; r < restarts; ++r) {
        std::vector<int> c(NM);
        for (int i = 0; i < N; ++i) c[i] = 1 + (int)(rng() & 1); // linear nonzero helps e2
        for (int i = N; i < NM; ++i) c[i] = trit(rng);
        int u = uncovered(c);
        for (int s = 0; s < steps && u; ++s) {
            // pick an uncovered point and flip a coefficient that hits it
            int p = -1;
            for (int t = 0; t < 32; ++t) {
                int cand = (int)(rng() % NP);
                if (eval_b(c, zeros[cand]) == 0) { p = cand; break; }
            }
            if (p < 0) {
                for (int i = 0; i < NP; ++i) if (eval_b(c, zeros[i]) == 0) { p = i; break; }
            }
            if (p < 0) { u = 0; break; }
            int i = hit[p][rng() % hit[p].size()];
            int old = c[i];
            int best_local_u = u;
            int best_val = old;
            for (int v = 0; v < 3; ++v) if (v != old) {
                c[i] = v;
                int uu = uncovered(c);
                if (uu < best_local_u || (uu == best_local_u && (rng() & 3) == 0)) {
                    best_local_u = uu;
                    best_val = v;
                }
            }
            c[i] = best_val;
            u = uncovered(c);
            if ((s & 255) == 255 && u > 0) {
                // random kick
                int j = moni(rng);
                c[j] = trit(rng);
                u = uncovered(c);
            }
        }
        if (u < best) {
            best = u;
            bestc = c;
            std::cerr << "restart " << r << " uncovered=" << best << "\n";
        }
        if (best == 0) break;
    }
    std::cout << "N=" << N << " best_uncovered=" << best << " zeros=" << NP << "\n";
    if (best == 0) {
        std::cout << "WITNESS";
        for (int v : bestc) std::cout << " " << v;
        std::cout << "\n";
    }
    return best == 0 ? 0 : 1;
}
