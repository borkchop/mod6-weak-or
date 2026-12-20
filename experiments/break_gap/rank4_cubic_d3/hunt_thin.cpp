// Fast local search for thin degree-<=3 polynomials on F_3^R.
#include "f3cube.hpp"

#include <cstdio>
#include <cstdlib>
#include <vector>

static uint32_t rng_state = 1;
static uint32_t rnd() {
    rng_state = rng_state * 1664525u + 1013904223u;
    return rng_state;
}

int main(int argc, char** argv) {
    int R = 4, samples = 20000, steps = 400, homog = 0;
    if (argc >= 2) R = std::atoi(argv[1]);
    if (argc >= 3) samples = std::atoi(argv[2]);
    if (argc >= 4) steps = std::atoi(argv[3]);
    if (argc >= 5) homog = std::atoi(argv[4]);
    if (argc >= 6) rng_state = (uint32_t)std::atoi(argv[5]);
    F3Cube F;
    F.init(R);
    const auto& idx = homog ? F.idx_hom : F.idx_le3;
    int n = (int)idx.size();
    std::vector<uint8_t> contrib(n * F.Q);
    for (int i = 0; i < n; ++i)
        for (int p = 0; p < F.Q; ++p) contrib[i * F.Q + p] = F.em(p, idx[i]);

    int best_full = F.Q + 1, best_any = F.Q + 1;
    std::vector<int> best_coeff;
    std::vector<int> coeff(n);
    std::vector<uint8_t> val(F.Q);

    auto zeros = [&]() {
        int z = 0;
        for (int p = 0; p < F.Q; ++p) z += val[p] == 0;
        return z;
    };
    auto evalc = [&]() {
        for (int p = 0; p < F.Q; ++p) {
            int s = 0;
            for (int i = 0; i < n; ++i) s += coeff[i] * contrib[i * F.Q + p];
            val[p] = (uint8_t)F3Cube::mod3(s);
        }
    };

    for (int s = 0; s < samples; ++s) {
        bool zp = true;
        while (zp) {
            zp = true;
            for (int i = 0; i < n; ++i) {
                coeff[i] = rnd() % 3;
                if (coeff[i]) zp = false;
            }
        }
        evalc();
        int z = zeros();
        for (int t = 0; t < steps; ++t) {
            int i = rnd() % n;
            int old = coeff[i];
            int neu = (old + 1 + rnd() % 2) % 3;
            int dlt = F3Cube::mod3(neu - old);
            coeff[i] = neu;
            for (int p = 0; p < F.Q; ++p)
                val[p] = (uint8_t)F3Cube::mod3(val[p] + dlt * contrib[i * F.Q + p]);
            int z2 = zeros();
            if (z2 < z || (z2 == z && rnd() % 5 == 0) || (z2 <= z + 3 && rnd() % 50 == 0)) {
                z = z2;
            } else {
                coeff[i] = old;
                int back = F3Cube::mod3(old - neu);
                for (int p = 0; p < F.Q; ++p)
                    val[p] = (uint8_t)F3Cube::mod3(val[p] + back * contrib[i * F.Q + p]);
            }
        }
        evalc();
        z = zeros();
        if (z < best_any) best_any = z;
        bool full = F.full_rank(val);
        if (full && z < best_full) {
            best_full = z;
            best_coeff = coeff;
            std::printf("new best full |Z|=%d sample=%d\n", z, s);
            std::fflush(stdout);
        }
        if (z <= 6 && full) {
            std::printf("FOUND |Z|=%d\n", z);
            std::printf("coeff:");
            for (int i = 0; i < n; ++i) std::printf(" %d", coeff[i]);
            std::printf("\nzeros:");
            for (int p = 0; p < F.Q; ++p) if (!val[p]) {
                std::printf(" (");
                for (int k = 0; k < R; ++k) std::printf("%d%s", F.pt(p,k), k+1==R?"":",");
                std::printf(")");
            }
            std::printf("\n");
            // write B table
            FILE* fp = std::fopen("B_hunt_found.txt", "w");
            for (int p = 0; p < F.Q; ++p) std::fprintf(fp, "%d%c", val[p], p+1==F.Q?'\n':' ');
            std::fclose(fp);
            return 0;
        }
    }
    std::printf("R=%d homog=%d samples=%d best_any=%d best_full=%d\n", R, homog, samples, best_any,
                best_full);
    if (!best_coeff.empty()) {
        coeff = best_coeff;
        evalc();
        std::printf("zeros:");
        for (int p = 0; p < F.Q; ++p)
            if (!val[p]) {
                std::printf(" (");
                for (int k = 0; k < R; ++k) std::printf("%d%s", F.pt(p, k), k + 1 == R ? "" : ",");
                std::printf(")");
            }
        std::printf("\n");
    }
    return best_full <= 6 ? 0 : 1;
}
