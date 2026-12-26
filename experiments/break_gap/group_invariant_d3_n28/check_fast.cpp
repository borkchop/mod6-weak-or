// Fast 2^N evaluator for degree-<=3 pairs (q over F2, b over F3).
// Input polynomial file:
//   n
//   nmon
//   mask qcoeff bcoeff
//
// Usage:
//   check_fast poly.txt
//   check_fast poly.txt hunt K
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>
#ifdef _OPENMP
#include <omp.h>
#endif

using std::uint32_t;
using std::uint64_t;
using std::uint8_t;

static void die(const std::string &msg) {
    std::cerr << msg << "\n";
    std::exit(2);
}

int main(int argc, char **argv) {
    if (argc < 2) die("usage: check_fast poly.txt [hunt K]");
    std::ifstream in(argv[1]);
    if (!in) die(std::string("cannot open ") + argv[1]);
    int n = 0, nmon = 0;
    in >> n >> nmon;
    if (!in || n < 1 || n > 28) die("bad n");
    const uint64_t NP = 1ULL << n;
    const uint64_t NW = NP >> 6;
    std::vector<uint64_t> qbits(NW, 0);
    std::vector<uint8_t> b(NP, 0);
    for (int i = 0; i < nmon; i++) {
        uint32_t mask;
        int qc, bc;
        in >> mask >> qc >> bc;
        if (!in) die("truncated polynomial");
        if (mask == 0 || mask >= NP) die("bad mask");
        int wt = __builtin_popcount(mask);
        if (wt < 1 || wt > 3) die("monomial weight out of range");
        if (qc & 1) qbits[mask >> 6] |= 1ULL << (mask & 63);
        b[mask] = uint8_t((bc % 3 + 3) % 3);
    }

    // Bitsliced F2 zeta transform.
    for (int i = 0; i < n; i++) {
        if (i < 6) {
            const uint64_t step = 1ULL << i;
            const uint64_t mask = (i == 0 ? 0x5555555555555555ULL :
                                   i == 1 ? 0x3333333333333333ULL :
                                   i == 2 ? 0x0F0F0F0F0F0F0F0FULL :
                                   i == 3 ? 0x00FF00FF00FF00FFULL :
                                   i == 4 ? 0x0000FFFF0000FFFFULL :
                                            0x00000000FFFFFFFFULL);
#ifdef _OPENMP
#pragma omp parallel for schedule(static)
#endif
            for (uint64_t w = 0; w < NW; w++) {
                qbits[w] ^= (qbits[w] & mask) << step;
            }
        } else {
            const uint64_t step = 1ULL << (i - 6);
#ifdef _OPENMP
#pragma omp parallel for schedule(static)
#endif
            for (uint64_t w = 0; w < NW; w++) {
                if (w & step) qbits[w] ^= qbits[w ^ step];
            }
        }
    }

    // F3 zeta transform.
    for (int i = 0; i < n; i++) {
        const uint64_t bit = 1ULL << i;
#ifdef _OPENMP
#pragma omp parallel for schedule(static)
#endif
        for (uint64_t base = 0; base < NP; base += (bit << 1)) {
            uint8_t *hi = b.data() + base + bit;
            uint8_t *lo = b.data() + base;
            for (uint64_t t = 0; t < bit; t++) {
                uint8_t s = uint8_t(hi[t] + lo[t]);
                hi[t] = uint8_t(s >= 3 ? s - 3 : s);
            }
        }
    }

    const bool hunt = argc >= 3 && std::string(argv[2]) == "hunt";
    int cap = hunt && argc >= 4 ? std::atoi(argv[3]) : 0;
    uint64_t viol = 0;
    uint64_t first = 0;
    std::vector<uint32_t> samples;

    auto qval = [&](uint64_t x) -> int {
        return int((qbits[x >> 6] >> (x & 63)) & 1ULL);
    };

    if (!hunt) {
#ifdef _OPENMP
#pragma omp parallel
        {
            uint64_t vloc = 0, floc = 0;
#pragma omp for schedule(static)
            for (uint64_t x = 1; x < NP; x++) {
                if (qval(x) == 0 && b[x] == 0) {
                    vloc++;
                    if (floc == 0) floc = x;
                }
            }
#pragma omp critical
            {
                viol += vloc;
                if (floc && (first == 0 || floc < first)) first = floc;
            }
        }
#else
        for (uint64_t x = 1; x < NP; x++) {
            if (qval(x) == 0 && b[x] == 0) {
                viol++;
                if (!first) first = x;
            }
        }
#endif
    } else {
        // Collect up to `cap` violators, preferring a spread of weights.
        std::vector<std::vector<uint32_t>> bywt(n + 1);
        for (uint64_t x = 1; x < NP; x++) {
            if (qval(x) == 0 && b[x] == 0) {
                viol++;
                if (!first) first = x;
                int w = __builtin_popcountll(x);
                if ((int)bywt[w].size() < cap) bywt[w].push_back(uint32_t(x));
            }
        }
        // Round-robin across weights so the master sees diverse profiles.
        std::vector<int> idx(n + 1, 0);
        bool progress = true;
        while ((int)samples.size() < cap && progress) {
            progress = false;
            for (int w = 1; w <= n && (int)samples.size() < cap; w++) {
                if (idx[w] < (int)bywt[w].size()) {
                    samples.push_back(bywt[w][idx[w]++]);
                    progress = true;
                }
            }
        }
    }

    std::cout << "n=" << n << " points=" << (NP - 1) << " violations=" << viol;
    if (viol) {
        std::cout << " first=" << first
                  << " weight=" << __builtin_popcountll(first);
    }
    std::cout << "\n";
    if (hunt) {
        for (uint32_t x : samples) std::cout << "viol " << x << "\n";
    }
    return viol == 0 ? 0 : 1;
}
