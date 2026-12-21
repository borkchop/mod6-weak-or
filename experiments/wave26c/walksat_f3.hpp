#pragma once
#include "anf.hpp"
#include <cstdint>
#include <random>
#include <vector>

// WalkSAT-style search for a degree-<=d polynomial F over F3 with F(0)=0
// and F(x) != 0 for every x in S. Returns true on success.
inline bool walksat_partner(int N, int d, const std::vector<int>& S,
                            std::vector<uint8_t>& Fout, int max_flips,
                            int restarts, std::mt19937& rng) {
    auto mons = monomials_upto(N, d);
    const int LIM = 1 << N;
    const int M = (int)mons.size();
    if (S.empty()) {
        Fout.assign(LIM, 0);
        return true;
    }
    std::uniform_int_distribution<int> C3(0, 2);
    std::uniform_real_distribution<double> U(0.0, 1.0);

    auto rebuild = [&](const std::vector<uint8_t>& coeff, std::vector<uint8_t>& val) {
        val.assign(LIM, 0);
        for (int x = 0; x < LIM; x++) val[x] = eval_f3_monomials((uint64_t)x, mons, coeff);
    };
    auto count_bad = [&](const std::vector<uint8_t>& val) {
        int bad = 0;
        for (int x : S)
            if (val[x] == 0) bad++;
        return bad;
    };

    std::vector<uint8_t> best_val;
    int best_bad = LIM;

    for (int rs = 0; rs < restarts; rs++) {
        std::vector<uint8_t> coeff(M), val;
        for (int i = 0; i < M; i++) coeff[i] = (uint8_t)C3(rng);
        rebuild(coeff, val);
        int bad = count_bad(val);
        for (int flip = 0; flip < max_flips && bad > 0; flip++) {
            // collect unsatisfied
            int pick = -1;
            int seen = 0;
            for (int x : S) {
                if (val[x] == 0) {
                    seen++;
                    if ((int)(rng() % seen) == 0) pick = x;
                }
            }
            if (pick < 0) break;

            // candidate monomials contained in pick
            std::vector<int> cand;
            for (int i = 0; i < M; i++)
                if (((uint64_t)pick & mons[i]) == mons[i]) cand.push_back(i);
            if (cand.empty()) break;

            int chosen = cand[rng() % cand.size()];
            uint8_t old = coeff[chosen];
            int best_delta_bad = 1e9;
            uint8_t best_neu = old;
            // evaluate both alternative values
            for (uint8_t neu = 0; neu < 3; neu++) {
                if (neu == old) continue;
                int delta = (int)neu - (int)old;
                int nb = 0;
                uint64_t m = mons[chosen];
                for (int x : S) {
                    uint8_t v = val[x];
                    if (((uint64_t)x & m) == m) {
                        int t = (int)v + delta;
                        t %= 3;
                        if (t < 0) t += 3;
                        v = (uint8_t)t;
                    }
                    if (v == 0) nb++;
                }
                if (nb < best_delta_bad) {
                    best_delta_bad = nb;
                    best_neu = neu;
                }
            }
            // noise: sometimes take a random alternative
            if (U(rng) < 0.15) {
                best_neu = (uint8_t)((old + 1 + (rng() & 1)) % 3);
                if (best_neu == old) best_neu = (uint8_t)((old + 1) % 3);
            }
            int delta = (int)best_neu - (int)old;
            coeff[chosen] = best_neu;
            uint64_t m = mons[chosen];
            for (int x = 0; x < LIM; x++) {
                if (((uint64_t)x & m) == m) {
                    int t = (int)val[x] + delta;
                    t %= 3;
                    if (t < 0) t += 3;
                    val[x] = (uint8_t)t;
                }
            }
            bad = count_bad(val);
        }
        if (bad < best_bad) {
            best_bad = bad;
            best_val = val;
        }
        if (bad == 0) {
            Fout = val;
            return true;
        }
    }
    if (!best_val.empty()) Fout = best_val;
    return best_bad == 0;
}
