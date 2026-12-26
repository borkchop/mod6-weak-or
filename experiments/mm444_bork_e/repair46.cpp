// Local repair of a near rank-46 GF(2) scheme.
#include "gf2.hpp"
#include <chrono>
#include <iostream>

static int residual_scheme(const Scheme& S) { return brent_failures(S); }

static void random_residual_replace(Scheme& S, Rng& rng) {
    Tensor M, A;
    matmul_tensor(M);
    scheme_tensor(S, A);
    int pi = -1, pj = -1, pc = -1, seen = 0;
    for (int i = 0; i < 16; i++)
        for (int j = 0; j < 16; j++) {
            uint16_t d = (uint16_t)(M.s[i][j] ^ A.s[i][j]);
            for (int c = 0; c < 16; c++) if ((d >> c) & 1) {
                seen++;
                if (rng(seen) == 0) { pi = i; pj = j; pc = c; }
            }
        }
    if (pi < 0 || S.r == 0) return;
    int r = rng(S.r);
    S.u[r] = (uint16_t)(1u << pi);
    S.v[r] = (uint16_t)(1u << pj);
    S.w[r] = (uint16_t)(1u << pc);
}

int main(int argc, char** argv) {
    if (argc < 2) {
        std::cerr << "usage: repair46 scheme.sch [seconds]\n";
        return 1;
    }
    int seconds = argc > 2 ? std::atoi(argv[2]) : 90;
    Scheme S;
    if (!load_sch(argv[1], S)) return 1;
    drop_zeros(S);
    Rng rng(0xC0FFEEULL);
    Scheme bestS = S;
    int best = residual_scheme(S);
    std::cerr << "repair start rank=" << S.r << " residual=" << best << "\n";

    auto consider = [&](Scheme T, const char* why) {
        drop_zeros(T);
        int res = residual_scheme(T);
        if (res < best) {
            best = res;
            bestS = T;
            std::cerr << "improve residual=" << best << " via " << why << " rank=" << T.r << "\n";
            save_sch("certs/best_als_repair.sch", T, why);
        }
        return res;
    };

    // Exhaustive single-bit flips.
    for (int r = 0; r < S.r; r++)
        for (int axis = 0; axis < 3; axis++)
            for (int bit = 0; bit < 16; bit++) {
                Scheme T = bestS;
                if (r >= T.r) break;
                if (axis == 0) T.u[r] ^= (uint16_t)(1u << bit);
                else if (axis == 1) T.v[r] ^= (uint16_t)(1u << bit);
                else T.w[r] ^= (uint16_t)(1u << bit);
                consider(T, "bitflip");
                if (best == 0) goto done;
            }

    // Exhaustive 2-bit flips: the residual-16/18 plateaus are 1-flip local minima.
    {
        Scheme cur = bestS;
        int nbits = cur.r * 48;
        for (int a = 0; a < nbits && best > 0; a++) {
            for (int b = a + 1; b < nbits; b++) {
                Scheme T = cur;
                auto flip = [&](int k) {
                    int r = k / 48, rem = k % 48, axis = rem / 16, bit = rem % 16;
                    if (axis == 0) T.u[r] ^= (uint16_t)(1u << bit);
                    else if (axis == 1) T.v[r] ^= (uint16_t)(1u << bit);
                    else T.w[r] ^= (uint16_t)(1u << bit);
                };
                flip(a); flip(b);
                consider(T, "bitflip2");
                if (best == 0) goto done;
            }
        }
        std::cerr << "after 2-flip residual=" << best << "\n";
    }

    // Replace each column by a residual rank-1 atom.
    {
        Tensor M, A;
        matmul_tensor(M);
        scheme_tensor(bestS, A);
        std::vector<std::array<int,3>> atoms;
        for (int i = 0; i < 16; i++)
            for (int j = 0; j < 16; j++) {
                uint16_t d = (uint16_t)(M.s[i][j] ^ A.s[i][j]);
                for (int c = 0; c < 16; c++) if ((d >> c) & 1) atoms.push_back({i, j, c});
            }
        for (int r = 0; r < bestS.r; r++)
            for (auto& at : atoms) {
                Scheme T = bestS;
                T.u[r] = (uint16_t)(1u << at[0]);
                T.v[r] = (uint16_t)(1u << at[1]);
                T.w[r] = (uint16_t)(1u << at[2]);
                consider(T, "atom");
                if (best == 0) goto done;
            }
        std::cerr << "after atom replace residual=" << best << " atoms=" << atoms.size() << "\n";
    }

    // Random 3-bit flips.
    {
        Scheme cur = bestS;
        int nbits = cur.r * 48;
        auto flip = [&](Scheme& T, int k) {
            int r = k / 48, rem = k % 48, axis = rem / 16, bit = rem % 16;
            if (axis == 0) T.u[r] ^= (uint16_t)(1u << bit);
            else if (axis == 1) T.v[r] ^= (uint16_t)(1u << bit);
            else T.w[r] ^= (uint16_t)(1u << bit);
        };
        for (int t = 0; t < 400000 && best > 0; t++) {
            Scheme T = cur;
            int a = rng(nbits), b = rng(nbits), c = rng(nbits);
            if (a == b || a == c || b == c) continue;
            flip(T, a); flip(T, b); flip(T, c);
            consider(T, "bitflip3");
            if (best == 0) goto done;
        }
        std::cerr << "after 3-flip samples residual=" << best << "\n";
    }

    {
        auto t0 = std::chrono::steady_clock::now();
        int steps = 0;
        while (std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count() < seconds) {
            Scheme T = bestS;
            int mode = rng(6);
            if (mode == 0) random_residual_replace(T, rng);
            else if (mode == 1 && T.r) {
                int r = rng(T.r);
                T.u[r] = rng.nz16(); T.v[r] = rng.nz16(); T.w[r] = rng.nz16();
            } else if (mode == 2 && T.r) {
                int r = rng(T.r);
                T.u[r] ^= (uint16_t)(1u << rng(16));
            } else if (mode == 3 && T.r) {
                int r = rng(T.r);
                T.v[r] ^= (uint16_t)(1u << rng(16));
            } else if (mode == 4 && T.r) {
                int r = rng(T.r);
                T.w[r] ^= (uint16_t)(1u << rng(16));
            } else if (T.r >= 2) {
                random_flip(T, rng);
            }
            consider(T, "walk");
            steps++;
            if (best == 0) break;
            // Greedy descent from current best every so often.
            if ((steps & 255) == 0) {
                bool moved = true;
                while (moved && best > 0) {
                    moved = false;
                    Scheme cur = bestS;
                    for (int r = 0; r < cur.r && !moved; r++)
                        for (int axis = 0; axis < 3 && !moved; axis++)
                            for (int bit = 0; bit < 16; bit++) {
                                Scheme U = cur;
                                if (axis == 0) U.u[r] ^= (uint16_t)(1u << bit);
                                else if (axis == 1) U.v[r] ^= (uint16_t)(1u << bit);
                                else U.w[r] ^= (uint16_t)(1u << bit);
                                if (consider(U, "greedy") < best + 1 && residual_scheme(bestS) < residual_scheme(cur)) {
                                    moved = true;
                                    break;
                                }
                            }
                }
            }
        }
    }

done:
    int br = brent_failures(bestS);
    std::cerr << "repair done residual=" << best << " brent=" << br << " rank=" << bestS.r << "\n";
    save_sch("certs/best_als_repair.sch", bestS, "repair");
    if (br == 0 && bestS.r <= 46 && scheme_equals_matmul(bestS)) {
        save_sch("certs/VERIFIED_RANK_46.sch", bestS, "repair hit");
        save_json_scheme("certs/VERIFIED_RANK_46.json", bestS, "repair hit");
        return 0;
    }
    return 2;
}
