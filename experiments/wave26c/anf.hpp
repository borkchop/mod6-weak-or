#pragma once
#include <cstdint>
#include <vector>
#include <algorithm>

inline int popcnt64(uint64_t x) { return __builtin_popcountll(x); }

inline int anf_degree_f2(std::vector<uint8_t> a, int n) {
    const int N = 1 << n;
    for (int i = 0; i < n; i++) {
        for (int mask = 0; mask < N; mask++) {
            if (mask & (1 << i)) a[mask] ^= a[mask ^ (1 << i)];
        }
    }
    int deg = 0;
    for (int mask = 0; mask < N; mask++)
        if (a[mask] & 1) deg = std::max(deg, popcnt64(mask));
    return deg;
}

inline int anf_degree_f3(std::vector<uint8_t> a, int n) {
    const int N = 1 << n;
    for (int i = 0; i < n; i++) {
        for (int mask = 0; mask < N; mask++) {
            if (mask & (1 << i)) {
                int v = (int)a[mask] - (int)a[mask ^ (1 << i)];
                v %= 3;
                if (v < 0) v += 3;
                a[mask] = (uint8_t)v;
            }
        }
    }
    int deg = 0;
    for (int mask = 0; mask < N; mask++)
        if (a[mask] % 3) deg = std::max(deg, popcnt64(mask));
    return deg;
}

// Evaluate multilinear F3 polynomial given coeffs on monomials encoded as bitmasks.
inline uint8_t eval_f3_monomials(uint64_t x, const std::vector<uint64_t>& mons,
                                const std::vector<uint8_t>& coeff) {
    int s = 0;
    for (size_t i = 0; i < mons.size(); i++) {
        if ((x & mons[i]) == mons[i]) s += coeff[i];
    }
    return (uint8_t)(s % 3);
}

inline uint8_t eval_f2_monomials(uint64_t x, const std::vector<uint64_t>& mons,
                                const std::vector<uint8_t>& coeff) {
    uint8_t s = 0;
    for (size_t i = 0; i < mons.size(); i++) {
        if ((x & mons[i]) == mons[i]) s ^= (coeff[i] & 1);
    }
    return s;
}

inline std::vector<uint64_t> monomials_upto(int n, int d) {
    std::vector<uint64_t> m;
    const uint64_t LIM = 1ull << n;
    for (uint64_t mask = 1; mask < LIM; mask++) {
        if (popcnt64(mask) <= d) m.push_back(mask);
    }
    return m;
}
