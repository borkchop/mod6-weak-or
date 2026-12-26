// F_16 arithmetic and the C5-centralizer restriction of <4,4,4> over GF(2).
#pragma once
#include <cstdint>
#include <stdexcept>
#include <vector>

// Matrices are 16-bit, bit (4*row+col).
namespace f16 {

inline int getb(uint16_t m, int i, int j) { return (m >> (4 * i + j)) & 1; }

inline uint16_t mmul(uint16_t a, uint16_t b) {
    uint16_t out = 0;
    for (int i = 0; i < 4; i++) {
        for (int j = 0; j < 4; j++) {
            int s = 0;
            for (int k = 0; k < 4; k++) s ^= getb(a, i, k) & getb(b, k, j);
            if (s) out |= (uint16_t)(1u << (4 * i + j));
        }
    }
    return out;
}

inline uint16_t mtrans(uint16_t a) {
    uint16_t t = 0;
    for (int i = 0; i < 4; i++)
        for (int j = 0; j < 4; j++)
            if (getb(a, i, j)) t |= (uint16_t)(1u << (4 * j + i));
    return t;
}

inline uint16_t mid() {
    return (1u << 0) | (1u << 5) | (1u << 10) | (1u << 15);
}

inline uint16_t minv(uint16_t a) {
    uint16_t rows[4];
    for (int i = 0; i < 4; i++)
        rows[i] = (uint16_t)(((a >> (4 * i)) & 0xF) | ((1u << i) << 4));
    for (int col = 0; col < 4; col++) {
        int piv = -1;
        for (int r = col; r < 4; r++)
            if ((rows[r] >> col) & 1) { piv = r; break; }
        if (piv < 0) throw std::runtime_error("singular");
        std::swap(rows[col], rows[piv]);
        for (int r = 0; r < 4; r++)
            if (r != col && ((rows[r] >> col) & 1)) rows[r] ^= rows[col];
    }
    uint16_t inv = 0;
    for (int i = 0; i < 4; i++)
        inv |= (uint16_t)(((rows[i] >> 4) & 0xF) << (4 * i));
    return inv;
}

inline int mrank(uint16_t m) {
    uint16_t rows[4];
    for (int i = 0; i < 4; i++) rows[i] = (m >> (4 * i)) & 0xF;
    int r = 0;
    for (int col = 0; col < 4; col++) {
        int piv = -1;
        for (int i = r; i < 4; i++)
            if ((rows[i] >> col) & 1) { piv = i; break; }
        if (piv < 0) continue;
        std::swap(rows[r], rows[piv]);
        for (int i = 0; i < 4; i++)
            if (i != r && ((rows[i] >> col) & 1)) rows[i] ^= rows[r];
        r++;
    }
    return r;
}

inline int pair(uint16_t u, uint16_t a) {
    return __builtin_parity((unsigned)(u & a));
}

// Companion of x^4 + x + 1.
inline uint16_t companion_singer() {
    // [0 0 0 1]
    // [1 0 0 1]
    // [0 1 0 0]
    // [0 0 1 0]
    uint16_t m = 0;
    m |= 1u << (4 * 1 + 0);
    m |= 1u << (4 * 2 + 1);
    m |= 1u << (4 * 3 + 2);
    m |= 1u << (4 * 0 + 3);
    m |= 1u << (4 * 1 + 3);
    return m;
}

inline uint16_t mpow(uint16_t a, int e) {
    uint16_t r = mid();
    while (e) {
        if (e & 1) r = mmul(r, a);
        a = mmul(a, a);
        e >>= 1;
    }
    return r;
}

struct Action {
    uint16_t T, Tinv, Tt, Ttinv;
    uint16_t K[16];     // F_2[T] power basis span, index = coordinate mask
    uint16_t UV[16];    // F_2[T^T] power basis span
    Action() {
        uint16_t S = companion_singer();
        T = mpow(S, 3);
        Tinv = minv(T);
        Tt = mtrans(T);
        Ttinv = minv(Tt);
        auto fill = [](uint16_t gen, uint16_t* out) {
            uint16_t basis[4];
            uint16_t p = mid();
            for (int i = 0; i < 4; i++) {
                basis[i] = p;
                p = mmul(p, gen);
            }
            for (int mask = 0; mask < 16; mask++) {
                uint16_t v = 0;
                for (int i = 0; i < 4; i++)
                    if ((mask >> i) & 1) v ^= basis[i];
                out[mask] = v;
            }
        };
        fill(T, K);
        fill(Tt, UV);
    }

    uint16_t dual_U(uint16_t M) const {
        return mmul(mmul(Ttinv, M), Tt);
    }
    uint16_t dual_W(uint16_t M) const {
        return mmul(mmul(T, M), Tinv);
    }

    int coord_K(uint16_t M) const {
        for (int mask = 0; mask < 16; mask++)
            if (K[mask] == M) return mask;
        return -1;
    }
    int functional_UV(uint16_t M) const {
        int mask = 0;
        for (int i = 0; i < 4; i++)
            if (pair(M, K[1 << i])) mask |= 1 << i;
        return mask;
    }
};

}  // namespace f16
