// Finite-field arithmetic for Wave 26C. Header-only, exact, no floating point.
#pragma once
#include <cstdint>
#include <stdexcept>
#include <vector>

struct GF2k {
    int k;
    uint32_t mod; // primitive polynomial, bit k set
    uint32_t mask;
    std::vector<uint32_t> exp; // exp[i] = g^i, length 2*(2^k-1)
    std::vector<int> log;     // log[0] unused

    explicit GF2k(int k_) : k(k_) {
        static const uint32_t PRIM[] = {
            0, 0,
            0b111,            // x^2+x+1
            0b1011,           // x^3+x+1
            0b10011,          // x^4+x+1
            0b100101,         // x^5+x^2+1
            0b1000011,        // x^6+x+1
            0b10000011,       // x^7+x+1
            0b100011101,      // x^8+x^4+x^3+x^2+1
            0b1000010001,     // x^9+x^4+1
            0b10000001001,    // x^10+x^3+1
            0b100000000101,   // x^11+x^2+1
            0b1000001010011,  // x^12+x^6+x^4+x+1
        };
        if (k < 2 || k > 12) throw std::runtime_error("GF2k k");
        mod = PRIM[k];
        mask = (1u << k) - 1;
        int n = (1 << k) - 1;
        exp.assign(2 * n, 0);
        log.assign(1 << k, -1);
        uint32_t x = 1;
        for (int i = 0; i < n; i++) {
            exp[i] = x;
            log[x] = i;
            x <<= 1;
            if (x & (1u << k)) x ^= mod;
            x &= mask;
        }
        for (int i = 0; i < n; i++) exp[i + n] = exp[i];
        if (x != 1) throw std::runtime_error("not primitive");
    }

    uint32_t mul(uint32_t a, uint32_t b) const {
        if (!a || !b) return 0;
        int n = (1 << k) - 1;
        return exp[log[a] + log[b]];
    }
    uint32_t sqr(uint32_t a) const { return mul(a, a); }
    uint32_t pow(uint32_t a, uint64_t e) const {
        if (e == 0) return 1;
        if (!a) return 0;
        int n = (1 << k) - 1;
        int ee = (int)(e % (uint64_t)n);
        return exp[(log[a] * ee) % n];
    }
    uint32_t inv(uint32_t a) const {
        if (!a) throw std::runtime_error("inv0");
        int n = (1 << k) - 1;
        return exp[n - log[a]];
    }
    // Absolute trace to F2.
    uint32_t trace(uint32_t a) const {
        uint32_t t = 0, x = a;
        for (int i = 0; i < k; i++) {
            t ^= x;
            x = sqr(x);
        }
        return t & 1u;
    }
    // Norm to F2 is 1 iff a != 0.
    uint32_t norm(uint32_t a) const { return a ? 1u : 0u; }
};

struct GF3l {
    int l;
    int mod[8]; // coefficients of monic irr, mod[l]=1, length l+1
    int Q;      // 3^l
    std::vector<int> exp, log;

    static int ipow3(int l) {
        int q = 1;
        while (l--) q *= 3;
        return q;
    }

    // Encode polynomial digits base 3, low digit constant term.
    static int encode(const int* c, int l) {
        int v = 0, p = 1;
        for (int i = 0; i < l; i++) {
            v += c[i] * p;
            p *= 3;
        }
        return v;
    }
    void decode(int v, int* c) const {
        for (int i = 0; i < l; i++) {
            c[i] = v % 3;
            v /= 3;
        }
    }

    explicit GF3l(int l_) : l(l_) {
        // monic irreducibles, low-to-high, last coeff 1
        // l=1: x
        // l=2: x^2+1
        // l=3: x^3+2x+1
        // l=4: x^4+x+2
        // l=5: x^5+2x+1
        static const int IRR[6][6] = {
            {0},
            {0, 1},
            {1, 0, 1},
            {1, 2, 0, 1},
            {2, 1, 0, 0, 1},
            {1, 2, 0, 0, 0, 1},
        };
        if (l < 1 || l > 5) throw std::runtime_error("GF3l l");
        for (int i = 0; i <= l; i++) mod[i] = IRR[l][i];
        Q = ipow3(l);
        // Build mul via schoolbook; find a generator by search.
        exp.assign(2 * (Q - 1), 0);
        log.assign(Q, -1);
        auto mul_raw = [&](int a, int b) {
            int A[8] = {0}, B[8] = {0}, C[16] = {0};
            decode(a, A);
            decode(b, B);
            for (int i = 0; i < l; i++)
                for (int j = 0; j < l; j++)
                    C[i + j] = (C[i + j] + A[i] * B[j]) % 3;
            for (int i = 2 * l - 2; i >= l; i--) {
                int f = C[i];
                if (!f) continue;
                // subtract f * x^{i-l} * mod
                for (int j = 0; j <= l; j++) {
                    C[i - l + j] = (C[i - l + j] - f * mod[j]) % 3;
                    if (C[i - l + j] < 0) C[i - l + j] += 3;
                }
            }
            return encode(C, l);
        };
        // store mul table lazily through a lambda capture is hard; recompute.
        // Find generator
        int gen = -1;
        for (int g = 2; g < Q && gen < 0; g++) {
            int x = 1;
            bool ok = true;
            std::vector<char> seen(Q, 0);
            for (int i = 0; i < Q - 1; i++) {
                if (seen[x]) {
                    ok = false;
                    break;
                }
                seen[x] = 1;
                x = mul_raw(x, g);
            }
            if (ok && x == 1) gen = g;
        }
        if (gen < 0) throw std::runtime_error("no generator");
        int x = 1;
        for (int i = 0; i < Q - 1; i++) {
            exp[i] = x;
            log[x] = i;
            x = mul_raw(x, gen);
        }
        for (int i = 0; i < Q - 1; i++) exp[i + Q - 1] = exp[i];
    }

    int add(int a, int b) const {
        int A[8], B[8], C[8];
        decode(a, A);
        decode(b, B);
        for (int i = 0; i < l; i++) C[i] = (A[i] + B[i]) % 3;
        return encode(C, l);
    }
    int mul(int a, int b) const {
        if (!a || !b) return 0;
        return exp[log[a] + log[b]];
    }
    int pow(int a, int e) const {
        if (e == 0) return 1;
        if (!a) return 0;
        int n = Q - 1;
        e %= n;
        if (e < 0) e += n;
        return exp[(log[a] * e) % n];
    }
    int trace(int a) const {
        // Tr(a) = a + a^3 + ... + a^{3^{l-1}} lands in F3 = {0,1,2}.
        int t = 0;
        int x = a;
        for (int i = 0; i < l; i++) {
            t = add(t, x);
            x = pow(x, 3);
        }
        return t; // encodings of F3 elements are 0,1,2
    }
    // Quadratic character / norm-to-F3 related: a^{(Q-1)/2} in {0,1,2}.
    int quadratic_char(int a) const {
        if (!a) return 0;
        return pow(a, (Q - 1) / 2);
    }
    int norm(int a) const {
        if (!a) return 0;
        return pow(a, (Q - 1) / 2);
    }
};
