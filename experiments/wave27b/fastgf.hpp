#pragma once
#include "common.hpp"

struct FastGF {
    int n = 0;
    u64 mod = 0, mask = 0, low = 0;
    u64 sqbit[64]{};

    void init(int n_, u64 mod_) {
        n = n_;
        mod = mod_;
        mask = (1ULL << n) - 1;
        low = mod & mask;
        GF2 slow{n, mod, mask};
        for (int i = 0; i < n; ++i) sqbit[i] = slow.sqr(1ULL << i);
    }
    u64 sqr(u64 a) const {
        u64 r = 0;
        while (a) {
            int i = __builtin_ctzll(a);
            r ^= sqbit[i];
            a &= a - 1;
        }
        return r;
    }
    u64 mulx(u64 a) const {
        bool hi = a & (1ULL << (n - 1));
        a = (a << 1) & mask;
        if (hi) a ^= low;
        return a;
    }
    u64 mul(u64 a, u64 b) const {
        u64 r = 0;
        while (b) {
            if (b & 1) r ^= a;
            b >>= 1;
            a = mulx(a);
        }
        return r;
    }
    int trace(u64 a) const {
        u64 t = 0, x = a;
        for (int i = 0; i < n; ++i) {
            t ^= x;
            x = sqr(x);
        }
        return (int)(t & 1);
    }
    int tr_pow(u64 z, int e) const {
        u64 p = 1, b = z;
        int ee = e;
        while (ee) {
            if (ee & 1) p = mul(p, b);
            b = mul(b, b);
            ee >>= 1;
        }
        return trace(p);
    }
    int tr7(u64 z) const {
        u64 z2 = sqr(z);
        u64 z4 = sqr(z2);
        return trace(mul(z, mul(z2, z4)));
    }
    int tr15(u64 z) const {
        u64 z2 = sqr(z);
        u64 z4 = sqr(z2);
        u64 z8 = sqr(z4);
        return trace(mul(mul(z, z2), mul(z4, z8)));
    }
};
