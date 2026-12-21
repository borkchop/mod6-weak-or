#pragma once
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <ctime>
#include <random>
#include <vector>

using u64 = uint64_t;
using u128 = unsigned __int128;

static int C2[80][80];
static int C3[80][80];

inline void init_binom() {
    for (int n = 0; n < 80; ++n) {
        C2[n][0] = C3[n][0] = 1;
        for (int k = 1; k <= n; ++k) {
            C2[n][k] = (C2[n - 1][k - 1] + C2[n - 1][k]) & 1;
            C3[n][k] = (C3[n - 1][k - 1] + C3[n - 1][k]) % 3;
        }
        for (int k = n + 1; k < 80; ++k) C2[n][k] = C3[n][k] = 0;
    }
}

inline int wt(u64 x) { return __builtin_popcountll(x); }

inline int eval_sym2(const int* a, int d, int w) {
    int s = 0;
    for (int k = 1; k <= d && k <= w; ++k) s ^= (a[k] & 1) & C2[w][k];
    return s;
}
inline int eval_sym3(const int* b, int d, int w) {
    int s = 0;
    for (int k = 1; k <= d && k <= w; ++k) s += b[k] * C3[w][k];
    s %= 3;
    if (s < 0) s += 3;
    return s;
}

struct GF2 {
    int n = 0;
    u64 mod = 0, mask = 0;
    u64 mul(u64 a, u64 b) const {
        u64 r = 0;
        while (b) {
            if (b & 1) r ^= a;
            b >>= 1;
            bool hi = a & (1ULL << (n - 1));
            a <<= 1;
            if (n < 64) a &= mask;
            if (hi) a ^= (mod & mask);
        }
        return r;
    }
    u64 sqr(u64 a) const { return mul(a, a); }
    u64 pow(u64 a, u64 e) const {
        u64 r = 1;
        while (e) {
            if (e & 1) r = mul(r, a);
            a = sqr(a);
            e >>= 1;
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
    int trace_pow(u64 z, int e) const { return trace(pow(z, (u64)e)); }
    int trace_lincomb(u64 z, const u64* c, const int* e, int t) const {
        int s = 0;
        for (int i = 0; i < t; ++i) {
            if (!c[i] && e[i] != 0) continue;
            u64 term = c[i] ? mul(c[i], pow(z, (u64)e[i])) : pow(z, (u64)e[i]);
            if (!c[i]) continue;
            s ^= trace(term);
        }
        return s;
    }
};

inline int deg_u128(u128 p) {
    if (!p) return -1;
    int d = 0;
    while (p >> (d + 1)) ++d;
    return d;
}
inline u128 reduce_u128(u128 a, u64 mod, int n) {
    while (deg_u128(a) >= n) a ^= (u128)mod << (deg_u128(a) - n);
    return a;
}
inline u128 gcd_u128(u128 a, u128 b) {
    while (b) {
        while (a && deg_u128(a) >= deg_u128(b))
            a ^= b << (deg_u128(a) - deg_u128(b));
        std::swap(a, b);
    }
    return a;
}
inline bool irreducible(u64 mod, int n) {
    auto powmod_x = [&](int e2) {
        u128 r = 2;
        for (int i = 0; i < e2; ++i) {
            u128 sq = 0;
            for (int b = 0; b <= n; ++b)
                if (r & ((u128)1 << b)) sq ^= (u128)1 << (2 * b);
            r = reduce_u128(sq, mod, n);
        }
        return r;
    };
    if (powmod_x(n) != 2) return false;
    int m = n;
    for (int p = 2; p * p <= m; ++p) {
        if (m % p == 0) {
            while (m % p == 0) m /= p;
            if (gcd_u128(mod, powmod_x(n / p) ^ 2) != 1) return false;
        }
    }
    if (m > 1 && gcd_u128(mod, powmod_x(n / m) ^ 2) != 1) return false;
    return true;
}

inline double now_sec() {
    timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return ts.tv_sec + ts.tv_nsec * 1e-9;
}
