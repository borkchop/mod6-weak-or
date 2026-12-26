// Start from B = { alpha : alpha+(m-1) is a necklace }, force constant suffixes,
// then repeatedly toggle the bit that most reduces the cycle count
// (tie: smallest index). Report whether a single cycle is reached.
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
#include <algorithm>

using u64 = uint64_t;

static int M, N;
static u64 MN, MM;

static u64 ipow(int m, int n) {
    u64 r = 1;
    for (int i = 0; i < n; ++i) r *= (u64)m;
    return r;
}

static void decode_alpha(u64 idx, int* a) {
    for (int i = N - 2; i >= 0; --i) {
        a[i] = (int)(idx % (u64)M);
        idx /= (u64)M;
    }
}

static bool is_necklace_alpha_max(const int* a) {
    int L = N; // length of alpha+(m-1)
    int s[64];
    for (int i = 0; i < N - 1; ++i) s[i] = a[i];
    s[N - 1] = M - 1;
    for (int r = 1; r < L; ++r) {
        for (int i = 0; i < L; ++i) {
            int x = s[(i + r) % L];
            int y = s[i];
            if (x < y) return false;
            if (x > y) break;
        }
    }
    return true;
}

static int cycles_of(const std::vector<uint8_t>& B) {
    std::vector<int> succ(MN);
    for (u64 v = 0; v < MN; ++v) {
        u64 alpha = v % MM;
        int x1 = (int)(v / MM);
        int last = (x1 + (B[alpha] ? 1 : 0)) % M;
        succ[v] = (int)(alpha * (u64)M + (u64)last);
    }
    std::vector<uint8_t> seen(MN, 0);
    int c = 0;
    for (u64 s = 0; s < MN; ++s) {
        if (seen[s]) continue;
        ++c;
        u64 v = s;
        while (!seen[v]) {
            seen[v] = 1;
            v = (u64)succ[v];
        }
    }
    return c;
}

int main(int argc, char** argv) {
    M = std::atoi(argv[1]);
    N = std::atoi(argv[2]);
    int mode = (argc > 3) ? std::atoi(argv[3]) : 0; // 0 best, 1 lex
    MN = ipow(M, N);
    MM = ipow(M, N - 1);
    std::vector<uint8_t> B(MM, 0);
    int a[64];
    for (u64 i = 0; i < MM; ++i) {
        decode_alpha(i, a);
        bool cons = true;
        for (int k = 1; k < N - 1; ++k) if (a[k] != a[0]) cons = false;
        if (cons || is_necklace_alpha_max(a)) B[i] = 1;
    }
    int c = cycles_of(B);
    int start = c;
    int steps = 0;
    while (c > 1 && steps < 10000) {
        int chosen = -1;
        int best = c;
        for (u64 i = 0; i < MM; ++i) {
            B[i] ^= 1;
            int nc = cycles_of(B);
            B[i] ^= 1;
            if (mode == 1) {
                if (nc < c) { chosen = (int)i; best = nc; break; }
            } else {
                if (nc < best) { best = nc; chosen = (int)i; }
            }
        }
        if (chosen < 0) {
            std::cerr << "STUCK start=" << start << " cycles=" << c
                      << " steps=" << steps << " |B|=";
            int sz = 0; for (auto b: B) sz += b;
            std::cerr << sz << "\n";
            return 1;
        }
        B[chosen] ^= 1;
        c = best;
        ++steps;
    }
    int sz = 0; for (auto b: B) sz += b;
    std::cerr << (c == 1 ? "OK" : "LIMIT")
              << " start=" << start << " cycles=" << c
              << " steps=" << steps << " |B|=" << sz << "\n";
    if (c == 1) {
        for (u64 i = 0; i < MM; ++i) std::cout << char('0' + B[i]);
        std::cout << "\n";
    }
    return c == 1 ? 0 : 1;
}
