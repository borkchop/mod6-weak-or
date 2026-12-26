// Repair from the necklace rule, then anneal from the resulting bump set.
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <random>
#include <vector>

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

static bool neck_endmax(u64 idx) {
    int a[64];
    decode_alpha(idx, a);
    int len = N - 1;
    int s[64];
    for (int i = 0; i < len; ++i) s[i] = a[i];
    s[len] = M - 1;
    int L = len + 1;
    for (int r = 1; r < L; ++r) {
        for (int i = 0; i < L; ++i) {
            int x = s[(i + r) % L], y = s[i];
            if (x < y) return false;
            if (x > y) break;
        }
    }
    return true;
}

static bool constant_alpha(u64 idx) {
    int a[64];
    decode_alpha(idx, a);
    for (int i = 1; i < N - 1; ++i) if (a[i] != a[0]) return false;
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
    int seed = argc > 3 ? std::atoi(argv[3]) : 1;
    int steps = argc > 4 ? std::atoi(argv[4]) : 100000;
    MN = ipow(M, N);
    MM = ipow(M, N - 1);
    std::vector<uint8_t> B(MM, 0);
    for (u64 i = 0; i < MM; ++i)
        if (constant_alpha(i) || neck_endmax(i)) B[i] = 1;

    int c = cycles_of(B);
    // Greedy best-toggle repair, capped.
    for (int step = 0; step < 30 && c > 1; ++step) {
        int chosen = -1, best = c;
        for (u64 i = 0; i < MM; ++i) {
            B[i] ^= 1;
            int nc = cycles_of(B);
            B[i] ^= 1;
            if (nc < best) { best = nc; chosen = (int)i; }
        }
        if (chosen < 0) break;
        B[chosen] ^= 1;
        c = best;
    }
    if (c == 1) {
        for (u64 i = 0; i < MM; ++i) std::cout << char('0' + B[i]);
        std::cout << "\n";
        return 0;
    }

    std::mt19937 rng(seed);
    int cur = c;
    double temp = 1.5;
    std::vector<uint8_t> bestB = B;
    int bestC = cur;
    for (int step = 0; step < steps; ++step) {
        u64 i = rng() % MM;
        if (constant_alpha(i)) continue;
        B[i] ^= 1;
        int nxt = cycles_of(B);
        bool accept = nxt <= cur;
        if (!accept) {
            double u = (rng() % 1000000) / 1000000.0;
            accept = u < std::exp((cur - nxt) / temp);
        }
        if (accept) {
            cur = nxt;
            if (cur < bestC) { bestC = cur; bestB = B; }
            if (cur == 1) {
                for (u64 j = 0; j < MM; ++j) std::cout << char('0' + B[j]);
                std::cout << "\n";
                return 0;
            }
        } else {
            B[i] ^= 1;
        }
        temp *= 0.9997;
        if (temp < 0.05) temp = 0.05;
    }
    std::cerr << "FAIL best_cycles=" << bestC << "\n";
    return 1;
}
