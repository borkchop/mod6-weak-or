// Deterministic local search for one Hamiltonian bump set of SB(m, n).
// Prints the bump bitstring on success.
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
#include <random>
#include <cmath>

using u64 = uint64_t;

static int M, N;
static u64 MN, MM;

static u64 ipow(int m, int n) {
    u64 r = 1;
    for (int i = 0; i < n; ++i) r *= (u64)m;
    return r;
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

static void decode_alpha(u64 idx, int* a) {
    int len = N - 1;
    for (int i = len - 1; i >= 0; --i) {
        a[i] = (int)(idx % (u64)M);
        idx /= (u64)M;
    }
}

static bool constant_alpha(u64 idx) {
    int a[64];
    decode_alpha(idx, a);
    for (int i = 1; i < N - 1; ++i) if (a[i] != a[0]) return false;
    return true;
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
            int x = s[(i + r) % L];
            int y = s[i];
            if (x < y) return false;
            if (x > y) break;
        }
    }
    return true;
}

int main(int argc, char** argv) {
    M = std::atoi(argv[1]);
    N = std::atoi(argv[2]);
    int seed = argc > 3 ? std::atoi(argv[3]) : 1;
    int steps = argc > 4 ? std::atoi(argv[4]) : 200000;
    MN = ipow(M, N);
    MM = ipow(M, N - 1);
    std::mt19937 rng(seed);
    std::vector<uint8_t> B(MM);
    for (u64 i = 0; i < MM; ++i) {
        // Start near the necklace rule, with a seed-dependent perturbation.
        bool base = constant_alpha(i) || neck_endmax(i);
        if ((int)(rng() % 20) == 0) base = !base;
        if (constant_alpha(i)) base = true;
        B[i] = base ? 1 : 0;
    }
    int cur = cycles_of(B);
    double temp = 2.5;
    for (int step = 0; step < steps; ++step) {
        u64 i = rng() % MM;
        if (constant_alpha(i)) continue;
        B[i] ^= 1;
        int nxt = cycles_of(B);
        bool accept = nxt <= cur;
        if (!accept) {
            double u = (rng() % 1000000) / 1000000.0;
            // cheap Metropolis
            double diff = (double)(cur - nxt);
            accept = u < std::exp(diff / temp);
        }
        if (accept) {
            cur = nxt;
            if (cur == 1) {
                for (u64 j = 0; j < MM; ++j) std::cout << char('0' + B[j]);
                std::cout << "\n";
                return 0;
            }
        } else {
            B[i] ^= 1;
        }
        temp *= 0.9995;
        if (temp < 0.05) temp = 0.05;
    }
    std::cerr << "FAIL best_cycles=" << cur << "\n";
    return 1;
}
