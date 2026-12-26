// Find the lexicographically smallest Hamiltonian bump bitstring for SB(m,3).
// Bit i corresponds to alpha index i in mixed radix (y,z) with z fastest.
// Lex order is on the bitstring b0 b1 ... b_{m^2-1}.
#include <cstdint>
#include <iostream>
#include <vector>
#include <string>

using u64 = uint64_t;

static bool is_ham(int m, u64 mask) {
    int N = m * m * m;
    int L = m * m;
    std::vector<uint8_t> seen(N, 0);
    int v = 0;
    for (int step = 0; step < N; ++step) {
        if (seen[v]) return false;
        seen[v] = 1;
        int x = v / L;
        int alpha = v % L;
        int bump = (int)((mask >> alpha) & 1ULL);
        int last = (x + bump) % m;
        v = alpha * m + last;
    }
    return v == 0;
}

int main(int argc, char** argv) {
    int m = std::atoi(argv[1]);
    int L = m * m;
    if (L > 25) {
        std::cerr << "too big\n";
        return 2;
    }
    u64 total = 1ULL << L;
    std::string best;
    u64 bestmask = 0;
    u64 hits = 0;
    for (u64 mask = 0; mask < total; ++mask) {
        if (!is_ham(m, mask)) continue;
        ++hits;
        std::string bits;
        bits.resize(L);
        for (int i = 0; i < L; ++i) bits[i] = ((mask >> i) & 1ULL) ? '1' : '0';
        if (best.empty() || bits < best) {
            best = bits;
            bestmask = mask;
        }
    }
    std::cout << "hits " << hits << "\n" << best << "\n";
    for (int y = 0; y < m; ++y) {
        for (int z = 0; z < m; ++z) std::cout << (best[y * m + z] == '1' ? 'B' : '.');
        std::cout << "\n";
    }
    return 0;
}
