// Fast bump-set engine for Knuth's SB(m, n).
// Compile: g++ -O3 -std=c++17 -o sb_core sb_core.cpp
//
// Encoding: a string x1 x2 ... xn is the integer
//   (...((x1)*m + x2)*m + ...)*m + xn
// so the last symbol is the least-significant digit.
//
// A bump set Bsubseteq Z_m^{n-1} is a bitvector of length m^{n-1}.
// Index of alpha = (a1,...,a_{n-1}) is the same mixed-radix encoding.
//
// Successor (Li / Knuth Ex. 223(e)):
//   f(x1 x2 ... xn) = x2 ... xn  (x1 + [x2...xn in B])  mod m
//
// Modes are selected by argv[1].

#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>

using u64 = uint64_t;

static int g_m, g_n;
static u64 g_mn;       // m^n
static u64 g_mnm1;     // m^{n-1}
static std::vector<uint8_t> g_B;  // size m^{n-1}

static u64 ipow(int m, int n) {
    u64 r = 1;
    for (int i = 0; i < n; ++i) r *= (u64)m;
    return r;
}

static void decode(u64 v, int m, int n, int* out) {
    for (int i = n - 1; i >= 0; --i) {
        out[i] = (int)(v % (u64)m);
        v /= (u64)m;
    }
}

static u64 encode(const int* a, int m, int n) {
    u64 v = 0;
    for (int i = 0; i < n; ++i) v = v * (u64)m + (u64)a[i];
    return v;
}

static u64 succ(u64 v) {
    // v = x1 * m^{n-1} + alpha, alpha = x2...xn
    u64 alpha = v % g_mnm1;
    int x1 = (int)(v / g_mnm1);
    int bump = g_B[alpha] ? 1 : 0;
    int last = (x1 + bump) % g_m;
    return alpha * (u64)g_m + (u64)last;
}

static bool is_single_cycle() {
    std::vector<uint8_t> seen(g_mn, 0);
    u64 v = 0;
    for (u64 i = 0; i < g_mn; ++i) {
        if (seen[v]) return false;
        seen[v] = 1;
        v = succ(v);
    }
    return v == 0;
}

static int cycle_count() {
    std::vector<uint8_t> seen(g_mn, 0);
    int cycles = 0;
    for (u64 s = 0; s < g_mn; ++s) {
        if (seen[s]) continue;
        ++cycles;
        u64 v = s;
        while (!seen[v]) {
            seen[v] = 1;
            v = succ(v);
        }
    }
    return cycles;
}

static void load_B_from_bits(const std::string& bits) {
    if (bits.size() != g_mnm1) {
        std::cerr << "B bitstring length " << bits.size()
                  << " != " << g_mnm1 << "\n";
        std::exit(2);
    }
    g_B.assign(g_mnm1, 0);
    for (u64 i = 0; i < g_mnm1; ++i) g_B[i] = bits[i] == '1';
}

static void setup(int m, int n) {
    g_m = m;
    g_n = n;
    g_mn = ipow(m, n);
    g_mnm1 = ipow(m, n - 1);
    g_B.assign(g_mnm1, 0);
}

// Count Hamiltonian bump sets by enumerating all 2^{m^{n-1}} subsets.
// Only feasible for tiny m^{n-1}.
static u64 count_hamiltonian(int m, int n) {
    setup(m, n);
    if (g_mnm1 > 25) {
        std::cerr << "m^{n-1} too large to enumerate\n";
        std::exit(2);
    }
    u64 total = 1ULL << g_mnm1;
    u64 hits = 0;
    for (u64 mask = 0; mask < total; ++mask) {
        for (u64 i = 0; i < g_mnm1; ++i) g_B[i] = (mask >> i) & 1ULL;
        if (is_single_cycle()) ++hits;
    }
    return hits;
}

// Necklace id: minimum encoding among rotations.
static u64 necklace_id(u64 v, int m, int n) {
    int a[32], b[32];
    decode(v, m, n, a);
    u64 best = v;
    for (int r = 1; r < n; ++r) {
        for (int i = 0; i < n; ++i) b[i] = a[(i + r) % n];
        u64 e = encode(b, m, n);
        if (e < best) best = e;
    }
    return best;
}

static void fiber_report(int m, int n) {
    setup(m, n);
    u64 fibers = g_mnm1;
    u64 mixed = 0;  // fibers whose m members are not in m distinct necklaces
    u64 max_share = 1;
    for (u64 alpha = 0; alpha < fibers; ++alpha) {
        std::vector<u64> ids;
        ids.reserve(m);
        for (int c = 0; c < m; ++c) {
            u64 v = alpha * (u64)m + (u64)c;
            ids.push_back(necklace_id(v, m, n));
        }
        std::sort(ids.begin(), ids.end());
        u64 distinct = 1;
        u64 run = 1;
        for (int i = 1; i < m; ++i) {
            if (ids[i] == ids[i - 1]) {
                ++run;
                if (run > max_share) max_share = run;
            } else {
                ++distinct;
                run = 1;
            }
        }
        if ((int)distinct != m) ++mixed;
    }
    std::cout << "m=" << m << " n=" << n
              << " fibers=" << fibers
              << " mixed_fibers=" << mixed
              << " max_necklace_multiplicity_in_a_fiber=" << max_share
              << "\n";
}

static void usage() {
    std::cerr
        << "usage:\n"
        << "  sb_core check m n bits     # 1 if single cycle else 0; also prints cycle count\n"
        << "  sb_core count m n          # enumerate all bump sets (tiny cases)\n"
        << "  sb_core cycles m n bits    # number of cycles of phi_B\n"
        << "  sb_core fiber m n          # necklace occupancy of fibers\n"
        << "  sb_core walk m n bits      # print the cycle as concatenated symbols if Hamiltonian\n";
}

int main(int argc, char** argv) {
    if (argc < 2) {
        usage();
        return 2;
    }
    std::string mode = argv[1];
    if (mode == "check" && argc == 5) {
        int m = std::atoi(argv[2]), n = std::atoi(argv[3]);
        setup(m, n);
        load_B_from_bits(argv[4]);
        bool ok = is_single_cycle();
        std::cout << (ok ? 1 : 0) << " " << cycle_count() << "\n";
        return ok ? 0 : 1;
    }
    if (mode == "cycles" && argc == 5) {
        int m = std::atoi(argv[2]), n = std::atoi(argv[3]);
        setup(m, n);
        load_B_from_bits(argv[4]);
        std::cout << cycle_count() << "\n";
        return 0;
    }
    if (mode == "count" && argc == 4) {
        int m = std::atoi(argv[2]), n = std::atoi(argv[3]);
        std::cout << count_hamiltonian(m, n) << "\n";
        return 0;
    }
    if (mode == "fiber" && argc == 4) {
        fiber_report(std::atoi(argv[2]), std::atoi(argv[3]));
        return 0;
    }
    if (mode == "walk" && argc == 5) {
        int m = std::atoi(argv[2]), n = std::atoi(argv[3]);
        setup(m, n);
        load_B_from_bits(argv[4]);
        if (!is_single_cycle()) {
            std::cout << "NOT_HAMILTONIAN " << cycle_count() << "\n";
            return 1;
        }
        u64 v = 0;
        int digs[32];
        for (u64 i = 0; i < g_mn; ++i) {
            decode(v, m, n, digs);
            std::cout << digs[0];
            v = succ(v);
        }
        std::cout << "\n";
        return 0;
    }
    usage();
    return 2;
}
