// Fast cycle counter for candidate bump rules on SB(m,n).
// Reads a bitstring B of length m^{n-1} from stdin? No: this file is a library-like
// tester compiled with a rule baked in via command line is awkward.
// Instead: read m, n, and a bitstring from argv, print cycle count.
// For search we keep the Python side generating bits; this is just a faster checker
// than spawning issues... actually sb_core already does this.
//
// This program enumerates a parameterized family of rules and reports those
// that yield a single cycle on a requested grid.
//
// Rule family for general odd n, alpha = (a0,...,a_{n-2}):
// We search small disjunctions of atomic predicates.
//
// Compile: g++ -O3 -std=c++17 -o rule_search rule_search.cpp

#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
#include <vector>

using u64 = uint64_t;

static int M, N;
static u64 MN, MM; // m^n, m^{n-1}
static std::vector<uint8_t> B;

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

static bool is_necklace_arr(const int* s, int len) {
    for (int r = 1; r < len; ++r) {
        for (int i = 0; i < len; ++i) {
            int x = s[(i + r) % len];
            int y = s[i];
            if (x < y) return false;
            if (x > y) break;
        }
    }
    return true;
}

static int cycles_of_B() {
    std::vector<int> succ(MN);
    for (u64 v = 0; v < MN; ++v) {
        // v encodes x1..xn, alpha = x2..xn index = v % MM
        u64 alpha = v % MM;
        int x1 = (int)(v / MM);
        int bump = B[alpha] ? 1 : 0;
        int last = (x1 + bump) % M;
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

// Atomic predicates on alpha[0..N-2]
enum Atom {
    A_CONST = 0,
    A_NECK_MAX,      // alpha+(m-1) necklace
    A_NECK_ZERO,     // 0+alpha necklace
    A_ALPHA_NECK,    // alpha necklace
    A_FIRST0,
    A_LAST0,
    A_FIRST_MAX,
    A_LAST_MAX,
    A_FIRST_EQ_LAST,
    A_SUM0,
    A_FIRST_LT_LAST,
    A_HAS0,
    A_NATOM
};

static bool atom_eval(int atom, const int* a) {
    int L = N - 1;
    switch (atom) {
        case A_CONST: {
            for (int i = 1; i < L; ++i) if (a[i] != a[0]) return false;
            return true;
        }
        case A_NECK_MAX: {
            int s[32];
            for (int i = 0; i < L; ++i) s[i] = a[i];
            s[L] = M - 1;
            return is_necklace_arr(s, L + 1);
        }
        case A_NECK_ZERO: {
            int s[32];
            s[0] = 0;
            for (int i = 0; i < L; ++i) s[i + 1] = a[i];
            return is_necklace_arr(s, L + 1);
        }
        case A_ALPHA_NECK:
            return is_necklace_arr(a, L);
        case A_FIRST0: return a[0] == 0;
        case A_LAST0: return a[L - 1] == 0;
        case A_FIRST_MAX: return a[0] == M - 1;
        case A_LAST_MAX: return a[L - 1] == M - 1;
        case A_FIRST_EQ_LAST: return a[0] == a[L - 1];
        case A_SUM0: {
            int s = 0;
            for (int i = 0; i < L; ++i) s += a[i];
            return s % M == 0;
        }
        case A_FIRST_LT_LAST: return a[0] < a[L - 1];
        case A_HAS0: {
            for (int i = 0; i < L; ++i) if (a[i] == 0) return true;
            return false;
        }
    }
    return false;
}

static void fill_B_or(const std::vector<int>& atoms, const std::vector<int>& neg) {
    int a[32];
    for (u64 idx = 0; idx < MM; ++idx) {
        decode_alpha(idx, a);
        bool bump = false;
        for (size_t k = 0; k < atoms.size(); ++k) {
            bool v = atom_eval(atoms[k], a);
            if (neg[k]) v = !v;
            if (v) { bump = true; break; }
        }
        // always force constants into B? optional, caller includes A_CONST if wanted
        B[idx] = bump ? 1 : 0;
    }
}

static bool check_grid(const std::vector<std::pair<int,int>>& grid, bool verbose) {
    for (auto [m, n] : grid) {
        M = m; N = n;
        MN = ipow(m, n);
        MM = ipow(m, n - 1);
        B.assign(MM, 0);
        // filled by caller before? we'll refill outside
        (void)verbose;
    }
    return true;
}

int main(int argc, char** argv) {
    // usage: rule_search
    // searches OR of up to 3 possibly negated atoms, reports rules that
    // succeed on the built-in grid.
    std::vector<std::pair<int,int>> grid = {
        {2,3},{3,3},{4,3},{5,3},
        {2,5},{3,5},{4,5},
        {2,7},{3,7}
    };
    // allow override: rule_search m n  -- just evaluate? not used

    int hits = 0;
    int tested = 0;
    // up to 3 atoms
    for (int k = 1; k <= 3; ++k) {
        std::vector<int> atoms(k), neg(k);
        // iterate combinations with replacement? use tuples of distinct atoms
        std::vector<int> idx(k);
        // simple nested loops for k<=3
        auto run = [&]() {
            // evaluate on grid
            bool all = true;
            std::vector<int> counts;
            for (auto [m, n] : grid) {
                M = m; N = n;
                MN = ipow(m, n);
                MM = ipow(m, n - 1);
                B.assign(MM, 0);
                fill_B_or(atoms, neg);
                // force constant suffixes to bump (necessary for Hamiltonicity when m^n>1)
                // Do NOT force; let the rule decide. Constants must be bumped for a cycle,
                // so a successful rule will bump them anyway.
                int c = cycles_of_B();
                counts.push_back(c);
                if (c != 1) all = false;
            }
            ++tested;
            if (all) {
                ++hits;
                std::cout << "HIT";
                for (int i = 0; i < k; ++i) std::cout << " " << (neg[i] ? "!" : "") << atoms[i];
                std::cout << "\n";
            }
        };

        if (k == 1) {
            for (int a0 = 0; a0 < A_NATOM; ++a0)
                for (int n0 = 0; n0 < 2; ++n0) {
                    atoms[0] = a0; neg[0] = n0; run();
                }
        } else if (k == 2) {
            for (int a0 = 0; a0 < A_NATOM; ++a0)
            for (int a1 = a0 + 1; a1 < A_NATOM; ++a1)
            for (int n0 = 0; n0 < 2; ++n0)
            for (int n1 = 0; n1 < 2; ++n1) {
                atoms[0]=a0; atoms[1]=a1; neg[0]=n0; neg[1]=n1; run();
            }
        } else {
            for (int a0 = 0; a0 < A_NATOM; ++a0)
            for (int a1 = a0 + 1; a1 < A_NATOM; ++a1)
            for (int a2 = a1 + 1; a2 < A_NATOM; ++a2)
            for (int n0 = 0; n0 < 2; ++n0)
            for (int n1 = 0; n1 < 2; ++n1)
            for (int n2 = 0; n2 < 2; ++n2) {
                atoms[0]=a0; atoms[1]=a1; atoms[2]=a2;
                neg[0]=n0; neg[1]=n1; neg[2]=n2; run();
            }
        }
    }
    std::cerr << "tested " << tested << " hits " << hits << "\n";
    return 0;
}
