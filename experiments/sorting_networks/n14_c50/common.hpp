#pragma once

#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <vector>
#include <array>
#include <algorithm>
#include <fstream>
#include <sstream>
#include <stdexcept>

static constexpr int N_WIRES = 14;
static constexpr int N_INPUTS = 1 << N_WIRES;          // 16384
static constexpr int N_PLANES = N_INPUTS / 64;         // 256
static constexpr int N_GATES = 50;
static constexpr int GATE26 = 26;
static constexpr int N_PAIRS = N_WIRES * (N_WIRES - 1) / 2;  // 91
static constexpr int N_SORTED = N_WIRES + 1;           // 15

struct Gate {
    uint8_t i, j;  // always store i < j; min goes to i, max to j
};

struct Score {
    int failing = N_INPUTS;
    int distinct = N_INPUTS;
    int bad_classes = N_INPUTS;
    int inversions = 1 << 30;
    int gate26_distinct = N_INPUTS;
};

inline int gate26_band_penalty(int d) {
    if (d >= 150 && d <= 250) return 0;
    if (d < 150) return 150 - d;
    return d - 250;
}

inline bool score_better(const Score& a, const Score& b) {
    if (a.failing != b.failing) return a.failing < b.failing;
    if (a.distinct != b.distinct) return a.distinct < b.distinct;
    if (a.bad_classes != b.bad_classes) return a.bad_classes < b.bad_classes;
    if (a.inversions != b.inversions) return a.inversions < b.inversions;
    return gate26_band_penalty(a.gate26_distinct) < gate26_band_penalty(b.gate26_distinct);
}

inline uint64_t score_energy(const Score& s) {
    // Lexicographic packing that still leaves room for SA deltas.
    return (uint64_t)s.failing * 1000000000ULL
         + (uint64_t)s.distinct * 1000000ULL
         + (uint64_t)s.bad_classes * 1000ULL
         + (uint64_t)std::min(s.inversions, 999);
}

inline void all_pairs(Gate pairs[N_PAIRS]) {
    int t = 0;
    for (int i = 0; i < N_WIRES; ++i)
        for (int j = i + 1; j < N_WIRES; ++j)
            pairs[t++] = Gate{(uint8_t)i, (uint8_t)j};
}

inline bool gate_eq(Gate a, Gate b) { return a.i == b.i && a.j == b.j; }

inline bool valid_gate(Gate g) {
    return g.i < g.j && g.j < N_WIRES;
}

inline std::string gates_to_inline(const std::vector<Gate>& g) {
    std::ostringstream o;
    o << "[";
    for (size_t k = 0; k < g.size(); ++k) {
        if (k) o << ",";
        o << "[" << int(g[k].i) << "," << int(g[k].j) << "]";
    }
    o << "]";
    return o.str();
}

inline uint64_t network_hash(const std::vector<Gate>& g) {
    uint64_t h = 1469598103934665603ULL;
    for (auto x : g) {
        h ^= (uint64_t)x.i + 1;
        h *= 1099511628211ULL;
        h ^= (uint64_t)x.j + 1;
        h *= 1099511628211ULL;
    }
    return h;
}

// Known 51-comparator network (Green / Floyd-Knuth deletion of Green's 16-sorter;
// also the SorterHunter 51-CE, depth-10 listing).
inline std::vector<Gate> known_n14_c51() {
    const int raw[][2] = {
        {0,1},{2,3},{4,5},{6,7},{8,9},{10,11},{12,13},
        {0,2},{1,3},{4,8},{5,9},{10,12},{11,13},
        {0,4},{1,2},{3,7},{5,8},{6,10},{9,13},{11,12},
        {0,6},{1,5},{3,9},{4,10},{7,13},{8,12},
        {2,10},{3,11},{4,6},{7,9},
        {1,3},{2,8},{5,11},{6,7},{10,12},
        {1,4},{2,6},{3,5},{7,11},{8,10},{9,12},
        {2,4},{3,6},{5,8},{7,10},{9,11},
        {3,4},{5,6},{7,8},{9,10},
        {6,7}
    };
    std::vector<Gate> g;
    for (auto& p : raw) g.push_back(Gate{(uint8_t)p[0], (uint8_t)p[1]});
    return g;
}

inline std::vector<Gate> known_n14_c52() {
    const int raw[][2] = {
        {0,1},{2,3},{4,5},{6,7},{8,9},{10,11},{12,13},
        {0,2},{1,3},{4,8},{5,9},{10,12},{11,13},
        {0,10},{1,6},{2,11},{3,13},{5,8},{7,12},
        {1,4},{2,8},{3,6},{5,11},{7,10},{9,12},
        {0,1},{3,9},{4,10},{5,7},{6,8},{12,13},
        {1,5},{2,4},{3,7},{6,10},{8,12},{9,11},
        {1,2},{3,5},{4,6},{7,9},{8,10},{11,12},
        {2,3},{4,5},{6,7},{8,9},{10,11},
        {3,4},{5,6},{7,8},{9,10}
    };
    std::vector<Gate> g;
    for (auto& p : raw) g.push_back(Gate{(uint8_t)p[0], (uint8_t)p[1]});
    return g;
}

inline std::vector<Gate> known_n13_c45() {
    const int raw[][2] = {
        {0,12},{1,10},{2,9},{3,7},{5,11},{6,8},
        {1,6},{2,3},{4,11},{7,9},{8,10},
        {0,4},{1,2},{3,6},{7,8},{9,10},{11,12},
        {4,6},{5,9},{8,11},{10,12},
        {0,5},{3,8},{4,7},{6,11},{9,10},
        {0,1},{2,5},{6,9},{7,8},{10,11},
        {1,3},{2,4},{5,6},{9,10},
        {1,2},{3,4},{5,7},{6,8},
        {2,3},{4,5},{6,7},{8,9},
        {3,4},{5,6}
    };
    std::vector<Gate> g;
    for (auto& p : raw) g.push_back(Gate{(uint8_t)p[0], (uint8_t)p[1]});
    return g;
}

inline bool parse_gates_text(const std::string& text, std::vector<Gate>& out) {
    out.clear();
    std::string s = text;
    for (char& c : s) {
        if (c == '[' || c == ']' || c == '(' || c == ')' || c == ',' || c == ';') c = ' ';
    }
    std::istringstream in(s);
    int a, b;
    while (in >> a >> b) {
        if (a > b) std::swap(a, b);
        if (a < 0 || b >= N_WIRES || a == b) return false;
        out.push_back(Gate{(uint8_t)a, (uint8_t)b});
    }
    return !out.empty();
}

inline bool load_gates_file(const std::string& path, std::vector<Gate>& out) {
    std::ifstream f(path);
    if (!f) return false;
    std::ostringstream ss;
    ss << f.rdbuf();
    std::string text = ss.str();
    // Prefer a "gates" JSON array if present.
    auto pos = text.find("\"gates\"");
    if (pos != std::string::npos) {
        auto lb = text.find('[', pos);
        if (lb != std::string::npos) {
            int depth = 0;
            size_t rb = lb;
            for (; rb < text.size(); ++rb) {
                if (text[rb] == '[') depth++;
                else if (text[rb] == ']') {
                    depth--;
                    if (depth == 0) { rb++; break; }
                }
            }
            return parse_gates_text(text.substr(lb, rb - lb), out);
        }
    }
    return parse_gates_text(text, out);
}
