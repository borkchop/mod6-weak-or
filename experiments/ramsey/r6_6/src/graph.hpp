// Bit-parallel undirected graph on n <= 128 vertices.
// Search engine uses two uint64_t words per vertex (n=102 fits in 2 words).
#pragma once

#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <vector>

static constexpr int MAXN = 128;
static constexpr int NW = 2;

struct Bits {
    uint64_t w[NW];
    Bits() { w[0] = w[1] = 0; }
    explicit Bits(uint64_t a, uint64_t b = 0) {
        w[0] = a;
        w[1] = b;
    }
    void clear() { w[0] = w[1] = 0; }
    bool empty() const { return (w[0] | w[1]) == 0; }
    int pop() const { return __builtin_popcountll(w[0]) + __builtin_popcountll(w[1]); }
    bool test(int i) const { return (w[i >> 6] >> (i & 63)) & 1ULL; }
    void set(int i) { w[i >> 6] |= 1ULL << (i & 63); }
    void reset(int i) { w[i >> 6] &= ~(1ULL << (i & 63)); }
    void flip(int i) { w[i >> 6] ^= 1ULL << (i & 63); }
    Bits operator&(const Bits& o) const { return Bits(w[0] & o.w[0], w[1] & o.w[1]); }
    Bits operator|(const Bits& o) const { return Bits(w[0] | o.w[0], w[1] | o.w[1]); }
    Bits operator^(const Bits& o) const { return Bits(w[0] ^ o.w[0], w[1] ^ o.w[1]); }
    Bits operator~() const { return Bits(~w[0], ~w[1]); }
    Bits& operator&=(const Bits& o) {
        w[0] &= o.w[0];
        w[1] &= o.w[1];
        return *this;
    }
    Bits& operator|=(const Bits& o) {
        w[0] |= o.w[0];
        w[1] |= o.w[1];
        return *this;
    }
    bool operator==(const Bits& o) const { return w[0] == o.w[0] && w[1] == o.w[1]; }
    int lsb() const {
        if (w[0]) return __builtin_ctzll(w[0]);
        if (w[1]) return 64 + __builtin_ctzll(w[1]);
        return -1;
    }
};

inline Bits bits_universe(int n) {
    Bits b;
    for (int i = 0; i < n; i++) b.set(i);
    return b;
}

inline Bits bits_gt(int v, int n) {
    Bits b;
    for (int i = v + 1; i < n; i++) b.set(i);
    return b;
}

struct Graph {
    int n = 0;
    Bits adj[MAXN];
    Bits universe;

    void init(int n_) {
        n = n_;
        universe = bits_universe(n);
        for (int i = 0; i < MAXN; i++) adj[i].clear();
    }

    bool has_edge(int u, int v) const { return adj[u].test(v); }

    void set_edge(int u, int v, bool e) {
        if (u == v) return;
        if (e) {
            adj[u].set(v);
            adj[v].set(u);
        } else {
            adj[u].reset(v);
            adj[v].reset(u);
        }
    }

    void flip_edge(int u, int v) {
        adj[u].flip(v);
        adj[v].flip(u);
    }

    int degree(int v) const { return adj[v].pop(); }

    int nedges() const {
        int s = 0;
        for (int i = 0; i < n; i++) s += adj[i].pop();
        return s / 2;
    }

    void complement_inplace() {
        for (int i = 0; i < n; i++) {
            adj[i] = (~adj[i]) & universe;
            adj[i].reset(i);
        }
    }
};

// Count k-cliques in the induced subgraph on `cand`, enumerating vertices in
// increasing order so each clique is counted once.
inline long long count_cliques_rec(const Graph& g, Bits cand, int k) {
    if (k <= 0) return 1;
    int pc = cand.pop();
    if (pc < k) return 0;
    if (k == 1) return pc;
    long long total = 0;
    Bits c = cand;
    while (c.pop() >= k) {
        int v = c.lsb();
        c.reset(v);
        total += count_cliques_rec(g, c & g.adj[v], k - 1);
    }
    return total;
}

inline long long count_K(const Graph& g, int k) {
    return count_cliques_rec(g, g.universe, k);
}

inline long long count_I(const Graph& g, int k) {
    Graph c = g;
    c.complement_inplace();
    return count_cliques_rec(c, c.universe, k);
}

inline long long count_K_in(const Graph& g, Bits cand, int k) {
    return count_cliques_rec(g, cand, k);
}

inline long long count_I_in(const Graph& g, Bits cand, int k) {
    Graph c = g;
    c.complement_inplace();
    return count_cliques_rec(c, cand, k);
}

// Exact K6 + I6.
inline long long score66(const Graph& g, long long* k6 = nullptr, long long* i6 = nullptr) {
    long long a = count_K(g, 6);
    long long b = count_I(g, 6);
    if (k6) *k6 = a;
    if (i6) *i6 = b;
    return a + b;
}

// Change in K6+I6 if edge (u,v) is flipped.
// Adding uv creates K4s in N(u)&N(v) and destroys I4s in common non-neighbors.
inline long long delta_flip(const Graph& g, int u, int v) {
    Bits common_n = g.adj[u] & g.adj[v];
    Bits common_non = (~g.adj[u]) & (~g.adj[v]) & g.universe;
    common_n.reset(u);
    common_n.reset(v);
    common_non.reset(u);
    common_non.reset(v);
    long long k4 = count_K_in(g, common_n, 4);
    long long i4 = count_I_in(g, common_non, 4);
    if (g.has_edge(u, v)) {
        // remove edge: lose those K6, gain those I6
        return -k4 + i4;
    }
    return k4 - i4;
}

// Collect up to `limit` K6s (as 6 vertex ids). Returns total found (may exceed limit stored).
struct CliqueList {
    std::vector<std::array<int, 6>> cliques;
    long long total = 0;
    int limit = 0;
};

inline void collect_K_rec(const Graph& g, Bits cand, int k, int* stk, int depth, CliqueList& out) {
    if (out.limit > 0 && (int)out.cliques.size() >= out.limit) return;
    if (k == 0) {
        out.total++;
        if (out.limit <= 0 || (int)out.cliques.size() < out.limit) {
            std::array<int, 6> a{};
            for (int i = 0; i < 6; i++) a[i] = stk[i];
            out.cliques.push_back(a);
        }
        return;
    }
    Bits c = cand;
    while (c.pop() >= k) {
        if (out.limit > 0 && (int)out.cliques.size() >= out.limit) return;
        int v = c.lsb();
        c.reset(v);
        stk[depth] = v;
        collect_K_rec(g, c & g.adj[v], k - 1, stk, depth + 1, out);
    }
}

inline CliqueList collect_K6(const Graph& g, int limit) {
    CliqueList out;
    out.limit = limit;
    int stk[6];
    collect_K_rec(g, g.universe, 6, stk, 0, out);
    return out;
}

inline CliqueList collect_I6(const Graph& g, int limit) {
    Graph c = g;
    c.complement_inplace();
    return collect_K6(c, limit);
}

// graph6
inline std::string to_graph6(const Graph& g) {
    int n = g.n;
    std::string s;
    if (n <= 62) {
        s.push_back(char(n + 63));
    } else if (n <= 258047) {
        s.push_back(char(126));
        s.push_back(char(((n >> 12) & 63) + 63));
        s.push_back(char(((n >> 6) & 63) + 63));
        s.push_back(char((n & 63) + 63));
    } else {
        std::fprintf(stderr, "n too large for graph6 helper\n");
        std::exit(1);
    }
    int bit = 0;
    int acc = 0;
    for (int j = 1; j < n; j++) {
        for (int i = 0; i < j; i++) {
            acc = (acc << 1) | (g.has_edge(i, j) ? 1 : 0);
            bit++;
            if (bit == 6) {
                s.push_back(char(acc + 63));
                bit = 0;
                acc = 0;
            }
        }
    }
    if (bit) {
        acc <<= (6 - bit);
        s.push_back(char(acc + 63));
    }
    return s;
}

inline bool from_graph6(const std::string& in, Graph& g) {
    std::string s = in;
    while (!s.empty() && (s.back() == '\n' || s.back() == '\r')) s.pop_back();
    if (s.size() >= 10 && s.compare(0, 10, ">>graph6<<") == 0) s = s.substr(10);
    if (s.empty()) return false;
    int idx = 0;
    int n = 0;
    unsigned char c0 = (unsigned char)s[idx++];
    if (c0 == 126) {
        if (s.size() < 4) return false;
        n = (((unsigned char)s[idx] - 63) << 12) | (((unsigned char)s[idx + 1] - 63) << 6) |
            ((unsigned char)s[idx + 2] - 63);
        idx += 3;
    } else {
        n = int(c0) - 63;
    }
    if (n < 0 || n > MAXN) return false;
    g.init(n);
    int bit = 0;
    int acc = 0;
    auto nextbit = [&]() -> int {
        if (bit == 0) {
            if (idx >= (int)s.size()) return 0;
            acc = int((unsigned char)s[idx++]) - 63;
            bit = 6;
        }
        bit--;
        return (acc >> bit) & 1;
    };
    for (int j = 1; j < n; j++) {
        for (int i = 0; i < j; i++) {
            if (nextbit()) g.set_edge(i, j, true);
        }
    }
    return true;
}

inline bool load_graph_file(const char* path, Graph& g) {
    FILE* f = std::fopen(path, "r");
    if (!f) return false;
    char buf[1 << 16];
    if (!std::fgets(buf, sizeof(buf), f)) {
        std::fclose(f);
        return false;
    }
    std::fclose(f);
    return from_graph6(std::string(buf), g);
}

inline bool save_graph_file(const char* path, const Graph& g) {
    FILE* f = std::fopen(path, "w");
    if (!f) return false;
    std::string s = to_graph6(g);
    std::fprintf(f, "%s\n", s.c_str());
    std::fclose(f);
    return true;
}
