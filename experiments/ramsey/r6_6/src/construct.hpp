// Structured constructions on n=102 and Paley(101).
#pragma once

#include "graph.hpp"

#include <numeric>
#include <random>
#include <utility>

inline bool is_quadratic_residue_mod(int a, int p) {
    a %= p;
    if (a < 0) a += p;
    if (a == 0) return false;
    for (int x = 1; x < p; x++)
        if ((1LL * x * x) % p == a) return true;
    return false;
}

inline Graph paley(int p) {
    Graph g;
    g.init(p);
    for (int i = 0; i < p; i++) {
        for (int j = i + 1; j < p; j++) {
            if (is_quadratic_residue_mod(j - i, p)) g.set_edge(i, j, true);
        }
    }
    return g;
}

inline Graph random_graph(int n, double p, std::mt19937_64& rng) {
    Graph g;
    g.init(n);
    std::bernoulli_distribution B(p);
    for (int i = 0; i < n; i++)
        for (int j = i + 1; j < n; j++)
            if (B(rng)) g.set_edge(i, j, true);
    return g;
}

// Circulant on Z_n: connection distances 1..floor(n/2), bit d-1 of mask for d < n/2,
// and if n even the diameter n/2 is bit floor((n-1)/2) wait: we store bits 0..floor(n/2)-1
// corresponding to distances 1..floor(n/2). Distance n/2 is its own inverse.
inline Graph circulant(int n, const std::vector<int>& dist_on) {
    Graph g;
    g.init(n);
    std::vector<char> on(n, 0);
    for (int d : dist_on) {
        int a = d % n;
        if (a < 0) a += n;
        if (a == 0) continue;
        on[a] = 1;
        on[n - a] = 1;
    }
    for (int i = 0; i < n; i++)
        for (int j = i + 1; j < n; j++) {
            int d = j - i;
            if (on[d]) g.set_edge(i, j, true);
        }
    return g;
}

inline Graph circulant_from_bits(int n, uint64_t bits) {
    int half = n / 2;
    std::vector<int> dist;
    for (int d = 1; d <= half; d++)
        if (bits & (1ULL << (d - 1))) dist.push_back(d);
    return circulant(n, dist);
}

// 2-block circulant on 2 * m vertices. Vertex = block * m + x.
// vars layout:
//   [0, hA)  internal block 0 distances 1..floor((m-1)? m odd: (m-1)/2)
//   [hA, hA+hB) internal block 1
//   [hA+hB, hA+hB+m) cross differences 0..m-1  (edge (0,x)~(1,y) iff C[(x-y) mod m])
struct Block2Spec {
    int m = 51;
    int h = 25;  // internal distances 1..h for odd m
    int nvars() const { return h + h + m; }
};

inline int b2_internal_index(int m, int dist) {
    int d = dist % m;
    if (d < 0) d += m;
    if (d > m / 2) d = m - d;
    return d - 1;  // 0 .. (m/2 - 1) for odd m
}

inline Graph block2_from_vars(const Block2Spec& sp, const std::vector<char>& vars) {
    int m = sp.m;
    Graph g;
    g.init(2 * m);
    int h = sp.h;
    for (int b = 0; b < 2; b++) {
        int off = b * h;
        for (int x = 0; x < m; x++) {
            for (int y = x + 1; y < m; y++) {
                int idx = b2_internal_index(m, y - x);
                if (vars[off + idx]) g.set_edge(b * m + x, b * m + y, true);
            }
        }
    }
    int coff = 2 * h;
    for (int x = 0; x < m; x++) {
        for (int y = 0; y < m; y++) {
            int diff = (x - y) % m;
            if (diff < 0) diff += m;
            if (vars[coff + diff]) g.set_edge(x, m + y, true);
        }
    }
    return g;
}

inline int b2_edge_var(const Block2Spec& sp, int u, int v) {
    // returns variable index, or -1 if u==v
    int m = sp.m;
    if (u > v) std::swap(u, v);
    int bu = u / m, xu = u % m;
    int bv = v / m, xv = v % m;
    if (bu == bv) {
        int idx = b2_internal_index(m, xv - xu);
        return bu * sp.h + idx;
    }
    // u in block 0, v in block 1
    int x = (bu == 0) ? xu : xv;
    int y = (bu == 0) ? xv : xu;
    int diff = (x - y) % m;
    if (diff < 0) diff += m;
    return 2 * sp.h + diff;
}

// 3-block circulant on 3*m.
// internals: 3 * h vars, h = floor((m-1)/2) for odd m? m=34 even, distances 1..17, 17=m/2 self-inverse.
struct Block3Spec {
    int m = 34;
    int h = 17;  // distances 1..h
    int nvars() const { return 3 * h + 3 * m; }
};

inline int b3_internal_index(int m, int dist) {
    int d = dist % m;
    if (d < 0) d += m;
    if (d > m / 2) d = m - d;
    return d - 1;
}

inline Graph block3_from_vars(const Block3Spec& sp, const std::vector<char>& vars) {
    int m = sp.m, h = sp.h;
    Graph g;
    g.init(3 * m);
    for (int b = 0; b < 3; b++) {
        for (int x = 0; x < m; x++) {
            for (int y = x + 1; y < m; y++) {
                int idx = b3_internal_index(m, y - x);
                if (vars[b * h + idx]) g.set_edge(b * m + x, b * m + y, true);
            }
        }
    }
    // cross pairs (0,1), (0,2), (1,2) stored after 3*h, each m diffs: edge (b,x)~(c,y) iff C[(x-y) mod m]
    auto cross_off = [&](int b, int c) {
        if (b > c) std::swap(b, c);
        int k = 0;
        if (b == 0 && c == 1) k = 0;
        else if (b == 0 && c == 2) k = 1;
        else k = 2;
        return 3 * h + k * m;
    };
    for (int b = 0; b < 3; b++) {
        for (int c = b + 1; c < 3; c++) {
            int off = cross_off(b, c);
            for (int x = 0; x < m; x++) {
                for (int y = 0; y < m; y++) {
                    int diff = (x - y) % m;
                    if (diff < 0) diff += m;
                    if (vars[off + diff]) g.set_edge(b * m + x, c * m + y, true);
                }
            }
        }
    }
    return g;
}

inline int b3_edge_var(const Block3Spec& sp, int u, int v) {
    int m = sp.m, h = sp.h;
    int bu = u / m, xu = u % m;
    int bv = v / m, xv = v % m;
    if (bu == bv) return bu * h + b3_internal_index(m, xv - xu);
    int b = bu, c = bv, x = xu, y = xv;
    if (b > c) {
        std::swap(b, c);
        std::swap(x, y);
    }
    int k = 0;
    if (b == 0 && c == 1) k = 0;
    else if (b == 0 && c == 2) k = 1;
    else k = 2;
    int diff = (x - y) % m;
    if (diff < 0) diff += m;
    return 3 * h + k * m + diff;
}

// 6-block circulant on 6 * 17 = 102 vertices. Z_17 acts by rotating every block.
// vars: 6 internal blocks * 8 distances, then C(6,2)=15 cross pairs * 17 differences = 303.
struct Block6Spec {
    int m = 17;
    int blocks = 6;
    int h = 8;
    int ncross() const { return blocks * (blocks - 1) / 2; }
    int nvars() const { return blocks * h + ncross() * m; }
};

inline int b6_internal_index(int m, int dist) {
    int d = dist % m;
    if (d < 0) d += m;
    if (d > m / 2) d = m - d;
    return d - 1;
}

inline int b6_cross_k(int b, int c) {
    if (b > c) std::swap(b, c);
    int k = 0;
    for (int i = 0; i < 6; i++) {
        for (int j = i + 1; j < 6; j++) {
            if (i == b && j == c) return k;
            k++;
        }
    }
    return -1;
}

inline Graph block6_from_vars(const Block6Spec& sp, const std::vector<char>& vars) {
    int m = sp.m, h = sp.h, B = sp.blocks;
    Graph g;
    g.init(B * m);
    for (int b = 0; b < B; b++) {
        for (int x = 0; x < m; x++) {
            for (int y = x + 1; y < m; y++) {
                int idx = b6_internal_index(m, y - x);
                if (vars[b * h + idx]) g.set_edge(b * m + x, b * m + y, true);
            }
        }
    }
    for (int b = 0; b < B; b++) {
        for (int c = b + 1; c < B; c++) {
            int off = B * h + b6_cross_k(b, c) * m;
            for (int x = 0; x < m; x++) {
                for (int y = 0; y < m; y++) {
                    int diff = (x - y) % m;
                    if (diff < 0) diff += m;
                    if (vars[off + diff]) g.set_edge(b * m + x, c * m + y, true);
                }
            }
        }
    }
    return g;
}

inline int b6_edge_var(const Block6Spec& sp, int u, int v) {
    int m = sp.m, h = sp.h;
    int bu = u / m, xu = u % m;
    int bv = v / m, xv = v % m;
    if (bu == bv) return bu * h + b6_internal_index(m, xv - xu);
    int b = bu, c = bv, x = xu, y = xv;
    if (b > c) {
        std::swap(b, c);
        std::swap(x, y);
    }
    int diff = (x - y) % m;
    if (diff < 0) diff += m;
    return sp.blocks * h + b6_cross_k(b, c) * m + diff;
}

inline std::vector<std::pair<int, int>> b6_orbit_edges(const Block6Spec& sp, int var) {
    std::vector<std::pair<int, int>> edges;
    int m = sp.m, h = sp.h, B = sp.blocks;
    if (var < B * h) {
        int b = var / h;
        int d = (var % h) + 1;
        for (int x = 0; x < m; x++) {
            int y = (x + d) % m;
            int u = b * m + x, v = b * m + y;
            if (u > v) std::swap(u, v);
            edges.push_back({u, v});
        }
    } else {
        int idx = var - B * h;
        int k = idx / m;
        int diff = idx % m;
        int b = -1, c = -1, t = 0;
        for (int i = 0; i < B && b < 0; i++) {
            for (int j = i + 1; j < B; j++) {
                if (t == k) {
                    b = i;
                    c = j;
                    break;
                }
                t++;
            }
        }
        for (int y = 0; y < m; y++) {
            int x = (y + diff) % m;
            edges.push_back({b * m + x, c * m + y});
        }
    }
    return edges;
}

inline std::vector<char> paley17_block6_seed(const Block6Spec& sp, std::mt19937_64& rng, int variant) {
    std::vector<char> vars(sp.nvars(), 0);
    // Internal Paley(17): distances that are quadratic residues mod 17: 1,2,4,8.
    auto is_qr17 = [](int d) {
        d %= 17;
        if (d < 0) d += 17;
        if (d == 0) return false;
        int r = (d * d) % 17;  // dummy to keep the compiler quiet if unused
        (void)r;
        for (int x = 1; x < 17; x++)
            if ((x * x) % 17 == d) return true;
        return false;
    };
    for (int b = 0; b < sp.blocks; b++) {
        for (int d = 1; d <= sp.h; d++) {
            bool on = is_qr17(d);
            if (variant == 1) on = !on && d != 0;
            if (variant == 2) on = (rng() & 1);
            vars[b * sp.h + (d - 1)] = on ? 1 : 0;
        }
    }
    int base = sp.blocks * sp.h;
    for (int k = 0; k < sp.ncross(); k++) {
        for (int diff = 0; diff < sp.m; diff++) {
            bool on = false;
            if (variant == 0) on = is_qr17(diff) || diff == 0;
            else if (variant == 1) on = (diff == k % sp.m);
            else on = (rng() & 1);
            vars[base + k * sp.m + diff] = on ? 1 : 0;
        }
    }
    return vars;
}

// Finite groups of order 102. Elements 0..101, identity 0.
struct Group102 {
    const char* name;
    int mul[102][102];
    int inv[102];
};

inline void group_finish_inv(Group102& G) {
    for (int a = 0; a < 102; a++) {
        G.inv[a] = -1;
        for (int b = 0; b < 102; b++) {
            if (G.mul[a][b] == 0 && G.mul[b][a] == 0) {
                G.inv[a] = b;
                break;
            }
        }
        if (G.inv[a] < 0) {
            std::fprintf(stderr, "group %s: no inverse for %d\n", G.name, a);
            std::exit(1);
        }
    }
}

inline Group102 group_Z102() {
    Group102 G;
    G.name = "Z102";
    for (int a = 0; a < 102; a++)
        for (int b = 0; b < 102; b++) G.mul[a][b] = (a + b) % 102;
    group_finish_inv(G);
    return G;
}

// Dihedral of order 102: rotations 0..50, reflections 51..101.
inline Group102 group_D102() {
    Group102 G;
    G.name = "D102";
    auto enc = [](int rot, int ref) { return ref ? 51 + rot : rot; };
    for (int a = 0; a < 102; a++) {
        int ra = a < 51 ? a : a - 51;
        int fa = a >= 51;
        for (int b = 0; b < 102; b++) {
            int rb = b < 51 ? b : b - 51;
            int fb = b >= 51;
            int rot, ref;
            if (!fa && !fb) {
                rot = (ra + rb) % 51;
                ref = 0;
            } else if (!fa && fb) {
                rot = (ra + rb) % 51;
                ref = 1;
            } else if (fa && !fb) {
                rot = (ra - rb) % 51;
                if (rot < 0) rot += 51;
                ref = 1;
            } else {
                rot = (ra - rb) % 51;
                if (rot < 0) rot += 51;
                ref = 0;
            }
            G.mul[a][b] = enc(rot, ref);
        }
    }
    group_finish_inv(G);
    return G;
}

// Z3 x D34. D34: rotations 0..16, reflections 17..33. id = z3 * 34 + d34.
inline Group102 group_Z3xD34() {
    Group102 G;
    G.name = "Z3xD34";
    auto dmul = [](int a, int b) {
        int ra = a < 17 ? a : a - 17;
        int fa = a >= 17;
        int rb = b < 17 ? b : b - 17;
        int fb = b >= 17;
        int rot, ref;
        if (!fa && !fb) {
            rot = (ra + rb) % 17;
            ref = 0;
        } else if (!fa && fb) {
            rot = (ra + rb) % 17;
            ref = 1;
        } else if (fa && !fb) {
            rot = (ra - rb) % 17;
            if (rot < 0) rot += 17;
            ref = 1;
        } else {
            rot = (ra - rb) % 17;
            if (rot < 0) rot += 17;
            ref = 0;
        }
        return ref ? 17 + rot : rot;
    };
    for (int a = 0; a < 102; a++) {
        int za = a / 34, da = a % 34;
        for (int b = 0; b < 102; b++) {
            int zb = b / 34, db = b % 34;
            G.mul[a][b] = ((za + zb) % 3) * 34 + dmul(da, db);
        }
    }
    group_finish_inv(G);
    return G;
}

// Z17 x S3. S3 as D3: rot 0..2, ref 3..5. id = z17 * 6 + s3.
inline Group102 group_Z17xS3() {
    Group102 G;
    G.name = "Z17xS3";
    auto smul = [](int a, int b) {
        int ra = a < 3 ? a : a - 3;
        int fa = a >= 3;
        int rb = b < 3 ? b : b - 3;
        int fb = b >= 3;
        int rot, ref;
        if (!fa && !fb) {
            rot = (ra + rb) % 3;
            ref = 0;
        } else if (!fa && fb) {
            rot = (ra + rb) % 3;
            ref = 1;
        } else if (fa && !fb) {
            rot = (ra - rb) % 3;
            if (rot < 0) rot += 3;
            ref = 1;
        } else {
            rot = (ra - rb) % 3;
            if (rot < 0) rot += 3;
            ref = 0;
        }
        return ref ? 3 + rot : rot;
    };
    for (int a = 0; a < 102; a++) {
        int za = a / 6, sa = a % 6;
        for (int b = 0; b < 102; b++) {
            int zb = b / 6, sb = b % 6;
            G.mul[a][b] = ((za + zb) % 17) * 6 + smul(sa, sb);
        }
    }
    group_finish_inv(G);
    return G;
}

// Inverse-closed connection pairs for undirected Cayley graph.
inline std::vector<std::pair<int, int>> cayley_pairs(const Group102& G) {
    std::vector<std::pair<int, int>> pairs;
    std::vector<char> seen(102, 0);
    seen[0] = 1;
    for (int s = 1; s < 102; s++) {
        if (seen[s]) continue;
        int t = G.inv[s];
        seen[s] = 1;
        seen[t] = 1;
        if (t < s) pairs.push_back({t, s});
        else pairs.push_back({s, t});
    }
    return pairs;
}

inline Graph cayley_from_mask(const Group102& G, const std::vector<std::pair<int, int>>& pairs,
                              const std::vector<char>& on) {
    std::vector<char> S(102, 0);
    for (size_t i = 0; i < pairs.size(); i++) {
        if (on[i]) {
            S[pairs[i].first] = 1;
            S[pairs[i].second] = 1;
        }
    }
    Graph g;
    g.init(102);
    for (int u = 0; u < 102; u++) {
        for (int v = u + 1; v < 102; v++) {
            int s = G.mul[G.inv[u]][v];
            if (S[s]) g.set_edge(u, v, true);
        }
    }
    return g;
}

inline Graph paley101_plus_vertex(const std::vector<char>& neigh) {
    Graph p = paley(101);
    Graph g;
    g.init(102);
    for (int i = 0; i < 101; i++)
        for (int j = i + 1; j < 101; j++)
            if (p.has_edge(i, j)) g.set_edge(i, j, true);
    for (int i = 0; i < 101; i++)
        if (neigh[i]) g.set_edge(i, 101, true);
    return g;
}

// Conference / Paley-plus-infinity seed: vertex 101 joined to quadratic residues.
inline Graph paley_conference_seed() {
    std::vector<char> neigh(101, 0);
    for (int i = 1; i < 101; i++)
        if (is_quadratic_residue_mod(i, 101)) neigh[i] = 1;
    // also join 0? 0 is not a residue. Leave 101 not adjacent to 0.
    return paley101_plus_vertex(neigh);
}
