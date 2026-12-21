// Wave 43A: graph-structured CRT weak-OR search.
// q is multilinear over F_2, F is multilinear over F_3, both with zero constant.
// A pair is weak-OR when no nonempty Boolean input is a common zero.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <numeric>
#include <string>
#include <unordered_set>
#include <utility>
#include <vector>

using namespace std;

struct Graph {
    int n = 0;
    string name;
    vector<uint32_t> adj;
    vector<array<int, 3>> triples;
    vector<vector<int>> triples_at; // triples incident to each vertex, packed as 3 ids
};

static uint32_t bit(int i) { return 1u << i; }
static int popcnt(uint32_t x) { return __builtin_popcount(x); }

static void add_edge(Graph& g, int u, int v) {
    if (u == v) return;
    g.adj[u] |= bit(v);
    g.adj[v] |= bit(u);
}

static Graph make_empty(int n, const string& name) {
    Graph g;
    g.n = n;
    g.name = name;
    g.adj.assign(n, 0);
    g.triples_at.assign(n, {});
    return g;
}

static void add_triple(Graph& g, int a, int b, int c) {
    if (a > b) swap(a, b);
    if (b > c) swap(b, c);
    if (a > b) swap(a, b);
    g.triples.push_back({a, b, c});
    int id = (int)g.triples.size() - 1;
    g.triples_at[a].push_back(id);
    g.triples_at[b].push_back(id);
    g.triples_at[c].push_back(id);
}

static Graph complete_graph(int n) {
    Graph g = make_empty(n, "K" + to_string(n));
    for (int i = 0; i < n; i++)
        for (int j = i + 1; j < n; j++) add_edge(g, i, j);
    return g;
}

static Graph cycle_graph(int n) {
    Graph g = make_empty(n, "C" + to_string(n));
    for (int i = 0; i < n; i++) add_edge(g, i, (i + 1) % n);
    return g;
}

static Graph complete_bipartite(int a, int b) {
    Graph g = make_empty(a + b, "K" + to_string(a) + "_" + to_string(b));
    for (int i = 0; i < a; i++)
        for (int j = 0; j < b; j++) add_edge(g, i, a + j);
    return g;
}

static bool is_qr(int p, int x) {
    x %= p;
    if (x < 0) x += p;
    if (x == 0) return false;
    int r = 1, e = (p - 1) / 2, b = x;
    while (e) {
        if (e & 1) r = (int)((1ll * r * b) % p);
        b = (int)((1ll * b * b) % p);
        e >>= 1;
    }
    return r == 1;
}

static Graph paley_graph(int p) {
    Graph g = make_empty(p, "Paley" + to_string(p));
    for (int i = 0; i < p; i++)
        for (int j = i + 1; j < p; j++)
            if (is_qr(p, j - i)) add_edge(g, i, j);
    return g;
}

static Graph circulant_graph(int n, const vector<int>& conn, const string& name) {
    Graph g = make_empty(n, name);
    for (int i = 0; i < n; i++)
        for (int d : conn) add_edge(g, i, (i + d) % n);
    return g;
}

static Graph kneser_k2(int m) {
    vector<pair<int, int>> verts;
    for (int i = 0; i < m; i++)
        for (int j = i + 1; j < m; j++) verts.push_back({i, j});
    int n = (int)verts.size();
    Graph g = make_empty(n, "Kneser" + to_string(m) + "_2");
    for (int a = 0; a < n; a++)
        for (int b = a + 1; b < n; b++) {
            if (verts[a].first != verts[b].first && verts[a].first != verts[b].second &&
                verts[a].second != verts[b].first && verts[a].second != verts[b].second)
                add_edge(g, a, b);
        }
    return g;
}

static Graph grid_graph(int r, int c) {
    Graph g = make_empty(r * c, "Grid" + to_string(r) + "x" + to_string(c));
    auto id = [&](int i, int j) { return i * c + j; };
    for (int i = 0; i < r; i++)
        for (int j = 0; j < c; j++) {
            if (j + 1 < c) add_edge(g, id(i, j), id(i, j + 1));
            if (i + 1 < r) add_edge(g, id(i, j), id(i + 1, j));
        }
    return g;
}

static Graph prism_graph(int n) {
    Graph g = make_empty(2 * n, "Prism" + to_string(n));
    for (int i = 0; i < n; i++) {
        add_edge(g, i, (i + 1) % n);
        add_edge(g, n + i, n + (i + 1) % n);
        add_edge(g, i, n + i);
    }
    return g;
}

static Graph complement_graph(const Graph& g) {
    Graph h = make_empty(g.n, g.name + "_comp");
    uint32_t all = (g.n == 32) ? 0xffffffffu : ((1u << g.n) - 1u);
    for (int i = 0; i < g.n; i++) {
        h.adj[i] = all ^ g.adj[i] ^ bit(i);
    }
    return h;
}

static array<int, 3> norm_pg(int q, int a, int b, int c) {
    a %= q; b %= q; c %= q;
    if (a < 0) a += q;
    if (b < 0) b += q;
    if (c < 0) c += q;
    auto inv = [&](int x) {
        for (int t = 1; t < q; t++) if ((x * t) % q == 1) return t;
        return 1;
    };
    if (a != 0) {
        int iv = inv(a);
        return {1, (b * iv) % q, (c * iv) % q};
    }
    if (b != 0) {
        int iv = inv(b);
        return {0, 1, (c * iv) % q};
    }
    return {0, 0, 1};
}

static Graph projective_plane_graph(int q) {
    vector<array<int, 3>> pts;
    for (int a = 0; a < q; a++)
        for (int b = 0; b < q; b++)
            for (int c = 0; c < q; c++) {
                if (!a && !b && !c) continue;
                auto p = norm_pg(q, a, b, c);
                if (find(pts.begin(), pts.end(), p) == pts.end()) pts.push_back(p);
            }
    int n = (int)pts.size();
    Graph g = make_empty(n, "PG2_" + to_string(q));
    auto dot = [&](array<int, 3> u, array<int, 3> v) {
        return (u[0] * v[0] + u[1] * v[1] + u[2] * v[2]) % q;
    };
    for (auto L : pts) {
        vector<int> mem;
        for (int i = 0; i < n; i++)
            if (dot(pts[i], L) == 0) mem.push_back(i);
        for (int i = 0; i < (int)mem.size(); i++)
            for (int j = i + 1; j < (int)mem.size(); j++)
                add_edge(g, mem[i], mem[j]);
        for (int i = 0; i < (int)mem.size(); i++)
            for (int j = i + 1; j < (int)mem.size(); j++)
                for (int k = j + 1; k < (int)mem.size(); k++)
                    add_triple(g, mem[i], mem[j], mem[k]);
    }
    return g;
}

static Graph ag23_hypergraph() {
    Graph g = make_empty(9, "AG2_3");
    auto id = [](int x, int y) { return 3 * x + y; };
    vector<array<int, 3>> lines;
    for (int x = 0; x < 3; x++) {
        lines.push_back({id(x, 0), id(x, 1), id(x, 2)});
        lines.push_back({id(0, x), id(1, x), id(2, x)});
    }
    for (int s = 0; s < 3; s++) {
        lines.push_back({id(0, s), id(1, (1 + s) % 3), id(2, (2 + s) % 3)});
        lines.push_back({id(0, s), id(1, (s + 2) % 3), id(2, (s + 1) % 3)});
    }
    for (auto L : lines) {
        add_edge(g, L[0], L[1]);
        add_edge(g, L[0], L[2]);
        add_edge(g, L[1], L[2]);
        add_triple(g, L[0], L[1], L[2]);
    }
    return g;
}

static Graph incidence_from_plane(const Graph& plane, int line_size, const string& name) {
    int n = plane.n;
    vector<vector<int>> lines;
    vector<char> used(n * n, 0);
    for (int i = 0; i < n; i++) {
        for (int j = i + 1; j < n; j++) {
            if (used[i * n + j]) continue;
            if (((plane.adj[i] >> j) & 1u) == 0) continue;
            vector<int> mem = {i, j};
            for (int k = 0; k < n; k++) {
                if (k == i || k == j) continue;
                bool ok = true;
                for (int v : mem)
                    if (((plane.adj[v] >> k) & 1u) == 0) ok = false;
                if (ok) mem.push_back(k);
            }
            if ((int)mem.size() == line_size) {
                sort(mem.begin(), mem.end());
                lines.push_back(mem);
                for (int a = 0; a < (int)mem.size(); a++)
                    for (int b = a + 1; b < (int)mem.size(); b++)
                        used[mem[a] * n + mem[b]] = 1;
            }
        }
    }
    int b = (int)lines.size();
    Graph g = make_empty(n + b, name);
    for (int L = 0; L < b; L++)
        for (int p : lines[L]) add_edge(g, p, n + L);
    return g;
}

enum FeatKind {
    F_W = 0, F_E1, F_E2, F_T1, F_T2, F_WEDGE1, F_HYP1, F_K4_1,
    F_WL, F_WR, F_WE1, F_W2
};

struct HashRow {
    size_t operator()(const vector<int>& v) const {
        size_t h = 1469598103934665603ull;
        for (int x : v) {
            h ^= (size_t)(uint32_t)x + 0x9e3779b97f4a7c15ull;
            h *= 1099511628211ull;
        }
        return h;
    }
};

static int edges_among(const Graph& g, uint32_t S) {
    int e = 0;
    uint32_t T = S;
    while (T) {
        int v = __builtin_ctz(T);
        T &= T - 1;
        e += popcnt(g.adj[v] & T);
    }
    return e;
}

struct FeatureTable {
    int n = 0, B = 0;
    vector<vector<int>> uniq;
};

static FeatureTable collect_unique(const Graph& g1, const Graph* g2,
                                   const vector<int>& kinds, int nL) {
    FeatureTable tab;
    tab.n = g1.n;
    tab.B = (int)kinds.size();
    unordered_set<vector<int>, HashRow> seen;
    int n = g1.n;
    bool need_e1 = false, need_e2 = false, need_t1 = false, need_t2 = false;
    bool need_wd = false, need_hy = false, need_k4 = false, need_bip = false;
    for (int k : kinds) {
        if (k == F_E1 || k == F_WE1) need_e1 = true;
        if (k == F_E2) need_e2 = true;
        if (k == F_T1) need_t1 = true;
        if (k == F_T2) need_t2 = true;
        if (k == F_WEDGE1) need_wd = true;
        if (k == F_HYP1) need_hy = true;
        if (k == F_K4_1) need_k4 = true;
        if (k == F_WL || k == F_WR) need_bip = true;
    }
    uint32_t S = 0;
    int w = 0, e1 = 0, e2 = 0, t1 = 0, t2 = 0, wd = 0, hy = 0, k4 = 0, wL = 0;
    auto pack = [&](vector<int>& row) {
        row.resize(kinds.size());
        for (size_t i = 0; i < kinds.size(); i++) {
            switch (kinds[i]) {
                case F_W: row[i] = w; break;
                case F_E1: row[i] = e1; break;
                case F_E2: row[i] = e2; break;
                case F_T1: row[i] = t1; break;
                case F_T2: row[i] = t2; break;
                case F_WEDGE1: row[i] = wd; break;
                case F_HYP1: row[i] = hy; break;
                case F_K4_1: row[i] = k4; break;
                case F_WL: row[i] = wL; break;
                case F_WR: row[i] = w - wL; break;
                case F_WE1: row[i] = w * e1; break;
                case F_W2: row[i] = w * w; break;
                default: row[i] = 0; break;
            }
        }
    };
    vector<int> row;
    pack(row);
    seen.insert(row);

    auto apply = [&](int v, int sgn) {
        // sgn = +1 add, -1 remove. S is the set BEFORE the update when adding,
        // and AFTER the update when removing? We update S first for add, and
        // compute deltas from the set without v.
        uint32_t without = S & ~bit(v);
        int d1 = (need_e1 || need_t1 || need_wd) ? popcnt(g1.adj[v] & without) : 0;
        int d2 = (g2 && (need_e2 || need_t2)) ? popcnt(g2->adj[v] & without) : 0;
        int tri1 = need_t1 ? edges_among(g1, g1.adj[v] & without) : 0;
        int tri2 = (g2 && need_t2) ? edges_among(*g2, g2->adj[v] & without) : 0;
        int k4add = 0;
        if (need_k4) {
            uint32_t Nv = g1.adj[v] & without;
            uint32_t T = Nv;
            while (T) {
                int a = __builtin_ctz(T);
                T &= T - 1;
                uint32_t U = g1.adj[a] & T;
                while (U) {
                    int b = __builtin_ctz(U);
                    U &= U - 1;
                    k4add += popcnt(g1.adj[b] & U);
                }
            }
        }
        int hypadd = 0;
        if (need_hy) {
            for (int id : g1.triples_at[v]) {
                auto tr = g1.triples[id];
                uint32_t m = bit(tr[0]) | bit(tr[1]) | bit(tr[2]);
                if ((without & (m ^ bit(v))) == (m ^ bit(v))) hypadd++;
            }
        }
        int wedge_add = 0;
        if (need_wd) {
            wedge_add += d1 * (d1 - 1) / 2;
            uint32_t Nv = g1.adj[v] & without;
            uint32_t U = Nv;
            while (U) {
                int u = __builtin_ctz(U);
                U &= U - 1;
                wedge_add += popcnt(g1.adj[u] & without);
            }
        }
        w += sgn;
        e1 += sgn * d1;
        e2 += sgn * d2;
        t1 += sgn * tri1;
        t2 += sgn * tri2;
        k4 += sgn * k4add;
        hy += sgn * hypadd;
        wd += sgn * wedge_add;
        if (need_bip && v < nL) wL += sgn;
        S ^= bit(v);
    };

    uint32_t lim = (n >= 32) ? 0 : (1u << n);
    uint32_t prev = 0;
    for (uint32_t i = 1; i < lim; i++) {
        uint32_t gray = i ^ (i >> 1);
        uint32_t diff = gray ^ prev;
        int v = __builtin_ctz(diff);
        int sgn = (gray & bit(v)) ? +1 : -1;
        apply(v, sgn);
        pack(row);
        seen.insert(row);
        if (seen.size() > 1500000) {
            tab.uniq.clear();
            return tab;
        }
        prev = gray;
    }
    tab.uniq.assign(seen.begin(), seen.end());
    return tab;
}

static int eval_poly_feat(const vector<int>& feat, const vector<int>& coeff, int p) {
    long long v = 0;
    for (size_t i = 0; i < coeff.size(); i++) v += 1ll * coeff[i] * feat[i];
    v %= p;
    if (v < 0) v += p;
    return (int)v;
}

struct Hit {
    bool found = false;
    vector<int> qcoeff, fcoeff;
    int checked_pairs = 0;
};

static Hit search_feature_pair(const FeatureTable& tab, int d, const vector<int>& degs) {
    Hit hit;
    int B = tab.B;
    vector<int> idx;
    for (int i = 0; i < B; i++)
        if (degs[i] <= d) idx.push_back(i);
    int b = (int)idx.size();
    if (b == 0 || b > 8) return hit;

    vector<int> zero(B, 0);
    vector<vector<int>> rows;
    for (auto& u : tab.uniq)
        if (u != zero) rows.push_back(u);

    long long totalF = 1;
    for (int i = 0; i < b; i++) totalF *= 3;
    vector<int> fcoeff(B, 0), qcoeff(B, 0);

    for (long long fc = 0; fc < totalF; fc++) {
        fill(fcoeff.begin(), fcoeff.end(), 0);
        long long code = fc;
        for (int i = 0; i < b; i++) {
            fcoeff[idx[i]] = (int)(code % 3);
            code /= 3;
        }
        vector<int> zids;
        for (int r = 0; r < (int)rows.size(); r++)
            if (eval_poly_feat(rows[r], fcoeff, 3) == 0) zids.push_back(r);
        if (zids.empty()) {
            hit.found = true;
            hit.qcoeff.assign(B, 0);
            hit.fcoeff = fcoeff;
            return hit;
        }
        int qlim = 1 << b;
        for (int qc = 1; qc < qlim; qc++) {
            fill(qcoeff.begin(), qcoeff.end(), 0);
            for (int i = 0; i < b; i++)
                if (qc & (1 << i)) qcoeff[idx[i]] = 1;
            hit.checked_pairs++;
            bool ok = true;
            for (int r : zids) {
                if (eval_poly_feat(rows[r], qcoeff, 2) == 0) {
                    ok = false;
                    break;
                }
            }
            if (ok) {
                hit.found = true;
                hit.qcoeff = qcoeff;
                hit.fcoeff = fcoeff;
                return hit;
            }
        }
    }
    return hit;
}

struct Mono {
    uint32_t mask;
    int c;
};

static void add_mono(vector<Mono>& m, uint32_t mask, int c, int p) {
    c %= p;
    if (c < 0) c += p;
    if (!mask || c == 0) return;
    m.push_back({mask, c});
}

static vector<Mono> combine(vector<Mono> m, int p) {
    sort(m.begin(), m.end(), [](const Mono& a, const Mono& b) { return a.mask < b.mask; });
    vector<Mono> out;
    for (auto& x : m) {
        if (!out.empty() && out.back().mask == x.mask)
            out.back().c = (out.back().c + x.c) % p;
        else out.push_back(x);
    }
    vector<Mono> nz;
    for (auto& x : out)
        if (x.c) nz.push_back(x);
    return nz;
}

static int kind_index(const vector<int>& kinds, int kind) {
    for (size_t i = 0; i < kinds.size(); i++)
        if (kinds[i] == kind) return (int)i;
    return -1;
}

static vector<Mono> realize(const Graph& g1, const Graph* g2, const vector<int>& kinds,
                            const vector<int>& coeff, int nL, int p) {
    vector<Mono> m;
    int n = g1.n;
    int iw = kind_index(kinds, F_W), ie1 = kind_index(kinds, F_E1), ie2 = kind_index(kinds, F_E2);
    int it1 = kind_index(kinds, F_T1), it2 = kind_index(kinds, F_T2);
    int iwd = kind_index(kinds, F_WEDGE1), ih = kind_index(kinds, F_HYP1), ik4 = kind_index(kinds, F_K4_1);
    int iwL = kind_index(kinds, F_WL), iwR = kind_index(kinds, F_WR);
    int iwe = kind_index(kinds, F_WE1), iw2 = kind_index(kinds, F_W2);
    auto C = [&](int i) { return i >= 0 ? coeff[i] : 0; };
    if (C(iw))
        for (int i = 0; i < n; i++) add_mono(m, bit(i), C(iw), p);
    if (C(iwL))
        for (int i = 0; i < nL; i++) add_mono(m, bit(i), C(iwL), p);
    if (C(iwR))
        for (int i = nL; i < n; i++) add_mono(m, bit(i), C(iwR), p);
    auto add_edges = [&](const Graph& g, int c) {
        if (!c) return;
        for (int i = 0; i < n; i++)
            for (int j = i + 1; j < n; j++)
                if ((g.adj[i] >> j) & 1u) add_mono(m, bit(i) | bit(j), c, p);
    };
    add_edges(g1, C(ie1));
    if (g2) add_edges(*g2, C(ie2));
    auto add_triangles = [&](const Graph& g, int c) {
        if (!c) return;
        for (int i = 0; i < n; i++)
            for (int j = i + 1; j < n; j++) if ((g.adj[i] >> j) & 1u)
                for (int k = j + 1; k < n; k++)
                    if (((g.adj[i] >> k) & 1u) && ((g.adj[j] >> k) & 1u))
                        add_mono(m, bit(i) | bit(j) | bit(k), c, p);
    };
    add_triangles(g1, C(it1));
    if (g2) add_triangles(*g2, C(it2));
    if (C(iwd)) {
        for (int v = 0; v < n; v++)
            for (int a = 0; a < n; a++) if (a != v && ((g1.adj[v] >> a) & 1u))
                for (int b = a + 1; b < n; b++) if (b != v && ((g1.adj[v] >> b) & 1u))
                    add_mono(m, bit(v) | bit(a) | bit(b), C(iwd), p);
    }
    if (C(ih)) {
        for (auto tr : g1.triples)
            add_mono(m, bit(tr[0]) | bit(tr[1]) | bit(tr[2]), C(ih), p);
    }
    if (C(ik4)) {
        for (int a = 0; a < n; a++)
            for (int b = a + 1; b < n; b++) if ((g1.adj[a] >> b) & 1u)
                for (int c = b + 1; c < n; c++)
                    if (((g1.adj[a] >> c) & 1u) && ((g1.adj[b] >> c) & 1u))
                        for (int d = c + 1; d < n; d++)
                            if (((g1.adj[a] >> d) & 1u) && ((g1.adj[b] >> d) & 1u) &&
                                ((g1.adj[c] >> d) & 1u))
                                add_mono(m, bit(a) | bit(b) | bit(c) | bit(d), C(ik4), p);
    }
    if (C(iw2)) {
        // (sum x_i)^2 multilinear = sum x_i + 2 sum_{i<j} x_i x_j
        int c = C(iw2);
        for (int i = 0; i < n; i++) add_mono(m, bit(i), c, p);
        for (int i = 0; i < n; i++)
            for (int j = i + 1; j < n; j++) add_mono(m, bit(i) | bit(j), 2 * c, p);
    }
    if (C(iwe)) {
        int c = C(iwe);
        for (int u = 0; u < n; u++)
            for (int v = u + 1; v < n; v++) if ((g1.adj[u] >> v) & 1u) {
                add_mono(m, bit(u) | bit(v), c, p);
                add_mono(m, bit(u) | bit(v), c, p);
                for (int i = 0; i < n; i++) if (i != u && i != v)
                    add_mono(m, bit(i) | bit(u) | bit(v), c, p);
            }
    }
    return combine(m, p);
}

static int eval_monos(const vector<Mono>& m, uint32_t S, int p) {
    int v = 0;
    for (auto& x : m)
        if ((S & x.mask) == x.mask) v += x.c;
    return v % p;
}

struct TouchPoly {
    int n = 0, p = 2;
    vector<vector<pair<uint32_t, int>>> touch; // rest mask, coeff
};

static TouchPoly build_touch(const vector<Mono>& m, int n, int p) {
    TouchPoly t;
    t.n = n;
    t.p = p;
    t.touch.assign(n, {});
    for (auto& x : m) {
        uint32_t mask = x.mask;
        while (mask) {
            int v = __builtin_ctz(mask);
            mask &= mask - 1;
            t.touch[v].push_back({x.mask ^ bit(v), x.c});
        }
    }
    return t;
}

static int touch_delta(const TouchPoly& t, int v, uint32_t without) {
    int d = 0;
    for (auto& e : t.touch[v])
        if ((without & e.first) == e.first) d += e.second;
    d %= t.p;
    if (d < 0) d += t.p;
    return d;
}

static bool full_cube_weak(const vector<Mono>& q, const vector<Mono>& F, int n, uint32_t* witness) {
    TouchPoly tq = build_touch(q, n, 2);
    TouchPoly tf = build_touch(F, n, 3);
    uint32_t S = 0;
    int qv = 0, fv = 0;
    uint32_t lim = 1u << n;
    uint32_t prev = 0;
    for (uint32_t i = 1; i < lim; i++) {
        uint32_t gray = i ^ (i >> 1);
        int v = __builtin_ctz(gray ^ prev);
        uint32_t without = S & ~bit(v);
        int dq = touch_delta(tq, v, without);
        int df = touch_delta(tf, v, without);
        if (gray & bit(v)) {
            qv = (qv + dq) & 1;
            fv += df;
            if (fv >= 3) fv -= 3;
            S |= bit(v);
        } else {
            qv = (qv + dq) & 1; // F_2: subtract equals add
            fv -= df;
            if (fv < 0) fv += 3;
            S &= ~bit(v);
        }
        if (qv == 0 && fv == 0) {
            if (witness) *witness = S;
            return false;
        }
        prev = gray;
    }
    return true;
}

static void write_witness(const string& path, int n, int d, const string& family,
                          const vector<Mono>& q, const vector<Mono>& F) {
    ofstream out(path);
    out << "{\n  \"N\": " << n << ",\n  \"d\": " << d << ",\n  \"family\": \"" << family << "\",\n";
    out << "  \"q\": [\n";
    for (size_t i = 0; i < q.size(); i++) {
        out << "    {\"mask\": " << q[i].mask << ", \"c\": " << q[i].c << "}";
        out << (i + 1 == q.size() ? "\n" : ",\n");
    }
    out << "  ],\n  \"F\": [\n";
    for (size_t i = 0; i < F.size(); i++) {
        out << "    {\"mask\": " << F[i].mask << ", \"c\": " << F[i].c << "}";
        out << (i + 1 == F.size() ? "\n" : ",\n");
    }
    out << "  ]\n}\n";
}

static int binom_small(int n, int k) {
    if (k < 0 || k > n) return 0;
    long long r = 1;
    for (int i = 1; i <= k; i++) r = r * (n - k + i) / i;
    return (int)r;
}

static bool symmetric_weight_ok(int n, int d, const vector<int>& qc, const vector<int>& fc) {
    for (int w = 1; w <= n; w++) {
        int q = 0, f = 0;
        for (int k = 1; k <= d; k++) {
            q += qc[k] * (binom_small(w, k) % 2);
            f += fc[k] * (binom_small(w, k) % 3);
        }
        if ((q % 2) == 0 && (f % 3) == 0) return false;
    }
    return true;
}

static int g_bestN[8];
static int g_capture = 0;
static ofstream g_log;

static bool consider_family(const Graph& g1, const Graph* g2, const vector<int>& kinds,
                            const vector<int>& degs, int nL, int d, int ceiling,
                            const string& tag) {
    if (g1.n > 29) {
        printf("SKIP %s N=%d exceeds enumeration cap 29\n", tag.c_str(), g1.n);
        return false;
    }
    FeatureTable tab = collect_unique(g1, g2, kinds, nL);
    if (tab.uniq.empty()) {
        printf("FAMILY %s N=%d d=%d uniq=CAP hit=0\n", tag.c_str(), g1.n, d);
        fflush(stdout);
        g_log << tag << "\t" << g1.n << "\t" << d << "\tCAP\t0\t0\n";
        return false;
    }
    Hit hit = search_feature_pair(tab, d, degs);
    printf("FAMILY %s N=%d d=%d uniq=%d hit=%d pairs=%d\n",
           tag.c_str(), g1.n, d, (int)tab.uniq.size(), hit.found ? 1 : 0, hit.checked_pairs);
    fflush(stdout);
    g_log << tag << "\t" << g1.n << "\t" << d << "\t" << tab.uniq.size() << "\t"
          << (hit.found ? 1 : 0) << "\t" << hit.checked_pairs << "\n";
    g_log.flush();
    if (!hit.found) return false;
    auto q = realize(g1, g2, kinds, hit.qcoeff, nL, 2);
    auto F = realize(g1, g2, kinds, hit.fcoeff, nL, 3);
    uint32_t bad = 0;
    bool ok = full_cube_weak(q, F, g1.n, &bad);
    printf("  REALIZE qterms=%d Fterms=%d cube=%s bad=%u\n",
           (int)q.size(), (int)F.size(), ok ? "OK" : "FAIL", bad);
    fflush(stdout);
    if (!ok) return false;
    if (g1.n > g_bestN[d]) g_bestN[d] = g1.n;
    string safe = tag;
    for (char& c : safe)
        if (!(c == '_' || (c >= 'A' && c <= 'Z') || (c >= 'a' && c <= 'z') || (c >= '0' && c <= '9')))
            c = '_';
    string path = "data/wave43a_" + safe + "_d" + to_string(d) + ".json";
    write_witness(path, g1.n, d, tag, q, F);
    if (g1.n > ceiling) {
        printf("  CAPTURE candidate d=%d N=%d ceiling=%d\n", d, g1.n, ceiling);
        g_capture = 1;
    }
    return true;
}

int main() {
    g_log.open("experiments/wave43a_graph_crt/search_log.tsv");
    g_log << "family\tN\td\tuniq\thit\tpairs\n";
    memset(g_bestN, 0, sizeof(g_bestN));

    {
        vector<int> qc(6, 0), fc(6, 0);
        qc[1] = qc[2] = qc[3] = 1;
        fc[2] = 1; fc[3] = 2;
        printf("SEED_SYM d=3 N=27 ok=%d N=28 ok=%d\n",
               symmetric_weight_ok(27, 3, qc, fc) ? 1 : 0,
               symmetric_weight_ok(28, 3, qc, fc) ? 1 : 0);
        qc.assign(6, 0); fc.assign(6, 0);
        qc[1] = qc[2] = qc[3] = qc[4] = 1;
        fc[2] = fc[3] = fc[4] = 1;
        printf("SEED_SYM d=4 N=36 ok=%d N=37 ok=%d\n",
               symmetric_weight_ok(36, 4, qc, fc) ? 1 : 0,
               symmetric_weight_ok(37, 4, qc, fc) ? 1 : 0);
        qc.assign(7, 0); fc.assign(7, 0);
        qc[1] = qc[2] = qc[3] = qc[4] = qc[5] = 1;
        fc[1] = 1; fc[3] = 1; fc[4] = 2; fc[5] = 1;
        printf("SEED_SYM d=5 N=53 ok=%d N=54 ok=%d\n",
               symmetric_weight_ok(53, 5, qc, fc) ? 1 : 0,
               symmetric_weight_ok(54, 5, qc, fc) ? 1 : 0);
    }

    const int ceil3 = 27, ceil4 = 36;
    vector<int> kinds_deg3 = {F_W, F_E1, F_T1, F_WEDGE1};
    vector<int> degs_deg3 = {1, 2, 3, 3};
    vector<int> kinds_deg3b = {F_W, F_E1, F_E2, F_T1, F_T2};
    vector<int> degs_deg3b = {1, 2, 2, 3, 3};
    vector<int> kinds_hyp = {F_W, F_E1, F_HYP1};
    vector<int> degs_hyp = {1, 2, 3};
    vector<int> kinds_deg4 = {F_W, F_E1, F_T1, F_WEDGE1, F_K4_1};
    vector<int> degs_deg4 = {1, 2, 3, 3, 4};
    vector<int> kinds_bip = {F_WL, F_WR, F_E1, F_WEDGE1};
    vector<int> degs_bip = {1, 1, 2, 3};
    vector<int> kinds_prod = {F_W, F_E1, F_T1, F_WE1, F_W2};
    vector<int> degs_prod = {1, 2, 3, 3, 2};

    vector<Graph> graphs;
    graphs.push_back(complete_graph(27));
    graphs.push_back(complete_graph(28));
    graphs.push_back(paley_graph(13));
    graphs.push_back(paley_graph(17));
    graphs.push_back(cycle_graph(27));
    graphs.push_back(cycle_graph(28));
    graphs.push_back(kneser_k2(7));
    graphs.push_back(kneser_k2(8));
    graphs.push_back(kneser_k2(5));
    graphs.push_back(grid_graph(4, 7));
    graphs.push_back(prism_graph(14));
    graphs.push_back(circulant_graph(28, {1, 2, 7}, "Circ28_127"));
    graphs.push_back(circulant_graph(28, {1, 3, 5, 7}, "Circ28_odd"));
    graphs.push_back(circulant_graph(27, {1, 3, 9}, "Circ27_139"));
    graphs.push_back(circulant_graph(29, {1, 4, 5, 6, 7, 9, 13}, "Circ29_sample"));
    graphs.push_back(complete_bipartite(14, 14));
    graphs.push_back(complete_bipartite(13, 15));
    graphs.push_back(ag23_hypergraph());
    graphs.push_back(projective_plane_graph(3));
    graphs.push_back(projective_plane_graph(5));

    for (auto& g : graphs) {
        if (g.n > 29) {
            printf("SKIP %s N=%d\n", g.name.c_str(), g.n);
            continue;
        }
        consider_family(g, nullptr, kinds_deg3, degs_deg3, 0, 3, ceil3, g.name);
        Graph gc = complement_graph(g);
        consider_family(g, &gc, kinds_deg3b, degs_deg3b, 0, 3, ceil3, g.name + "+comp");
        consider_family(g, nullptr, kinds_prod, degs_prod, 0, 3, ceil3, g.name + "+prod");
        if (!g.triples.empty())
            consider_family(g, nullptr, kinds_hyp, degs_hyp, 0, 3, ceil3, g.name + "+hyp");
        if (g.n <= 22)
            consider_family(g, nullptr, kinds_deg4, degs_deg4, 0, 4, ceil4, g.name + "_d4");
    }

    for (int n : {27, 28, 29}) {
        Graph a = circulant_graph(n, {1, 2}, "C2_" + to_string(n));
        Graph b = circulant_graph(n, {1, 3, 5}, "C3_" + to_string(n));
        consider_family(a, &b, kinds_deg3b, degs_deg3b, 0, 3, ceil3, a.name + "x" + b.name);
        Graph p = paley_graph(n == 29 ? 29 : (n == 27 ? 13 : 17));
        (void)p;
    }
    {
        Graph a = paley_graph(29);
        Graph b = cycle_graph(29);
        consider_family(a, &b, kinds_deg3b, degs_deg3b, 0, 3, ceil3, "Paley29xC29");
        consider_family(a, nullptr, kinds_deg3, degs_deg3, 0, 3, ceil3, "Paley29");
        Graph ac = complement_graph(a);
        consider_family(a, &ac, kinds_deg3b, degs_deg3b, 0, 3, ceil3, "Paley29+comp");
    }

    {
        Graph kb = complete_bipartite(10, 11);
        consider_family(kb, nullptr, kinds_bip, degs_bip, 10, 3, ceil3, "bip_10_11");
        Graph kb2 = complete_bipartite(14, 14);
        consider_family(kb2, nullptr, kinds_bip, degs_bip, 14, 3, ceil3, "bip_14_14");
        Graph kb3 = complete_bipartite(14, 15);
        consider_family(kb3, nullptr, kinds_bip, degs_bip, 14, 3, ceil3, "bip_14_15");
    }

    {
        Graph plane3 = projective_plane_graph(3);
        Graph inc = incidence_from_plane(plane3, 4, "IncPG2_3");
        printf("INCIDENCE %s N=%d\n", inc.name.c_str(), inc.n);
        if (inc.n <= 29)
            consider_family(inc, nullptr, kinds_deg3, degs_deg3, 0, 3, ceil3, inc.name);
        Graph plane5 = projective_plane_graph(5);
        Graph inc5 = incidence_from_plane(plane5, 6, "IncPG2_5");
        printf("INCIDENCE %s N=%d\n", inc5.name.c_str(), inc5.n);
    }

    int paley_best = 0;
    for (int p : {5, 13, 17, 29}) {
        Graph g = paley_graph(p);
        FeatureTable tab = collect_unique(g, nullptr, kinds_deg3, 0);
        Hit hit = search_feature_pair(tab, 3, degs_deg3);
        printf("PALEY_FAMILY p=%d hit=%d uniq=%d\n", p, hit.found ? 1 : 0, (int)tab.uniq.size());
        if (hit.found) paley_best = p;
        g_log << "PaleyFamily" << p << "\t" << p << "\t3\t" << tab.uniq.size() << "\t"
              << (hit.found ? 1 : 0) << "\t" << hit.checked_pairs << "\n";
    }

    printf("BEST_GRAPH_N d3=%d d4=%d paley_best=%d\n", g_bestN[3], g_bestN[4], paley_best);
    printf("N_OVER_D2 d3=%.6f\n", g_bestN[3] ? (double)g_bestN[3] / 9.0 : 0.0);
    printf("CAPTURE %s\n", g_capture ? "yes" : "no");
    g_log.close();
    return 0;
}
