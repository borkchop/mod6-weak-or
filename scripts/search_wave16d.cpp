// Direct search for A o B = I_L with A = U2 V2^T over F2, B = U3 V3^T over F3.
// Methods: atom-clique heuristics, exact max-clique for tiny atom graphs,
// bit-packed simulated annealing, tabu, and alternating exact-row optimization.
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iostream>
#include <random>
#include <string>
#include <vector>

using Clock = std::chrono::steady_clock;

static Clock::time_point g_deadline;
static bool timed_out() { return Clock::now() >= g_deadline; }

struct Rng {
    uint64_t s;
    explicit Rng(uint64_t seed) : s(seed ? seed : 1) {}
    uint64_t next() {
        s ^= s << 13;
        s ^= s >> 7;
        s ^= s << 17;
        return s;
    }
    int below(int n) { return n <= 0 ? 0 : int(next() % uint64_t(n)); }
    double uniform() { return (next() >> 11) * (1.0 / 9007199254740992.0); }
};

static int dot2(uint32_t a, uint32_t b) { return __builtin_popcount(a & b) & 1; }

static int pow3[16];

static void init_pow3() {
    pow3[0] = 1;
    for (int i = 1; i < 16; i++) pow3[i] = pow3[i - 1] * 3;
}

static int trit(int code, int k) { return (code / pow3[k]) % 3; }

static int set_trit(int code, int k, int v) {
    int cur = trit(code, k);
    return code + (v - cur) * pow3[k];
}

static int dot3(int a, int b, int r) {
    int s = 0;
    for (int k = 0; k < r; k++) s += trit(a, k) * trit(b, k);
    return s % 3;
}

struct Atom {
    uint32_t u2, v2;
    int u3, v3;
};

static bool compatible(const Atom& a, const Atom& b, int r3) {
    int aij = dot2(a.u2, b.v2);
    int bij = dot3(a.u3, b.v3, r3);
    int aji = dot2(b.u2, a.v2);
    int bji = dot3(b.u3, a.v3, r3);
    return (aij == 0 || bij == 0) && (aji == 0 || bji == 0);
}

static Atom random_atom(Rng& rng, int r2, int r3) {
    uint32_t mask2 = r2 >= 32 ? 0xffffffffu : ((1u << r2) - 1u);
    Atom a;
    do { a.u2 = uint32_t(rng.next()) & mask2; } while (a.u2 == 0);
    a.v2 = uint32_t(rng.next()) & mask2;
    if (dot2(a.u2, a.v2) == 0) {
        int bit = __builtin_ctz(a.u2);
        a.v2 ^= (1u << bit);
    }
    int lim3 = pow3[r3];
    do { a.u3 = rng.below(lim3); } while (a.u3 == 0);
    a.v3 = rng.below(lim3);
    int d = dot3(a.u3, a.v3, r3);
    if (d != 1) {
        int k = 0;
        while (k < r3 && trit(a.u3, k) == 0) k++;
        int uk = trit(a.u3, k);
        int vk = trit(a.v3, k);
        int need = (1 - d + 3) % 3;  // add this to the product uk*vk
        // new product = old product + need, new vk = new product * inv(uk)
        int new_prod = (uk * vk + need) % 3;
        int inv = (uk == 1) ? 1 : 2;  // 2*2=1 mod 3
        int new_vk = (new_prod * inv) % 3;
        a.v3 = set_trit(a.v3, k, new_vk);
    }
    return a;
}

static void enumerate_atoms(int r2, int r3, std::vector<Atom>& out) {
    out.clear();
    uint32_t n2 = 1u << r2;
    int n3 = pow3[r3];
    std::vector<std::pair<uint32_t, uint32_t>> p2;
    for (uint32_t u = 1; u < n2; u++)
        for (uint32_t v = 0; v < n2; v++)
            if (dot2(u, v) == 1) p2.push_back({u, v});
    std::vector<std::pair<int, int>> p3;
    for (int u = 1; u < n3; u++)
        for (int v = 0; v < n3; v++)
            if (dot3(u, v, r3) == 1) p3.push_back({u, v});
    out.reserve(p2.size() * p3.size());
    for (auto& a : p2)
        for (auto& b : p3)
            out.push_back(Atom{a.first, a.second, b.first, b.second});
}

struct Clique {
    std::vector<Atom> atoms;
};

static bool fits(const Clique& c, const Atom& a, int r3) {
    for (const auto& b : c.atoms)
        if (!compatible(a, b, r3)) return false;
    return true;
}

static Clique greedy_random(const std::vector<Atom>& all, Rng& rng, int r3) {
    std::vector<int> order(all.size());
    for (int i = 0; i < int(all.size()); i++) order[i] = i;
    for (int i = int(all.size()) - 1; i > 0; i--) {
        int j = rng.below(i + 1);
        std::swap(order[i], order[j]);
    }
    Clique c;
    for (int id : order) {
        if (fits(c, all[id], r3)) c.atoms.push_back(all[id]);
    }
    return c;
}

static void extend_by_scan(Clique& c, const std::vector<Atom>& all, int r3) {
    bool added = true;
    while (added && !timed_out()) {
        added = false;
        for (const auto& a : all) {
            if (fits(c, a, r3)) {
                c.atoms.push_back(a);
                added = true;
            }
        }
    }
}

// Exact Bron–Kerbosch with pivoting, bitset adjacency, n <= 256.
static int bk_best = 0;
static std::vector<int> bk_clique, bk_best_set;
static int bk_nodes = 0;
static int bk_node_cap = 0;

static void bk(const std::vector<std::vector<uint64_t>>& adj, std::vector<uint64_t> P,
               std::vector<uint64_t> X, int words, int n) {
    if (bk_nodes++ > bk_node_cap || timed_out()) return;
    int pcount = 0, xcount = 0;
    for (int w = 0; w < words; w++) {
        pcount += __builtin_popcountll(P[w]);
        xcount += __builtin_popcountll(X[w]);
    }
    if (pcount == 0 && xcount == 0) {
        if (int(bk_clique.size()) > bk_best) {
            bk_best = int(bk_clique.size());
            bk_best_set = bk_clique;
        }
        return;
    }
    if (int(bk_clique.size()) + pcount <= bk_best) return;
    // Pivot: vertex in P|X with max neighbors in P.
    int pivot = -1, best_nb = -1;
    for (int v = 0; v < n; v++) {
        uint64_t bit = 1ull << (v & 63);
        int w = v >> 6;
        if (((P[w] | X[w]) & bit) == 0) continue;
        int nb = 0;
        for (int ww = 0; ww < words; ww++) nb += __builtin_popcountll(P[ww] & adj[v][ww]);
        if (nb > best_nb) {
            best_nb = nb;
            pivot = v;
        }
    }
    std::vector<int> cand;
    for (int v = 0; v < n; v++) {
        uint64_t bit = 1ull << (v & 63);
        int w = v >> 6;
        if ((P[w] & bit) == 0) continue;
        if (pivot >= 0) {
            uint64_t pbit = 1ull << (pivot & 63);
            if (adj[pivot][v >> 6] & pbit) continue;  // skip neighbors of pivot
        }
        cand.push_back(v);
    }
    for (int v : cand) {
        if (timed_out() || bk_nodes > bk_node_cap) return;
        bk_clique.push_back(v);
        std::vector<uint64_t> P2(words), X2(words);
        for (int w = 0; w < words; w++) {
            P2[w] = P[w] & adj[v][w];
            X2[w] = X[w] & adj[v][w];
        }
        bk(adj, P2, X2, words, n);
        bk_clique.pop_back();
        P[v >> 6] &= ~(1ull << (v & 63));
        X[v >> 6] |= (1ull << (v & 63));
    }
}

static Clique exact_clique(const std::vector<Atom>& all, int r3, int node_cap) {
    int n = int(all.size());
    int words = (n + 63) / 64;
    std::vector<std::vector<uint64_t>> adj(n, std::vector<uint64_t>(words, 0));
    for (int i = 0; i < n; i++) {
        for (int j = i + 1; j < n; j++) {
            if (compatible(all[i], all[j], r3)) {
                adj[i][j >> 6] |= 1ull << (j & 63);
                adj[j][i >> 6] |= 1ull << (i & 63);
            }
        }
    }
    bk_best = 0;
    bk_clique.clear();
    bk_best_set.clear();
    bk_nodes = 0;
    bk_node_cap = node_cap;
    std::vector<uint64_t> P(words, 0), X(words, 0);
    for (int i = 0; i < n; i++) P[i >> 6] |= 1ull << (i & 63);
    bk(adj, P, X, words, n);
    Clique c;
    for (int id : bk_best_set) c.atoms.push_back(all[id]);
    std::fprintf(stderr, "exact clique n=%d best=%d nodes=%d\n", n, bk_best, bk_nodes);
    return c;
}

// ---------------- factor search ----------------

struct State {
    int L, r2, r3;
    std::vector<uint32_t> u2, v2;
    std::vector<int> u3, v3;  // base-3 codes
};

static int energy_of(const State& s) {
    int bad = 0;
    for (int i = 0; i < s.L; i++) {
        if (dot2(s.u2[i], s.v2[i]) != 1) bad++;
        if (dot3(s.u3[i], s.v3[i], s.r3) != 1) bad++;
        for (int j = 0; j < i; j++) {
            int aij = dot2(s.u2[i], s.v2[j]);
            int bij = dot3(s.u3[i], s.v3[j], s.r3);
            int aji = dot2(s.u2[j], s.v2[i]);
            int bji = dot3(s.u3[j], s.v3[i], s.r3);
            if (aij && bij) bad++;
            if (aji && bji) bad++;
        }
    }
    return bad;
}

static void seed_product(State& s) {
    // L must be r2*r3. Index a*r3+i: U2=V2=e_a, U3=V3=e_i.
    for (int a = 0; a < s.r2; a++) {
        for (int i = 0; i < s.r3; i++) {
            int idx = a * s.r3 + i;
            if (idx >= s.L) return;
            s.u2[idx] = 1u << a;
            s.v2[idx] = 1u << a;
            s.u3[idx] = pow3[i];
            s.v3[idx] = pow3[i];
        }
    }
}

static void seed_random(State& s, Rng& rng) {
    for (int i = 0; i < s.L; i++) {
        Atom a = random_atom(rng, s.r2, s.r3);
        s.u2[i] = a.u2;
        s.v2[i] = a.v2;
        s.u3[i] = a.u3;
        s.v3[i] = a.v3;
    }
}

static void load_clique(State& s, const Clique& c) {
    s.L = int(c.atoms.size());
    s.u2.resize(s.L);
    s.v2.resize(s.L);
    s.u3.resize(s.L);
    s.v3.resize(s.L);
    for (int i = 0; i < s.L; i++) {
        s.u2[i] = c.atoms[i].u2;
        s.v2[i] = c.atoms[i].v2;
        s.u3[i] = c.atoms[i].u3;
        s.v3[i] = c.atoms[i].v3;
    }
}

// Column-i violations that depend on v2[i], given the rest.
static int col_v2_cost(const State& s, int i, uint32_t v) {
    int bad = 0;
    if (dot2(s.u2[i], v) != 1) bad++;
    for (int k = 0; k < s.L; k++) {
        if (k == i) continue;
        int a = dot2(s.u2[k], v);
        int b = dot3(s.u3[k], s.v3[i], s.r3);
        if (a && b) bad++;
    }
    return bad;
}

static int row_u2_cost(const State& s, int i, uint32_t u) {
    int bad = 0;
    if (dot2(u, s.v2[i]) != 1) bad++;
    for (int k = 0; k < s.L; k++) {
        if (k == i) continue;
        int a = dot2(u, s.v2[k]);
        int b = dot3(s.u3[i], s.v3[k], s.r3);
        if (a && b) bad++;
    }
    return bad;
}

static int col_v3_cost(const State& s, int i, int v) {
    int bad = 0;
    if (dot3(s.u3[i], v, s.r3) != 1) bad++;
    for (int k = 0; k < s.L; k++) {
        if (k == i) continue;
        int a = dot2(s.u2[k], s.v2[i]);
        int b = dot3(s.u3[k], v, s.r3);
        if (a && b) bad++;
    }
    return bad;
}

static int row_u3_cost(const State& s, int i, int u) {
    int bad = 0;
    if (dot3(u, s.v3[i], s.r3) != 1) bad++;
    for (int k = 0; k < s.L; k++) {
        if (k == i) continue;
        int a = dot2(s.u2[i], s.v2[k]);
        int b = dot3(u, s.v3[k], s.r3);
        if (a && b) bad++;
    }
    return bad;
}

static bool exact_pass(State& s, Rng& rng) {
    bool improved = false;
    int n2 = 1 << s.r2;
    int n3 = pow3[s.r3];
    std::vector<int> order(s.L);
    for (int i = 0; i < s.L; i++) order[i] = i;
    for (int t = s.L - 1; t > 0; t--) std::swap(order[t], order[rng.below(t + 1)]);
    for (int i : order) {
        if (timed_out()) return improved;
        int best = col_v2_cost(s, i, s.v2[i]);
        uint32_t bestv = s.v2[i];
        for (int v = 0; v < n2; v++) {
            int c = col_v2_cost(s, i, uint32_t(v));
            if (c < best) {
                best = c;
                bestv = uint32_t(v);
            }
        }
        if (bestv != s.v2[i]) {
            s.v2[i] = bestv;
            improved = true;
        }
        best = row_u2_cost(s, i, s.u2[i]);
        uint32_t bestu = s.u2[i];
        for (int u = 0; u < n2; u++) {
            int c = row_u2_cost(s, i, uint32_t(u));
            if (c < best) {
                best = c;
                bestu = uint32_t(u);
            }
        }
        if (bestu != s.u2[i]) {
            s.u2[i] = bestu;
            improved = true;
        }
        best = col_v3_cost(s, i, s.v3[i]);
        int bestv3 = s.v3[i];
        for (int v = 0; v < n3; v++) {
            int c = col_v3_cost(s, i, v);
            if (c < best) {
                best = c;
                bestv3 = v;
            }
        }
        if (bestv3 != s.v3[i]) {
            s.v3[i] = bestv3;
            improved = true;
        }
        best = row_u3_cost(s, i, s.u3[i]);
        int bestu3 = s.u3[i];
        for (int u = 0; u < n3; u++) {
            int c = row_u3_cost(s, i, u);
            if (c < best) {
                best = c;
                bestu3 = u;
            }
        }
        if (bestu3 != s.u3[i]) {
            s.u3[i] = bestu3;
            improved = true;
        }
    }
    return improved;
}

static void sa_search(State& s, Rng& rng, int& best_energy, State& best_state) {
    int e = energy_of(s);
    if (e < best_energy) {
        best_energy = e;
        best_state = s;
    }
    double T = 1.5;
    int n2mask = (1 << s.r2) - 1;
    int steps = 0;
    std::vector<int> tabu_until(s.L * 8, 0);
    while (!timed_out() && e > 0) {
        steps++;
        int i = rng.below(s.L);
        int which = rng.below(4);
        int old_e = e;
        uint32_t old2 = 0;
        int old3 = 0;
        if (which == 0) {
            old2 = s.u2[i];
            int bit = rng.below(s.r2);
            s.u2[i] ^= (1u << bit);
            s.u2[i] &= uint32_t(n2mask);
        } else if (which == 1) {
            old2 = s.v2[i];
            int bit = rng.below(s.r2);
            s.v2[i] ^= (1u << bit);
            s.v2[i] &= uint32_t(n2mask);
        } else if (which == 2) {
            old3 = s.u3[i];
            int k = rng.below(s.r3);
            int nv = (trit(s.u3[i], k) + 1 + rng.below(2)) % 3;
            s.u3[i] = set_trit(s.u3[i], k, nv);
        } else {
            old3 = s.v3[i];
            int k = rng.below(s.r3);
            int nv = (trit(s.v3[i], k) + 1 + rng.below(2)) % 3;
            s.v3[i] = set_trit(s.v3[i], k, nv);
        }
        int ne = energy_of(s);
        int slot = (i * 4 + which);
        bool reject = false;
        if (ne > e) {
            double p = std::exp(-(ne - e) / T);
            if (rng.uniform() > p) reject = true;
        }
        if (!reject && tabu_until[slot] > steps && ne >= e) reject = true;
        if (reject) {
            if (which == 0) s.u2[i] = old2;
            else if (which == 1) s.v2[i] = old2;
            else if (which == 2) s.u3[i] = old3;
            else s.v3[i] = old3;
            e = old_e;
        } else {
            e = ne;
            tabu_until[slot] = steps + 7;
            if (e < best_energy) {
                best_energy = e;
                best_state = s;
            }
        }
        if ((steps & 255) == 0) T *= 0.97;
        if (T < 0.05) T = 0.8;
        if ((steps & 1023) == 0 && s.r2 <= 8 && s.r3 <= 6) {
            exact_pass(s, rng);
            e = energy_of(s);
            if (e < best_energy) {
                best_energy = e;
                best_state = s;
            }
        }
    }
}

// The SA function references a dummy; keep compilation clean by not using it.
// (Placeholder removed below if the compiler complains — see the rewrite note.)

static int rank_f2_mat(const std::vector<std::vector<int>>& M) {
    int n = int(M.size());
    if (!n) return 0;
    std::vector<uint64_t> rows(n, 0);
    // n <= 128 assumed for the rank helper used on witnesses; fall back if larger.
    if (n > 63) {
        // Bit-packed with two words via vector of ints, simple GE.
        std::vector<std::vector<int>> A = M;
        int rank = 0;
        int m = int(A[0].size());
        for (int col = 0; col < m && rank < n; col++) {
            int piv = -1;
            for (int i = rank; i < n; i++) if (A[i][col]) { piv = i; break; }
            if (piv < 0) continue;
            std::swap(A[rank], A[piv]);
            for (int i = 0; i < n; i++) if (i != rank && A[i][col])
                for (int j = col; j < m; j++) A[i][j] ^= A[rank][j];
            rank++;
        }
        return rank;
    }
    for (int i = 0; i < n; i++) {
        uint64_t row = 0;
        for (int j = 0; j < int(M[i].size()); j++) if (M[i][j]) row |= 1ull << j;
        rows[i] = row;
    }
    int rank = 0;
    int m = int(M[0].size());
    for (int col = 0; col < m; col++) {
        int piv = -1;
        for (int i = rank; i < n; i++) if ((rows[i] >> col) & 1ull) { piv = i; break; }
        if (piv < 0) continue;
        std::swap(rows[rank], rows[piv]);
        for (int i = 0; i < n; i++) if (i != rank && ((rows[i] >> col) & 1ull)) rows[i] ^= rows[rank];
        rank++;
    }
    return rank;
}

static int rank_f3_mat(std::vector<std::vector<int>> A) {
    int n = int(A.size());
    if (!n) return 0;
    int m = int(A[0].size());
    int rank = 0;
    for (int col = 0; col < m && rank < n; col++) {
        int piv = -1;
        for (int i = rank; i < n; i++) if (A[i][col]) { piv = i; break; }
        if (piv < 0) continue;
        std::swap(A[rank], A[piv]);
        int inv = A[rank][col] == 1 ? 1 : 2;
        if (inv != 1) for (int j = col; j < m; j++) A[rank][j] = (A[rank][j] * inv) % 3;
        for (int i = 0; i < n; i++) if (i != rank && A[i][col]) {
            int f = A[i][col];
            for (int j = col; j < m; j++) A[i][j] = (A[i][j] - f * A[rank][j] % 3 + 3) % 3;
        }
        rank++;
    }
    return rank;
}

static void decode3(int code, int r, std::vector<int>& out) {
    out.resize(r);
    for (int k = 0; k < r; k++) out[k] = trit(code, k);
}

static void decode2(uint32_t code, int r, std::vector<int>& out) {
    out.resize(r);
    for (int k = 0; k < r; k++) out[k] = (code >> k) & 1;
}

static void write_json(const std::string& path, const State& s, const std::string& name) {
    std::vector<std::vector<int>> U2(s.L), V2(s.L), U3(s.L), V3(s.L);
    for (int i = 0; i < s.L; i++) {
        decode2(s.u2[i], s.r2, U2[i]);
        decode2(s.v2[i], s.r2, V2[i]);
        decode3(s.u3[i], s.r3, U3[i]);
        decode3(s.v3[i], s.r3, V3[i]);
    }
    std::vector<std::vector<int>> A(s.L, std::vector<int>(s.L)), B(s.L, std::vector<int>(s.L));
    for (int i = 0; i < s.L; i++)
        for (int j = 0; j < s.L; j++) {
            A[i][j] = dot2(s.u2[i], s.v2[j]);
            B[i][j] = dot3(s.u3[i], s.v3[j], s.r3);
        }
    int r2 = rank_f2_mat(A);
    int r3 = rank_f3_mat(B);
    std::ofstream out(path);
    out << "{\n";
    out << "  \"name\": \"" << name << "\",\n";
    out << "  \"source\": \"direct_factor_search\",\n";
    out << "  \"L\": " << s.L << ",\n";
    out << "  \"factor_r2\": " << s.r2 << ",\n";
    out << "  \"factor_r3\": " << s.r3 << ",\n";
    out << "  \"rank2\": " << r2 << ",\n";
    out << "  \"rank3\": " << r3 << ",\n";
    auto dump = [&](const char* key, const std::vector<std::vector<int>>& M, bool last) {
        out << "  \"" << key << "\": [\n";
        for (int i = 0; i < s.L; i++) {
            out << "    [";
            for (int k = 0; k < int(M[i].size()); k++) {
                if (k) out << ", ";
                out << M[i][k];
            }
            out << "]" << (i + 1 == s.L ? "\n" : ",\n");
        }
        out << "  ]" << (last ? "\n" : ",\n");
    };
    dump("U2", U2, false);
    dump("V2", V2, false);
    dump("U3", U3, false);
    dump("V3", V3, true);
    out << "}\n";
    std::printf("WROTE %s L=%d factor=(%d,%d) rank=(%d,%d)\n", path.c_str(), s.L, s.r2, s.r3, r2, r3);
}

static Clique sample_clique_search(int r2, int r3, Rng& rng, int samples) {
    Clique best;
    for (int t = 0; t < samples && !timed_out(); t++) {
        Clique c;
        // Try to grow from empty by random atoms, with a few passes.
        for (int pass = 0; pass < 3; pass++) {
            for (int s = 0; s < 4000 && !timed_out(); s++) {
                Atom a = random_atom(rng, r2, r3);
                if (fits(c, a, r3)) c.atoms.push_back(a);
            }
        }
        if (c.atoms.size() > best.atoms.size()) best = c;
    }
    return best;
}

static int try_grow(State& s, Rng& rng, int target_L) {
    // Append rows and try to repair with exact passes + short SA.
    while (s.L < target_L && !timed_out()) {
        State t = s;
        t.L += 1;
        t.u2.push_back(0);
        t.v2.push_back(0);
        t.u3.push_back(0);
        t.v3.push_back(0);
        Atom a = random_atom(rng, t.r2, t.r3);
        t.u2.back() = a.u2;
        t.v2.back() = a.v2;
        t.u3.back() = a.u3;
        t.v3.back() = a.v3;
        for (int rep = 0; rep < 8 && !timed_out(); rep++) {
            exact_pass(t, rng);
            if (energy_of(t) == 0) break;
            // Resample the newest row.
            a = random_atom(rng, t.r2, t.r3);
            t.u2.back() = a.u2;
            t.v2.back() = a.v2;
            t.u3.back() = a.u3;
            t.v3.back() = a.v3;
        }
        exact_pass(t, rng);
        if (energy_of(t) != 0) return s.L;
        s = t;
        std::fprintf(stderr, "grew to L=%d at (%d,%d)\n", s.L, s.r2, s.r3);
    }
    return s.L;
}

int main(int argc, char** argv) {
    init_pow3();
    int r2 = 4, r3 = 4, seconds = 20;
    uint64_t seed = 16;
    std::string outdir = "experiments/wave16d/witnesses";
    for (int i = 1; i < argc; i++) {
        std::string a = argv[i];
        if (a == "--r2" && i + 1 < argc) r2 = std::atoi(argv[++i]);
        else if (a == "--r3" && i + 1 < argc) r3 = std::atoi(argv[++i]);
        else if (a == "--seconds" && i + 1 < argc) seconds = std::atoi(argv[++i]);
        else if (a == "--seed" && i + 1 < argc) seed = std::strtoull(argv[++i], nullptr, 10);
        else if (a == "--out" && i + 1 < argc) outdir = argv[++i];
    }
    if (seconds > 170) seconds = 170;
    g_deadline = Clock::now() + std::chrono::seconds(seconds);
    Rng rng(seed + 1000 * r2 + r3);

    Clique best;
    // Product construction is always feasible at L = r2*r3.
    {
        State prod;
        prod.r2 = r2;
        prod.r3 = r3;
        prod.L = r2 * r3;
        prod.u2.assign(prod.L, 0);
        prod.v2.assign(prod.L, 0);
        prod.u3.assign(prod.L, 0);
        prod.v3.assign(prod.L, 0);
        seed_product(prod);
        if (energy_of(prod) != 0) {
            std::fprintf(stderr, "product seed failed\n");
            return 2;
        }
        best.atoms.resize(prod.L);
        for (int i = 0; i < prod.L; i++)
            best.atoms[i] = Atom{prod.u2[i], prod.v2[i], prod.u3[i], prod.v3[i]};
        std::fprintf(stderr, "product L=%d\n", prod.L);
    }

    long long atoms_est = 1;
    // rough atom count
    atoms_est = (long long)((1 << r2) - 1) * (1 << (r2 - 1)) * (long long)(pow3[r3] - 1) * pow3[r3 - 1];
    std::fprintf(stderr, "atom estimate %lld\n", atoms_est);

    if (atoms_est <= 20000 && !timed_out()) {
        std::vector<Atom> all;
        enumerate_atoms(r2, r3, all);
        std::fprintf(stderr, "enumerated %zu atoms\n", all.size());
        if (all.size() <= 220 && !timed_out()) {
            Clique ex = exact_clique(all, r3, 20000000);
            if (ex.atoms.size() > best.atoms.size()) best = ex;
        }
        int restarts = 0;
        while (!timed_out() && restarts < 400) {
            Clique c = greedy_random(all, rng, r3);
            if (c.atoms.size() > best.atoms.size()) {
                best = c;
                std::fprintf(stderr, "greedy L=%zu\n", best.atoms.size());
            }
            restarts++;
        }
        extend_by_scan(best, all, r3);
    } else {
        Clique c = sample_clique_search(r2, r3, rng, 200);
        if (c.atoms.size() > best.atoms.size()) best = c;
    }

    // Factor SA trying to beat the current best by one or more rows.
    State cur;
    cur.r2 = r2;
    cur.r3 = r3;
    load_clique(cur, best);
    int target = int(best.atoms.size()) + 1;
    while (!timed_out() && target <= int(best.atoms.size()) + 8) {
        State s = cur;
        // grow the arrays to target with random atoms
        while (int(s.u2.size()) < target) {
            Atom a = random_atom(rng, r2, r3);
            s.u2.push_back(a.u2);
            s.v2.push_back(a.v2);
            s.u3.push_back(a.u3);
            s.v3.push_back(a.v3);
        }
        s.L = target;
        int best_e = energy_of(s);
        State best_s = s;
        // short exact repair first
        for (int rep = 0; rep < 6 && !timed_out() && best_e > 0; rep++) {
            exact_pass(s, rng);
            best_e = energy_of(s);
            best_s = s;
        }
        if (best_e > 0 && !timed_out()) sa_search(s, rng, best_e, best_s);
        if (best_e == 0) {
            cur = best_s;
            best.atoms.clear();
            for (int i = 0; i < cur.L; i++)
                best.atoms.push_back(Atom{cur.u2[i], cur.v2[i], cur.u3[i], cur.v3[i]});
            std::fprintf(stderr, "SA reached L=%d energy 0\n", cur.L);
            target = cur.L + 1;
        } else {
            std::fprintf(stderr, "SA failed L=%d best energy %d\n", target, best_e);
            target++;
            // don't spend the whole budget on impossible lengths; one failure advances
            if (target > int(best.atoms.size()) + 3) break;
        }
    }

    // Final grow attempt from the best clique.
    load_clique(cur, best);
    try_grow(cur, rng, cur.L + 6);
    if (cur.L > int(best.atoms.size())) {
        best.atoms.clear();
        for (int i = 0; i < cur.L; i++)
            best.atoms.push_back(Atom{cur.u2[i], cur.v2[i], cur.u3[i], cur.v3[i]});
    }

    State out;
    out.r2 = r2;
    out.r3 = r3;
    load_clique(out, best);
    int e = energy_of(out);
    if (e != 0) {
        std::fprintf(stderr, "internal energy %d, refusing to write\n", e);
        return 3;
    }
    char path[512];
    std::snprintf(path, sizeof(path), "%s/search_r2%d_r3%d.json", outdir.c_str(), r2, r3);
    char name[128];
    std::snprintf(name, sizeof(name), "search_r2%d_r3%d_L%d", r2, r3, out.L);
    write_json(path, out, name);
    std::printf("BEST r2=%d r3=%d L=%d product=%d\n", r2, r3, out.L, r2 * r3);
    return 0;
}
