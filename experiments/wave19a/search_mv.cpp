// Wave 19A: Z/6Z matching-vector search.
// Symmetric bitset clique, residue-restricted clique, non-symmetric growth, ILS.
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iostream>
#include <numeric>
#include <random>
#include <string>
#include <vector>

using namespace std;

static inline int mod6(int x) {
    x %= 6;
    if (x < 0) x += 6;
    return x;
}

struct Clock {
    chrono::steady_clock::time_point t0;
    double limit;
    Clock(double lim) : t0(chrono::steady_clock::now()), limit(lim) {}
    double elapsed() const {
        return chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    }
    bool done() const { return elapsed() >= limit; }
};

static int ip_raw(const uint8_t* a, const uint8_t* b, int m) {
    int s = 0;
    for (int k = 0; k < m; ++k) s += int(a[k]) * int(b[k]);
    return mod6(s);
}

static void decode(int code, int m, uint8_t* out) {
    for (int k = 0; k < m; ++k) {
        out[k] = uint8_t(code % 6);
        code /= 6;
    }
}

static int encode(const uint8_t* v, int m) {
    int code = 0, p = 1;
    for (int k = 0; k < m; ++k) {
        code += int(v[k]) * p;
        p *= 6;
    }
    return code;
}

static int ip_code(int ca, int cb, int m) {
    uint8_t a[16], b[16];
    decode(ca, m, a);
    decode(cb, m, b);
    return ip_raw(a, b, m);
}

struct Family {
    int m = 0;
    vector<vector<uint8_t>> U, V;
};

static bool is_mv(const Family& F) {
    int M = (int)F.U.size();
    if (M == 0 || (int)F.V.size() != M) return false;
    for (int i = 0; i < M; ++i) {
        for (int j = 0; j < M; ++j) {
            int val = ip_raw(F.U[i].data(), F.V[j].data(), F.m);
            if (i == j) {
                if (val != 0) return false;
            } else if (val == 0) {
                return false;
            }
        }
    }
    return true;
}

static void write_family(const string& path, const Family& F, const string& name, const string& method) {
    ofstream out(path);
    int M = (int)F.U.size();
    out << "{\n  \"name\": \"" << name << "\",\n";
    out << "  \"M\": " << M << ",\n  \"m\": " << F.m << ",\n";
    out << "  \"method\": \"" << method << "\",\n";
    out << "  \"symmetric\": " << (F.U == F.V ? "true" : "false") << ",\n";
    out << "  \"U\": [\n";
    for (int i = 0; i < M; ++i) {
        out << "    [";
        for (int k = 0; k < F.m; ++k) {
            if (k) out << ", ";
            out << int(F.U[i][k]);
        }
        out << "]" << (i + 1 == M ? "\n" : ",\n");
    }
    out << "  ],\n  \"V\": [\n";
    for (int i = 0; i < M; ++i) {
        out << "    [";
        for (int k = 0; k < F.m; ++k) {
            if (k) out << ", ";
            out << int(F.V[i][k]);
        }
        out << "]" << (i + 1 == M ? "\n" : ",\n");
    }
    out << "  ]\n}\n";
}

static Family load_seed(const string& path) {
    // Minimal JSON loader for our own witness format: lists of integer vectors.
    Family F;
    ifstream in(path);
    if (!in) return F;
    string s((istreambuf_iterator<char>(in)), istreambuf_iterator<char>());
    auto grab_int = [&](const string& key) {
        auto p = s.find("\"" + key + "\"");
        if (p == string::npos) return 0;
        p = s.find(':', p);
        return atoi(s.c_str() + p + 1);
    };
    F.m = grab_int("m");
    auto parse_list = [&](const string& key, vector<vector<uint8_t>>& dest) {
        auto p = s.find("\"" + key + "\"");
        if (p == string::npos) return;
        p = s.find('[', p);
        int depth = 0;
        vector<uint8_t> cur;
        bool in_vec = false;
        for (size_t i = p; i < s.size(); ++i) {
            char c = s[i];
            if (c == '[') {
                depth++;
                if (depth == 2) {
                    in_vec = true;
                    cur.clear();
                }
            } else if (c == ']') {
                if (depth == 2 && in_vec) {
                    dest.push_back(cur);
                    in_vec = false;
                }
                depth--;
                if (depth == 0) break;
            } else if (in_vec && (isdigit((unsigned char)c))) {
                int v = 0;
                while (i < s.size() && isdigit((unsigned char)s[i])) {
                    v = v * 10 + (s[i] - '0');
                    i++;
                }
                i--;
                cur.push_back(uint8_t(v));
            }
        }
    };
    parse_list("U", F.U);
    parse_list("V", F.V);
    if (F.V.empty()) F.V = F.U;
    return F;
}

// ---------- isotropic enumeration ----------
static vector<int> isotropic_codes(int m, int alphabet_max) {
    // alphabet_max=5 means full Z/6Z. Smaller means coordinates in 0..alphabet_max.
    int base = alphabet_max + 1;
    long long total = 1;
    for (int i = 0; i < m; ++i) total *= base;
    vector<int> out;
    out.reserve(size_t(total / 4));
    uint8_t v[16];
    for (long long code = 0; code < total; ++code) {
        long long x = code;
        int sq = 0;
        bool nonzero = false;
        for (int k = 0; k < m; ++k) {
            int d = int(x % base);
            x /= base;
            v[k] = uint8_t(d);
            sq += d * d;
            if (d) nonzero = true;
        }
        if (nonzero && mod6(sq) == 0) {
            // store as base-6 code so ip_code works
            out.push_back(encode(v, m));
        }
    }
    return out;
}

// ---------- bitset clique ----------
struct Graph {
    int n = 0;
    int words = 0;
    vector<uint64_t> adj; // n * words
    const uint64_t* row(int i) const { return &adj[size_t(i) * words]; }
    uint64_t* row(int i) { return &adj[size_t(i) * words]; }
};

static Graph build_graph(const vector<int>& codes, int m, const vector<int>& allowed, Clock& clk) {
    Graph G;
    G.n = (int)codes.size();
    G.words = (G.n + 63) / 64;
    G.adj.assign(size_t(G.n) * G.words, 0);
    vector<uint8_t> vec(size_t(G.n) * m);
    for (int i = 0; i < G.n; ++i) decode(codes[i], m, &vec[size_t(i) * m]);
    bool allow[6] = {false, false, false, false, false, false};
    for (int a : allowed) allow[a] = true;
    for (int i = 0; i < G.n; ++i) {
        if ((i & 255) == 0 && clk.done()) break;
        const uint8_t* ui = &vec[size_t(i) * m];
        for (int j = i + 1; j < G.n; ++j) {
            int val = ip_raw(ui, &vec[size_t(j) * m], m);
            if (allow[val]) {
                G.row(i)[j >> 6] |= 1ULL << (j & 63);
                G.row(j)[i >> 6] |= 1ULL << (i & 63);
            }
        }
    }
    return G;
}

static vector<int> greedy_clique(const Graph& G, const vector<int>& order) {
    int n = G.n, W = G.words;
    vector<uint64_t> cand(W, ~0ULL);
    if (n & 63) cand[W - 1] = (1ULL << (n & 63)) - 1;
    vector<int> clique;
    for (int v : order) {
        if ((cand[v >> 6] >> (v & 63)) & 1ULL) {
            clique.push_back(v);
            const uint64_t* r = G.row(v);
            for (int w = 0; w < W; ++w) cand[w] &= r[w];
        }
    }
    return clique;
}

static vector<int> clique_search(const Graph& G, mt19937& rng, Clock& clk, const vector<int>& seed_idx) {
    vector<int> best = seed_idx;
    vector<int> order(G.n);
    iota(order.begin(), order.end(), 0);
    // seed greedy from identity order and random orders
    while (!clk.done()) {
        shuffle(order.begin(), order.end(), rng);
        auto c = greedy_clique(G, order);
        if (c.size() > best.size()) best.swap(c);
        // ILS: drop a few, refill from remaining candidates in random order
        if (!best.empty()) {
            vector<int> cur = best;
            int drop = 1 + int(rng() % max(1, (int)cur.size() / 8));
            shuffle(cur.begin(), cur.end(), rng);
            cur.resize(cur.size() - min(drop, (int)cur.size() - 1));
            vector<uint64_t> cand(G.words, ~0ULL);
            if (G.n & 63) cand[G.words - 1] = (1ULL << (G.n & 63)) - 1;
            for (int v : cur) {
                const uint64_t* r = G.row(v);
                for (int w = 0; w < G.words; ++w) cand[w] &= r[w];
            }
            shuffle(order.begin(), order.end(), rng);
            for (int v : order) {
                if ((cand[v >> 6] >> (v & 63)) & 1ULL) {
                    cur.push_back(v);
                    const uint64_t* r = G.row(v);
                    for (int w = 0; w < G.words; ++w) cand[w] &= r[w];
                }
            }
            if (cur.size() > best.size()) best.swap(cur);
        }
    }
    return best;
}

// on-the-fly greedy when the graph is too big to store
static vector<int> onthefly_clique(const vector<int>& codes, int m, mt19937& rng, Clock& clk,
                                   const vector<int>& allowed) {
    bool allow[6] = {};
    for (int a : allowed) allow[a] = true;
    vector<int> best;
    vector<int> order = codes;
    vector<uint8_t> buf(size_t(codes.size()) * m);
    for (size_t i = 0; i < codes.size(); ++i) decode(codes[i], m, &buf[i * m]);
    while (!clk.done()) {
        shuffle(order.begin(), order.end(), rng);
        vector<int> clique;
        vector<uint8_t> cvec;
        for (int code : order) {
            uint8_t v[16];
            decode(code, m, v);
            bool ok = true;
            for (size_t t = 0; t < clique.size(); ++t) {
                int val = ip_raw(v, &cvec[t * m], m);
                if (!allow[val]) {
                    ok = false;
                    break;
                }
            }
            if (ok) {
                clique.push_back(code);
                cvec.insert(cvec.end(), v, v + m);
            }
        }
        if (clique.size() > best.size()) best.swap(clique);
        // one ILS refill
        if (best.size() >= 4 && !clk.done()) {
            vector<int> cur = best;
            int drop = 1 + int(rng() % max(1, (int)cur.size() / 6));
            shuffle(cur.begin(), cur.end(), rng);
            cur.resize(cur.size() - drop);
            vector<uint8_t> kept(cur.size() * m);
            for (size_t i = 0; i < cur.size(); ++i) decode(cur[i], m, &kept[i * m]);
            shuffle(order.begin(), order.end(), rng);
            for (int code : order) {
                uint8_t v[16];
                decode(code, m, v);
                bool ok = true;
                for (size_t t = 0; t < cur.size(); ++t) {
                    if (!allow[ip_raw(v, &kept[t * m], m)]) {
                        ok = false;
                        break;
                    }
                }
                if (ok) {
                    cur.push_back(code);
                    kept.insert(kept.end(), v, v + m);
                }
            }
            if (cur.size() > best.size()) best.swap(cur);
        }
    }
    return best;
}

static Family codes_to_sym(const vector<int>& codes, int m) {
    Family F;
    F.m = m;
    for (int c : codes) {
        vector<uint8_t> v(m);
        decode(c, m, v.data());
        F.U.push_back(v);
        F.V.push_back(v);
    }
    return F;
}

// ---------- non-symmetric growth ----------
static bool compatible_add(const Family& F, const uint8_t* u, const uint8_t* v) {
    if (ip_raw(u, v, F.m) != 0) return false;
    for (size_t i = 0; i < F.U.size(); ++i) {
        if (ip_raw(u, F.V[i].data(), F.m) == 0) return false;
        if (ip_raw(F.U[i].data(), v, F.m) == 0) return false;
    }
    return true;
}

static Family nonsym_search(int m, mt19937& rng, Clock& clk, Family seed) {
    Family best = seed;
    if (!best.U.empty() && !is_mv(best)) {
        best = Family();
        best.m = m;
    }
    uniform_int_distribution<int> dist(0, 5);
    while (!clk.done()) {
        Family F;
        F.m = m;
        // restart from a random subset of the seed, or empty
        if (!seed.U.empty() && (rng() & 1)) {
            vector<int> idx(seed.U.size());
            iota(idx.begin(), idx.end(), 0);
            shuffle(idx.begin(), idx.end(), rng);
            int keep = int(seed.U.size()) - int(rng() % max(1, (int)seed.U.size() / 5));
            if (keep < 1) keep = 1;
            for (int t = 0; t < keep; ++t) {
                F.U.push_back(seed.U[idx[t]]);
                F.V.push_back(seed.V[idx[t]]);
            }
        }
        int fails = 0;
        while (fails < 4000 && !clk.done()) {
            uint8_t u[16], v[16];
            for (int k = 0; k < m; ++k) u[k] = uint8_t(dist(rng));
            bool added = false;
            for (int tries = 0; tries < 80; ++tries) {
                for (int k = 0; k < m; ++k) v[k] = uint8_t(dist(rng));
                if (compatible_add(F, u, v)) {
                    F.U.emplace_back(u, u + m);
                    F.V.emplace_back(v, v + m);
                    added = true;
                    break;
                }
            }
            if (added) fails = 0;
            else fails++;
        }
        if (F.U.size() > best.U.size() && is_mv(F)) best = F;
        if (!best.U.empty()) seed = best;
    }
    return best;
}

// structured non-symmetric: u constant weight, try many partners already handled in python.
// Here: grow from a loaded family by coordinate mutation ILS.
static Family mutate_ils(Family F, mt19937& rng, Clock& clk) {
    if (F.U.empty()) return F;
    Family best = F;
    uniform_int_distribution<int> sided(0, 1);
    uniform_int_distribution<int> vald(0, 5);
    while (!clk.done()) {
        Family cur = best;
        // remove a random member
        if (cur.U.size() > 2) {
            int i = int(rng() % cur.U.size());
            cur.U.erase(cur.U.begin() + i);
            cur.V.erase(cur.V.begin() + i);
        }
        // mutate a few coordinates
        int muts = 1 + int(rng() % 3);
        for (int t = 0; t < muts && !cur.U.empty(); ++t) {
            int i = int(rng() % cur.U.size());
            int k = int(rng() % cur.m);
            if (sided(rng)) cur.V[i][k] = uint8_t(vald(rng));
            else cur.U[i][k] = uint8_t(vald(rng));
        }
        if (!is_mv(cur)) continue;
        // refill
        uniform_int_distribution<int> dist(0, 5);
        int fails = 0;
        while (fails < 1500 && !clk.done()) {
            uint8_t u[16], v[16];
            for (int k = 0; k < cur.m; ++k) u[k] = uint8_t(dist(rng));
            bool added = false;
            for (int tries = 0; tries < 60; ++tries) {
                for (int k = 0; k < cur.m; ++k) v[k] = uint8_t(dist(rng));
                if (compatible_add(cur, u, v)) {
                    cur.U.emplace_back(u, u + cur.m);
                    cur.V.emplace_back(v, v + cur.m);
                    added = true;
                    break;
                }
            }
            if (added) fails = 0;
            else fails++;
        }
        if (cur.U.size() > best.U.size() && is_mv(cur)) best = cur;
    }
    return best;
}

int main(int argc, char** argv) {
    if (argc < 4) {
        cerr << "usage: search_mv MODE m seconds [seed.json] [out.json]\n";
        cerr << "MODE: sym | sym_restricted | onthefly | nonsym | mutate\n";
        return 1;
    }
    string mode = argv[1];
    int m = atoi(argv[2]);
    double seconds = atof(argv[3]);
    string seed_path = argc > 4 ? argv[4] : "";
    string out_path = argc > 5 ? argv[5] : "";
    string allow_s = argc > 6 ? argv[6] : "1,2,3,4,5";
    int alphabet = argc > 7 ? atoi(argv[7]) : 5;

    vector<int> allowed;
    {
        string cur;
        for (char c : allow_s) {
            if (c == ',') {
                if (!cur.empty()) allowed.push_back(atoi(cur.c_str()));
                cur.clear();
            } else cur.push_back(c);
        }
        if (!cur.empty()) allowed.push_back(atoi(cur.c_str()));
    }

    Clock clk(seconds);
    mt19937 rng(0xC0FFEEu ^ (m * 1009) ^ (unsigned)mode.size());
    Family seed;
    if (!seed_path.empty() && seed_path != "-") seed = load_seed(seed_path);

    Family best;
    best.m = m;
    if (!seed.U.empty() && seed.m == m && is_mv(seed)) best = seed;

    if (mode == "sym" || mode == "sym_restricted") {
        auto codes = isotropic_codes(m, alphabet);
        cerr << "isotropic " << codes.size() << " alphabet " << alphabet << "\n";
        // map seed vectors to indices if present
        vector<int> seed_idx;
        if (!best.U.empty() && best.U == best.V) {
            // skip index seed; greedy will rediscover
        }
        long long n = (long long)codes.size();
        long long bytes = n * ((n + 63) / 64) * 8;
        if (bytes < 700000000LL && n <= 90000) {
            Graph G = build_graph(codes, m, allowed, clk);
            cerr << "graph built t=" << clk.elapsed() << "\n";
            auto clique = clique_search(G, rng, clk, seed_idx);
            vector<int> chosen;
            for (int i : clique) chosen.push_back(codes[i]);
            Family F = codes_to_sym(chosen, m);
            if (F.U.size() > best.U.size()) best = F;
        } else {
            auto chosen = onthefly_clique(codes, m, rng, clk, allowed);
            Family F = codes_to_sym(chosen, m);
            if (F.U.size() > best.U.size()) best = F;
        }
    } else if (mode == "onthefly") {
        auto codes = isotropic_codes(m, alphabet);
        cerr << "isotropic " << codes.size() << "\n";
        auto chosen = onthefly_clique(codes, m, rng, clk, allowed);
        Family F = codes_to_sym(chosen, m);
        if (F.U.size() > best.U.size()) best = F;
    } else if (mode == "nonsym") {
        best = nonsym_search(m, rng, clk, best);
    } else if (mode == "mutate") {
        best = mutate_ils(best, rng, clk);
    } else {
        cerr << "unknown mode\n";
        return 1;
    }

    bool ok = is_mv(best);
    cout << "RESULT mode=" << mode << " m=" << m << " M=" << best.U.size()
         << " ok=" << (ok ? 1 : 0) << " t=" << clk.elapsed() << "\n";
    if (!out_path.empty() && ok && !best.U.empty()) {
        write_family(out_path, best, out_path, mode);
    }
    return ok ? 0 : 2;
}
