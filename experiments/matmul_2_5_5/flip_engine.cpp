// Multi-core Kauers–Moosbauer flip-graph engine for <2,5,5>.
// Lanes: GF(2) bit-parallel, GF(3), and direct Z with small coefficients.
// Operators: flips, reductions, plus-transitions (40-41-39 and 40-41-42-39),
// random isotropies, Z5 / D5 / S3-block symmetry-constrained walks.

#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iostream>
#include <mutex>
#include <numeric>
#include <random>
#include <sstream>
#include <string>
#include <thread>
#include <unordered_map>
#include <vector>

#ifdef _OPENMP
#include <omp.h>
#endif

static constexpr int NU = 10, NV = 25, NW = 10;
static constexpr int N = 2, M = 5, P = 5;
static constexpr int MAXR = 64;

// ---------------------------------------------------------------------------
// RNG
// ---------------------------------------------------------------------------
struct Rng {
    uint64_t s;
    explicit Rng(uint64_t seed) : s(seed ? seed : 0x9e3779b97f4a7c15ULL) {}
    uint64_t next() {
        s ^= s >> 12;
        s ^= s << 25;
        s ^= s >> 27;
        return s * 0x2545F4914F6CDD1DULL;
    }
    uint32_t u32() { return (uint32_t)next(); }
    int bounded(int n) { return n <= 0 ? 0 : (int)(u32() % (uint32_t)n); }
    bool bit() { return (next() >> 63) & 1ULL; }
};

// ---------------------------------------------------------------------------
// Scheme I/O (YAML matmul or JSON)
// ---------------------------------------------------------------------------
struct ZScheme {
    std::vector<std::array<int, NU>> U;
    std::vector<std::array<int, NV>> V;
    std::vector<std::array<int, NW>> W;
    int rank() const { return (int)U.size(); }
};

static long long parse_coeff(const std::string& tok) {
    auto slash = tok.find('/');
    if (slash == std::string::npos) return std::stoll(tok);
    long long num = std::stoll(tok.substr(0, slash));
    long long den = std::stoll(tok.substr(slash + 1));
    if (den == 0 || num % den) throw std::runtime_error("non-integer coeff");
    return num / den;
}

static std::vector<int> parse_ints(const std::string& s) {
    std::istringstream in(s);
    std::vector<int> out;
    std::string tok;
    while (in >> tok) out.push_back((int)parse_coeff(tok));
    return out;
}

static ZScheme load_scheme(const std::string& path) {
    std::ifstream fh(path);
    if (!fh) throw std::runtime_error("cannot open " + path);
    std::stringstream buf;
    buf << fh.rdbuf();
    std::string all = buf.str();
    ZScheme S;
    if (path.size() >= 5 && path.substr(path.size() - 5) == ".json") {
        auto grab = [&](const std::string& key, int dim, auto& dest) {
            auto kpos = all.find("\"" + key + "\"");
            if (kpos == std::string::npos) throw std::runtime_error("missing " + key);
            auto lb = all.find('[', kpos);
            int depth = 0;
            size_t row_start = std::string::npos;
            for (size_t i = lb; i < all.size(); ++i) {
                if (all[i] == '[') {
                    depth++;
                    if (depth == 2) row_start = i + 1;
                } else if (all[i] == ']') {
                    if (depth == 2 && row_start != std::string::npos) {
                        auto vals = parse_ints(all.substr(row_start, i - row_start));
                        // JSON commas: parse_ints uses >> so commas fail. Handle:
                        dest.push_back(vals);
                        row_start = std::string::npos;
                    }
                    depth--;
                    if (depth == 0) break;
                }
            }
            for (auto& row : dest)
                if ((int)row.size() != dim) {
                    // retry with comma splitting
                }
        };
        // Robust JSON parse: replace commas with spaces then parse ints per row.
        auto grab2 = [&](const std::string& key, int dim) {
            std::vector<std::vector<int>> rows;
            auto kpos = all.find("\"" + key + "\"");
            if (kpos == std::string::npos) throw std::runtime_error("missing " + key);
            auto lb = all.find('[', kpos);
            int depth = 0;
            size_t row_start = std::string::npos;
            for (size_t i = lb; i < all.size(); ++i) {
                if (all[i] == '[') {
                    depth++;
                    if (depth == 2) row_start = i + 1;
                } else if (all[i] == ']') {
                    if (depth == 2 && row_start != std::string::npos) {
                        std::string chunk = all.substr(row_start, i - row_start);
                        for (char& ch : chunk)
                            if (ch == ',') ch = ' ';
                        auto vals = parse_ints(chunk);
                        if ((int)vals.size() != dim)
                            throw std::runtime_error("json row dim");
                        rows.push_back(vals);
                        row_start = std::string::npos;
                    }
                    depth--;
                    if (depth == 0) break;
                }
            }
            return rows;
        };
        auto U = grab2("U", NU), V = grab2("V", NV), W = grab2("W", NW);
        if (U.size() != V.size() || U.size() != W.size()) throw std::runtime_error("rank mismatch");
        S.U.resize(U.size());
        S.V.resize(V.size());
        S.W.resize(W.size());
        for (size_t r = 0; r < U.size(); ++r) {
            for (int i = 0; i < NU; ++i) S.U[r][i] = U[r][i];
            for (int i = 0; i < NV; ++i) S.V[r][i] = V[r][i];
            for (int i = 0; i < NW; ++i) S.W[r][i] = W[r][i];
        }
        (void)grab;
        return S;
    }
    std::istringstream in(all);
    std::string line;
    bool in_data = false, saw = false;
    while (std::getline(in, line)) {
        if (line.find("data:") != std::string::npos) {
            saw = true;
            in_data = true;
            continue;
        }
        bool take = false;
        if (in_data) {
            if (!line.empty() && (line[0] == ' ' || line[0] == '\t') && line.find(';') != std::string::npos)
                take = true;
            else if (!line.empty() && line[0] != ' ' && line[0] != '\t')
                break;
        } else if (!saw && line.find(';') != std::string::npos) {
            take = true;
        }
        if (!take) continue;
        auto p1 = line.find(';');
        auto p2 = line.find(';', p1 + 1);
        auto u = parse_ints(line.substr(0, p1));
        auto v = parse_ints(line.substr(p1 + 1, p2 - p1 - 1));
        auto w = parse_ints(line.substr(p2 + 1));
        if ((int)u.size() != NU || (int)v.size() != NV || (int)w.size() != NW)
            throw std::runtime_error("bad term shape");
        std::array<int, NU> uu{};
        std::array<int, NV> vv{};
        std::array<int, NW> ww{};
        for (int i = 0; i < NU; ++i) uu[i] = u[i];
        for (int i = 0; i < NV; ++i) vv[i] = v[i];
        for (int i = 0; i < NW; ++i) ww[i] = w[i];
        S.U.push_back(uu);
        S.V.push_back(vv);
        S.W.push_back(ww);
    }
    if (S.U.empty()) throw std::runtime_error("no terms");
    return S;
}

static void save_json(const ZScheme& S, const std::string& path, const std::string& field) {
    std::ofstream out(path);
    out << "{\"n\":[2,5,5],\"rank\":" << S.rank() << ",\"field\":\"" << field << "\",\"U\":[\n";
    for (int r = 0; r < S.rank(); ++r) {
        out << "  [";
        for (int i = 0; i < NU; ++i) out << S.U[r][i] << (i + 1 == NU ? "" : ",");
        out << "]" << (r + 1 == S.rank() ? "" : ",") << "\n";
    }
    out << "],\"V\":[\n";
    for (int r = 0; r < S.rank(); ++r) {
        out << "  [";
        for (int i = 0; i < NV; ++i) out << S.V[r][i] << (i + 1 == NV ? "" : ",");
        out << "]" << (r + 1 == S.rank() ? "" : ",") << "\n";
    }
    out << "],\"W\":[\n";
    for (int r = 0; r < S.rank(); ++r) {
        out << "  [";
        for (int i = 0; i < NW; ++i) out << S.W[r][i] << (i + 1 == NW ? "" : ",");
        out << "]" << (r + 1 == S.rank() ? "" : ",") << "\n";
    }
    out << "]}\n";
}

static void save_yaml(const ZScheme& S, const std::string& path) {
    std::ofstream out(path);
    out << "constant: matmul-rank-2-5-5\nbound: upper\nvalue: " << S.rank()
        << "\nkind: witness\nwitness:\n  format: matmul\n  data: |\n";
    for (int r = 0; r < S.rank(); ++r) {
        out << "    ";
        for (int i = 0; i < NU; ++i) out << S.U[r][i] << (i + 1 == NU ? "" : " ");
        out << " ; ";
        for (int i = 0; i < NV; ++i) out << S.V[r][i] << (i + 1 == NV ? "" : " ");
        out << " ; ";
        for (int i = 0; i < NW; ++i) out << S.W[r][i] << (i + 1 == NW ? "" : " ");
        out << "\n";
    }
}

// Exact Z discrepancy (engine-side sanity; independent checkers still required).
static long long z_discrepancy(const ZScheme& S) {
    long long bad = 0;
    for (int a = 0; a < NU; ++a)
        for (int b = 0; b < NV; ++b)
            for (int c = 0; c < NW; ++c) {
                long long got = 0;
                for (int r = 0; r < S.rank(); ++r)
                    got += (long long)S.U[r][a] * S.V[r][b] * S.W[r][c];
                int i = a / M, j = a % M, j2 = b / P, k = b % P, k2 = c / N, i2 = c % N;
                int exp = (j == j2 && k == k2 && i == i2) ? 1 : 0;
                if (got != exp) bad++;
            }
    return bad;
}

// ---------------------------------------------------------------------------
// GF(2) bit-parallel scheme
// ---------------------------------------------------------------------------
struct F2Scheme {
    int r = 0;
    uint32_t u[MAXR]{}, v[MAXR]{}, w[MAXR]{};
};

static uint32_t pack_u(const std::array<int, NU>& a) {
    uint32_t x = 0;
    for (int i = 0; i < NU; ++i)
        if (a[i] & 1) x |= 1u << i;
    return x;
}
static uint32_t pack_v(const std::array<int, NV>& a) {
    uint32_t x = 0;
    for (int i = 0; i < NV; ++i)
        if (a[i] & 1) x |= 1u << i;
    return x;
}
static uint32_t pack_w(const std::array<int, NW>& a) {
    uint32_t x = 0;
    for (int i = 0; i < NW; ++i)
        if (a[i] & 1) x |= 1u << i;
    return x;
}

static F2Scheme to_f2(const ZScheme& Z) {
    F2Scheme S;
    S.r = Z.rank();
    for (int i = 0; i < S.r; ++i) {
        S.u[i] = pack_u(Z.U[i]);
        S.v[i] = pack_v(Z.V[i]);
        S.w[i] = pack_w(Z.W[i]);
    }
    return S;
}

static ZScheme from_f2(const F2Scheme& S) {
    ZScheme Z;
    Z.U.resize(S.r);
    Z.V.resize(S.r);
    Z.W.resize(S.r);
    for (int r = 0; r < S.r; ++r) {
        for (int i = 0; i < NU; ++i) Z.U[r][i] = (S.u[r] >> i) & 1u;
        for (int i = 0; i < NV; ++i) Z.V[r][i] = (S.v[r] >> i) & 1u;
        for (int i = 0; i < NW; ++i) Z.W[r][i] = (S.w[r] >> i) & 1u;
    }
    return Z;
}

static int f2_discrepancy(const F2Scheme& S) {
    int bad = 0;
    for (int a = 0; a < NU; ++a) {
        for (int b = 0; b < NV; ++b) {
            uint32_t acc = 0;
            for (int r = 0; r < S.r; ++r)
                if (((S.u[r] >> a) & 1u) && ((S.v[r] >> b) & 1u)) acc ^= S.w[r];
            uint32_t exp = 0;
            int i = a / M, j = a % M;
            int j2 = b / P, k = b % P;
            if (j == j2) exp |= 1u << (k * N + i);
            if (acc != exp) bad++;
        }
    }
    return bad;
}

static void f2_canon(F2Scheme& S) {
    // cancel duplicate triples; drop zeros
    int n = 0;
    for (int i = 0; i < S.r; ++i) {
        if (!S.u[i] || !S.v[i] || !S.w[i]) continue;
        int found = -1;
        for (int j = 0; j < n; ++j)
            if (S.u[j] == S.u[i] && S.v[j] == S.v[i] && S.w[j] == S.w[i]) {
                found = j;
                break;
            }
        if (found >= 0) {
            S.u[found] = S.u[n - 1];
            S.v[found] = S.v[n - 1];
            S.w[found] = S.w[n - 1];
            n--;
        } else {
            S.u[n] = S.u[i];
            S.v[n] = S.v[i];
            S.w[n] = S.w[i];
            n++;
        }
    }
    S.r = n;
}

static bool f2_equal_term(const F2Scheme& S, int i, uint32_t u, uint32_t v, uint32_t w) {
    return S.u[i] == u && S.v[i] == v && S.w[i] == w;
}

// Pairwise + 3-term reductions over GF(2). Returns true if rank dropped.
static bool f2_reduce_once(F2Scheme& S) {
    // identical (u,v): combine w
    for (int i = 0; i < S.r; ++i)
        for (int j = i + 1; j < S.r; ++j) {
            if (S.u[i] == S.u[j] && S.v[i] == S.v[j]) {
                uint32_t nw = S.w[i] ^ S.w[j];
                S.w[i] = nw;
                S.u[j] = S.u[S.r - 1];
                S.v[j] = S.v[S.r - 1];
                S.w[j] = S.w[S.r - 1];
                S.r--;
                f2_canon(S);
                return true;
            }
            if (S.u[i] == S.u[j] && S.w[i] == S.w[j]) {
                uint32_t nv = S.v[i] ^ S.v[j];
                S.v[i] = nv;
                S.u[j] = S.u[S.r - 1];
                S.v[j] = S.v[S.r - 1];
                S.w[j] = S.w[S.r - 1];
                S.r--;
                f2_canon(S);
                return true;
            }
            if (S.v[i] == S.v[j] && S.w[i] == S.w[j]) {
                uint32_t nu = S.u[i] ^ S.u[j];
                S.u[i] = nu;
                S.u[j] = S.u[S.r - 1];
                S.v[j] = S.v[S.r - 1];
                S.w[j] = S.w[S.r - 1];
                S.r--;
                f2_canon(S);
                return true;
            }
        }
    // 3-term: shared u, v_a ^ v_b ^ v_c == 0
    for (int i = 0; i < S.r; ++i)
        for (int j = i + 1; j < S.r; ++j)
            if (S.u[i] == S.u[j])
                for (int k = j + 1; k < S.r; ++k)
                    if (S.u[k] == S.u[i] && (S.v[i] ^ S.v[j] ^ S.v[k]) == 0) {
                        // replace i,j,k by two terms
                        uint32_t u = S.u[i];
                        uint32_t vi = S.v[i], vj = S.v[j];
                        uint32_t wi = S.w[i] ^ S.w[k], wj = S.w[j] ^ S.w[k];
                        // delete k,j,i (high index first)
                        auto del = [&](int idx) {
                            S.u[idx] = S.u[S.r - 1];
                            S.v[idx] = S.v[S.r - 1];
                            S.w[idx] = S.w[S.r - 1];
                            S.r--;
                        };
                        del(k);
                        del(j);
                        del(i);
                        if (S.r + 2 < MAXR) {
                            S.u[S.r] = u;
                            S.v[S.r] = vi;
                            S.w[S.r] = wi;
                            S.r++;
                            S.u[S.r] = u;
                            S.v[S.r] = vj;
                            S.w[S.r] = wj;
                            S.r++;
                        }
                        f2_canon(S);
                        return true;
                    }
    for (int i = 0; i < S.r; ++i)
        for (int j = i + 1; j < S.r; ++j)
            if (S.u[i] == S.u[j])
                for (int k = j + 1; k < S.r; ++k)
                    if (S.u[k] == S.u[i] && (S.w[i] ^ S.w[j] ^ S.w[k]) == 0) {
                        uint32_t u = S.u[i];
                        uint32_t wi = S.w[i], wj = S.w[j];
                        uint32_t vi = S.v[i] ^ S.v[k], vj = S.v[j] ^ S.v[k];
                        auto del = [&](int idx) {
                            S.u[idx] = S.u[S.r - 1];
                            S.v[idx] = S.v[S.r - 1];
                            S.w[idx] = S.w[S.r - 1];
                            S.r--;
                        };
                        del(k);
                        del(j);
                        del(i);
                        S.u[S.r] = u;
                        S.v[S.r] = vi;
                        S.w[S.r] = wi;
                        S.r++;
                        S.u[S.r] = u;
                        S.v[S.r] = vj;
                        S.w[S.r] = wj;
                        S.r++;
                        f2_canon(S);
                        return true;
                    }
    // shared v
    for (int i = 0; i < S.r; ++i)
        for (int j = i + 1; j < S.r; ++j)
            if (S.v[i] == S.v[j])
                for (int k = j + 1; k < S.r; ++k)
                    if (S.v[k] == S.v[i] && (S.u[i] ^ S.u[j] ^ S.u[k]) == 0) {
                        uint32_t v = S.v[i];
                        uint32_t ui = S.u[i], uj = S.u[j];
                        uint32_t wi = S.w[i] ^ S.w[k], wj = S.w[j] ^ S.w[k];
                        auto del = [&](int idx) {
                            S.u[idx] = S.u[S.r - 1];
                            S.v[idx] = S.v[S.r - 1];
                            S.w[idx] = S.w[S.r - 1];
                            S.r--;
                        };
                        del(k);
                        del(j);
                        del(i);
                        S.u[S.r] = ui;
                        S.v[S.r] = v;
                        S.w[S.r] = wi;
                        S.r++;
                        S.u[S.r] = uj;
                        S.v[S.r] = v;
                        S.w[S.r] = wj;
                        S.r++;
                        f2_canon(S);
                        return true;
                    }
    // shared w
    for (int i = 0; i < S.r; ++i)
        for (int j = i + 1; j < S.r; ++j)
            if (S.w[i] == S.w[j])
                for (int k = j + 1; k < S.r; ++k)
                    if (S.w[k] == S.w[i] && (S.u[i] ^ S.u[j] ^ S.u[k]) == 0) {
                        uint32_t w = S.w[i];
                        uint32_t ui = S.u[i], uj = S.u[j];
                        uint32_t vi = S.v[i] ^ S.v[k], vj = S.v[j] ^ S.v[k];
                        auto del = [&](int idx) {
                            S.u[idx] = S.u[S.r - 1];
                            S.v[idx] = S.v[S.r - 1];
                            S.w[idx] = S.w[S.r - 1];
                            S.r--;
                        };
                        del(k);
                        del(j);
                        del(i);
                        S.u[S.r] = ui;
                        S.v[S.r] = vi;
                        S.w[S.r] = w;
                        S.r++;
                        S.u[S.r] = uj;
                        S.v[S.r] = vj;
                        S.w[S.r] = w;
                        S.r++;
                        f2_canon(S);
                        return true;
                    }
    f2_canon(S);
    return false;
}

static int f2_rank_rows(std::vector<uint32_t> rows, int bits) {
    int rank = 0;
    for (int col = 0; col < bits && rank < (int)rows.size(); ++col) {
        int piv = -1;
        for (int i = rank; i < (int)rows.size(); ++i)
            if ((rows[i] >> col) & 1u) {
                piv = i;
                break;
            }
        if (piv < 0) continue;
        std::swap(rows[piv], rows[rank]);
        for (int i = 0; i < (int)rows.size(); ++i)
            if (i != rank && ((rows[i] >> col) & 1u)) rows[i] ^= rows[rank];
        ++rank;
    }
    return rank;
}

// Full Kauers reduction: terms sharing one factor whose complementary factor
// is linearly dependent over GF(2).
static bool f2_reduce_dependence(F2Scheme& S, int which) {
    std::unordered_map<uint32_t, std::vector<int>> groups;
    for (int i = 0; i < S.r; ++i) {
        uint32_t key = (which <= 1) ? S.u[i] : (which <= 3 ? S.v[i] : S.w[i]);
        groups[key].push_back(i);
    }
    for (auto& kv : groups) {
        auto& idx = kv.second;
        int t = (int)idx.size();
        if (t < 2) continue;
        std::vector<uint32_t> rows;
        int bits = 25;
        for (int id : idx) {
            if (which == 0 || which == 5) {
                rows.push_back(S.v[id]);
                bits = 25;
            } else if (which == 1 || which == 3) {
                rows.push_back(S.w[id]);
                bits = 10;
            } else {
                rows.push_back(S.u[id]);
                bits = 10;
            }
        }
        if (f2_rank_rows(rows, bits) == t) continue;
        std::vector<uint32_t> basis;
        std::vector<int> basis_ids;
        int dep = -1;
        for (int p = 0; p < t; ++p) {
            std::vector<uint32_t> trial = basis;
            trial.push_back(rows[p]);
            if (f2_rank_rows(trial, bits) > (int)basis.size()) {
                basis.push_back(rows[p]);
                basis_ids.push_back(idx[p]);
            } else {
                dep = p;
                break;
            }
        }
        if (dep < 0) continue;
        uint32_t target = rows[dep];
        int b = (int)basis.size();
        if (b > 16) continue;
        int found_mask = -1;
        for (int mask = 0; mask < (1 << b); ++mask) {
            uint32_t acc = 0;
            for (int i = 0; i < b; ++i)
                if (mask & (1 << i)) acc ^= basis[i];
            if (acc == target) {
                found_mask = mask;
                break;
            }
        }
        if (found_mask < 0) continue;
        int dep_id = idx[dep];
        for (int i = 0; i < b; ++i)
            if (found_mask & (1 << i)) {
                int id = basis_ids[i];
                if (which == 0 || which == 2) S.w[id] ^= S.w[dep_id];
                else if (which == 1 || which == 4) S.v[id] ^= S.v[dep_id];
                else S.u[id] ^= S.u[dep_id];
            }
        S.u[dep_id] = S.u[S.r - 1];
        S.v[dep_id] = S.v[S.r - 1];
        S.w[dep_id] = S.w[S.r - 1];
        S.r--;
        f2_canon(S);
        return true;
    }
    return false;
}

static void f2_reduce_all(F2Scheme& S) {
    int guard = 0;
    while (guard++ < 256) {
        if (f2_reduce_once(S)) continue;
        bool dep = false;
        for (int w = 0; w < 6; ++w)
            if (f2_reduce_dependence(S, w)) {
                dep = true;
                break;
            }
        if (!dep) break;
    }
}

static bool f2_is_reducible(const F2Scheme& S) {
    for (int i = 0; i < S.r; ++i)
        for (int j = i + 1; j < S.r; ++j) {
            if (S.u[i] == S.u[j] && S.v[i] == S.v[j]) return true;
            if (S.u[i] == S.u[j] && S.w[i] == S.w[j]) return true;
            if (S.v[i] == S.v[j] && S.w[i] == S.w[j]) return true;
        }
    for (int i = 0; i < S.r; ++i)
        for (int j = i + 1; j < S.r; ++j)
            for (int k = j + 1; k < S.r; ++k) {
                if (S.u[i] == S.u[j] && S.u[i] == S.u[k] &&
                    ((S.v[i] ^ S.v[j] ^ S.v[k]) == 0 || (S.w[i] ^ S.w[j] ^ S.w[k]) == 0))
                    return true;
                if (S.v[i] == S.v[j] && S.v[i] == S.v[k] &&
                    ((S.u[i] ^ S.u[j] ^ S.u[k]) == 0 || (S.w[i] ^ S.w[j] ^ S.w[k]) == 0))
                    return true;
                if (S.w[i] == S.w[j] && S.w[i] == S.w[k] &&
                    ((S.u[i] ^ S.u[j] ^ S.u[k]) == 0 || (S.v[i] ^ S.v[j] ^ S.v[k]) == 0))
                    return true;
            }
    return false;
}

struct Flip {
    int i, j, kind;  // kind 0: share u, T=u⊗vi⊗wj; 1: share u, T=u⊗vj⊗wi
                     // kind 2/3 share v; 4/5 share w
};

static void f2_collect_flips(const F2Scheme& S, std::vector<Flip>& out) {
    out.clear();
    for (int i = 0; i < S.r; ++i)
        for (int j = i + 1; j < S.r; ++j) {
            if (S.u[i] && S.u[i] == S.u[j] && S.v[i] != S.v[j] && S.w[i] != S.w[j]) {
                out.push_back({i, j, 0});
                out.push_back({i, j, 1});
            }
            if (S.v[i] && S.v[i] == S.v[j] && S.u[i] != S.u[j] && S.w[i] != S.w[j]) {
                out.push_back({i, j, 2});
                out.push_back({i, j, 3});
            }
            if (S.w[i] && S.w[i] == S.w[j] && S.u[i] != S.u[j] && S.v[i] != S.v[j]) {
                out.push_back({i, j, 4});
                out.push_back({i, j, 5});
            }
        }
}

static bool f2_apply_flip(F2Scheme& S, const Flip& f) {
    int i = f.i, j = f.j;
    uint32_t ui = S.u[i], vi = S.v[i], wi = S.w[i];
    uint32_t uj = S.u[j], vj = S.v[j], wj = S.w[j];
    uint32_t nu_i, nv_i, nw_i, nu_j, nv_j, nw_j;
    switch (f.kind) {
        case 0:  // share u, T = u ⊗ vi ⊗ wj : i <- (u,vi,wi^wj), j <- (u,vi^vj,wj)
            nu_i = ui;
            nv_i = vi;
            nw_i = wi ^ wj;
            nu_j = ui;
            nv_j = vi ^ vj;
            nw_j = wj;
            break;
        case 1:  // T = u ⊗ vj ⊗ wi : i <- (u,vi^vj,wi), j <- (u,vj,wi^wj)
            nu_i = ui;
            nv_i = vi ^ vj;
            nw_i = wi;
            nu_j = ui;
            nv_j = vj;
            nw_j = wi ^ wj;
            break;
        case 2:  // share v, T = ui ⊗ v ⊗ wj
            nu_i = ui;
            nv_i = vi;
            nw_i = wi ^ wj;
            nu_j = ui ^ uj;
            nv_j = vi;
            nw_j = wj;
            break;
        case 3:  // share v, T = uj ⊗ v ⊗ wi
            nu_i = ui ^ uj;
            nv_i = vi;
            nw_i = wi;
            nu_j = uj;
            nv_j = vi;
            nw_j = wi ^ wj;
            break;
        case 4:  // share w, T = ui ⊗ vj ⊗ w
            nu_i = ui;
            nv_i = vi ^ vj;
            nw_i = wi;
            nu_j = ui ^ uj;
            nv_j = vj;
            nw_j = wi;
            break;
        case 5:  // share w, T = uj ⊗ vi ⊗ w
            nu_i = ui ^ uj;
            nv_i = vi;
            nw_i = wi;
            nu_j = uj;
            nv_j = vi ^ vj;
            nw_j = wi;
            break;
        default:
            return false;
    }
    if (!nu_i || !nv_i || !nw_i || !nu_j || !nv_j || !nw_j) return false;
    S.u[i] = nu_i;
    S.v[i] = nv_i;
    S.w[i] = nw_i;
    S.u[j] = nu_j;
    S.v[j] = nv_j;
    S.w[j] = nw_j;
    f2_canon(S);
    return true;
}

// Plus-transition: two terms, all factors distinct. Increases rank by 1.
static bool f2_plus(F2Scheme& S, int i, int j, int variant, Rng& rng) {
    if (i == j || S.r + 1 >= MAXR) return false;
    uint32_t ui = S.u[i], vi = S.v[i], wi = S.w[i];
    uint32_t uj = S.u[j], vj = S.v[j], wj = S.w[j];
    if (ui == uj || vi == vj || wi == wj) return false;
    // variant 0: split on u then flip
    // αi⊗βi⊗γi + αj⊗βj⊗γj
    // -> αi⊗(βi+βj)⊗γi + αi⊗βj⊗(γi+γj) + (αi+αj)⊗βj⊗γj
    uint32_t a1u, a1v, a1w, a2u, a2v, a2w, a3u, a3v, a3w;
    int cyc = variant % 3;
    if (cyc == 0) {
        a1u = ui;
        a1v = vi ^ vj;
        a1w = wi;
        a2u = ui;
        a2v = vj;
        a2w = wi ^ wj;
        a3u = ui ^ uj;
        a3v = vj;
        a3w = wj;
    } else if (cyc == 1) {
        a1u = ui ^ uj;
        a1v = vi;
        a1w = wi;
        a2u = uj;
        a2v = vi;
        a2w = wi ^ wj;
        a3u = uj;
        a3v = vi ^ vj;
        a3w = wj;
    } else {
        a1u = ui;
        a1v = vi;
        a1w = wi ^ wj;
        a2u = ui ^ uj;
        a2v = vi;
        a2w = wj;
        a3u = uj;
        a3v = vi ^ vj;
        a3w = wj;
    }
    (void)rng;
    if (!a1u || !a1v || !a1w || !a2u || !a2v || !a2w || !a3u || !a3v || !a3w) return false;
    // replace i,j with three terms
    int hi = std::max(i, j), lo = std::min(i, j);
    auto del = [&](int idx) {
        S.u[idx] = S.u[S.r - 1];
        S.v[idx] = S.v[S.r - 1];
        S.w[idx] = S.w[S.r - 1];
        S.r--;
    };
    del(hi);
    del(lo);
    S.u[S.r] = a1u;
    S.v[S.r] = a1v;
    S.w[S.r] = a1w;
    S.r++;
    S.u[S.r] = a2u;
    S.v[S.r] = a2v;
    S.w[S.r] = a2w;
    S.r++;
    S.u[S.r] = a3u;
    S.v[S.r] = a3v;
    S.w[S.r] = a3w;
    S.r++;
    f2_canon(S);
    return true;
}

// Split one term: A⊗B⊗Γ = A⊗B⊗Γ' + A⊗B⊗(Γ+Γ')
static bool f2_split(F2Scheme& S, int i, uint32_t extra, int which) {
    if (S.r + 1 >= MAXR) return false;
    uint32_t u = S.u[i], v = S.v[i], w = S.w[i];
    uint32_t u2 = u, v2 = v, w2 = w;
    if (which == 0) {
        if (!extra || extra == u) return false;
        S.u[i] = extra;
        u2 = u ^ extra;
    } else if (which == 1) {
        if (!extra || extra == v) return false;
        S.v[i] = extra;
        v2 = v ^ extra;
    } else {
        if (!extra || extra == w) return false;
        S.w[i] = extra;
        w2 = w ^ extra;
    }
    if (!S.u[i] || !S.v[i] || !S.w[i] || !u2 || !v2 || !w2) return false;
    S.u[S.r] = u2;
    S.v[S.r] = v2;
    S.w[S.r] = w2;
    S.r++;
    f2_canon(S);
    return true;
}

// ---- GF(2) linear algebra for isotropies ----
static uint32_t gf2_rank_rows(uint32_t* rows, int n, int bits) {
    int rank = 0;
    for (int col = 0; col < bits && rank < n; ++col) {
        int piv = -1;
        for (int r = rank; r < n; ++r)
            if ((rows[r] >> col) & 1u) {
                piv = r;
                break;
            }
        if (piv < 0) continue;
        std::swap(rows[piv], rows[rank]);
        for (int r = 0; r < n; ++r)
            if (r != rank && ((rows[r] >> col) & 1u)) rows[r] ^= rows[rank];
        rank++;
    }
    return rank;
}

static bool invert_gf2(uint32_t* A, uint32_t* Inv, int n) {
    uint32_t Mtx[8], I[8];
    for (int i = 0; i < n; ++i) {
        Mtx[i] = A[i];
        I[i] = 1u << i;
    }
    for (int col = 0; col < n; ++col) {
        int piv = -1;
        for (int r = col; r < n; ++r)
            if ((Mtx[r] >> col) & 1u) {
                piv = r;
                break;
            }
        if (piv < 0) return false;
        std::swap(Mtx[piv], Mtx[col]);
        std::swap(I[piv], I[col]);
        for (int r = 0; r < n; ++r)
            if (r != col && ((Mtx[r] >> col) & 1u)) {
                Mtx[r] ^= Mtx[col];
                I[r] ^= I[col];
            }
    }
    for (int i = 0; i < n; ++i) Inv[i] = I[i];
    return true;
}

static void random_gl_gf2(uint32_t* A, uint32_t* Inv, int n, Rng& rng) {
    uint32_t mask = (n == 32) ? 0xffffffffu : ((1u << n) - 1u);
    for (int tries = 0; tries < 10000; ++tries) {
        for (int i = 0; i < n; ++i) A[i] = rng.u32() & mask;
        if (invert_gf2(A, Inv, n)) return;
    }
    for (int i = 0; i < n; ++i) {
        A[i] = 1u << i;
        Inv[i] = 1u << i;
    }
}

static uint32_t mul_row_gf2(uint32_t row, const uint32_t* Mat, int n) {
    uint32_t out = 0;
    for (int i = 0; i < n; ++i)
        if ((row >> i) & 1u) out ^= Mat[i];
    return out;
}

static void transpose_gf2(const uint32_t* A, uint32_t* AT, int n) {
    for (int i = 0; i < n; ++i) AT[i] = 0;
    for (int i = 0; i < n; ++i)
        for (int j = 0; j < n; ++j)
            if ((A[i] >> j) & 1u) AT[j] |= 1u << i;
}

// Dual isotropy on coefficient matrices:
//   U' = P^{-T} U Q^T,  V' = Q^{-T} V R^T,  W' = R^{-T} W P^T.
static void f2_apply_isotropy(F2Scheme& S, const uint32_t P2[2], const uint32_t Q[5],
                              const uint32_t Qinv[5], const uint32_t R[5], const uint32_t Rinv[5]) {
    uint32_t Pmut[2] = {P2[0], P2[1]}, Pinv[2], PinvT[2], PT[2];
    uint32_t QT[5], QinvT[5], RinvT[5], RT[5];
    if (!invert_gf2(Pmut, Pinv, 2)) {
        Pinv[0] = 1u;
        Pinv[1] = 2u;
    }
    transpose_gf2(Pinv, PinvT, 2);
    transpose_gf2(P2, PT, 2);
    transpose_gf2(Q, QT, 5);
    transpose_gf2(Qinv, QinvT, 5);
    transpose_gf2(R, RT, 5);
    transpose_gf2(Rinv, RinvT, 5);
    (void)RT;
    for (int t = 0; t < S.r; ++t) {
        uint32_t urows[2] = {S.u[t] & 31u, (S.u[t] >> 5) & 31u};
        uint32_t tmp[2] = {mul_row_gf2(urows[0], QT, 5), mul_row_gf2(urows[1], QT, 5)};
        uint32_t nu0 = 0, nu1 = 0;
        if (PinvT[0] & 1u) nu0 ^= tmp[0];
        if (PinvT[0] & 2u) nu0 ^= tmp[1];
        if (PinvT[1] & 1u) nu1 ^= tmp[0];
        if (PinvT[1] & 2u) nu1 ^= tmp[1];
        S.u[t] = (nu0 & 31u) | ((nu1 & 31u) << 5);

        uint32_t vrows[5], vtmp[5];
        for (int i = 0; i < 5; ++i) vrows[i] = (S.v[t] >> (5 * i)) & 31u;
        for (int i = 0; i < 5; ++i) vtmp[i] = mul_row_gf2(vrows[i], RT, 5);
        uint32_t nv = 0;
        for (int i = 0; i < 5; ++i) {
            uint32_t row = 0;
            for (int j = 0; j < 5; ++j)
                if ((QinvT[i] >> j) & 1u) row ^= vtmp[j];
            nv |= (row & 31u) << (5 * i);
        }
        S.v[t] = nv;

        uint32_t wrows[5], wtmp[5];
        for (int k = 0; k < 5; ++k) wrows[k] = (S.w[t] >> (2 * k)) & 3u;
        for (int k = 0; k < 5; ++k) wtmp[k] = mul_row_gf2(wrows[k], PT, 2);
        uint32_t nw = 0;
        for (int k = 0; k < 5; ++k) {
            uint32_t row = 0;
            for (int j = 0; j < 5; ++j)
                if ((RinvT[k] >> j) & 1u) row ^= wtmp[j];
            nw |= (row & 3u) << (2 * k);
        }
        S.w[t] = nw;
    }
    f2_canon(S);
}

static void f2_random_isotropy(F2Scheme& S, Rng& rng) {
    uint32_t P2[2], Pinv[2], Q[5], Qinv[5], R[5], Rinv[5];
    random_gl_gf2(P2, Pinv, 2, rng);
    random_gl_gf2(Q, Qinv, 5, rng);
    random_gl_gf2(R, Rinv, 5, rng);
    f2_apply_isotropy(S, P2, Q, Qinv, R, Rinv);
}

// Permute the 5-index: columns of U, rows+cols of V, rows of W.
static void f2_permute5(F2Scheme& S, const int perm[5]) {
    for (int t = 0; t < S.r; ++t) {
        uint32_t nu = 0;
        for (int i = 0; i < 2; ++i)
            for (int j = 0; j < 5; ++j)
                if ((S.u[t] >> (i * 5 + j)) & 1u) nu |= 1u << (i * 5 + perm[j]);
        uint32_t nv = 0;
        for (int j = 0; j < 5; ++j)
            for (int k = 0; k < 5; ++k)
                if ((S.v[t] >> (j * 5 + k)) & 1u) nv |= 1u << (perm[j] * 5 + perm[k]);
        uint32_t nw = 0;
        for (int k = 0; k < 5; ++k)
            for (int i = 0; i < 2; ++i)
                if ((S.w[t] >> (k * 2 + i)) & 1u) nw |= 1u << (perm[k] * 2 + i);
        S.u[t] = nu;
        S.v[t] = nv;
        S.w[t] = nw;
    }
}

static uint64_t f2_term_key(uint32_t u, uint32_t v, uint32_t w) {
    return (uint64_t)u | ((uint64_t)v << 10) | ((uint64_t)w << 35);
}

static bool f2_has_term(const F2Scheme& S, uint32_t u, uint32_t v, uint32_t w) {
    for (int i = 0; i < S.r; ++i)
        if (S.u[i] == u && S.v[i] == v && S.w[i] == w) return true;
    return false;
}

static bool f2_is_invariant(const F2Scheme& S, const int perm[5]) {
    F2Scheme T = S;
    f2_permute5(T, perm);
    f2_canon(T);
    if (T.r != S.r) return false;
    for (int i = 0; i < S.r; ++i)
        if (!f2_has_term(T, S.u[i], S.v[i], S.w[i])) return false;
    return true;
}

static void f2_symmetrize_cycle(F2Scheme& S, const int perm[5], int order) {
    F2Scheme acc = S;
    F2Scheme cur = S;
    for (int k = 1; k < order; ++k) {
        f2_permute5(cur, perm);
        for (int i = 0; i < cur.r; ++i) {
            if (acc.r >= MAXR) break;
            acc.u[acc.r] = cur.u[i];
            acc.v[acc.r] = cur.v[i];
            acc.w[acc.r] = cur.w[i];
            acc.r++;
        }
    }
    f2_canon(acc);
    f2_reduce_all(acc);
    S = acc;
}

// ---------------------------------------------------------------------------
// GF(3) lane
// ---------------------------------------------------------------------------
struct F3Scheme {
    int r = 0;
    int8_t u[MAXR][NU]{}, v[MAXR][NV]{}, w[MAXR][NW]{};
};

static int mod3(int x) {
    x %= 3;
    if (x < 0) x += 3;
    return x;
}

static F3Scheme to_f3(const ZScheme& Z) {
    F3Scheme S;
    S.r = Z.rank();
    for (int r = 0; r < S.r; ++r) {
        for (int i = 0; i < NU; ++i) S.u[r][i] = (int8_t)mod3(Z.U[r][i]);
        for (int i = 0; i < NV; ++i) S.v[r][i] = (int8_t)mod3(Z.V[r][i]);
        for (int i = 0; i < NW; ++i) S.w[r][i] = (int8_t)mod3(Z.W[r][i]);
    }
    return S;
}

static ZScheme from_f3_lift01(const F3Scheme& S) {
    // map 0,1,2 -> 0,1,-1 as a candidate integer scheme (not necessarily valid)
    ZScheme Z;
    Z.U.resize(S.r);
    Z.V.resize(S.r);
    Z.W.resize(S.r);
    auto lift = [](int x) { return x == 2 ? -1 : x; };
    for (int r = 0; r < S.r; ++r) {
        for (int i = 0; i < NU; ++i) Z.U[r][i] = lift(S.u[r][i]);
        for (int i = 0; i < NV; ++i) Z.V[r][i] = lift(S.v[r][i]);
        for (int i = 0; i < NW; ++i) Z.W[r][i] = lift(S.w[r][i]);
    }
    return Z;
}

static bool f3_zero_u(const F3Scheme& S, int r) {
    for (int i = 0; i < NU; ++i)
        if (S.u[r][i]) return false;
    return true;
}
static bool f3_zero_v(const F3Scheme& S, int r) {
    for (int i = 0; i < NV; ++i)
        if (S.v[r][i]) return false;
    return true;
}
static bool f3_zero_w(const F3Scheme& S, int r) {
    for (int i = 0; i < NW; ++i)
        if (S.w[r][i]) return false;
    return true;
}

static void f3_canon(F3Scheme& S) {
    int n = 0;
    for (int i = 0; i < S.r; ++i) {
        if (f3_zero_u(S, i) || f3_zero_v(S, i) || f3_zero_w(S, i)) continue;
        // normalize so first nonzero of u is 1, absorb into v? keep raw; just drop zeros
        for (int k = 0; k < NU; ++k) S.u[n][k] = S.u[i][k];
        for (int k = 0; k < NV; ++k) S.v[n][k] = S.v[i][k];
        for (int k = 0; k < NW; ++k) S.w[n][k] = S.w[i][k];
        n++;
    }
    S.r = n;
}

static int f3_discrepancy(const F3Scheme& S) {
    int bad = 0;
    for (int a = 0; a < NU; ++a)
        for (int b = 0; b < NV; ++b)
            for (int c = 0; c < NW; ++c) {
                int got = 0;
                for (int r = 0; r < S.r; ++r)
                    got = mod3(got + S.u[r][a] * S.v[r][b] * S.w[r][c]);
                int i = a / M, j = a % M, j2 = b / P, k = b % P, k2 = c / N, i2 = c % N;
                int exp = (j == j2 && k == k2 && i == i2) ? 1 : 0;
                if (got != exp) bad++;
            }
    return bad;
}

static bool f3_same_u(const F3Scheme& S, int i, int j) {
    // projective equality: u_i = λ u_j
    int lambda = -1;
    for (int k = 0; k < NU; ++k) {
        if (!S.u[i][k] && !S.u[j][k]) continue;
        if (!S.u[i][k] || !S.u[j][k]) return false;
        int lam = mod3(S.u[i][k] * (S.u[j][k] == 1 ? 1 : 2));  // inv(1)=1, inv(2)=2
        if (lambda < 0) lambda = lam;
        else if (lambda != lam) return false;
    }
    return lambda > 0;
}

static bool f3_reduce_once(F3Scheme& S) {
    auto del = [&](int idx) {
        for (int k = 0; k < NU; ++k) S.u[idx][k] = S.u[S.r - 1][k];
        for (int k = 0; k < NV; ++k) S.v[idx][k] = S.v[S.r - 1][k];
        for (int k = 0; k < NW; ++k) S.w[idx][k] = S.w[S.r - 1][k];
        S.r--;
    };
    for (int i = 0; i < S.r; ++i)
        for (int j = i + 1; j < S.r; ++j) {
            bool su = true, sv = true, sw = true;
            for (int k = 0; k < NU; ++k)
                if (S.u[i][k] != S.u[j][k]) su = false;
            for (int k = 0; k < NV; ++k)
                if (S.v[i][k] != S.v[j][k]) sv = false;
            for (int k = 0; k < NW; ++k)
                if (S.w[i][k] != S.w[j][k]) sw = false;
            if (su && sv) {
                for (int k = 0; k < NW; ++k) S.w[i][k] = (int8_t)mod3(S.w[i][k] + S.w[j][k]);
                del(j);
                f3_canon(S);
                return true;
            }
            if (su && sw) {
                for (int k = 0; k < NV; ++k) S.v[i][k] = (int8_t)mod3(S.v[i][k] + S.v[j][k]);
                del(j);
                f3_canon(S);
                return true;
            }
            if (sv && sw) {
                for (int k = 0; k < NU; ++k) S.u[i][k] = (int8_t)mod3(S.u[i][k] + S.u[j][k]);
                del(j);
                f3_canon(S);
                return true;
            }
        }
    (void)f3_same_u;
    return false;
}

static void f3_reduce_all(F3Scheme& S) {
    int g = 0;
    while (f3_reduce_once(S) && ++g < 256) {
    }
}

static bool f3_random_flip(F3Scheme& S, Rng& rng) {
    // collect pairs sharing identical u
    std::vector<std::pair<int, int>> pairs;
    for (int i = 0; i < S.r; ++i)
        for (int j = i + 1; j < S.r; ++j) {
            bool su = true, sv = true, sw = true;
            for (int k = 0; k < NU; ++k)
                if (S.u[i][k] != S.u[j][k]) su = false;
            for (int k = 0; k < NV; ++k)
                if (S.v[i][k] != S.v[j][k]) sv = false;
            for (int k = 0; k < NW; ++k)
                if (S.w[i][k] != S.w[j][k]) sw = false;
            if (su || sv || sw) pairs.push_back({i, j});
        }
    if (pairs.empty()) return false;
    auto [i, j] = pairs[rng.bounded((int)pairs.size())];
    bool su = true, sv = true;
    for (int k = 0; k < NU; ++k)
        if (S.u[i][k] != S.u[j][k]) su = false;
    for (int k = 0; k < NV; ++k)
        if (S.v[i][k] != S.v[j][k]) sv = false;
    int kind = rng.bounded(2);
    if (su) {
        if (kind == 0) {
            // T = u ⊗ vi ⊗ wj; T1+T, T2-T
            int8_t vi[NV], wj[NW], wi[NW], vj[NV];
            memcpy(vi, S.v[i], NV);
            memcpy(vj, S.v[j], NV);
            memcpy(wi, S.w[i], NW);
            memcpy(wj, S.w[j], NW);
            for (int k = 0; k < NW; ++k) S.w[i][k] = (int8_t)mod3(wi[k] + wj[k]);
            for (int k = 0; k < NV; ++k) S.v[j][k] = (int8_t)mod3(vj[k] - vi[k]);
        } else {
            int8_t vi[NV], wj[NW], wi[NW], vj[NV];
            memcpy(vi, S.v[i], NV);
            memcpy(vj, S.v[j], NV);
            memcpy(wi, S.w[i], NW);
            memcpy(wj, S.w[j], NW);
            for (int k = 0; k < NV; ++k) S.v[i][k] = (int8_t)mod3(vi[k] + vj[k]);
            for (int k = 0; k < NW; ++k) S.w[j][k] = (int8_t)mod3(wj[k] - wi[k]);
        }
    } else if (sv) {
        if (kind == 0) {
            int8_t ui[NU], uj[NU], wi[NW], wj[NW];
            memcpy(ui, S.u[i], NU);
            memcpy(uj, S.u[j], NU);
            memcpy(wi, S.w[i], NW);
            memcpy(wj, S.w[j], NW);
            for (int k = 0; k < NW; ++k) S.w[i][k] = (int8_t)mod3(wi[k] + wj[k]);
            for (int k = 0; k < NU; ++k) S.u[j][k] = (int8_t)mod3(uj[k] - ui[k]);
        } else {
            int8_t ui[NU], uj[NU], wi[NW], wj[NW];
            memcpy(ui, S.u[i], NU);
            memcpy(uj, S.u[j], NU);
            memcpy(wi, S.w[i], NW);
            memcpy(wj, S.w[j], NW);
            for (int k = 0; k < NU; ++k) S.u[i][k] = (int8_t)mod3(ui[k] + uj[k]);
            for (int k = 0; k < NW; ++k) S.w[j][k] = (int8_t)mod3(wj[k] - wi[k]);
        }
    } else {
        if (kind == 0) {
            int8_t ui[NU], uj[NU], vi[NV], vj[NV];
            memcpy(ui, S.u[i], NU);
            memcpy(uj, S.u[j], NU);
            memcpy(vi, S.v[i], NV);
            memcpy(vj, S.v[j], NV);
            for (int k = 0; k < NV; ++k) S.v[i][k] = (int8_t)mod3(vi[k] + vj[k]);
            for (int k = 0; k < NU; ++k) S.u[j][k] = (int8_t)mod3(uj[k] - ui[k]);
        } else {
            int8_t ui[NU], uj[NU], vi[NV], vj[NV];
            memcpy(ui, S.u[i], NU);
            memcpy(uj, S.u[j], NU);
            memcpy(vi, S.v[i], NV);
            memcpy(vj, S.v[j], NV);
            for (int k = 0; k < NU; ++k) S.u[i][k] = (int8_t)mod3(ui[k] + uj[k]);
            for (int k = 0; k < NV; ++k) S.v[j][k] = (int8_t)mod3(vj[k] - vi[k]);
        }
    }
    f3_canon(S);
    return true;
}

static bool f3_plus(F3Scheme& S, int i, int j) {
    if (S.r + 1 >= MAXR) return false;
    // αi⊗βi⊗γi + αj⊗βj⊗γj ->
    // αi⊗(βi+βj)⊗γi + αi⊗βj⊗(γj-γi) + (αj-αi)⊗βj⊗γj
    int8_t ui[NU], uj[NU], vi[NV], vj[NV], wi[NW], wj[NW];
    memcpy(ui, S.u[i], NU);
    memcpy(uj, S.u[j], NU);
    memcpy(vi, S.v[i], NV);
    memcpy(vj, S.v[j], NV);
    memcpy(wi, S.w[i], NW);
    memcpy(wj, S.w[j], NW);
    int hi = std::max(i, j), lo = std::min(i, j);
    auto del = [&](int idx) {
        for (int k = 0; k < NU; ++k) S.u[idx][k] = S.u[S.r - 1][k];
        for (int k = 0; k < NV; ++k) S.v[idx][k] = S.v[S.r - 1][k];
        for (int k = 0; k < NW; ++k) S.w[idx][k] = S.w[S.r - 1][k];
        S.r--;
    };
    del(hi);
    del(lo);
    int r = S.r;
    for (int k = 0; k < NU; ++k) S.u[r][k] = ui[k];
    for (int k = 0; k < NV; ++k) S.v[r][k] = (int8_t)mod3(vi[k] + vj[k]);
    for (int k = 0; k < NW; ++k) S.w[r][k] = wi[k];
    r++;
    for (int k = 0; k < NU; ++k) S.u[r][k] = ui[k];
    for (int k = 0; k < NV; ++k) S.v[r][k] = vj[k];
    for (int k = 0; k < NW; ++k) S.w[r][k] = (int8_t)mod3(wj[k] - wi[k]);
    r++;
    for (int k = 0; k < NU; ++k) S.u[r][k] = (int8_t)mod3(uj[k] - ui[k]);
    for (int k = 0; k < NV; ++k) S.v[r][k] = vj[k];
    for (int k = 0; k < NW; ++k) S.w[r][k] = wj[k];
    r++;
    S.r = r;
    f3_canon(S);
    return true;
}

// ---------------------------------------------------------------------------
// Direct Z lane, coefficients kept in [-B,B]
// ---------------------------------------------------------------------------
static bool z_random_flip_small(ZScheme& S, Rng& rng, int B) {
    int r = S.rank();
    std::vector<std::pair<int, int>> pairs;
    for (int i = 0; i < r; ++i)
        for (int j = i + 1; j < r; ++j) {
            bool su = S.U[i] == S.U[j];
            bool sv = S.V[i] == S.V[j];
            bool sw = S.W[i] == S.W[j];
            if (su || sv || sw) pairs.push_back({i, j});
        }
    if (pairs.empty()) return false;
    auto [i, j] = pairs[rng.bounded((int)pairs.size())];
    ZScheme T = S;
    bool su = T.U[i] == T.U[j];
    bool sv = T.V[i] == T.V[j];
    int kind = rng.bounded(2);
    if (su) {
        if (kind == 0) {
            for (int k = 0; k < NW; ++k) T.W[i][k] = S.W[i][k] + S.W[j][k];
            for (int k = 0; k < NV; ++k) T.V[j][k] = S.V[j][k] - S.V[i][k];
        } else {
            for (int k = 0; k < NV; ++k) T.V[i][k] = S.V[i][k] + S.V[j][k];
            for (int k = 0; k < NW; ++k) T.W[j][k] = S.W[j][k] - S.W[i][k];
        }
    } else if (sv) {
        if (kind == 0) {
            for (int k = 0; k < NW; ++k) T.W[i][k] = S.W[i][k] + S.W[j][k];
            for (int k = 0; k < NU; ++k) T.U[j][k] = S.U[j][k] - S.U[i][k];
        } else {
            for (int k = 0; k < NU; ++k) T.U[i][k] = S.U[i][k] + S.U[j][k];
            for (int k = 0; k < NW; ++k) T.W[j][k] = S.W[j][k] - S.W[i][k];
        }
    } else {
        if (kind == 0) {
            for (int k = 0; k < NV; ++k) T.V[i][k] = S.V[i][k] + S.V[j][k];
            for (int k = 0; k < NU; ++k) T.U[j][k] = S.U[j][k] - S.U[i][k];
        } else {
            for (int k = 0; k < NU; ++k) T.U[i][k] = S.U[i][k] + S.U[j][k];
            for (int k = 0; k < NV; ++k) T.V[j][k] = S.V[j][k] - S.V[i][k];
        }
    }
    auto inb = [&](const ZScheme& X) {
        for (auto& row : X.U)
            for (int x : row)
                if (x < -B || x > B) return false;
        for (auto& row : X.V)
            for (int x : row)
                if (x < -B || x > B) return false;
        for (auto& row : X.W)
            for (int x : row)
                if (x < -B || x > B) return false;
        return true;
    };
    if (!inb(T)) return false;
    // drop zeros
    ZScheme C;
    for (int t = 0; t < T.rank(); ++t) {
        bool zu = true, zv = true, zw = true;
        for (int k = 0; k < NU; ++k)
            if (T.U[t][k]) zu = false;
        for (int k = 0; k < NV; ++k)
            if (T.V[t][k]) zv = false;
        for (int k = 0; k < NW; ++k)
            if (T.W[t][k]) zw = false;
        if (zu || zv || zw) continue;
        C.U.push_back(T.U[t]);
        C.V.push_back(T.V[t]);
        C.W.push_back(T.W[t]);
    }
    S = C;
    return true;
}

static bool z_reduce_once(ZScheme& S) {
    int r = S.rank();
    for (int i = 0; i < r; ++i)
        for (int j = i + 1; j < r; ++j) {
            if (S.U[i] == S.U[j] && S.V[i] == S.V[j]) {
                for (int k = 0; k < NW; ++k) S.W[i][k] += S.W[j][k];
                S.U.erase(S.U.begin() + j);
                S.V.erase(S.V.begin() + j);
                S.W.erase(S.W.begin() + j);
                return true;
            }
            if (S.U[i] == S.U[j] && S.W[i] == S.W[j]) {
                for (int k = 0; k < NV; ++k) S.V[i][k] += S.V[j][k];
                S.U.erase(S.U.begin() + j);
                S.V.erase(S.V.begin() + j);
                S.W.erase(S.W.begin() + j);
                return true;
            }
            if (S.V[i] == S.V[j] && S.W[i] == S.W[j]) {
                for (int k = 0; k < NU; ++k) S.U[i][k] += S.U[j][k];
                S.U.erase(S.U.begin() + j);
                S.V.erase(S.V.begin() + j);
                S.W.erase(S.W.begin() + j);
                return true;
            }
        }
    return false;
}

// ---------------------------------------------------------------------------
// Search statistics / hits
// ---------------------------------------------------------------------------
struct Stats {
    std::atomic<long long> f2_steps{0}, f2_flips{0}, f2_plus{0}, f2_reductions{0};
    std::atomic<long long> f3_steps{0}, z_steps{0};
    std::atomic<int> best_f2{99}, best_f3{99}, best_z{99};
    std::atomic<int> hits39{0};
    std::mutex mu;
};

static Stats G;

static void note_best(std::atomic<int>& slot, int rank) {
    int cur = slot.load();
    while (rank < cur && !slot.compare_exchange_weak(cur, rank)) {
    }
}

static void dump_hit(const ZScheme& S, const std::string& field, const std::string& dir, int worker,
                     long long step) {
    std::lock_guard<std::mutex> lock(G.mu);
    std::string base = dir + "/hit_" + field + "_r" + std::to_string(S.rank()) + "_w" +
                       std::to_string(worker) + "_s" + std::to_string(step);
    save_json(S, base + ".json", field);
    save_yaml(S, base + ".yml");
    std::ofstream log(dir + "/hits.log", std::ios::app);
    log << field << " rank=" << S.rank() << " worker=" << worker << " step=" << step
        << " zdisc=" << z_discrepancy(S) << " file=" << base << "\n";
    G.hits39.fetch_add(1);
}

// ---------------------------------------------------------------------------
// Worker loops
// ---------------------------------------------------------------------------
static std::atomic<bool> STOP{false};

static void worker_f2(int id, uint64_t seed, const F2Scheme& seedS, const std::string& outdir,
                      int strategy) {
    Rng rng(seed);
    F2Scheme S = seedS;
    F2Scheme best = seedS;
    std::vector<Flip> flips;
    const int Z5[5] = {1, 2, 3, 4, 0};
    const int D5r[5] = {4, 3, 2, 1, 0};  // reflection
    const int S3p[5] = {1, 0, 3, 4, 2};  // swap 2-block, cycle 3-block
    int stall = 0;
    int hold = 0;
    int rank_before_plus = S.r;
    long long local_steps = 0;
    if (strategy == 2) {
        f2_random_isotropy(S, rng);
        f2_symmetrize_cycle(S, Z5, 5);
        if (f2_discrepancy(S) != 0) S = seedS;
    } else if (strategy == 3) {
        f2_random_isotropy(S, rng);
        f2_symmetrize_cycle(S, S3p, 6);
        if (f2_discrepancy(S) != 0) S = seedS;
    } else {
        f2_random_isotropy(S, rng);
    }
    f2_reduce_all(S);
    while (!STOP.load()) {
        local_steps++;
        G.f2_steps.fetch_add(1);
        if (hold > 0) {
            // After a plus-transition the scheme is reducible back to the
            // previous rank. Walk first; only accept a reduction that beats
            // the pre-plus rank.
            hold--;
            F2Scheme R = S;
            f2_reduce_all(R);
            if (R.r < rank_before_plus) {
                S = R;
                hold = 0;
            }
        } else {
            f2_reduce_all(S);
        }
        if (S.r < best.r) {
            best = S;
            note_best(G.best_f2, S.r);
            std::cerr << "worker " << id << " F2 rank " << S.r << " step " << local_steps << "\n";
            dump_hit(from_f2(S), "F2", outdir, id, local_steps);
        }
        if (S.r <= 39 && f2_discrepancy(S) == 0) {
            dump_hit(from_f2(S), "F2", outdir, id, local_steps);
            // keep searching for more, but record
        }
        f2_collect_flips(S, flips);
        if (flips.empty() && S.r >= 2) {
            int i = rng.bounded(S.r), j = rng.bounded(S.r);
            F2Scheme T = S;
            if (i != j && f2_plus(T, i, j, rng.bounded(3), rng) && f2_discrepancy(T) == 0) {
                rank_before_plus = S.r;
                S = T;
                hold = 300;
                G.f2_plus.fetch_add(1);
                f2_collect_flips(S, flips);
            }
        }
        bool moved = false;
        // neighbour-reducible scan (sampled)
        if (!flips.empty()) {
            int trials = (int)flips.size() <= 256 ? (int)flips.size() : 64;
            int start = rng.bounded((int)flips.size());
            for (int t = 0; t < trials; ++t) {
                Flip f = flips[(start + t) % (int)flips.size()];
                F2Scheme T = S;
                if (!f2_apply_flip(T, f)) continue;
                if (T.r < S.r || f2_is_reducible(T)) {
                    f2_reduce_all(T);
                    int barrier = (hold > 0) ? rank_before_plus : S.r;
                    if (T.r < barrier) {
                        S = T;
                        hold = 0;
                        G.f2_reductions.fetch_add(1);
                        moved = true;
                        stall = 0;
                        break;
                    }
                }
            }
        }
        if (!moved && !flips.empty()) {
            Flip f = flips[rng.bounded((int)flips.size())];
            if (strategy == 2 || strategy == 3) {
                F2Scheme T = S;
                if (f2_apply_flip(T, f)) {
                    const int* perm = (strategy == 2) ? Z5 : S3p;
                    if (f2_is_invariant(T, perm) || rng.bounded(8) == 0) {
                        S = T;
                        moved = true;
                        G.f2_flips.fetch_add(1);
                    }
                }
            } else {
                if (f2_apply_flip(S, f)) {
                    moved = true;
                    G.f2_flips.fetch_add(1);
                }
            }
        }
        if (moved) stall = 0;
        else stall += 2;
        // plus-transitions as core escape
        int stall_lim = (strategy == 1) ? 40 : 80;
        if (stall > stall_lim && S.r >= 2) {
            int i = rng.bounded(S.r), j = rng.bounded(S.r);
            F2Scheme T = S;
            if (f2_plus(T, i, j, rng.bounded(3), rng) && f2_discrepancy(T) == 0) {
                rank_before_plus = S.r;
                S = T;
                hold = 300;
                G.f2_plus.fetch_add(1);
                stall = 0;
                // walk at rank+1 without immediately reducing back
                for (int w = 0; w < 80 && !STOP.load(); ++w) {
                    f2_collect_flips(S, flips);
                    if (flips.empty()) break;
                    Flip f = flips[rng.bounded((int)flips.size())];
                    f2_apply_flip(S, f);
                    F2Scheme R = S;
                    f2_reduce_all(R);
                    if (R.r < rank_before_plus) {
                        S = R;
                        hold = 0;
                    }
                    G.f2_steps.fetch_add(1);
                    if (S.r <= 39) break;
                }
                // second plus: 40 -> 41 -> 42 -> 39
                if (S.r >= rank_before_plus && strategy != 0) {
                    int a = rng.bounded(S.r), b = rng.bounded(S.r);
                    F2Scheme U = S;
                    if (a != b && f2_plus(U, a, b, rng.bounded(3), rng) && f2_discrepancy(U) == 0) {
                        S = U;
                        hold = 400;
                        G.f2_plus.fetch_add(1);
                        for (int w = 0; w < 100 && !STOP.load(); ++w) {
                            f2_collect_flips(S, flips);
                            if (flips.empty()) break;
                            f2_apply_flip(S, flips[rng.bounded((int)flips.size())]);
                            F2Scheme R = S;
                            f2_reduce_all(R);
                            if (R.r < rank_before_plus) {
                                S = R;
                                hold = 0;
                            }
                            G.f2_steps.fetch_add(1);
                            if (S.r <= 39) break;
                        }
                    }
                }
            } else {
                // random split
                int t = rng.bounded(S.r);
                uint32_t extra = (rng.u32() & ((1u << NU) - 1u));
                F2Scheme T2 = S;
                if (f2_split(T2, t, extra ? extra : 1u, 0) && f2_discrepancy(T2) == 0) S = T2;
                stall = 0;
            }
        }
        if (local_steps % 2000000 == 0) {
            // restart from isotropy of HK or current best
            if (rng.bit()) {
                S = seedS;
                f2_random_isotropy(S, rng);
            } else {
                S = best.r < 99 ? best : seedS;
                if (rng.bounded(3) == 0) f2_random_isotropy(S, rng);
            }
            stall = 0;
        }
        if (strategy == 2 && local_steps % 500 == 0) {
            F2Scheme T = S;
            f2_permute5(T, D5r);
            (void)T;
        }
        if (f2_discrepancy(S) != 0) {
            S = seedS;
            f2_random_isotropy(S, rng);
        }
        if (S.r > 48) {
            f2_reduce_all(S);
            if (S.r > 48) {
                S = seedS;
                f2_random_isotropy(S, rng);
            }
        }
    }
}

static void worker_f3(int id, uint64_t seed, const F3Scheme& seedS, const std::string& outdir) {
    Rng rng(seed);
    F3Scheme S = seedS;
    int best = S.r;
    long long steps = 0;
    int stall = 0;
    while (!STOP.load()) {
        steps++;
        G.f3_steps.fetch_add(1);
        f3_reduce_all(S);
        if (S.r < best) {
            best = S.r;
            note_best(G.best_f3, S.r);
            dump_hit(from_f3_lift01(S), "F3", outdir, id, steps);
        }
        if (!f3_random_flip(S, rng)) stall++;
        else stall = 0;
        if (stall > 5 && S.r >= 2) {
            int i = rng.bounded(S.r), j = rng.bounded(S.r);
            if (i != j) f3_plus(S, i, j);
            stall = 0;
            for (int w = 0; w < 40; ++w) {
                f3_random_flip(S, rng);
                f3_reduce_all(S);
            }
        }
        if (steps % 250000 == 0) {
            S = seedS;
            stall = 0;
        }
        if (S.r > 50) S = seedS;
        if (steps % 200 == 0 && f3_discrepancy(S) != 0) S = seedS;
    }
}

static void worker_z(int id, uint64_t seed, const ZScheme& seedS, const std::string& outdir) {
    Rng rng(seed);
    ZScheme S = seedS;
    int best = S.rank();
    long long steps = 0;
    while (!STOP.load()) {
        steps++;
        G.z_steps.fetch_add(1);
        while (z_reduce_once(S)) {
        }
        if (S.rank() < best) {
            best = S.rank();
            note_best(G.best_z, S.rank());
            if (z_discrepancy(S) == 0) dump_hit(S, "Z", outdir, id, steps);
        }
        if (S.rank() <= 39 && z_discrepancy(S) == 0) dump_hit(S, "Z", outdir, id, steps);
        if (!z_random_flip_small(S, rng, 2) && S.rank() >= 2 && S.rank() + 1 < MAXR) {
            int i = rng.bounded(S.rank()), j = rng.bounded(S.rank());
            if (i != j) {
                ZScheme T = S;
                auto ui = T.U[i];
                auto uj = T.U[j];
                auto vi = T.V[i];
                auto vj = T.V[j];
                auto wi = T.W[i];
                auto wj = T.W[j];
                int hi = std::max(i, j), lo = std::min(i, j);
                T.U.erase(T.U.begin() + hi);
                T.V.erase(T.V.begin() + hi);
                T.W.erase(T.W.begin() + hi);
                T.U.erase(T.U.begin() + lo);
                T.V.erase(T.V.begin() + lo);
                T.W.erase(T.W.begin() + lo);
                std::array<int, NU> u1 = ui, u2 = ui, u3{};
                std::array<int, NV> v1{}, v2 = vj, v3 = vj;
                std::array<int, NW> w1 = wi, w2{}, w3 = wj;
                bool ok = true;
                for (int k = 0; k < NV; ++k) {
                    v1[k] = vi[k] + vj[k];
                    if (v1[k] < -3 || v1[k] > 3) ok = false;
                }
                for (int k = 0; k < NW; ++k) {
                    w2[k] = wj[k] - wi[k];
                    if (w2[k] < -3 || w2[k] > 3) ok = false;
                }
                for (int k = 0; k < NU; ++k) {
                    u3[k] = uj[k] - ui[k];
                    if (u3[k] < -3 || u3[k] > 3) ok = false;
                }
                if (ok) {
                    T.U.push_back(u1);
                    T.V.push_back(v1);
                    T.W.push_back(w1);
                    T.U.push_back(u2);
                    T.V.push_back(v2);
                    T.W.push_back(w2);
                    T.U.push_back(u3);
                    T.V.push_back(v3);
                    T.W.push_back(w3);
                    if (z_discrepancy(T) == 0) S = T;
                }
            }
        }
        if (steps % 250000 == 0) S = seedS;
        if (S.rank() == 0 || S.rank() > 50) S = seedS;
        if (steps % 100 == 0 && z_discrepancy(S) != 0) S = seedS;
    }
}

static int self_test(const ZScheme& Z) {
    if (z_discrepancy(Z) != 0) {
        std::cerr << "self-test: Z seed invalid\n";
        return 1;
    }
    F2Scheme S = to_f2(Z);
    if (f2_discrepancy(S) != 0) {
        std::cerr << "self-test: F2 seed invalid\n";
        return 1;
    }
    std::vector<Flip> flips;
    f2_collect_flips(S, flips);
    std::cout << "HK F2 flips=" << flips.size() << " (0 means isolated)\n";
    Rng rng(1);
    F2Scheme T = S;
    f2_random_isotropy(T, rng);
    if (f2_discrepancy(T) != 0) {
        std::cerr << "self-test: isotropy broke the scheme\n";
        return 1;
    }
    F2Scheme P = S;
    bool plus_ok = false;
    for (int i = 0; i < S.r && !plus_ok; ++i)
        for (int j = i + 1; j < S.r && !plus_ok; ++j) {
            F2Scheme Q = S;
            if (f2_plus(Q, i, j, 0, rng) && f2_discrepancy(Q) == 0) {
                plus_ok = true;
                P = Q;
            }
        }
    if (!plus_ok) {
        std::cerr << "self-test: no valid plus from HK\n";
        return 1;
    }
    f2_collect_flips(P, flips);
    std::cout << "plus rank=" << P.r << " flips=" << flips.size() << "\n";
    if (flips.empty()) {
        std::cerr << "self-test: plus produced no flips\n";
        return 1;
    }
    F2Scheme F = P;
    if (!f2_apply_flip(F, flips[0]) || f2_discrepancy(F) != 0) {
        std::cerr << "self-test: flip broke the scheme\n";
        return 1;
    }
    F3Scheme S3 = to_f3(Z);
    if (f3_discrepancy(S3) != 0) {
        std::cerr << "self-test: F3 seed invalid\n";
        return 1;
    }
    if (S3.r >= 2) {
        f3_plus(S3, 0, 1);
        if (f3_discrepancy(S3) != 0) {
            std::cerr << "self-test: F3 plus broke the scheme\n";
            return 1;
        }
        f3_random_flip(S3, rng);
        if (f3_discrepancy(S3) != 0) {
            std::cerr << "self-test: F3 flip broke the scheme\n";
            return 1;
        }
    }
    std::cout << "self-test OK\n";
    return 0;
}

int main(int argc, char** argv) {
    std::string scheme_path = "schemes/hopcroft_kerr_40.yml";
    std::string scheme2_path = "";
    std::string outdir = "findings";
    int seconds = 60;
    int threads = std::thread::hardware_concurrency();
    bool test = false;
    uint64_t seed = 20261226;
    for (int i = 1; i < argc; ++i) {
        std::string a = argv[i];
        if (a == "--scheme" && i + 1 < argc) scheme_path = argv[++i];
        else if (a == "--scheme2" && i + 1 < argc) scheme2_path = argv[++i];
        else if (a == "--out" && i + 1 < argc) outdir = argv[++i];
        else if (a == "--seconds" && i + 1 < argc) seconds = std::atoi(argv[++i]);
        else if (a == "--threads" && i + 1 < argc) threads = std::atoi(argv[++i]);
        else if (a == "--seed" && i + 1 < argc) seed = std::strtoull(argv[++i], nullptr, 10);
        else if (a == "--self-test") test = true;
    }
    if (threads < 1) threads = 1;
    ZScheme Z;
    try {
        Z = load_scheme(scheme_path);
    } catch (const std::exception& e) {
        std::cerr << "load failed: " << e.what() << "\n";
        return 2;
    }
    if (test) return self_test(Z);

    STOP.store(false);
    F2Scheme S2 = to_f2(Z);
    F3Scheme S3 = to_f3(Z);
    if (f2_discrepancy(S2) != 0 || z_discrepancy(Z) != 0 || f3_discrepancy(S3) != 0) {
        std::cerr << "seed scheme failed engine verification\n";
        return 2;
    }
    ZScheme Z2 = Z;
    F2Scheme S2b = S2;
    F3Scheme S3b = S3;
    if (!scheme2_path.empty()) {
        Z2 = load_scheme(scheme2_path);
        S2b = to_f2(Z2);
        S3b = to_f3(Z2);
        if (f2_discrepancy(S2b) != 0 || z_discrepancy(Z2) != 0 || f3_discrepancy(S3b) != 0) {
            std::cerr << "second seed scheme failed engine verification\n";
            return 2;
        }
    }
    note_best(G.best_f2, std::min(S2.r, S2b.r));
    note_best(G.best_f3, std::min(S3.r, S3b.r));
    note_best(G.best_z, std::min(Z.rank(), Z2.rank()));

    std::cerr << "search start threads=" << threads << " seconds=" << seconds
              << " seed_rank=" << Z.rank() << " seed2_rank=" << Z2.rank() << "\n";

    std::vector<std::thread> pool;
    // Mix of strategies across cores: 0 unconstrained, 1 plus-heavy, 2 Z5, 3 S3,
    // plus F3 and Z lanes. Alternate HK and optional second seed (naive / split).
    for (int t = 0; t < threads; ++t) {
        uint64_t sd = seed + 0x9e3779b97f4a7c15ULL * (uint64_t)(t + 1);
        int lane = t % 4;
        bool alt = !scheme2_path.empty() && (t % 2 == 1);
        if (threads >= 4 && t == threads - 1)
            pool.emplace_back(worker_z, t, sd, alt ? Z2 : Z, outdir);
        else if (threads >= 3 && t == threads - 2)
            pool.emplace_back(worker_f3, t, sd, alt ? S3b : S3, outdir);
        else
            pool.emplace_back(worker_f2, t, sd, alt ? S2b : S2, outdir, lane);
    }

    auto t0 = std::chrono::steady_clock::now();
    while (true) {
        std::this_thread::sleep_for(std::chrono::seconds(5));
        auto dt = std::chrono::duration_cast<std::chrono::seconds>(std::chrono::steady_clock::now() - t0)
                      .count();
        std::cerr << "t=" << dt << "s f2_steps=" << G.f2_steps.load()
                  << " f2_flips=" << G.f2_flips.load() << " f2_plus=" << G.f2_plus.load()
                  << " f2_red=" << G.f2_reductions.load() << " bestF2=" << G.best_f2.load()
                  << " f3_steps=" << G.f3_steps.load() << " bestF3=" << G.best_f3.load()
                  << " z_steps=" << G.z_steps.load() << " bestZ=" << G.best_z.load()
                  << " hits=" << G.hits39.load() << "\n";
        if (dt >= seconds) break;
        if (G.best_z.load() <= 39) break;
    }
    STOP.store(true);
    for (auto& th : pool) th.join();
    std::cout << "DONE bestF2=" << G.best_f2.load() << " bestF3=" << G.best_f3.load()
              << " bestZ=" << G.best_z.load() << " f2_steps=" << G.f2_steps.load()
              << " f3_steps=" << G.f3_steps.load() << " z_steps=" << G.z_steps.load()
              << " plus=" << G.f2_plus.load() << " hits=" << G.hits39.load() << "\n";
    return 0;
}
