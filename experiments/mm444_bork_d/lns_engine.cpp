// Lane D engine: GF(2) <4,4,4> residual flattenings, core compression,
// 2-/3-term deletion repairs, flip walks, and low-rank subset mining.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iostream>
#include <numeric>
#include <random>
#include <sstream>
#include <string>
#include <unordered_set>
#include <utility>
#include <vector>

#ifdef _OPENMP
#include <omp.h>
#endif

using u16 = uint16_t;
using u32 = uint32_t;
using u64 = uint64_t;

struct Term {
    u16 u, v, w;
    bool operator==(const Term& o) const { return u == o.u && v == o.v && w == o.w; }
    bool operator<(const Term& o) const {
        if (u != o.u) return u < o.u;
        if (v != o.v) return v < o.v;
        return w < o.w;
    }
};

struct Scheme {
    std::string name;
    std::vector<Term> terms;
};

struct Bits256 {
    u64 w[4]{};
    void bit_xor(const Bits256& o) {
        w[0] ^= o.w[0];
        w[1] ^= o.w[1];
        w[2] ^= o.w[2];
        w[3] ^= o.w[3];
    }
    bool zero() const { return (w[0] | w[1] | w[2] | w[3]) == 0; }
    int msb() const {
        for (int i = 3; i >= 0; --i) {
            if (w[i]) return i * 64 + 63 - __builtin_clzll(w[i]);
        }
        return -1;
    }
    bool bit(int i) const { return (w[i >> 6] >> (i & 63)) & 1ULL; }
    void set(int i) { w[i >> 6] |= 1ULL << (i & 63); }
};

static int pop16(u16 x) { return __builtin_popcount((unsigned)x); }

static int rank_u16(std::vector<u16> rows) {
    int rank = 0;
    for (int col = 15; col >= 0; --col) {
        int piv = -1;
        for (int i = rank; i < (int)rows.size(); ++i) {
            if ((rows[i] >> col) & 1) {
                piv = i;
                break;
            }
        }
        if (piv < 0) continue;
        std::swap(rows[rank], rows[piv]);
        for (int i = 0; i < (int)rows.size(); ++i) {
            if (i != rank && ((rows[i] >> col) & 1)) rows[i] ^= rows[rank];
        }
        ++rank;
    }
    return rank;
}

static int rank_bits256(std::vector<Bits256> rows) {
    int rank = 0;
    for (int col = 255; col >= 0; --col) {
        int piv = -1;
        for (int i = rank; i < (int)rows.size(); ++i) {
            if (rows[i].bit(col)) {
                piv = i;
                break;
            }
        }
        if (piv < 0) continue;
        std::swap(rows[rank], rows[piv]);
        for (int i = 0; i < (int)rows.size(); ++i) {
            if (i != rank && rows[i].bit(col)) rows[i].bit_xor(rows[rank]);
        }
        ++rank;
        if (rank == (int)rows.size()) break;
    }
    return rank;
}

static Bits256 outer_vw(u16 v, u16 w) {
    Bits256 b;
    for (int iv = 0; iv < 16; ++iv) {
        if (((v >> iv) & 1) == 0) continue;
        for (int iw = 0; iw < 16; ++iw) {
            if ((w >> iw) & 1) b.set(iv * 16 + iw);
        }
    }
    return b;
}

static Bits256 outer_uw(u16 u, u16 w) {
    Bits256 b;
    for (int iu = 0; iu < 16; ++iu) {
        if (((u >> iu) & 1) == 0) continue;
        for (int iw = 0; iw < 16; ++iw) {
            if ((w >> iw) & 1) b.set(iu * 16 + iw);
        }
    }
    return b;
}

static Bits256 outer_uv(u16 u, u16 v) {
    Bits256 b;
    for (int iu = 0; iu < 16; ++iu) {
        if (((u >> iu) & 1) == 0) continue;
        for (int iv = 0; iv < 16; ++iv) {
            if ((v >> iv) & 1) b.set(iu * 16 + iv);
        }
    }
    return b;
}

struct FlatRanks {
    int rU, rV, rW;
    int maxr() const { return std::max(rU, std::max(rV, rW)); }
    int minr() const { return std::min(rU, std::min(rV, rW)); }
    int sum() const { return rU + rV + rW; }
    int vol() const { return rU * rV * rW; }
};

static void residual_flattenings(const std::vector<Term>& terms, const int* idx, int k,
                                 Bits256 FU[16], Bits256 FV[16], Bits256 FW[16]) {
    for (int i = 0; i < 16; ++i) {
        FU[i] = Bits256{};
        FV[i] = Bits256{};
        FW[i] = Bits256{};
    }
    for (int t = 0; t < k; ++t) {
        const Term& tm = terms[idx[t]];
        Bits256 vw = outer_vw(tm.v, tm.w);
        Bits256 uw = outer_uw(tm.u, tm.w);
        Bits256 uv = outer_uv(tm.u, tm.v);
        for (int i = 0; i < 16; ++i) {
            if ((tm.u >> i) & 1) FU[i].bit_xor(vw);
            if ((tm.v >> i) & 1) FV[i].bit_xor(uw);
            if ((tm.w >> i) & 1) FW[i].bit_xor(uv);
        }
    }
}

static FlatRanks flattening_ranks(const std::vector<Term>& terms, const int* idx, int k) {
    Bits256 FU[16], FV[16], FW[16];
    residual_flattenings(terms, idx, k, FU, FV, FW);
    std::vector<Bits256> ru(FU, FU + 16), rv(FV, FV + 16), rw(FW, FW + 16);
    return FlatRanks{rank_bits256(ru), rank_bits256(rv), rank_bits256(rw)};
}

// Column-space basis of a 16 x 256 flattening: each column is a 16-bit U-vector.
static std::vector<u16> mode_basis_from_flat(const Bits256 F[16]) {
    std::vector<u16> cols;
    cols.reserve(256);
    for (int c = 0; c < 256; ++c) {
        u16 col = 0;
        for (int i = 0; i < 16; ++i) {
            if (F[i].bit(c)) col |= (u16)(1u << i);
        }
        if (col) cols.push_back(col);
    }
    // Gaussian elimination to a basis.
    std::vector<u16> basis;
    for (u16 x : cols) {
        for (u16 b : basis) x = std::min(x, (u16)(x ^ b));
        if (x) {
            basis.push_back(x);
            std::sort(basis.begin(), basis.end(), std::greater<u16>());
        }
    }
    return basis;
}

// Dual functionals: dual[a] is a 16-bit mask so that popcount(dual[a] & basis[b])%2 == [a==b].
static bool make_dual(const std::vector<u16>& basis, std::vector<u16>& dual) {
    int r = (int)basis.size();
    dual.assign(r, 0);
    if (r == 0) return true;
    // Augment [B | I] where B is r x 16, rows = basis bits.
    // Work with 16 columns. Represent each basis row as u16, identity as extra r bits packed in u32.
    std::vector<u32> rows(r);
    for (int i = 0; i < r; ++i) rows[i] = (u32)basis[i] | (1u << (16 + i));
    int rank = 0;
    std::vector<int> pivot_col(r, -1);
    for (int col = 0; col < 16 && rank < r; ++col) {
        int piv = -1;
        for (int i = rank; i < r; ++i) {
            if ((rows[i] >> col) & 1u) {
                piv = i;
                break;
            }
        }
        if (piv < 0) continue;
        std::swap(rows[rank], rows[piv]);
        for (int i = 0; i < r; ++i) {
            if (i != rank && ((rows[i] >> col) & 1u)) rows[i] ^= rows[rank];
        }
        pivot_col[rank] = col;
        ++rank;
    }
    if (rank != r) return false;
    // After RREF, row i corresponds to original identity combination stored in bits 16.. 
    // We need left inverse: coordinates. Dual vectors: for each original basis index.
    // Easier reconstruction: invert by solving basis^T * d = e_a, i.e. find d with <basis[b], d> = delta.
    // Use the transformed identity: original row combination.
    // Recompute with explicit Gauss-Jordan tracking of combinations.
    std::vector<u16> b = basis;
    std::vector<u16> comb(r);
    for (int i = 0; i < r; ++i) comb[i] = (u16)(1u << i);  // combination of original dual targets? 
    // We'll solve for each dual separately.
    dual.assign(r, 0);
    for (int a = 0; a < r; ++a) {
        // Solve M x = e_a where M rows are basis vectors, x is 16-bit dual.
        // Unknowns: 16 bits of d. Equations: <basis[i], d> = [i==a].
        // Build r x 16 matrix.
        std::vector<u32> eq(r);
        for (int i = 0; i < r; ++i) eq[i] = (u32)basis[i] | ((i == a) ? (1u << 16) : 0);
        int rk = 0;
        int pivcol[16];
        for (int i = 0; i < 16; ++i) pivcol[i] = -1;
        for (int col = 0; col < 16 && rk < r; ++col) {
            int piv = -1;
            for (int i = rk; i < r; ++i) if ((eq[i] >> col) & 1u) { piv = i; break; }
            if (piv < 0) continue;
            std::swap(eq[rk], eq[piv]);
            for (int i = 0; i < r; ++i) if (i != rk && ((eq[i] >> col) & 1u)) eq[i] ^= eq[rk];
            pivcol[col] = rk;
            ++rk;
        }
        if (rk != r) return false;
        u16 d = 0;
        for (int col = 0; col < 16; ++col) {
            if (pivcol[col] >= 0 && ((eq[pivcol[col]] >> 16) & 1u)) d |= (u16)(1u << col);
        }
        dual[a] = d;
        for (int i = 0; i < r; ++i) {
            int ip = pop16((u16)(basis[i] & d)) & 1;
            if (ip != (i == a)) return false;
        }
    }
    return true;
}

static u16 apply_basis(const std::vector<u16>& basis, u16 coords) {
    u16 x = 0;
    for (int i = 0; i < (int)basis.size(); ++i) if ((coords >> i) & 1) x ^= basis[i];
    return x;
}

static u16 coords_of(const std::vector<u16>& dual, u16 ambient) {
    u16 c = 0;
    for (int i = 0; i < (int)dual.size(); ++i) {
        if (pop16((u16)(dual[i] & ambient)) & 1) c |= (u16)(1u << i);
    }
    return c;
}

struct Core {
    int rU = 0, rV = 0, rW = 0;
    std::vector<u16> basisU, basisV, basisW;
    std::vector<u16> dualU, dualV, dualW;
    std::vector<uint8_t> bits;  // rU * rV * rW, index ((a*rV)+b)*rW+c
    FlatRanks flat{};
};

static int core_index(const Core& C, int a, int b, int c) {
    return (a * C.rV + b) * C.rW + c;
}

static bool compress_subset(const std::vector<Term>& terms, const int* idx, int k, Core& C) {
    Bits256 FU[16], FV[16], FW[16];
    residual_flattenings(terms, idx, k, FU, FV, FW);
    C.basisU = mode_basis_from_flat(FU);
    C.basisV = mode_basis_from_flat(FV);
    C.basisW = mode_basis_from_flat(FW);
    C.rU = (int)C.basisU.size();
    C.rV = (int)C.basisV.size();
    C.rW = (int)C.basisW.size();
    C.flat = FlatRanks{C.rU, C.rV, C.rW};
    if (!make_dual(C.basisU, C.dualU) || !make_dual(C.basisV, C.dualV) || !make_dual(C.basisW, C.dualW))
        return false;
    C.bits.assign(C.rU * C.rV * C.rW, 0);
    // Build residual tensor bits.
    static thread_local uint8_t R[4096];
    std::memset(R, 0, sizeof(R));
    for (int t = 0; t < k; ++t) {
        const Term& tm = terms[idx[t]];
        for (int ij = 0; ij < 16; ++ij) if ((tm.u >> ij) & 1)
            for (int kl = 0; kl < 16; ++kl) if ((tm.v >> kl) & 1)
                for (int ab = 0; ab < 16; ++ab) if ((tm.w >> ab) & 1)
                    R[(ij << 8) | (kl << 4) | ab] ^= 1;
    }
    for (int a = 0; a < C.rU; ++a) {
        for (int b = 0; b < C.rV; ++b) {
            for (int c = 0; c < C.rW; ++c) {
                uint8_t s = 0;
                for (int i = 0; i < 16; ++i) if ((C.dualU[a] >> i) & 1)
                    for (int j = 0; j < 16; ++j) if ((C.dualV[b] >> j) & 1)
                        for (int kk = 0; kk < 16; ++kk) if ((C.dualW[c] >> kk) & 1)
                            s ^= R[(i << 8) | (j << 4) | kk];
                C.bits[core_index(C, a, b, c)] = s;
            }
        }
    }
    // Reconstruct and check.
    for (int i = 0; i < 16; ++i) {
        u16 ca = coords_of(C.dualU, (u16)(1u << i));
        // e_i may not lie in the span; reconstruction uses basis expansion of coordinates of projections.
        (void)ca;
    }
    uint8_t rec[4096];
    std::memset(rec, 0, sizeof(rec));
    for (int a = 0; a < C.rU; ++a) if (C.basisU[a])
        for (int b = 0; b < C.rV; ++b)
            for (int c = 0; c < C.rW; ++c) if (C.bits[core_index(C, a, b, c)]) {
                u16 u = C.basisU[a], v = C.basisV[b], w = C.basisW[c];
                for (int i = 0; i < 16; ++i) if ((u >> i) & 1)
                    for (int j = 0; j < 16; ++j) if ((v >> j) & 1)
                        for (int kk = 0; kk < 16; ++kk) if ((w >> kk) & 1)
                            rec[(i << 8) | (j << 4) | kk] ^= 1;
            }
    if (std::memcmp(R, rec, 4096) != 0) return false;
    return true;
}

static std::string core_hex(const Core& C) {
    std::string out;
    int n = (int)C.bits.size();
    for (int i = 0; i < n; i += 4) {
        int v = 0;
        for (int t = 0; t < 4; ++t) if (i + t < n && C.bits[i + t]) v |= 1 << t;
        const char* hexd = "0123456789abcdef";
        out.push_back(hexd[v]);
    }
    return out;
}

static void add_term_tensor(uint8_t R[4096], const Term& tm) {
    for (int ij = 0; ij < 16; ++ij) if ((tm.u >> ij) & 1)
        for (int kl = 0; kl < 16; ++kl) if ((tm.v >> kl) & 1)
            for (int ab = 0; ab < 16; ++ab) if ((tm.w >> ab) & 1)
                R[(ij << 8) | (kl << 4) | ab] ^= 1;
}

static bool brent_ok(const std::vector<Term>& terms) {
    uint8_t T[4096];
    std::memset(T, 0, sizeof(T));
    for (const Term& tm : terms) add_term_tensor(T, tm);
    for (int i = 0; i < 4; ++i)
        for (int j = 0; j < 4; ++j)
            for (int k = 0; k < 4; ++k)
                for (int l = 0; l < 4; ++l)
                    for (int a = 0; a < 4; ++a)
                        for (int b = 0; b < 4; ++b) {
                            int want = (j == k && i == a && l == b) ? 1 : 0;
                            int idx = (((((i * 4 + j) * 4 + k) * 4 + l) * 4 + a) * 4 + b);
                            if (T[idx] != want) return false;
                        }
    return true;
}

static std::vector<Term> canonical_terms(std::vector<Term> t) {
    std::vector<Term> live;
    for (auto x : t) if (x.u && x.v && x.w) live.push_back(x);
    std::sort(live.begin(), live.end());
    live.erase(std::unique(live.begin(), live.end()), live.end());  // duplicates cancel over GF(2)! 
    // unique() removes duplicates, but two identical terms cancel. Handle parity.
    return live;
}

static std::vector<Term> normalize_scheme(const std::vector<Term>& in) {
    std::vector<Term> live;
    for (auto x : in) if (x.u && x.v && x.w) live.push_back(x);
    std::sort(live.begin(), live.end());
    std::vector<Term> out;
    for (size_t i = 0; i < live.size();) {
        size_t j = i + 1;
        while (j < live.size() && live[j] == live[i]) ++j;
        if (((j - i) & 1) == 1) out.push_back(live[i]);
        i = j;
    }
    return out;
}

static std::string scheme_key(const std::vector<Term>& t) {
    auto n = normalize_scheme(t);
    std::ostringstream os;
    for (auto x : n) os << x.u << ',' << x.v << ',' << x.w << ';';
    return os.str();
}

static std::vector<Scheme> load_pool(const std::string& path) {
    std::ifstream in(path);
    std::vector<Scheme> pool;
    std::string line;
    Scheme cur;
    bool in_s = false;
    while (std::getline(in, line)) {
        if (line.rfind("SCHEME ", 0) == 0) {
            cur = Scheme{};
            std::istringstream is(line.substr(7));
            is >> cur.name;
            in_s = true;
        } else if (line == "END") {
            cur.terms = normalize_scheme(cur.terms);
            pool.push_back(cur);
            in_s = false;
        } else if (in_s && !line.empty()) {
            unsigned u, v, w;
            if (std::sscanf(line.c_str(), "%x %x %x", &u, &v, &w) == 3) {
                cur.terms.push_back(Term{(u16)u, (u16)v, (u16)w});
            }
        }
    }
    return pool;
}

static void write_scheme_json(const std::string& path, const std::string& name, const std::vector<Term>& terms) {
    std::ofstream out(path);
    out << "{\"name\":\"" << name << "\",\"rank\":" << terms.size() << ",\"terms\":[";
    for (size_t i = 0; i < terms.size(); ++i) {
        if (i) out << ",";
        out << "[" << terms[i].u << "," << terms[i].v << "," << terms[i].w << "]";
    }
    out << "]}\n";
}

// Rank-1 tensors in the compressed space.
static std::vector<std::array<u16, 3>> rank1_list(int rU, int rV, int rW) {
    std::vector<std::array<u16, 3>> out;
    int nU = (1 << rU) - 1, nV = (1 << rV) - 1, nW = (1 << rW) - 1;
    out.reserve(nU * nV * nW);
    for (int u = 1; u <= nU; ++u)
        for (int v = 1; v <= nV; ++v)
            for (int w = 1; w <= nW; ++w)
                out.push_back({(u16)u, (u16)v, (u16)w});
    return out;
}

static void add_rank1_core(std::vector<uint8_t>& T, int rU, int rV, int rW, u16 u, u16 v, u16 w) {
    for (int a = 0; a < rU; ++a) if ((u >> a) & 1)
        for (int b = 0; b < rV; ++b) if ((v >> b) & 1)
            for (int c = 0; c < rW; ++c) if ((w >> c) & 1)
                T[(a * rV + b) * rW + c] ^= 1;
}

static bool core_equal(const std::vector<uint8_t>& A, const std::vector<uint8_t>& B) {
    return A == B;
}

// Exact tensor rank decision for tiny cores by exhaustive search up to max_rank.
// Returns rank if <= max_rank, else max_rank+1. Returns -1 if search space too big.
static int exact_rank_bruteforce(const Core& C, int max_rank, std::vector<std::array<u16, 3>>* witness) {
    int n1 = (1 << C.rU) - 1, n2 = (1 << C.rV) - 1, n3 = (1 << C.rW) - 1;
    long long nrank1 = 1LL * n1 * n2 * n3;
    if (C.rU == 0 || C.rV == 0 || C.rW == 0) {
        bool z = true;
        for (auto b : C.bits) if (b) z = false;
        if (witness) witness->clear();
        return z ? 0 : max_rank + 1;
    }
    if (nrank1 > 4000 && max_rank >= 3) return -1;
    auto r1 = rank1_list(C.rU, C.rV, C.rW);
    std::vector<uint8_t> zero(C.bits.size(), 0);
    if (core_equal(C.bits, zero)) {
        if (witness) witness->clear();
        return 0;
    }
    // rank 1
    for (auto t : r1) {
        std::vector<uint8_t> T(C.bits.size(), 0);
        add_rank1_core(T, C.rU, C.rV, C.rW, t[0], t[1], t[2]);
        if (core_equal(T, C.bits)) {
            if (witness) *witness = {t};
            return 1;
        }
    }
    if (max_rank < 2) return 2;
    // rank 2
    for (size_t i = 0; i < r1.size(); ++i) {
        std::vector<uint8_t> Ti(C.bits.size(), 0);
        add_rank1_core(Ti, C.rU, C.rV, C.rW, r1[i][0], r1[i][1], r1[i][2]);
        for (size_t j = i + 1; j < r1.size(); ++j) {
            std::vector<uint8_t> T = Ti;
            add_rank1_core(T, C.rU, C.rV, C.rW, r1[j][0], r1[j][1], r1[j][2]);
            if (core_equal(T, C.bits)) {
                if (witness) *witness = {r1[i], r1[j]};
                return 2;
            }
        }
    }
    if (max_rank < 3) return 3;
    if (nrank1 > 400) return -1;
    for (size_t i = 0; i < r1.size(); ++i) {
        std::vector<uint8_t> Ti(C.bits.size(), 0);
        add_rank1_core(Ti, C.rU, C.rV, C.rW, r1[i][0], r1[i][1], r1[i][2]);
        for (size_t j = i + 1; j < r1.size(); ++j) {
            std::vector<uint8_t> Tj = Ti;
            add_rank1_core(Tj, C.rU, C.rV, C.rW, r1[j][0], r1[j][1], r1[j][2]);
            for (size_t k = j + 1; k < r1.size(); ++k) {
                std::vector<uint8_t> T = Tj;
                add_rank1_core(T, C.rU, C.rV, C.rW, r1[k][0], r1[k][1], r1[k][2]);
                if (core_equal(T, C.bits)) {
                    if (witness) *witness = {r1[i], r1[j], r1[k]};
                    return 3;
                }
            }
        }
    }
    return max_rank + 1;
}

static std::vector<Term> lift_witness(const Core& C, const std::vector<std::array<u16, 3>>& wit) {
    std::vector<Term> out;
    for (auto t : wit) {
        Term tm{apply_basis(C.basisU, t[0]), apply_basis(C.basisV, t[1]), apply_basis(C.basisW, t[2])};
        if (tm.u && tm.v && tm.w) out.push_back(tm);
    }
    return out;
}

static std::vector<Term> replace_subset(const std::vector<Term>& terms, const int* idx, int k,
                                        const std::vector<Term>& repl) {
    std::vector<char> drop(terms.size(), 0);
    for (int i = 0; i < k; ++i) drop[idx[i]] = 1;
    std::vector<Term> out;
    for (size_t i = 0; i < terms.size(); ++i) if (!drop[i]) out.push_back(terms[i]);
    out.insert(out.end(), repl.begin(), repl.end());
    return normalize_scheme(out);
}

struct RepairStats {
    long long pairs = 0, triples = 0;
    long long pair_flat_lt2 = 0, triple_flat_le2 = 0;
    long long improved = 0;
    int best_rank = 47;
};

static void repair_23(const Scheme& S, RepairStats& st, const std::string& cert_dir, bool& found46) {
    int n = (int)S.terms.size();
    int idx[3];
    // pairs
    for (int i = 0; i < n; ++i) {
        for (int j = i + 1; j < n; ++j) {
            idx[0] = i; idx[1] = j;
            ++st.pairs;
            FlatRanks fr = flattening_ranks(S.terms, idx, 2);
            if (fr.maxr() >= 2) continue;  // tensor rank >= 2, cannot replace by 1
            ++st.pair_flat_lt2;
            Core C;
            if (!compress_subset(S.terms, idx, 2, C)) {
                std::cerr << "compress fail pair " << S.name << "\n";
                continue;
            }
            std::vector<std::array<u16, 3>> wit;
            int rk = exact_rank_bruteforce(C, 1, &wit);
            if (rk >= 0 && rk <= 1) {
                auto repl = lift_witness(C, wit);
                auto neu = replace_subset(S.terms, idx, 2, repl);
                if ((int)neu.size() < st.best_rank && brent_ok(neu)) {
                    st.best_rank = (int)neu.size();
                    ++st.improved;
                    std::cerr << "IMPROVED pair " << S.name << " rank " << neu.size() << "\n";
                    if ((int)neu.size() <= 46) {
                        found46 = true;
                        write_scheme_json(cert_dir + "/rank" + std::to_string(neu.size()) + "_pair.json",
                                          S.name + "_pair", neu);
                    }
                }
            }
        }
    }
    // triples
    for (int i = 0; i < n; ++i) {
        for (int j = i + 1; j < n; ++j) {
            for (int k = j + 1; k < n; ++k) {
                idx[0] = i; idx[1] = j; idx[2] = k;
                ++st.triples;
                FlatRanks fr = flattening_ranks(S.terms, idx, 3);
                if (fr.maxr() > 2) continue;  // cannot have tensor rank <= 2
                ++st.triple_flat_le2;
                Core C;
                if (!compress_subset(S.terms, idx, 3, C)) {
                    std::cerr << "compress fail triple " << S.name << "\n";
                    continue;
                }
                std::vector<std::array<u16, 3>> wit;
                int rk = exact_rank_bruteforce(C, 2, &wit);
                if (rk >= 0 && rk <= 2) {
                    auto repl = lift_witness(C, wit);
                    auto neu = replace_subset(S.terms, idx, 3, repl);
                    if ((int)neu.size() < (int)S.terms.size() && brent_ok(neu)) {
                        if ((int)neu.size() < st.best_rank) st.best_rank = (int)neu.size();
                        ++st.improved;
                        std::cerr << "IMPROVED triple " << S.name << " rank " << neu.size() << "\n";
                        if ((int)neu.size() <= 46) {
                            found46 = true;
                            write_scheme_json(cert_dir + "/rank" + std::to_string(neu.size()) + "_triple.json",
                                              S.name + "_triple", neu);
                        }
                    }
                }
            }
        }
    }
}

// Flip / plus walk.
static bool try_plus(std::vector<Term>& terms, int i, int j, int mode) {
    Term a = terms[i], b = terms[j];
    if (mode == 0) {
        if (a.u != b.u || a.v == b.v) return false;
        terms[i] = Term{a.u, a.v, (u16)(a.w ^ b.w)};
        terms[j] = Term{a.u, (u16)(a.v ^ b.v), b.w};
    } else if (mode == 1) {
        if (a.v != b.v || a.u == b.u) return false;
        terms[i] = Term{a.u, a.v, (u16)(a.w ^ b.w)};
        terms[j] = Term{(u16)(a.u ^ b.u), a.v, b.w};
    } else {
        if (a.w != b.w || a.u == b.u) return false;
        terms[i] = Term{a.u, (u16)(a.v ^ b.v), a.w};
        terms[j] = Term{(u16)(a.u ^ b.u), b.v, a.w};
    }
    if (!terms[i].u || !terms[i].v || !terms[i].w) return false;
    if (!terms[j].u || !terms[j].v || !terms[j].w) return false;
    return true;
}

static void flip_walk_pool(const std::vector<Scheme>& pool, int walks, int steps, unsigned seed,
                           std::vector<Scheme>& extra) {
    std::unordered_set<std::string> seen;
    for (const auto& S : pool) seen.insert(scheme_key(S.terms));
    std::mt19937 rng(seed);
    int added = 0;
    for (int w = 0; w < walks; ++w) {
        const Scheme& start = pool[w % pool.size()];
        auto cur = start.terms;
        for (int s = 0; s < steps; ++s) {
            int n = (int)cur.size();
            if (n < 2) break;
            int i = (int)(rng() % n);
            int j = (int)(rng() % n);
            if (i == j) continue;
            int mode = (int)(rng() % 3);
            auto backup_i = cur[i], backup_j = cur[j];
            if (!try_plus(cur, i, j, mode)) {
                cur[i] = backup_i;
                cur[j] = backup_j;
                continue;
            }
            cur = normalize_scheme(cur);
            if (!brent_ok(cur)) {
                cur = start.terms;  // should not happen; reset
                continue;
            }
            if ((int)cur.size() < (int)start.terms.size()) {
                std::cerr << "FLIP RANK DROP " << start.name << " -> " << cur.size() << "\n";
                write_scheme_json(std::string("certificates/flip_rank_drop.json"), start.name, cur);
                extra.push_back(Scheme{start.name + "_drop", cur});
                return;
            }
            if ((int)cur.size() != (int)start.terms.size()) {
                cur = start.terms;
                continue;
            }
            std::string key = scheme_key(cur);
            if (!seen.count(key)) {
                seen.insert(key);
                Scheme neu;
                neu.name = start.name + "_flip" + std::to_string(added);
                neu.terms = cur;
                extra.push_back(neu);
                ++added;
            }
        }
    }
}

struct Mined {
    std::string scheme;
    int k;
    std::vector<int> idx;
    FlatRanks flat;
    Core core;
};

static std::string idx_key(const std::string& name, int k, std::vector<int> idx) {
    std::sort(idx.begin(), idx.end());
    std::ostringstream os;
    os << name << "|" << k << "|";
    for (int x : idx) os << x << ",";
    return os.str();
}

static bool better_flat(const FlatRanks& a, const FlatRanks& b) {
    if (a.vol() != b.vol()) return a.vol() < b.vol();
    if (a.maxr() != b.maxr()) return a.maxr() < b.maxr();
    if (a.sum() != b.sum()) return a.sum() < b.sum();
    return a.minr() < b.minr();
}

static void consider_subset(const Scheme& S, int k, std::vector<int> idx, std::vector<Mined>& keep,
                            std::unordered_set<std::string>& seen, int keep_n, int max_flat_allowed) {
    FlatRanks fr = flattening_ranks(S.terms, idx.data(), k);
    if (fr.maxr() > max_flat_allowed) return;
    std::string key = idx_key(S.name, k, idx);
    if (seen.count(key)) return;
    // Keep if we have room or this is better than the worst kept.
    if ((int)keep.size() >= keep_n) {
        int worst = 0;
        for (int i = 1; i < (int)keep.size(); ++i) {
            if (better_flat(keep[worst].flat, keep[i].flat)) worst = i;
        }
        if (!better_flat(fr, keep[worst].flat)) return;
        seen.erase(idx_key(keep[worst].scheme, keep[worst].k, keep[worst].idx));
        keep.erase(keep.begin() + worst);
    }
    seen.insert(key);
    Mined m;
    m.scheme = S.name;
    m.k = k;
    m.idx = idx;
    m.flat = fr;
    keep.push_back(std::move(m));
}

static void mine_scheme(const Scheme& S, int k, int random_samples, int keep_n, unsigned seed,
                        std::vector<Mined>& out) {
    int n = (int)S.terms.size();
    std::unordered_set<std::string> seen;
    std::vector<Mined> keep;
    std::mt19937 rng(seed);
    std::vector<int> all(n);
    std::iota(all.begin(), all.end(), 0);

    // Random samples.
    for (int s = 0; s < random_samples; ++s) {
        std::shuffle(all.begin(), all.end(), rng);
        std::vector<int> idx(all.begin(), all.begin() + k);
        consider_subset(S, k, idx, keep, seen, keep_n, k - 1);
    }

    // Greedy grow from every start, minimizing volume then max rank.
    for (int start = 0; start < n; ++start) {
        std::vector<int> idx = {start};
        std::vector<char> used(n, 0);
        used[start] = 1;
        while ((int)idx.size() < k) {
            int best_j = -1;
            FlatRanks bestf{99, 99, 99};
            for (int j = 0; j < n; ++j) if (!used[j]) {
                idx.push_back(j);
                FlatRanks fr = flattening_ranks(S.terms, idx.data(), (int)idx.size());
                idx.pop_back();
                if (best_j < 0 || better_flat(fr, bestf) ||
                    (fr.vol() == bestf.vol() && fr.maxr() == bestf.maxr() && fr.sum() < bestf.sum())) {
                    best_j = j;
                    bestf = fr;
                }
            }
            used[best_j] = 1;
            idx.push_back(best_j);
        }
        consider_subset(S, k, idx, keep, seen, keep_n, k - 1);
    }

    // Local search: swap one index on the current kept set.
    int refinements = std::min(12, (int)keep.size());
    std::vector<Mined> seeds = keep;
    std::sort(seeds.begin(), seeds.end(), [](const Mined& a, const Mined& b) { return better_flat(a.flat, b.flat); });
    for (int r = 0; r < refinements; ++r) {
        auto idx = seeds[r].idx;
        bool improved = true;
        int guard = 0;
        while (improved && guard++ < 40) {
            improved = false;
            FlatRanks cur = flattening_ranks(S.terms, idx.data(), k);
            std::vector<char> used(n, 0);
            for (int x : idx) used[x] = 1;
            for (int p = 0; p < k && !improved; ++p) {
                int old = idx[p];
                for (int j = 0; j < n; ++j) if (!used[j]) {
                    idx[p] = j;
                    FlatRanks fr = flattening_ranks(S.terms, idx.data(), k);
                    if (better_flat(fr, cur)) {
                        used[old] = 0;
                        used[j] = 1;
                        cur = fr;
                        improved = true;
                        break;
                    }
                    idx[p] = old;
                }
            }
        }
        consider_subset(S, k, idx, keep, seen, keep_n, k - 1);
    }

    // Compress kept subsets.
    for (auto& m : keep) {
        if (!compress_subset(S.terms, m.idx.data(), k, m.core)) {
            std::cerr << "compress failed " << S.name << " k=" << k << "\n";
            continue;
        }
        out.push_back(std::move(m));
    }
}

static void write_mined_jsonl(const std::string& path, const std::vector<Mined>& mined) {
    std::ofstream out(path);
    for (const auto& m : mined) {
        out << "{\"scheme\":\"" << m.scheme << "\",\"k\":" << m.k << ",\"idx\":[";
        for (size_t i = 0; i < m.idx.size(); ++i) {
            if (i) out << ",";
            out << m.idx[i];
        }
        out << "],\"rU\":" << m.core.rU << ",\"rV\":" << m.core.rV << ",\"rW\":" << m.core.rW
            << ",\"flat\":[" << m.flat.rU << "," << m.flat.rV << "," << m.flat.rW << "]"
            << ",\"vol\":" << m.core.rU * m.core.rV * m.core.rW
            << ",\"target\":" << (m.k - 1)
            << ",\"basisU\":[";
        for (size_t i = 0; i < m.core.basisU.size(); ++i) { if (i) out << ","; out << m.core.basisU[i]; }
        out << "],\"basisV\":[";
        for (size_t i = 0; i < m.core.basisV.size(); ++i) { if (i) out << ","; out << m.core.basisV[i]; }
        out << "],\"basisW\":[";
        for (size_t i = 0; i < m.core.basisW.size(); ++i) { if (i) out << ","; out << m.core.basisW[i]; }
        out << "],\"core\":\"" << core_hex(m.core) << "\"}\n";
    }
}

static int selftest(const std::vector<Scheme>& pool) {
    if (pool.empty()) {
        std::cerr << "empty pool\n";
        return 1;
    }
    const Scheme& S = pool[0];
    if (!brent_ok(S.terms)) {
        std::cerr << "selftest Brent failed on " << S.name << "\n";
        return 1;
    }
    int idx[11];
    for (int i = 0; i < 11; ++i) idx[i] = i;
    Core C;
    if (!compress_subset(S.terms, idx, 11, C)) {
        std::cerr << "selftest compression reconstruct failed\n";
        return 1;
    }
    // Original 11 compressed terms must rebuild the core.
    std::vector<uint8_t> T(C.bits.size(), 0);
    for (int t = 0; t < 11; ++t) {
        u16 cu = coords_of(C.dualU, S.terms[t].u);
        u16 cv = coords_of(C.dualV, S.terms[t].v);
        u16 cw = coords_of(C.dualW, S.terms[t].w);
        if (!cu || !cv || !cw) {
            std::cerr << "selftest factor left the flattening span\n";
            return 1;
        }
        add_rank1_core(T, C.rU, C.rV, C.rW, cu, cv, cw);
    }
    if (T != C.bits) {
        std::cerr << "selftest compressed terms do not rebuild core\n";
        return 1;
    }
    std::cerr << "selftest ok scheme=" << S.name << " rank=" << S.terms.size()
              << " sample_core=" << C.rU << "x" << C.rV << "x" << C.rW << "\n";
    return 0;
}

int main(int argc, char** argv) {
    std::string pool_path = "seeds/pool_rank47.txt";
    std::string out_dir = ".";
    std::string mode = "all";
    int random_samples = 2500;
    int keep_n = 24;
    int walks = 80;
    int steps = 400;
    unsigned seed = 20261226;
    for (int i = 1; i < argc; ++i) {
        std::string a = argv[i];
        auto next = [&]() { return std::string(argv[++i]); };
        if (a == "--pool") pool_path = next();
        else if (a == "--out") out_dir = next();
        else if (a == "--mode") mode = next();
        else if (a == "--samples") random_samples = std::stoi(next());
        else if (a == "--keep") keep_n = std::stoi(next());
        else if (a == "--walks") walks = std::stoi(next());
        else if (a == "--steps") steps = std::stoi(next());
        else if (a == "--seed") seed = (unsigned)std::stoul(next());
    }

    auto pool = load_pool(pool_path);
    std::cerr << "loaded " << pool.size() << " schemes from " << pool_path << "\n";
    if (selftest(pool) != 0) return 1;
    if (mode == "selftest") return 0;

    std::string cert_dir = out_dir + "/certificates";
    std::string log_dir = out_dir + "/logs";
    std::string core_dir = out_dir + "/cores";

    if (mode == "all" || mode == "flip") {
        std::vector<Scheme> extra;
        flip_walk_pool(pool, walks, steps, seed, extra);
        std::cerr << "flip-walk new rank-47 schemes: " << extra.size() << "\n";
        std::ofstream txt(out_dir + "/seeds/flip_rank47.txt");
        std::ofstream js(out_dir + "/seeds/flip_rank47.jsonl");
        for (auto& S : extra) {
            txt << "SCHEME " << S.name << " " << S.terms.size() << "\n";
            for (auto t : S.terms) {
                char buf[64];
                std::snprintf(buf, sizeof(buf), "%04x %04x %04x\n", t.u, t.v, t.w);
                txt << buf;
            }
            txt << "END\n";
            js << "{\"name\":\"" << S.name << "\",\"rank\":" << S.terms.size() << ",\"terms\":[";
            for (size_t i = 0; i < S.terms.size(); ++i) {
                if (i) js << ",";
                js << "[" << S.terms[i].u << "," << S.terms[i].v << "," << S.terms[i].w << "]";
            }
            js << "]}\n";
            pool.push_back(S);
        }
        std::ofstream meta(log_dir + "/flip_walk.json");
        meta << "{\"new_schemes\":" << extra.size() << ",\"walks\":" << walks << ",\"steps\":" << steps << "}\n";
    }

    bool found46 = false;
    if (mode == "all" || mode == "repair") {
        RepairStats total;
        int best = 47;
#ifdef _OPENMP
#pragma omp parallel
#endif
        {
            RepairStats local;
#ifdef _OPENMP
#pragma omp for schedule(dynamic)
#endif
            for (int s = 0; s < (int)pool.size(); ++s) {
                bool f = false;
                repair_23(pool[s], local, cert_dir, f);
                if (f) {
#ifdef _OPENMP
#pragma omp critical
#endif
                    found46 = true;
                }
            }
#ifdef _OPENMP
#pragma omp critical
#endif
            {
                total.pairs += local.pairs;
                total.triples += local.triples;
                total.pair_flat_lt2 += local.pair_flat_lt2;
                total.triple_flat_le2 += local.triple_flat_le2;
                total.improved += local.improved;
                if (local.best_rank < best) best = local.best_rank;
            }
        }
        total.best_rank = best;
        std::ofstream out(log_dir + "/repair23.json");
        out << "{\"pairs\":" << total.pairs << ",\"triples\":" << total.triples
            << ",\"pair_flat_lt2\":" << total.pair_flat_lt2
            << ",\"triple_flat_le2\":" << total.triple_flat_le2
            << ",\"improved\":" << total.improved
            << ",\"best_rank\":" << total.best_rank
            << ",\"found46\":" << (found46 ? "true" : "false") << "}\n";
        std::cerr << "repair23 pairs=" << total.pairs << " triples=" << total.triples
                  << " pair_flat_lt2=" << total.pair_flat_lt2
                  << " triple_flat_le2=" << total.triple_flat_le2
                  << " improved=" << total.improved
                  << " best=" << total.best_rank << "\n";
    }

    if (mode == "all" || mode == "mine") {
        std::vector<Mined> mined;
        // Mine a diverse subset of the pool: all original seeds plus a sample of flips.
        std::vector<int> which;
        for (int i = 0; i < (int)pool.size(); ++i) which.push_back(i);
        // Cap mining schemes to keep runtime reasonable, but always include the first originals.
        int mine_cap = std::min((int)pool.size(), 80);
#ifdef _OPENMP
#pragma omp parallel for schedule(dynamic)
#endif
        for (int wi = 0; wi < mine_cap; ++wi) {
            int s = which[wi];
            for (int k = 11; k <= 14; ++k) {
                std::vector<Mined> local;
                mine_scheme(pool[s], k, random_samples, keep_n, seed + 17u * s + 101u * k, local);
#ifdef _OPENMP
#pragma omp critical
#endif
                {
                    mined.insert(mined.end(), local.begin(), local.end());
                }
            }
        }
        write_mined_jsonl(core_dir + "/mined_cores.jsonl", mined);
        // Benchmark summary of achieved core dimensions.
        int best_vol[16];
        int best_min[16];
        int count[16];
        int hist_min7[16];
        int hist_min6[16];
        for (int k = 0; k < 16; ++k) {
            best_vol[k] = 1 << 30;
            best_min[k] = 99;
            count[k] = 0;
            hist_min7[k] = 0;
            hist_min6[k] = 0;
        }
        for (const auto& m : mined) {
            int k = m.k;
            count[k]++;
            best_vol[k] = std::min(best_vol[k], m.core.rU * m.core.rV * m.core.rW);
            best_min[k] = std::min(best_min[k], m.flat.minr());
            if (m.flat.minr() <= 7) hist_min7[k]++;
            if (m.flat.minr() <= 6) hist_min6[k]++;
        }
        std::ofstream sum(log_dir + "/core_benchmarks.json");
        sum << "{\"mined\":" << mined.size() << ",\"by_k\":{";
        for (int k = 11; k <= 14; ++k) {
            if (k > 11) sum << ",";
            sum << "\"" << k << "\":{\"count\":" << count[k]
                << ",\"best_vol\":" << (count[k] ? best_vol[k] : -1)
                << ",\"best_min_flat\":" << (count[k] ? best_min[k] : -1)
                << ",\"min_flat_le7\":" << hist_min7[k]
                << ",\"min_flat_le6\":" << hist_min6[k] << "}";
        }
        sum << "}}\n";
        std::cerr << "mined cores: " << mined.size() << "\n";
        for (int k = 11; k <= 14; ++k) {
            std::cerr << "  k=" << k << " count=" << count[k] << " best_vol=" << best_vol[k]
                      << " best_min_flat=" << best_min[k] << " le7=" << hist_min7[k]
                      << " le6=" << hist_min6[k] << "\n";
        }
    }
    return found46 ? 0 : 0;
}
