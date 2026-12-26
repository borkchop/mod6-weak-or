// Symmetry-orbit search for rank-<=46 bilinear schemes of <4,4,4> over GF(2).
// C++20 + OpenMP. Factors are uint16_t bitmasks, row-major idx = 4*row+col.
//
// Sectors:
//   free     unconstrained flip / plus / SA / ALS
//   c3       cyclic (U,V,W) -> (V, W^T, U^T)
//   z2pj     sandwich by block-J involution
//   z2swap   sandwich by 2x2-block swap
//   z2tau    transpose symmetry (U,V,W) -> (V^T, U^T, W^T)
//   klein    Pj sandwich together with block-swap (when both preserve)
//   s3       C3 cyclic + transpose (Strassen^2 lives here)
//
// Exact schemes stay on the Brent variety under flips, plus-transitions and
// reductions. Residual SA / ALS walk off-variety at a fixed target rank.

#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <mutex>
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

static constexpr int N = 4;
static constexpr int BITS = 16;
static constexpr int SLICES = 256;
static constexpr u16 IDENT = 0x8421; // filled in main; placeholder overwritten

struct Term {
    u16 u = 0, v = 0, w = 0;
    bool operator==(const Term& o) const { return u == o.u && v == o.v && w == o.w; }
    bool operator<(const Term& o) const {
        if (u != o.u) return u < o.u;
        if (v != o.v) return v < o.v;
        return w < o.w;
    }
};

struct Scheme {
    std::vector<Term> t;
    int rank() const { return (int)t.size(); }
};

static u16 g_ident = 0;
static u16 g_target[SLICES];

static inline int pop16(u16 x) { return __builtin_popcount((unsigned)x); }
static inline int ctz16(u16 x) { return __builtin_ctz((unsigned)x); }

static u16 transpose16(u16 x) {
    u16 y = 0;
    for (int i = 0; i < 4; i++)
        for (int j = 0; j < 4; j++)
            if ((x >> (4 * i + j)) & 1) y |= (u16)(1u << (4 * j + i));
    return y;
}

static u16 matmul16(u16 A, u16 B) {
    u16 C = 0;
    for (int i = 0; i < 4; i++) {
        for (int j = 0; j < 4; j++) {
            int s = 0;
            for (int k = 0; k < 4; k++)
                s ^= ((A >> (4 * i + k)) & 1) & ((B >> (4 * k + j)) & 1);
            if (s) C |= (u16)(1u << (4 * i + j));
        }
    }
    return C;
}

static bool invert16(u16 P, u16& Inv) {
    u32 M[4];
    for (int i = 0; i < 4; i++) {
        u32 row = 0;
        for (int j = 0; j < 4; j++)
            if ((P >> (4 * i + j)) & 1) row |= 1u << j;
        row |= 1u << (4 + i);
        M[i] = row;
    }
    for (int col = 0; col < 4; col++) {
        int piv = -1;
        for (int r = col; r < 4; r++)
            if ((M[r] >> col) & 1) {
                piv = r;
                break;
            }
        if (piv < 0) return false;
        std::swap(M[col], M[piv]);
        for (int r = 0; r < 4; r++)
            if (r != col && ((M[r] >> col) & 1)) M[r] ^= M[col];
    }
    Inv = 0;
    for (int i = 0; i < 4; i++)
        for (int j = 0; j < 4; j++)
            if ((M[i] >> (4 + j)) & 1) Inv |= (u16)(1u << (4 * i + j));
    return true;
}

static Term sandwich_term(u16 P, u16 Q, u16 R, Term t) {
    u16 Qi = 0, Ri = 0;
    invert16(Q, Qi);
    invert16(R, Ri);
    Term o;
    o.u = matmul16(matmul16(P, t.u), Qi);
    o.v = matmul16(matmul16(Q, t.v), Ri);
    o.w = matmul16(matmul16(P, t.w), Ri);
    return o;
}

static Term cyc_term(Term t) { return Term{t.v, transpose16(t.w), transpose16(t.u)}; }
static Term tau_term(Term t) { return Term{transpose16(t.v), transpose16(t.u), transpose16(t.w)}; }

static void init_target() {
    g_ident = 0;
    for (int i = 0; i < 4; i++) g_ident |= (u16)(1u << (4 * i + i));
    for (int ij = 0; ij < 16; ij++) {
        int i = ij / 4, j = ij % 4;
        for (int kl = 0; kl < 16; kl++) {
            int k = kl / 4, l = kl % 4;
            u16 slice = 0;
            if (j == k) {
                // want C[i][l] = 1, i.e. bit ab = 4*i+l
                slice |= (u16)(1u << (4 * i + l));
            }
            g_target[ij * 16 + kl] = slice;
        }
    }
}

static void accumulate(const Scheme& s, u16* acc) {
    std::memset(acc, 0, SLICES * sizeof(u16));
    for (const Term& t : s.t) {
        if (!t.u || !t.v || !t.w) continue;
        u16 uu = t.u;
        while (uu) {
            int ij = ctz16(uu);
            uu = (u16)(uu & (uu - 1));
            u16 vv = t.v;
            while (vv) {
                int kl = ctz16(vv);
                vv = (u16)(vv & (vv - 1));
                acc[ij * 16 + kl] ^= t.w;
            }
        }
    }
}

static int residual_hw(const Scheme& s) {
    u16 acc[SLICES];
    accumulate(s, acc);
    int hw = 0;
    for (int i = 0; i < SLICES; i++) hw += pop16((u16)(acc[i] ^ g_target[i]));
    return hw;
}

static bool is_exact(const Scheme& s) { return residual_hw(s) == 0; }

static void canonicalize(Scheme& s) {
    std::vector<Term> live;
    live.reserve(s.t.size());
    for (Term t : s.t) {
        if (t.u && t.v && t.w) live.push_back(t);
    }
    std::sort(live.begin(), live.end());
    // cancel duplicate pairs over GF(2)
    std::vector<Term> out;
    for (size_t i = 0; i < live.size();) {
        size_t j = i + 1;
        while (j < live.size() && live[j] == live[i]) j++;
        if (((j - i) & 1) == 1) out.push_back(live[i]);
        i = j;
    }
    s.t.swap(out);
}

static bool load_txt(const std::string& path, Scheme& s) {
    std::ifstream in(path);
    if (!in) return false;
    int r = 0;
    if (!(in >> r) || r < 0 || r > 256) return false;
    s.t.clear();
    s.t.reserve(r);
    for (int i = 0; i < r; i++) {
        unsigned u, v, w;
        if (!(in >> u >> v >> w)) return false;
        s.t.push_back(Term{(u16)u, (u16)v, (u16)w});
    }
    canonicalize(s);
    return true;
}

static bool save_txt(const std::string& path, const Scheme& s) {
    std::ofstream out(path);
    if (!out) return false;
    out << s.rank() << "\n";
    for (const Term& t : s.t) out << t.u << " " << t.v << " " << t.w << "\n";
    return true;
}

static bool save_json(const std::string& path, const Scheme& s, const std::string& meta) {
    std::ofstream out(path);
    if (!out) return false;
    auto dump_mat = [&](u16 x) {
        out << "[";
        for (int i = 0; i < 4; i++) {
            if (i) out << ",";
            out << "[";
            for (int j = 0; j < 4; j++) {
                if (j) out << ",";
                out << ((x >> (4 * i + j)) & 1);
            }
            out << "]";
        }
        out << "]";
    };
    out << "{\"m\":4,\"n\":4,\"p\":4,\"field\":\"Z2\",\"rank\":" << s.rank()
        << ",\"convention\":\"standard\",\"u\":[";
    for (int k = 0; k < s.rank(); k++) {
        if (k) out << ",";
        dump_mat(s.t[k].u);
    }
    out << "],\"v\":[";
    for (int k = 0; k < s.rank(); k++) {
        if (k) out << ",";
        dump_mat(s.t[k].v);
    }
    out << "],\"w\":[";
    for (int k = 0; k < s.rank(); k++) {
        if (k) out << ",";
        dump_mat(s.t[k].w);
    }
    out << "],\"meta\":{\"source\":\"" << meta << "\"}}\n";
    return true;
}

enum class Sector { Free, C3, Z2Pj, Z2Swap, Z2Tau, Klein, S3 };

static const char* sector_name(Sector g) {
    switch (g) {
        case Sector::Free: return "free";
        case Sector::C3: return "c3";
        case Sector::Z2Pj: return "z2pj";
        case Sector::Z2Swap: return "z2swap";
        case Sector::Z2Tau: return "z2tau";
        case Sector::Klein: return "klein";
        case Sector::S3: return "s3";
    }
    return "?";
}

static u16 PJ = 0, PSWAP = 0;

static Term apply_gen(Sector g, int gen, Term t) {
    switch (g) {
        case Sector::Free: return t;
        case Sector::C3: return cyc_term(t);
        case Sector::Z2Pj: return sandwich_term(PJ, PJ, PJ, t);
        case Sector::Z2Swap: return sandwich_term(PSWAP, PSWAP, PSWAP, t);
        case Sector::Z2Tau: return tau_term(t);
        case Sector::Klein:
            if (gen == 0) return sandwich_term(PJ, PJ, PJ, t);
            return sandwich_term(PSWAP, PSWAP, PSWAP, t);
        case Sector::S3:
            if (gen == 0) return cyc_term(t);
            return tau_term(t);
    }
    return t;
}

static int group_order(Sector g) {
    switch (g) {
        case Sector::Free: return 1;
        case Sector::C3: return 3;
        case Sector::Z2Pj:
        case Sector::Z2Swap:
        case Sector::Z2Tau: return 2;
        case Sector::Klein: return 4;
        case Sector::S3: return 6;
    }
    return 1;
}

static std::vector<Term> orbit_of(Sector g, Term t) {
    std::vector<Term> orb;
    orb.push_back(t);
    if (g == Sector::Free) return orb;
    // BFS closure under generators
    for (size_t i = 0; i < orb.size(); i++) {
        int ngen = (g == Sector::Klein || g == Sector::S3) ? 2 : 1;
        int reps = (g == Sector::C3 || g == Sector::S3) ? 2 : 1; // cyc and cyc^2
        for (int gen = 0; gen < ngen; gen++) {
            Term x = orb[i];
            for (int r = 0; r < reps; r++) {
                x = apply_gen(g, gen, x);
                bool seen = false;
                for (const Term& y : orb)
                    if (y == x) {
                        seen = true;
                        break;
                    }
                if (!seen) orb.push_back(x);
                if (g != Sector::C3 && g != Sector::S3) break;
            }
        }
        if ((int)orb.size() > group_order(g)) break;
    }
    std::sort(orb.begin(), orb.end());
    orb.erase(std::unique(orb.begin(), orb.end()), orb.end());
    return orb;
}

static bool scheme_invariant(const Scheme& s, Sector g) {
    if (g == Sector::Free) return true;
    std::unordered_set<u64> S;
    auto key = [](Term t) -> u64 { return (u64)t.u | ((u64)t.v << 16) | ((u64)t.w << 32); };
    for (Term t : s.t) S.insert(key(t));
    int ngen = (g == Sector::Klein || g == Sector::S3) ? 2 : 1;
    for (Term t : s.t) {
        for (int gen = 0; gen < ngen; gen++) {
            Term x = apply_gen(g, gen, t);
            if (!S.count(key(x))) return false;
            if (g == Sector::C3 || g == Sector::S3) {
                Term y = apply_gen(g, gen, x);
                if (!S.count(key(y))) return false;
            }
        }
    }
    return true;
}

static void add_orbit(Scheme& s, Sector g, Term t) {
    auto orb = orbit_of(g, t);
    for (Term x : orb) s.t.push_back(x);
}

static void rebuild_from_reps(Scheme& s, Sector g, const std::vector<Term>& reps) {
    s.t.clear();
    std::unordered_set<u64> seen;
    auto key = [](Term t) -> u64 { return (u64)t.u | ((u64)t.v << 16) | ((u64)t.w << 32); };
    for (Term r : reps) {
        for (Term x : orbit_of(g, r)) {
            u64 k = key(x);
            if (seen.insert(k).second) s.t.push_back(x);
        }
    }
    canonicalize(s);
}

static std::vector<Term> representatives(const Scheme& s, Sector g) {
    std::unordered_set<u64> seen;
    auto key = [](Term t) -> u64 { return (u64)t.u | ((u64)t.v << 16) | ((u64)t.w << 32); };
    std::vector<Term> reps;
    for (Term t : s.t) {
        if (seen.count(key(t))) continue;
        auto orb = orbit_of(g, t);
        for (Term x : orb) seen.insert(key(x));
        reps.push_back(t);
    }
    return reps;
}

// Flip two terms that share one factor. Returns false if not a valid flip pair.
static bool flip_pair(Scheme& s, int i, int j, int mode) {
    if (i == j) return false;
    Term& a = s.t[i];
    Term& b = s.t[j];
    if (mode == 0) {
        if (a.u != b.u || a.u == 0) return false;
        u16 v2 = b.v;
        b.w ^= a.w;
        a.v ^= v2;
    } else if (mode == 1) {
        if (a.v != b.v || a.v == 0) return false;
        u16 u2 = b.u;
        b.w ^= a.w;
        a.u ^= u2;
    } else {
        if (a.w != b.w || a.w == 0) return false;
        u16 v2 = b.v;
        b.u ^= a.u;
        a.v ^= v2;
    }
    return true;
}

static bool try_random_flip(Scheme& s, std::mt19937_64& rng) {
    int r = s.rank();
    if (r < 2) return false;
    int i = (int)(rng() % r);
    int mode = (int)(rng() % 3);
    std::vector<int> cand;
    for (int j = 0; j < r; j++) {
        if (j == i) continue;
        if (mode == 0 && s.t[j].u == s.t[i].u) cand.push_back(j);
        if (mode == 1 && s.t[j].v == s.t[i].v) cand.push_back(j);
        if (mode == 2 && s.t[j].w == s.t[i].w) cand.push_back(j);
    }
    if (cand.empty()) return false;
    int j = cand[rng() % cand.size()];
    return flip_pair(s, i, j, mode);
}

// Orbit-equivariant flip: apply the same combinatorial flip to every image,
// matching partners by applying the group. Conservative implementation:
// flip representatives i,j if they share a factor, then rebuild? That would
// break exactness. Instead: apply flip to (t, t') and to (g t, g t') for all g.
static bool try_orbit_flip(Scheme& s, Sector g, std::mt19937_64& rng) {
    if (g == Sector::Free) return try_random_flip(s, rng);
    int r = s.rank();
    if (r < 2) return false;
    auto key = [](Term t) -> u64 { return (u64)t.u | ((u64)t.v << 16) | ((u64)t.w << 32); };
    std::unordered_set<u64> S;
    for (Term t : s.t) S.insert(key(t));

    int i = (int)(rng() % r);
    int mode = (int)(rng() % 3);
    std::vector<int> cand;
    for (int j = 0; j < r; j++) {
        if (j == i) continue;
        if (mode == 0 && s.t[j].u == s.t[i].u) cand.push_back(j);
        if (mode == 1 && s.t[j].v == s.t[i].v) cand.push_back(j);
        if (mode == 2 && s.t[j].w == s.t[i].w) cand.push_back(j);
    }
    if (cand.empty()) return false;
    int j = cand[rng() % cand.size()];
    Term a = s.t[i], b = s.t[j];

    // Collect unique pairs (g a, g b)
    std::vector<std::pair<Term, Term>> pairs;
    auto push_pair = [&](Term x, Term y) {
        if (key(x) > key(y)) std::swap(x, y);
        for (auto& p : pairs)
            if (p.first == x && p.second == y) return;
        pairs.push_back({x, y});
    };
    std::vector<Term> images_a = orbit_of(g, a);
    // Map a -> ga and b -> gb by the same group word is not stored; instead
    // apply generators BFS in lockstep from (a,b).
    std::vector<std::pair<Term, Term>> frontier{{a, b}};
    std::unordered_set<u64> seenp;
    auto pkey = [&](Term x, Term y) { return key(x) * 0x9e3779b97f4a7c15ULL ^ key(y); };
    for (size_t qi = 0; qi < frontier.size(); qi++) {
        auto [x, y] = frontier[qi];
        if (!seenp.insert(pkey(x, y)).second) continue;
        push_pair(x, y);
        int ngen = (g == Sector::Klein || g == Sector::S3) ? 2 : 1;
        for (int gen = 0; gen < ngen; gen++) {
            Term x2 = apply_gen(g, gen, x);
            Term y2 = apply_gen(g, gen, y);
            frontier.push_back({x2, y2});
            if (g == Sector::C3 || g == Sector::S3) {
                frontier.push_back({apply_gen(g, gen, x2), apply_gen(g, gen, y2)});
            }
        }
        if (frontier.size() > 32) break;
    }
    (void)images_a;

    // Check every image pair is present and still shares the factor.
    Scheme trial = s;
    // Work on a copy of terms; locate by value.
    auto find_term = [&](Scheme& sc, Term t) -> int {
        for (int k = 0; k < sc.rank(); k++)
            if (sc.t[k] == t) return k;
        return -1;
    };
    for (auto [x, y] : pairs) {
        int ix = find_term(trial, x);
        int iy = find_term(trial, y);
        if (ix < 0 || iy < 0 || ix == iy) return false;
        if (!flip_pair(trial, ix, iy, mode)) return false;
    }
    canonicalize(trial);
    if (!scheme_invariant(trial, g)) return false;
    if (!is_exact(trial) && is_exact(s)) return false;
    s = std::move(trial);
    return true;
}

static void plus_transition(Scheme& s, std::mt19937_64& rng) {
    if (s.rank() == 0) return;
    int i = (int)(rng() % s.rank());
    Term t = s.t[i];
    int mode = (int)(rng() % 3);
    u16 delta = (u16)(1 + rng() % 65535);
    Term a = t, b = t;
    if (mode == 0) {
        a.w ^= delta;
        b.w = delta;
        b.u = t.u;
        b.v = t.v;
        a.u = t.u;
        a.v = t.v;
    } else if (mode == 1) {
        a.v ^= delta;
        b.v = delta;
        b.w = t.w;
        a.w = t.w;
    } else {
        a.u ^= delta;
        b.u = delta;
        b.v = t.v;
        b.w = t.w;
        a.v = t.v;
        a.w = t.w;
    }
    s.t[i] = a;
    s.t.push_back(b);
}

static void plus_transition_orbit(Scheme& s, Sector g, std::mt19937_64& rng) {
    if (g == Sector::Free) {
        plus_transition(s, rng);
        return;
    }
    if (s.rank() == 0) return;
    auto reps = representatives(s, g);
    if (reps.empty()) return;
    Term t = reps[rng() % reps.size()];
    // split t = a+b in one mode, then add the whole orbit of a and of b, remove orbit of t
    Scheme trial = s;
    auto key = [](Term x) -> u64 { return (u64)x.u | ((u64)x.v << 16) | ((u64)x.w << 32); };
    std::unordered_set<u64> rem;
    for (Term x : orbit_of(g, t)) rem.insert(key(x));
    std::vector<Term> kept;
    for (Term x : trial.t)
        if (!rem.count(key(x))) kept.push_back(x);
    trial.t.swap(kept);
    int mode = (int)(rng() % 3);
    u16 delta = (u16)(1 + rng() % 65535);
    Term a = t, b = t;
    if (mode == 0) {
        a.w ^= delta;
        b.w = delta;
    } else if (mode == 1) {
        a.v ^= delta;
        b.v = delta;
    } else {
        a.u ^= delta;
        b.u = delta;
    }
    add_orbit(trial, g, a);
    add_orbit(trial, g, b);
    canonicalize(trial);
    if (scheme_invariant(trial, g) && is_exact(trial)) s = std::move(trial);
}

static bool reduce_once(Scheme& s) {
    canonicalize(s);
    int r = s.rank();
    for (int i = 0; i < r; i++) {
        for (int j = i + 1; j < r; j++) {
            Term a = s.t[i], b = s.t[j];
            int same = (a.u == b.u) + (a.v == b.v) + (a.w == b.w);
            if (same >= 2) {
                Term m = a;
                if (a.u == b.u && a.v == b.v) m.w = (u16)(a.w ^ b.w);
                else if (a.u == b.u && a.w == b.w) m.v = (u16)(a.v ^ b.v);
                else m.u = (u16)(a.u ^ b.u);
                s.t[i] = m;
                s.t.erase(s.t.begin() + j);
                canonicalize(s);
                return true;
            }
        }
    }
    return false;
}

static void reduce_all(Scheme& s) {
    while (reduce_once(s)) {
    }
}

// Solve for W given U,V: 16 independent 256 x r systems over GF(2).
static bool als_solve_w(Scheme& s) {
    int r = s.rank();
    if (r <= 0 || r > 64) return false;
    // For each output bit ab, unknown x_s = bit ab of W_s.
    std::vector<u16> W(r, 0);
    for (int ab = 0; ab < 16; ab++) {
        // matrix 256 rows, r cols; use bitset rows as u64 if r<=64
        std::vector<u64> row(256, 0), rhs(256, 0);
        for (int ij = 0; ij < 16; ij++) {
            for (int kl = 0; kl < 16; kl++) {
                int e = ij * 16 + kl;
                u64 mask = 0;
                for (int sidx = 0; sidx < r; sidx++) {
                    if (((s.t[sidx].u >> ij) & 1) && ((s.t[sidx].v >> kl) & 1))
                        mask |= 1ULL << sidx;
                }
                row[e] = mask;
                rhs[e] = (g_target[e] >> ab) & 1;
            }
        }
        // Gaussian elimination
        int rank = 0;
        std::vector<int> where(r, -1);
        for (int col = 0; col < r && rank < 256; col++) {
            int piv = -1;
            for (int i = rank; i < 256; i++)
                if ((row[i] >> col) & 1) {
                    piv = i;
                    break;
                }
            if (piv < 0) continue;
            std::swap(row[piv], row[rank]);
            std::swap(rhs[piv], rhs[rank]);
            for (int i = 0; i < 256; i++)
                if (i != rank && ((row[i] >> col) & 1)) {
                    row[i] ^= row[rank];
                    rhs[i] ^= rhs[rank];
                }
            where[col] = rank;
            rank++;
        }
        for (int i = 0; i < 256; i++)
            if (row[i] == 0 && rhs[i]) return false;
        std::vector<int> sol(r, 0);
        for (int col = 0; col < r; col++)
            if (where[col] != -1) sol[col] = (int)rhs[where[col]];
        for (int sidx = 0; sidx < r; sidx++)
            if (sol[sidx]) W[sidx] |= (u16)(1u << ab);
    }
    for (int sidx = 0; sidx < r; sidx++) s.t[sidx].w = W[sidx];
    canonicalize(s);
    return is_exact(s);
}

static u16 rand_nz(std::mt19937_64& rng) { return (u16)(1 + rng() % 65535); }

static void mutate_residual(Scheme& s, Sector g, std::mt19937_64& rng) {
    if (s.t.empty()) return;
    if (g == Sector::Free) {
        int i = (int)(rng() % s.rank());
        int which = (int)(rng() % 3);
        int kind = (int)(rng() % 5);
        u16* f = which == 0 ? &s.t[i].u : which == 1 ? &s.t[i].v : &s.t[i].w;
        if (kind == 0) *f ^= (u16)(1u << (rng() % 16));
        else if (kind == 1) *f ^= rand_nz(rng);
        else if (kind == 2) *f = rand_nz(rng);
        else if (kind == 3) {
            // copy a factor from another term
            int j = (int)(rng() % s.rank());
            *f = which == 0 ? s.t[j].u : which == 1 ? s.t[j].v : s.t[j].w;
            if (!*f) *f = rand_nz(rng);
        } else {
            s.t[i].u = rand_nz(rng);
            s.t[i].v = rand_nz(rng);
            s.t[i].w = rand_nz(rng);
        }
        return;
    }
    auto reps = representatives(s, g);
    if (reps.empty()) return;
    Term r = reps[rng() % reps.size()];
    int which = (int)(rng() % 3);
    if (which == 0) r.u ^= (u16)(1u << (rng() % 16));
    else if (which == 1) r.v ^= (u16)(1u << (rng() % 16));
    else r.w ^= (u16)(1u << (rng() % 16));
    if (!r.u) r.u = rand_nz(rng);
    if (!r.v) r.v = rand_nz(rng);
    if (!r.w) r.w = rand_nz(rng);
    reps[rng() % reps.size()] = r; // replace a random rep (may be the mutated one)
    // actually replace the mutated representative
    // find original
    // simpler: rebuild from mutated set of reps with one replaced
    // The line above may have replaced a different rep; fix:
    // (handled below)
    // Rebuild
    // We mutated r which was a copy; put it back:
    // redo cleanly
}

static void mutate_residual_fixed(Scheme& s, Sector g, std::mt19937_64& rng) {
    if (g == Sector::Free) {
        mutate_residual(s, g, rng);
        canonicalize(s);
        return;
    }
    auto reps = representatives(s, g);
    if (reps.empty()) {
        s.t.clear();
        return;
    }
    int k = (int)(rng() % reps.size());
    Term r = reps[k];
    int which = (int)(rng() % 4);
    if (which == 0) r.u ^= (u16)(1u << (rng() % 16));
    else if (which == 1) r.v ^= (u16)(1u << (rng() % 16));
    else if (which == 2) r.w ^= (u16)(1u << (rng() % 16));
    else {
        r.u = rand_nz(rng);
        r.v = rand_nz(rng);
        r.w = rand_nz(rng);
    }
    if (!r.u) r.u = 1;
    if (!r.v) r.v = 1;
    if (!r.w) r.w = 1;
    reps[k] = r;
    rebuild_from_reps(s, g, reps);
}

static void force_rank_by_orbits(Scheme& s, Sector g, int target, std::mt19937_64& rng) {
    canonicalize(s);
    if (g == Sector::Free) {
        while (s.rank() > target) {
            s.t.erase(s.t.begin() + (rng() % s.rank()));
        }
        while (s.rank() < target) {
            s.t.push_back(Term{rand_nz(rng), rand_nz(rng), rand_nz(rng)});
        }
        return;
    }
    auto reps = representatives(s, g);
    rebuild_from_reps(s, g, reps);
    int guard = 0;
    while (s.rank() > target && !reps.empty() && guard++ < 1000) {
        reps.erase(reps.begin() + (rng() % reps.size()));
        rebuild_from_reps(s, g, reps);
    }
    guard = 0;
    while (s.rank() < target && guard++ < 1000) {
        Term r{rand_nz(rng), rand_nz(rng), rand_nz(rng)};
        reps.push_back(r);
        rebuild_from_reps(s, g, reps);
        if (s.rank() > target + 6) {
            // orbit too big; try a fixed term by searching a few randoms
            reps.pop_back();
            rebuild_from_reps(s, g, reps);
            bool placed = false;
            for (int t = 0; t < 200 && !placed; t++) {
                Term f{rand_nz(rng), rand_nz(rng), rand_nz(rng)};
                if ((int)orbit_of(g, f).size() == 1) {
                    reps.push_back(f);
                    rebuild_from_reps(s, g, reps);
                    placed = true;
                }
            }
            if (!placed) break;
        }
    }
}

struct Best {
    int best_exact_rank = 999;
    int best_hw_r46 = 4096;
    int best_hw_r47 = 4096;
    int best_hw_r48 = 4096;
    Scheme best_exact;
    Scheme best_r46;
    u64 flips = 0;
    u64 sa_steps = 0;
    u64 als_ok = 0;
    u64 exact_hits = 0;
};

static std::mutex g_mu;
static Best g_best[8];
static std::atomic<bool> g_found46{false};
static std::string g_outdir;

static int sector_index(Sector g) { return (int)g; }

static void consider_exact(Sector g, const Scheme& s, const std::string& tag) {
    if (!is_exact(s)) return;
    int r = s.rank();
    std::lock_guard<std::mutex> lk(g_mu);
    Best& B = g_best[sector_index(g)];
    B.exact_hits++;
    if (r < B.best_exact_rank) {
        B.best_exact_rank = r;
        B.best_exact = s;
        std::string base = g_outdir + "/best_exact_" + sector_name(g);
        save_txt(base + ".txt", s);
        save_json(base + ".json", s, std::string("exact ") + sector_name(g) + " " + tag);
        std::cerr << "[exact] sector=" << sector_name(g) << " rank=" << r << " tag=" << tag << "\n";
        if (r <= 46) {
            g_found46 = true;
            save_txt(g_outdir + "/VERIFIED_CANDIDATE_RANK.txt", s);
            save_json(g_outdir + "/VERIFIED_CANDIDATE_RANK.json", s, "rank<=46 candidate");
        }
    }
}

static void consider_hw(Sector g, const Scheme& s, int hw) {
    int r = s.rank();
    std::lock_guard<std::mutex> lk(g_mu);
    Best& B = g_best[sector_index(g)];
    if (r == 46 && hw < B.best_hw_r46) {
        B.best_hw_r46 = hw;
        B.best_r46 = s;
        save_txt(g_outdir + "/best_hw46_" + sector_name(g) + ".txt", s);
        std::cerr << "[hw46] sector=" << sector_name(g) << " hw=" << hw << "\n";
        if (hw == 0) {
            g_found46 = true;
            save_json(g_outdir + "/VERIFIED_CANDIDATE_RANK.json", s, "SA residual 0 rank 46");
            save_txt(g_outdir + "/VERIFIED_CANDIDATE_RANK.txt", s);
        }
    }
    if (r == 47 && hw < B.best_hw_r47) B.best_hw_r47 = hw;
    if (r == 48 && hw < B.best_hw_r48) B.best_hw_r48 = hw;
}

static void exact_walk(Scheme s, Sector g, std::mt19937_64& rng, double seconds, Best& local) {
    auto t0 = std::chrono::steady_clock::now();
    reduce_all(s);
    consider_exact(g, s, "start");
    Scheme cur = s;
    int stall = 0;
    while (!g_found46.load()) {
        double elapsed = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        if (elapsed >= seconds) break;
        Scheme nxt = cur;
        int move = (int)(rng() % 10);
        if (move < 6) {
            if (g == Sector::Free) try_random_flip(nxt, rng);
            else try_orbit_flip(nxt, g, rng);
            local.flips++;
        } else if (move < 8) {
            plus_transition_orbit(nxt, g, rng);
        } else {
            // kick: several flips
            for (int k = 0; k < 8; k++) {
                if (g == Sector::Free) try_random_flip(nxt, rng);
                else try_orbit_flip(nxt, g, rng);
                local.flips++;
            }
        }
        canonicalize(nxt);
        reduce_all(nxt);
        if (is_exact(nxt) && (g == Sector::Free || scheme_invariant(nxt, g))) {
            if (nxt.rank() < cur.rank() || (rng() % 20 == 0)) cur = nxt;
            consider_exact(g, nxt, "walk");
            stall = 0;
        } else {
            stall++;
        }
        if (stall > 200) {
            cur = s;
            plus_transition_orbit(cur, g, rng);
            stall = 0;
        }
        if (cur.rank() <= 46 && is_exact(cur)) {
            consider_exact(g, cur, "walk-hit");
            return;
        }
    }
}

static void sa_rank(Scheme start, Sector g, int target, std::mt19937_64& rng, double seconds, Best& local) {
    auto t0 = std::chrono::steady_clock::now();
    Scheme cur = start;
    force_rank_by_orbits(cur, g, target, rng);
    int hw = residual_hw(cur);
    consider_hw(g, cur, hw);
    double T = 8.0;
    Scheme best = cur;
    int best_hw = hw;
    u64 step = 0;
    while (!g_found46.load()) {
        double elapsed = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        if (elapsed >= seconds) break;
        Scheme nxt = cur;
        int kind = (int)(rng() % 10);
        if (kind < 7) mutate_residual_fixed(nxt, g, rng);
        else if (kind < 9) {
            // ALS: keep U,V mutate already done; solve W if free
            if (g == Sector::Free) {
                mutate_residual_fixed(nxt, g, rng);
                if (als_solve_w(nxt)) local.als_ok++;
            } else {
                mutate_residual_fixed(nxt, g, rng);
            }
        } else {
            force_rank_by_orbits(nxt, g, target, rng);
            mutate_residual_fixed(nxt, g, rng);
        }
        if (nxt.rank() != target) force_rank_by_orbits(nxt, g, target, rng);
        int nhw = residual_hw(nxt);
        local.sa_steps++;
        step++;
        int d = nhw - hw;
        bool acc = d <= 0 || std::generate_canonical<double, 10>(rng) < std::exp(-d / std::max(T, 1e-6));
        if (acc) {
            cur = std::move(nxt);
            hw = nhw;
        }
        if (hw < best_hw) {
            best_hw = hw;
            best = cur;
            consider_hw(g, best, best_hw);
        }
        if (hw == 0) {
            canonicalize(cur);
            if (is_exact(cur)) consider_exact(g, cur, "sa");
            return;
        }
        if ((step & 2047) == 0) T *= 0.97;
        if (T < 0.05) T = 4.0 + (rng() % 100) / 50.0; // reheat
        if ((step & 4095) == 0 && g == Sector::Free) {
            Scheme tmp = cur;
            if (als_solve_w(tmp)) {
                local.als_ok++;
                cur = tmp;
                hw = 0;
                consider_exact(g, cur, "als");
                return;
            }
        }
    }
    consider_hw(g, best, best_hw);
}

static std::vector<std::string> list_seeds(const std::string& root) {
    std::vector<std::string> out;
    namespace fs = std::filesystem;
    std::error_code ec;
    if (fs::exists(root, ec)) {
        for (auto it = fs::recursive_directory_iterator(root, ec);
             it != fs::recursive_directory_iterator(); it.increment(ec)) {
            if (ec) break;
            if (!it->is_regular_file()) continue;
            auto p = it->path();
            if (p.extension() != ".txt") continue;
            auto name = p.filename().string();
            if (name.find("index") != std::string::npos) continue;
            out.push_back(p.string());
        }
    }
    std::sort(out.begin(), out.end());
    out.erase(std::unique(out.begin(), out.end()), out.end());
    return out;
}

// Drop terms from an exact scheme down to `target`, then hill-climb residual.
static void drop_repair(Scheme start, Sector g, int target, std::mt19937_64& rng,
                        double seconds, Best& local) {
    if (!is_exact(start)) return;
    Scheme cur = start;
    if (g != Sector::Free && !scheme_invariant(cur, g)) return;
    force_rank_by_orbits(cur, g, target, rng);
    int hw = residual_hw(cur);
    consider_hw(g, cur, hw);
    auto t0 = std::chrono::steady_clock::now();
    Scheme best = cur;
    int best_hw = hw;
    u64 step = 0;
    double T = 3.0;
    while (!g_found46.load()) {
        double elapsed = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        if (elapsed >= seconds) break;
        Scheme nxt = cur;
        if (g == Sector::Free && (rng() % 7 == 0)) {
            Scheme als = nxt;
            mutate_residual_fixed(als, g, rng);
            if (als_solve_w(als) && als.rank() <= target) {
                local.als_ok++;
                consider_exact(g, als, "drop-als");
                if (als.rank() <= 46) return;
            }
        }
        mutate_residual_fixed(nxt, g, rng);
        if (nxt.rank() != target) force_rank_by_orbits(nxt, g, target, rng);
        int nhw = residual_hw(nxt);
        local.sa_steps++;
        step++;
        int d = nhw - hw;
        bool acc = d <= 0 || std::generate_canonical<double, 10>(rng) < std::exp(-d / std::max(T, 1e-6));
        if (acc) {
            cur = std::move(nxt);
            hw = nhw;
        }
        if (hw < best_hw) {
            best_hw = hw;
            best = cur;
            consider_hw(g, best, best_hw);
        }
        if (hw == 0) {
            canonicalize(cur);
            consider_exact(g, cur, "drop-repair");
            return;
        }
        if ((step & 1023) == 0) T *= 0.98;
        if (T < 0.08) T = 2.5;
    }
    consider_hw(g, best, best_hw);
}

static void write_checkpoint(const std::string& path, double elapsed) {
    std::ofstream out(path);
    out << "elapsed_sec " << elapsed << "\n";
    out << "found46 " << (g_found46.load() ? 1 : 0) << "\n";
    for (int i = 0; i < 7; i++) {
        Sector g = (Sector)i;
        const Best& B = g_best[i];
        out << sector_name(g) << " best_exact=" << B.best_exact_rank
            << " hw46=" << B.best_hw_r46 << " hw47=" << B.best_hw_r47
            << " hw48=" << B.best_hw_r48 << " flips=" << B.flips
            << " sa=" << B.sa_steps << " als=" << B.als_ok
            << " exact_hits=" << B.exact_hits << "\n";
    }
}

int main(int argc, char** argv) {
    init_target();
    PJ = 0;
    // [[0,1,0,0],[1,0,0,0],[0,0,0,1],[0,0,1,0]]
    PJ = (u16)((1u << 1) | (1u << 4) | (1u << (4 * 2 + 3)) | (1u << (4 * 3 + 2)));
    PSWAP = (u16)((1u << 2) | (1u << (4 + 3)) | (1u << (4 * 2 + 0)) | (1u << (4 * 3 + 1)));

    std::string seed_dir = "seeds";
    std::string out_dir = "checkpoints";
    double seconds = 1200.0;
    int threads = 0;
    u64 base_seed = 1;
    for (int i = 1; i < argc; i++) {
        std::string a = argv[i];
        if (a == "--seeds" && i + 1 < argc) seed_dir = argv[++i];
        else if (a == "--out" && i + 1 < argc) out_dir = argv[++i];
        else if (a == "--seconds" && i + 1 < argc) seconds = std::atof(argv[++i]);
        else if (a == "--threads" && i + 1 < argc) threads = std::atoi(argv[++i]);
        else if (a == "--seed" && i + 1 < argc) base_seed = std::strtoull(argv[++i], nullptr, 10);
        else if (a == "--selftest") {
            Scheme s;
            if (!load_txt(seed_dir + "/constructed/strassen2_r49.txt", s)) {
                std::cerr << "selftest: cannot load strassen2\n";
                return 1;
            }
            int hw = residual_hw(s);
            std::cout << "strassen2 rank=" << s.rank() << " hw=" << hw
                      << " c3=" << scheme_invariant(s, Sector::C3)
                      << " tau=" << scheme_invariant(s, Sector::Z2Tau)
                      << " s3=" << scheme_invariant(s, Sector::S3) << "\n";
            Scheme n;
            if (load_txt(seed_dir + "/constructed/naive_r64.txt", n)) {
                std::cout << "naive rank=" << n.rank() << " hw=" << residual_hw(n) << "\n";
            }
            Scheme at;
            if (!load_txt(seed_dir + "/known/alphatensor_r47.txt", at))
                load_txt(seed_dir + "/chen/known/alphatensor_r47.txt", at);
            if (at.rank() > 0) {
                std::cout << "alphatensor rank=" << at.rank() << " hw=" << residual_hw(at)
                          << " tau=" << scheme_invariant(at, Sector::Z2Tau) << "\n";
            }
            return hw == 0 ? 0 : 2;
        }
    }
    g_outdir = out_dir;
#ifdef _OPENMP
    if (threads <= 0) threads = omp_get_max_threads();
    omp_set_num_threads(threads);
#else
    threads = 1;
#endif
    std::cerr << "orbit_search threads=" << threads << " seconds=" << seconds
              << " seeds=" << seed_dir << " out=" << out_dir << "\n";

    auto seeds = list_seeds(seed_dir);
    std::vector<Scheme> loaded;
    std::vector<std::string> loaded_names;
    for (const auto& p : seeds) {
        Scheme s;
        if (load_txt(p, s) && s.rank() > 0) {
            loaded.push_back(s);
            loaded_names.push_back(p);
        }
    }
    std::cerr << "loaded " << loaded.size() << " seed schemes\n";
    if (loaded.empty()) {
        std::cerr << "no seeds\n";
        return 1;
    }
    std::vector<int> order(loaded.size());
    std::iota(order.begin(), order.end(), 0);
    std::stable_sort(order.begin(), order.end(), [&](int a, int b) {
        return loaded[a].rank() < loaded[b].rank();
    });
    {
        std::vector<Scheme> sorted;
        std::vector<std::string> sorted_names;
        sorted.reserve(loaded.size());
        for (int i : order) {
            sorted.push_back(std::move(loaded[i]));
            sorted_names.push_back(loaded_names[i]);
        }
        loaded.swap(sorted);
        loaded_names.swap(sorted_names);
    }
    std::cerr << "lowest seed rank " << loaded.front().rank()
              << " highest " << loaded.back().rank() << "\n";

    for (int i = 0; i < 7; i++) {
        g_best[i] = Best{};
    }

    auto t0 = std::chrono::steady_clock::now();
    std::atomic<int> jobs{0};

#ifdef _OPENMP
#pragma omp parallel
#endif
    {
#ifdef _OPENMP
        int tid = omp_get_thread_num();
#else
        int tid = 0;
#endif
        std::mt19937_64 rng(base_seed + 0x9e3779b97f4a7c15ULL * (u64)(tid + 1));
        Best local{};
        Sector sectors[] = {Sector::Free, Sector::C3, Sector::Z2Pj, Sector::Z2Swap,
                            Sector::Z2Tau, Sector::Klein, Sector::S3};
        while (!g_found46.load()) {
            double elapsed = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
            if (elapsed >= seconds) break;
            int job = jobs.fetch_add(1);
            Sector g = sectors[job % 7];
            // Prefer a seed compatible with the sector; fall back to any seed.
            const Scheme* seedp = &loaded[job % loaded.size()];
            int nload = (int)loaded.size();
            int nprobe = std::min(nload, 80);
            for (int probe = 0; probe < nprobe; probe++) {
                const Scheme& cand = loaded[(job + probe) % nload];
                if (is_exact(cand) && scheme_invariant(cand, g) && cand.rank() <= 55) {
                    seedp = &cand;
                    break;
                }
            }
            const Scheme& seed = *seedp;
            double slice = std::min(10.0, seconds - elapsed);
            if (slice < 0.2) break;

            bool inv = scheme_invariant(seed, g);
            if (inv && is_exact(seed)) {
                Scheme s = seed;
                exact_walk(s, g, rng, slice * 0.35, local);
                int targets[3] = {46, 47, 48};
                drop_repair(seed, g, targets[job % 3], rng, slice * 0.40, local);
            } else if (is_exact(seed) && g == Sector::Free) {
                Scheme s = seed;
                exact_walk(s, Sector::Free, rng, slice * 0.35, local);
                drop_repair(seed, Sector::Free, 46, rng, slice * 0.40, local);
            }
            // residual SA at 46/47/48
            int targets[3] = {46, 47, 48};
            int tgt = targets[job % 3];
            Scheme st = seed;
            sa_rank(st, g, tgt, rng, slice * 0.25, local);

            if (tid == 0) {
                double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
                // merge local stats occasionally
                {
                    std::lock_guard<std::mutex> lk(g_mu);
                    for (int i = 0; i < 7; i++) {
                        g_best[i].flips += 0; // per-sector stats updated in consider_*
                    }
                    g_best[sector_index(g)].flips += local.flips;
                    g_best[sector_index(g)].sa_steps += local.sa_steps;
                    g_best[sector_index(g)].als_ok += local.als_ok;
                    local.flips = local.sa_steps = local.als_ok = 0;
                }
                write_checkpoint(out_dir + "/checkpoint.txt", el);
            } else {
                std::lock_guard<std::mutex> lk(g_mu);
                g_best[sector_index(g)].flips += local.flips;
                g_best[sector_index(g)].sa_steps += local.sa_steps;
                g_best[sector_index(g)].als_ok += local.als_ok;
                local.flips = local.sa_steps = local.als_ok = 0;
            }
        }
    }

    double elapsed = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    write_checkpoint(out_dir + "/final_checkpoint.txt", elapsed);
    std::cout << "done elapsed=" << elapsed << " found46=" << g_found46.load() << "\n";
    for (int i = 0; i < 7; i++) {
        Sector g = (Sector)i;
        const Best& B = g_best[i];
        std::cout << sector_name(g) << " best_exact=" << B.best_exact_rank
                  << " hw46=" << B.best_hw_r46 << " hw47=" << B.best_hw_r47
                  << " hw48=" << B.best_hw_r48 << " flips=" << B.flips
                  << " sa=" << B.sa_steps << " als=" << B.als_ok << "\n";
    }
    return g_found46.load() ? 0 : 0;
}
