// Bit-packed flip-graph + plus-transition siege for <4,4,4> over GF(2).
// C++20 / AVX2 / OpenMP. Exact arithmetic only.
//
// Each 4x4 F_2 matrix is a uint16_t (bit 4*row+col). A term is (u,v,w).
// Standard Brent convention:
//   sum_s U[i][j] V[k][l] W[a][b] = [j==k][i==a][l==b]
//
// Build:
//   g++ -O3 -march=native -mavx2 -fopenmp -std=c++20 -o flip_plus_siege flip_plus_siege.cpp

#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <immintrin.h>
#include <iostream>
#include <mutex>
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

static constexpr int MAXR = 64;
static constexpr int TARGET_RANK = 46;

struct Term {
    u16 u, v, w;
};

struct Scheme {
    int r = 0;
    Term t[MAXR];
};

struct Rng {
    u64 s[4];
    explicit Rng(u64 seed) {
        // splitmix64 init
        for (int i = 0; i < 4; i++) {
            seed += 0x9e3779b97f4a7c15ULL;
            u64 z = seed;
            z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
            z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
            s[i] = z ^ (z >> 31);
        }
    }
    static inline u64 rotl(u64 x, int k) { return (x << k) | (x >> (64 - k)); }
    u64 next() {
        const u64 result = rotl(s[1] * 5, 7) * 9;
        const u64 t = s[1] << 17;
        s[2] ^= s[0];
        s[3] ^= s[1];
        s[1] ^= s[2];
        s[0] ^= s[3];
        s[2] ^= t;
        s[3] = rotl(s[3], 45);
        return result;
    }
    u32 u32n() { return (u32)next(); }
    int bounded(int n) { return n <= 0 ? 0 : (int)(u32n() % (u32)n); }
    u16 nonzero16() {
        u16 x;
        do {
            x = (u16)(u32n() & 0xFFFFu);
        } while (x == 0);
        return x;
    }
};

static inline int popcnt16(u16 x) { return __builtin_popcount((unsigned)x); }

static inline u16 transpose16(u16 x) {
    u16 y = 0;
    for (int i = 0; i < 4; i++)
        for (int j = 0; j < 4; j++)
            if ((x >> (4 * i + j)) & 1) y |= (u16)(1u << (4 * j + i));
    return y;
}

static int gf2_rank16(u16 x) {
    int rows[4] = {x & 0xF, (x >> 4) & 0xF, (x >> 8) & 0xF, (x >> 12) & 0xF};
    int rank = 0;
    for (int col = 0; col < 4; col++) {
        int piv = -1;
        for (int r = rank; r < 4; r++)
            if ((rows[r] >> col) & 1) {
                piv = r;
                break;
            }
        if (piv < 0) continue;
        std::swap(rows[rank], rows[piv]);
        for (int r = 0; r < 4; r++)
            if (r != rank && ((rows[r] >> col) & 1)) rows[r] ^= rows[rank];
        rank++;
    }
    return rank;
}

// Multiply two 4x4 GF(2) matrices stored as uint16 row-major bits.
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

static bool invert16(u16 A, u16 &inv) {
    // Gauss-Jordan on 4x8
    int m[4][8];
    for (int i = 0; i < 4; i++) {
        for (int j = 0; j < 4; j++) m[i][j] = (A >> (4 * i + j)) & 1;
        for (int j = 0; j < 4; j++) m[i][4 + j] = (i == j);
    }
    for (int col = 0; col < 4; col++) {
        int piv = -1;
        for (int r = col; r < 4; r++)
            if (m[r][col]) {
                piv = r;
                break;
            }
        if (piv < 0) return false;
        if (piv != col)
            for (int j = 0; j < 8; j++) std::swap(m[col][j], m[piv][j]);
        for (int r = 0; r < 4; r++)
            if (r != col && m[r][col])
                for (int j = 0; j < 8; j++) m[r][j] ^= m[col][j];
    }
    inv = 0;
    for (int i = 0; i < 4; i++)
        for (int j = 0; j < 4; j++)
            if (m[i][4 + j]) inv |= (u16)(1u << (4 * i + j));
    return true;
}

static u16 random_gl4(Rng &rng) {
    u16 A, inv;
    do {
        A = (u16)(rng.u32n() & 0xFFFFu);
    } while (!invert16(A, inv));
    return A;
}

static void compact_zeros(Scheme &s) {
    int w = 0;
    for (int i = 0; i < s.r; i++) {
        if (s.t[i].u && s.t[i].v && s.t[i].w) s.t[w++] = s.t[i];
    }
    s.r = w;
}

// Rank-decompose a 16x16 GF(2) matrix given as 16 row masks (row = v-bit, cols = w-bits).
// Writes up to 16 (v,w) pairs. Returns rank.
static int decompose16(u16 rows[16], u16 out_v[16], u16 out_w[16]) {
    int rank = 0;
    u16 basis_row[16];
    u16 basis_w[16];
    int pivot_of[16];
    for (int i = 0; i < 16; i++) pivot_of[i] = -1;
    for (int col = 0; col < 16; col++) {
        int piv = -1;
        for (int r = 0; r < 16; r++) {
            if (pivot_of[r] >= 0) continue;
            if ((rows[r] >> col) & 1) {
                piv = r;
                break;
            }
        }
        if (piv < 0) continue;
        pivot_of[piv] = col;
        basis_row[rank] = rows[piv];
        // We'll reconstruct later from original rows via Gaussian; store pivot col.
        basis_w[rank] = (u16)(1u << col); // placeholder
        // eliminate this col from other rows
        for (int r = 0; r < 16; r++) {
            if (r != piv && ((rows[r] >> col) & 1)) rows[r] ^= rows[piv];
        }
        rank++;
        if (rank == 16) break;
    }
    // Recompute a rank factorization from the reduced rows is messy because we
    // mutated `rows`. Use a second pass on a copy instead. This function is
    // rewritten below as decompose16_copy.
    (void)basis_row;
    (void)basis_w;
    (void)out_v;
    (void)out_w;
    return rank;
}

static int decompose16_factor(const u16 in_rows[16], u16 out_v[16], u16 out_w[16]) {
    u16 rows[16];
    u16 orig[16];
    for (int i = 0; i < 16; i++) {
        rows[i] = in_rows[i];
        orig[i] = in_rows[i];
    }
    int pivot_col_for_row[16];
    for (int i = 0; i < 16; i++) pivot_col_for_row[i] = -1;
    for (int col = 0; col < 16; col++) {
        int piv = -1;
        for (int r = 0; r < 16; r++) {
            if (pivot_col_for_row[r] >= 0) continue;
            if ((rows[r] >> col) & 1) {
                piv = r;
                break;
            }
        }
        if (piv < 0) continue;
        pivot_col_for_row[piv] = col;
        for (int r = 0; r < 16; r++) {
            if (r != piv && ((rows[r] >> col) & 1)) rows[r] ^= rows[piv];
        }
    }
    // Factorization: M = sum_p e_{pivot_row} wait.
    // After elimination, the pivot rows of the ORIGINAL matrix form a basis of
    // the row space. Each original row is a linear combination of those pivot
    // rows. Standard rank-1 decomposition:
    //   M = sum_{k=1}^rank  colvec_k * rowvec_k
    // Use: for each pivot (row p, col c), take
    //   w_k = original row p with non-pivot columns cleared? That's RREF of rows.
    // Simpler exact method: greedy — while matrix nonzero, pick a 1 at (i,j),
    // take v = e_i-support of column j? Column-row:
    // If M[i][j]=1, set v corresponding to bits of column j? Let's do:
    // While M != 0:
    //   find first 1 at (r,c)
    //   w = row r  (the full current row)
    //   v bits: all rows that have a 1 in column c? NO that's not rank-1 unless...
    // Correct greedy over GF(2):
    //   pick r with nonzero row, let w = row r, let v have bit r set and also
    //   bit s for every other row s that equals row r? That only works if we
    //   first make rows unique... 
    // Use the identity: M = sum_{pivot k}  (column of original? )
    // Practical exact algorithm used here:
    //   Convert to list of (v_bit, w_mask) by reading original rows:
    //   M's row i is orig[i], which is a 16-bit w-mask for v = 1<<i.
    //   Gaussian-eliminate the 16 vectors orig[i] in (GF(2))^16, tracking
    //   which original unit v-bits combine.
    u16 vec[16];
    u16 comb[16]; // combination of original row indices (as 16-bit v masks)
    for (int i = 0; i < 16; i++) {
        vec[i] = orig[i];
        comb[i] = (u16)(1u << i);
    }
    int rnk = 0;
    u16 bas_w[16], bas_v[16];
    for (int col = 0; col < 16; col++) {
        int piv = -1;
        for (int i = rnk; i < 16; i++)
            if ((vec[i] >> col) & 1) {
                piv = i;
                break;
            }
        if (piv < 0) continue;
        std::swap(vec[rnk], vec[piv]);
        std::swap(comb[rnk], comb[piv]);
        for (int i = 0; i < 16; i++)
            if (i != rnk && ((vec[i] >> col) & 1)) {
                vec[i] ^= vec[rnk];
                comb[i] ^= comb[rnk];
            }
        rnk++;
    }
    // Now first `rnk` rows of vec are a basis of the row space, comb tells
    // which original rows XOR to that basis vector. But we need a factorization
    // of the ORIGINAL matrix, not of the RREF. Use:
    // original row i = sum of some basis vectors.
    // Reconstruct coefficients by reducing orig[i] against the RREF basis.
    u16 coeff_row_v[16]; // for each basis k, the v-mask of original rows using it
    for (int k = 0; k < rnk; k++) coeff_row_v[k] = 0;
    for (int i = 0; i < 16; i++) {
        u16 row = orig[i];
        for (int k = 0; k < rnk; k++) {
            // find pivot column of basis k
            int pcol = -1;
            // pivot col is the first set bit of the reduced vec after full elim?
            // After full elimination, vec[k] is in RREF-like form but pivot cols
            // are the ones we selected in order; later columns may still be set.
            // Use: during reconstruction, subtract basis k if row has the pivot
            // bit of vec[k]. Pivot bit of vec[k] is the unique column that was
            // chosen when this basis vector was created — the lowest? Not unique
            // after later eliminations. Safer: Gaussian solve using original
            // elimination log. Alternative exact method below.
            (void)pcol;
        }
        (void)row;
        (void)i;
    }

    // Exact, simple O(rank * 16^2) factorization:
    // Copy orig into work. For k = 0..rank-1:
    //   find any 1 at (i,j)
    //   w = work row i
    //   v = 0; for each row s: if work[s] == w, set bit s and clear row s;
    //          else if work[s] == 0, skip; else if work[s] has... THIS FAILS
    //          unless we take v bits where row s has bit j set AND then
    //          subtract w from those rows: that is exactly
    //          v = sum_{s: work[s][j]==1} e_s,  w = work row? NO.
    // Standard: if M[i][j]=1,
    //   let w = row i, v = column j. Then M' = M + v w^T may increase other
    //   entries; over GF(2) M := M + v⊗w zeros column j and row i only if
    //   every 1 in column j sits on a row equal to row i. Not true in general.
    //
    // Correct: 
    //   w := row i
    //   v := column j   (bit s set iff M[s][j]=1)
    //   M := M + v ⊗ w
    // This zeros position (i,j) but is NOT guaranteed to reduce rank by 1
    // unless we choose a pivot properly.
    //
    // Pivot version:
    //   find i,j with M[i][j]=1
    //   w = row i
    //   v = column j
    //   M := M + v ⊗ w     // this XORs row i into every row that had a 1 in col j
    // After this, column j is zero AND row i is... row i becomes row i + row i = 0
    // because v has bit i set. Other rows s with M[s][j]=1 become row_s + row_i.
    // Rank drops by 1. Yes! This is the standard GF(2) rank-1 peel.
    u16 work[16];
    for (int i = 0; i < 16; i++) work[i] = orig[i];
    int outr = 0;
    while (outr < 16) {
        int pi = -1, pj = -1;
        for (int i = 0; i < 16 && pi < 0; i++)
            if (work[i]) {
                pi = i;
                pj = __builtin_ctz((unsigned)work[i]);
            }
        if (pi < 0) break;
        u16 wmask = work[pi];
        u16 vmask = 0;
        for (int s = 0; s < 16; s++)
            if ((work[s] >> pj) & 1) vmask |= (u16)(1u << s);
        out_v[outr] = vmask;
        out_w[outr] = wmask;
        for (int s = 0; s < 16; s++)
            if ((vmask >> s) & 1) work[s] ^= wmask;
        outr++;
    }
    (void)decompose16;
    (void)coeff_row_v;
    (void)bas_w;
    (void)bas_v;
    return outr;
}

static int reduce_scheme(Scheme &s) {
    compact_zeros(s);
    int removed_total = 0;
    bool changed = true;
    int guard = 0;
    while (changed && guard++ < 64) {
        changed = false;
        compact_zeros(s);
        for (int axis = 0; axis < 3; axis++) {
            // group by the shared factor on `axis`
            // n is small; O(r^2) grouping is fine
            bool used[MAXR];
            std::memset(used, 0, sizeof(used));
            for (int i = 0; i < s.r; i++) {
                if (used[i]) continue;
                u16 key = axis == 0 ? s.t[i].u : axis == 1 ? s.t[i].v : s.t[i].w;
                int idx[MAXR];
                int n = 0;
                for (int j = i; j < s.r; j++) {
                    u16 kj = axis == 0 ? s.t[j].u : axis == 1 ? s.t[j].v : s.t[j].w;
                    if (!used[j] && kj == key) {
                        idx[n++] = j;
                        used[j] = true;
                    }
                }
                if (n <= 1) continue;
                u16 rows[16];
                for (int k = 0; k < 16; k++) rows[k] = 0;
                for (int a = 0; a < n; a++) {
                    const Term &tm = s.t[idx[a]];
                    u16 x, y;
                    if (axis == 0) {
                        x = tm.v;
                        y = tm.w;
                    } else if (axis == 1) {
                        x = tm.u;
                        y = tm.w;
                    } else {
                        x = tm.u;
                        y = tm.v;
                    }
                    // accumulate outer product x ⊗ y into 16 rows
                    u16 xx = x;
                    while (xx) {
                        int b = __builtin_ctz((unsigned)xx);
                        rows[b] ^= y;
                        xx = (u16)(xx & (xx - 1));
                    }
                }
                u16 fv[16], fw[16];
                int nr = decompose16_factor(rows, fv, fw);
                if (nr < n) {
                    // rewrite: keep first idx[0], fill nr terms, mark rest empty
                    for (int a = 0; a < n; a++) {
                        s.t[idx[a]].u = s.t[idx[a]].v = s.t[idx[a]].w = 0;
                    }
                    for (int a = 0; a < nr; a++) {
                        Term nt{};
                        if (axis == 0) {
                            nt.u = key;
                            nt.v = fv[a];
                            nt.w = fw[a];
                        } else if (axis == 1) {
                            nt.v = key;
                            nt.u = fv[a];
                            nt.w = fw[a];
                        } else {
                            nt.w = key;
                            nt.u = fv[a];
                            nt.v = fw[a];
                        }
                        if (a == 0)
                            s.t[idx[0]] = nt;
                        else {
                            // find a zeroed slot among idx, else append
                            bool placed = false;
                            for (int b = 1; b < n; b++) {
                                if (s.t[idx[b]].u == 0) {
                                    s.t[idx[b]] = nt;
                                    placed = true;
                                    break;
                                }
                            }
                            if (!placed && s.r < MAXR) s.t[s.r++] = nt;
                        }
                    }
                    removed_total += (n - nr);
                    changed = true;
                    compact_zeros(s);
                }
            }
        }
    }
    compact_zeros(s);
    return removed_total;
}

static int shared_factor_pairs(const Scheme &s) {
    int c = 0;
    for (int i = 0; i < s.r; i++)
        for (int j = i + 1; j < s.r; j++)
            if (s.t[i].u == s.t[j].u || s.t[i].v == s.t[j].v || s.t[i].w == s.t[j].w) c++;
    return c;
}

static int flip_edge_count(const Scheme &s) { return shared_factor_pairs(s); }

static int near_reduction_score(const Scheme &s) {
    // Pairs that share one factor and have small Hamming distance on another.
    int score = 0;
    for (int i = 0; i < s.r; i++) {
        for (int j = i + 1; j < s.r; j++) {
            int share = (s.t[i].u == s.t[j].u) + (s.t[i].v == s.t[j].v) + (s.t[i].w == s.t[j].w);
            if (share == 0) continue;
            if (share >= 2) {
                score += 32;
                continue;
            }
            int d = 16;
            if (s.t[i].u == s.t[j].u) {
                d = std::min(popcnt16(s.t[i].v ^ s.t[j].v), popcnt16(s.t[i].w ^ s.t[j].w));
            } else if (s.t[i].v == s.t[j].v) {
                d = std::min(popcnt16(s.t[i].u ^ s.t[j].u), popcnt16(s.t[i].w ^ s.t[j].w));
            } else {
                d = std::min(popcnt16(s.t[i].u ^ s.t[j].u), popcnt16(s.t[i].v ^ s.t[j].v));
            }
            score += (16 - d);
        }
    }
    return score;
}

static int density_score(const Scheme &s) {
    return 64 * flip_edge_count(s) + near_reduction_score(s);
}

// Brent check: 4096 bits packed into 64 x u64.
static bool verify_brent(const Scheme &s) {
    alignas(32) u64 acc[64];
    std::memset(acc, 0, sizeof(acc));
    for (int t = 0; t < s.r; t++) {
        u16 u = s.t[t].u, v = s.t[t].v, w = s.t[t].w;
        if (!u || !v || !w) continue;
        u16 uu = u;
        while (uu) {
            int iu = __builtin_ctz((unsigned)uu);
            uu = (u16)(uu & (uu - 1));
            u16 vv = v;
            while (vv) {
                int iv = __builtin_ctz((unsigned)vv);
                vv = (u16)(vv & (vv - 1));
                int base = (iu << 8) | (iv << 4); // 12 bits, then 4 bits of w
                // acc bit index = base + bit of w; acc is 4096 bits = 64 u64
                u16 ww = w;
                while (ww) {
                    int iw = __builtin_ctz((unsigned)ww);
                    ww = (u16)(ww & (ww - 1));
                    int bit = base | iw;
                    acc[bit >> 6] ^= (1ULL << (bit & 63));
                }
            }
        }
    }
    // target: for each i,j,k,l,a,b: 1 iff j==k && i==a && l==b
    // index = ((((i*4+j)*4+k)*4+l)*4+a)*4+b = iu<<8 | iv<<4 | iw, with
    // iu = i*4+j, iv = k*4+l, iw = a*4+b
    for (int i = 0; i < 4; i++)
        for (int j = 0; j < 4; j++)
            for (int k = 0; k < 4; k++)
                for (int l = 0; l < 4; l++)
                    for (int a = 0; a < 4; a++)
                        for (int b = 0; b < 4; b++) {
                            int iu = i * 4 + j, iv = k * 4 + l, iw = a * 4 + b;
                            int bit = (iu << 8) | (iv << 4) | iw;
                            int want = (j == k && i == a && l == b) ? 1 : 0;
                            int got = (int)((acc[bit >> 6] >> (bit & 63)) & 1ULL);
                            if (got != want) return false;
                        }
    return true;
}

static bool apply_flip(Scheme &s, Rng &rng) {
    // collect candidate pairs
    int p_i[MAXR * MAXR / 2], p_j[MAXR * MAXR / 2], p_ax[MAXR * MAXR / 2];
    int np = 0;
    for (int i = 0; i < s.r; i++) {
        for (int j = i + 1; j < s.r; j++) {
            if (s.t[i].u == s.t[j].u && s.t[i].u) {
                p_i[np] = i;
                p_j[np] = j;
                p_ax[np] = 0;
                np++;
            }
            if (s.t[i].v == s.t[j].v && s.t[i].v) {
                p_i[np] = i;
                p_j[np] = j;
                p_ax[np] = 1;
                np++;
            }
            if (s.t[i].w == s.t[j].w && s.t[i].w) {
                p_i[np] = i;
                p_j[np] = j;
                p_ax[np] = 2;
                np++;
            }
        }
    }
    if (np == 0) return false;
    int k = rng.bounded(np);
    int i = p_i[k], j = p_j[k], ax = p_ax[k];
    int variant = rng.bounded(2);
    Term a = s.t[i], b = s.t[j];
    if (ax == 0) {
        if (variant == 0) {
            s.t[i] = Term{a.u, a.v, (u16)(a.w ^ b.w)};
            s.t[j] = Term{a.u, (u16)(a.v ^ b.v), b.w};
        } else {
            s.t[i] = Term{a.u, (u16)(a.v ^ b.v), a.w};
            s.t[j] = Term{a.u, b.v, (u16)(a.w ^ b.w)};
        }
    } else if (ax == 1) {
        if (variant == 0) {
            s.t[i] = Term{a.u, a.v, (u16)(a.w ^ b.w)};
            s.t[j] = Term{(u16)(a.u ^ b.u), a.v, b.w};
        } else {
            s.t[i] = Term{(u16)(a.u ^ b.u), a.v, a.w};
            s.t[j] = Term{b.u, a.v, (u16)(a.w ^ b.w)};
        }
    } else {
        if (variant == 0) {
            s.t[i] = Term{a.u, (u16)(a.v ^ b.v), a.w};
            s.t[j] = Term{(u16)(a.u ^ b.u), b.v, a.w};
        } else {
            s.t[i] = Term{(u16)(a.u ^ b.u), a.v, a.w};
            s.t[j] = Term{b.u, (u16)(a.v ^ b.v), a.w};
        }
    }
    return true;
}

// Arai plus: two terms -> three terms, rank +1.
static bool plus_arai(Scheme &s, Rng &rng) {
    if (s.r + 1 > MAXR || s.r < 2) return false;
    for (int tries = 0; tries < 64; tries++) {
        int i = rng.bounded(s.r);
        int j = rng.bounded(s.r);
        if (i == j) continue;
        Term a = s.t[i], b = s.t[j];
        if (a.u == b.u || a.v == b.v || a.w == b.w) continue;
        int mode = rng.bounded(3);
        Term t0, t1, t2;
        if (mode == 0) {
            // share u of first: (ui, vi+vj, wi), (ui, vj, wi+wj), (ui+uj, vj, wj)
            t0 = Term{a.u, (u16)(a.v ^ b.v), a.w};
            t1 = Term{a.u, b.v, (u16)(a.w ^ b.w)};
            t2 = Term{(u16)(a.u ^ b.u), b.v, b.w};
        } else if (mode == 1) {
            t0 = Term{(u16)(a.u ^ b.u), a.v, a.w};
            t1 = Term{b.u, a.v, (u16)(a.w ^ b.w)};
            t2 = Term{b.u, (u16)(a.v ^ b.v), b.w};
        } else {
            // share w: (ui+uj, vi, wi), (uj, vi+vj, wi), (uj, vj, wi+wj)
            t0 = Term{(u16)(a.u ^ b.u), a.v, a.w};
            t1 = Term{b.u, (u16)(a.v ^ b.v), a.w};
            t2 = Term{b.u, b.v, (u16)(a.w ^ b.w)};
        }
        if (!t0.u || !t0.v || !t0.w || !t1.u || !t1.v || !t1.w || !t2.u || !t2.v || !t2.w)
            continue;
        s.t[i] = t0;
        s.t[j] = t1;
        s.t[s.r++] = t2;
        return true;
    }
    return false;
}

static bool split_term(Scheme &s, Rng &rng) {
    if (s.r + 1 > MAXR || s.r < 1) return false;
    int i = rng.bounded(s.r);
    Term a = s.t[i];
    int axis = rng.bounded(3);
    u16 mask;
    if (axis == 0) {
        do {
            mask = rng.nonzero16();
        } while (mask == a.u);
        s.t[i] = Term{mask, a.v, a.w};
        s.t[s.r++] = Term{(u16)(a.u ^ mask), a.v, a.w};
    } else if (axis == 1) {
        do {
            mask = rng.nonzero16();
        } while (mask == a.v);
        s.t[i] = Term{a.u, mask, a.w};
        s.t[s.r++] = Term{a.u, (u16)(a.v ^ mask), a.w};
    } else {
        do {
            mask = rng.nonzero16();
        } while (mask == a.w);
        s.t[i] = Term{a.u, a.v, mask};
        s.t[s.r++] = Term{a.u, a.v, (u16)(a.w ^ mask)};
    }
    return true;
}

// Insert canceling pair that shares a factor with an existing term, then flip.
static bool canceling_pair_flip(Scheme &s, Rng &rng) {
    if (s.r + 2 > MAXR || s.r < 1) return false;
    int i = rng.bounded(s.r);
    Term a = s.t[i];
    int axis = rng.bounded(3);
    Term extra = a;
    if (axis == 0) {
        extra.v = rng.nonzero16();
        extra.w = rng.nonzero16();
        extra.u = a.u;
    } else if (axis == 1) {
        extra.u = rng.nonzero16();
        extra.w = rng.nonzero16();
        extra.v = a.v;
    } else {
        extra.u = rng.nonzero16();
        extra.v = rng.nonzero16();
        extra.w = a.w;
    }
    s.t[s.r++] = extra;
    s.t[s.r++] = extra; // canceling pair
    // flip one copy with term i
    int j = s.r - 1;
    if (axis == 0) {
        s.t[i] = Term{a.u, a.v, (u16)(a.w ^ extra.w)};
        s.t[j] = Term{a.u, (u16)(a.v ^ extra.v), extra.w};
    } else if (axis == 1) {
        s.t[i] = Term{a.u, a.v, (u16)(a.w ^ extra.w)};
        s.t[j] = Term{(u16)(a.u ^ extra.u), a.v, extra.w};
    } else {
        s.t[i] = Term{a.u, (u16)(a.v ^ extra.v), a.w};
        s.t[j] = Term{(u16)(a.u ^ extra.u), extra.v, a.w};
    }
    return true;
}

// Structured rank-2 split of one term into three via a dummy plus with a random rank-1
// that shares nothing, then the original identity is preserved because
// u⊗v⊗w = u⊗v'⊗w + u⊗(v+v')⊗w. That's split_term. Rank-2 split:
// u⊗v⊗w = u1⊗v⊗w + u2⊗v⊗w with u=u1+u2, and similarly a second split on one piece.
static bool structured_rank2_split(Scheme &s, Rng &rng) {
    if (s.r + 2 > MAXR) return false;
    if (!split_term(s, rng)) return false;
    return split_term(s, rng);
}

static void apply_sandwich(Scheme &s, u16 P, u16 Q, u16 R) {
    u16 Pinv, Qinv, Rinv, Qt, Rt, PinvT, QinvT;
    invert16(P, Pinv);
    invert16(Q, Qinv);
    invert16(R, Rinv);
    Qt = transpose16(Q);
    Rt = transpose16(R);
    PinvT = transpose16(Pinv);
    QinvT = transpose16(Qinv);
    // A' = P A Q^{-1}, B' = Q B R^{-1}, C' = P C R^{-1}
    // <U, A> = <U, P^{-1} A' Q> = <P^{-T} U Q^T, A'>
    // <V, B> = <V, Q^{-1} B' R> = <Q^{-T} V R^T, B'>
    // C' = P C R^{-1}, so W' = P W R^{-1}.
    for (int i = 0; i < s.r; i++) {
        s.t[i].u = matmul16(matmul16(PinvT, s.t[i].u), Qt);
        s.t[i].v = matmul16(matmul16(QinvT, s.t[i].v), Rt);
        s.t[i].w = matmul16(matmul16(P, s.t[i].w), Rinv);
    }
}

static void apply_transpose_swap(Scheme &s) {
    // (AB)^T = B^T A^T. New scheme multiplies B^T, A^T:
    // (U,V,W) -> (V^T, U^T, W^T)
    for (int i = 0; i < s.r; i++) {
        u16 u = transpose16(s.t[i].u);
        u16 v = transpose16(s.t[i].v);
        u16 w = transpose16(s.t[i].w);
        s.t[i] = Term{v, u, w};
    }
}

static void apply_cycle(Scheme &s) {
    // Cyclic slot permutation of the matrix multiplication tensor:
    // (U, V, W) -> (V, W, U) is NOT always valid in standard indexing.
    // Use transpose-swap plus reversing: (U,V,W) -> (W^T, U^T, V^T) then fix.
    // Safer: only sandwich + transpose-swap, which generate the sandwich-transpose
    // subgroup. Additionally apply the standard cycle in cyclic convention.
    // Convert standard W to cyclic by transpose, cycle, convert back.
    for (int i = 0; i < s.r; i++) s.t[i].w = transpose16(s.t[i].w);
    for (int i = 0; i < s.r; i++) {
        u16 u = s.t[i].u, v = s.t[i].v, w = s.t[i].w;
        s.t[i] = Term{v, w, u};
    }
    for (int i = 0; i < s.r; i++) s.t[i].w = transpose16(s.t[i].w);
}

static void random_isotropy(Scheme &s, Rng &rng) {
    u16 P = random_gl4(rng), Q = random_gl4(rng), R = random_gl4(rng);
    apply_sandwich(s, P, Q, R);
    if (rng.bounded(2)) apply_transpose_swap(s);
    int cyc = rng.bounded(3);
    for (int k = 0; k < cyc; k++) apply_cycle(s);
}

static u64 scheme_hash(const Scheme &s) {
    // order-independent xor-multiply hash of sorted terms
    u64 h = 0x9e3779b97f4a7c15ULL ^ (u64)s.r;
    std::array<u64, MAXR> keys;
    for (int i = 0; i < s.r; i++) {
        keys[i] = ((u64)s.t[i].u << 32) | ((u64)s.t[i].v << 16) | (u64)s.t[i].w;
    }
    std::sort(keys.begin(), keys.begin() + s.r);
    for (int i = 0; i < s.r; i++) {
        h ^= keys[i] + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
    }
    return h;
}

static std::string rank_signature(const Scheme &s) {
    std::vector<int> trip;
    trip.reserve(s.r * 3);
    int hu[5] = {0}, hv[5] = {0}, hw[5] = {0};
    for (int i = 0; i < s.r; i++) {
        int ru = gf2_rank16(s.t[i].u), rv = gf2_rank16(s.t[i].v), rw = gf2_rank16(s.t[i].w);
        hu[ru]++;
        hv[rv]++;
        hw[rw]++;
        trip.push_back((ru << 8) | (rv << 4) | rw);
    }
    std::sort(trip.begin(), trip.end());
    std::ostringstream os;
    os << "r" << s.r << "|u";
    for (int k = 1; k <= 4; k++) os << hu[k] << (k < 4 ? "," : "");
    os << "|v";
    for (int k = 1; k <= 4; k++) os << hv[k] << (k < 4 ? "," : "");
    os << "|w";
    for (int k = 1; k <= 4; k++) os << hw[k] << (k < 4 ? "," : "");
    os << "|sh" << shared_factor_pairs(s);
    os << "|t";
    for (int x : trip) os << std::hex << x;
    return os.str();
}

static void write_scheme_json(const std::string &path, const Scheme &s, const std::string &name) {
    std::ofstream f(path);
    f << "{\"name\":\"" << name << "\",\"rank\":" << s.r
      << ",\"field\":\"Z2\",\"convention\":\"standard\",\"terms\":[";
    for (int i = 0; i < s.r; i++) {
        if (i) f << ",";
        f << "[" << s.t[i].u << "," << s.t[i].v << "," << s.t[i].w << "]";
    }
    f << "]}\n";
}

static bool load_scheme_json_line(const std::string &line, Scheme &s) {
    // parse "terms":[[u,v,w],...]
    auto pos = line.find("\"terms\"");
    if (pos == std::string::npos) return false;
    pos = line.find('[', pos);
    if (pos == std::string::npos) return false;
    s.r = 0;
    size_t i = pos;
    while (i < line.size() && s.r < MAXR) {
        if (line[i] == '[') {
            // maybe start of a triple, not the outer array: look ahead for digit
            size_t j = i + 1;
            while (j < line.size() && (line[j] == ' ' || line[j] == '\n')) j++;
            if (j < line.size() && (line[j] == '-' || (line[j] >= '0' && line[j] <= '9'))) {
                unsigned u = 0, v = 0, w = 0;
                if (std::sscanf(line.c_str() + j, "%u,%u,%u", &u, &v, &w) == 3) {
                    s.t[s.r++] = Term{(u16)u, (u16)v, (u16)w};
                }
            }
        }
        i++;
        if (line[i - 1] == ']' && i < line.size() && line[i] == ']') break;
    }
    compact_zeros(s);
    return s.r > 0;
}

static std::vector<Scheme> load_jsonl(const std::string &path) {
    std::vector<Scheme> out;
    std::ifstream f(path);
    if (!f) return out;
    std::string line;
    while (std::getline(f, line)) {
        if (line.empty()) continue;
        Scheme s;
        if (load_scheme_json_line(line, s)) out.push_back(s);
    }
    return out;
}

static Scheme load_json_file(const std::string &path) {
    std::ifstream f(path);
    std::stringstream buf;
    buf << f.rdbuf();
    Scheme s;
    load_scheme_json_line(buf.str(), s);
    return s;
}

// Generate Strassen^2 directly.
static Scheme strassen2() {
    // 2x2 Strassen forms, bits row-major on 2x2: bit 2*r+c
    const u16 U2[7] = {0b1001, 0b1100, 0b0001, 0b1000, 0b0011, 0b0101, 0b1010};
    const u16 V2[7] = {0b1001, 0b0001, 0b1010, 0b0101, 0b1000, 0b0011, 0b1100};
    const u16 W2[7] = {0b1001, 0b1100, 0b1010, 0b0101, 0b0011, 0b1000, 0b0001};
    Scheme s;
    s.r = 0;
    for (int o = 0; o < 7; o++) {
        for (int in = 0; in < 7; in++) {
            u16 U = 0, V = 0, W = 0;
            for (int br = 0; br < 2; br++)
                for (int bc = 0; bc < 2; bc++) {
                    int obit = 2 * br + bc;
                    if ((U2[o] >> obit) & 1) {
                        for (int ir = 0; ir < 2; ir++)
                            for (int ic = 0; ic < 2; ic++)
                                if ((U2[in] >> (2 * ir + ic)) & 1)
                                    U |= (u16)(1u << (4 * (2 * br + ir) + (2 * bc + ic)));
                    }
                    if ((V2[o] >> obit) & 1) {
                        for (int ir = 0; ir < 2; ir++)
                            for (int ic = 0; ic < 2; ic++)
                                if ((V2[in] >> (2 * ir + ic)) & 1)
                                    V |= (u16)(1u << (4 * (2 * br + ir) + (2 * bc + ic)));
                    }
                    if ((W2[o] >> obit) & 1) {
                        for (int ir = 0; ir < 2; ir++)
                            for (int ic = 0; ic < 2; ic++)
                                if ((W2[in] >> (2 * ir + ic)) & 1)
                                    W |= (u16)(1u << (4 * (2 * br + ir) + (2 * bc + ic)));
                    }
                }
            s.t[s.r++] = Term{U, V, W};
        }
    }
    return s;
}

struct Stats {
    std::atomic<u64> flips{0};
    std::atomic<u64> pluses{0};
    std::atomic<u64> splits{0};
    std::atomic<u64> reductions{0};
    std::atomic<u64> isotropy{0};
    std::atomic<u64> verify_fail{0};
    std::atomic<int> best_rank{99};
    std::atomic<int> hit46{0};
};

struct GlobalBest {
    std::mutex mu;
    Scheme best;
    int best_rank = 99;
    int best_density = -1;
    std::unordered_set<std::string> sig47;
    std::unordered_set<u64> hash47;
    std::vector<std::pair<std::string, Scheme>> saved47;
};

static void consider_best(GlobalBest &G, Stats &S, const Scheme &s, const std::string &outdir) {
    int dens = density_score(s);
    std::lock_guard<std::mutex> lock(G.mu);
    if (s.r < G.best_rank || (s.r == G.best_rank && dens > G.best_density)) {
        G.best = s;
        G.best_rank = s.r;
        G.best_density = dens;
        S.best_rank.store(s.r);
        write_scheme_json(outdir + "/best_so_far.json", s, "best_so_far");
    }
    if (s.r == 47) {
        std::string sig = rank_signature(s);
        u64 h = scheme_hash(s);
        if (G.hash47.insert(h).second) {
            G.sig47.insert(sig);
            if (G.saved47.size() < 64) G.saved47.push_back({sig, s});
        } else {
            G.sig47.insert(sig);
        }
    }
    if (s.r <= TARGET_RANK) {
        S.hit46.store(1);
        write_scheme_json(outdir + "/candidate_rank_" + std::to_string(s.r) + ".json", s, "candidate");
    }
}

static int reduce_if_drops(Scheme &s) {
    Scheme tmp = s;
    int rem = reduce_scheme(tmp);
    if (tmp.r < s.r) {
        s = tmp;
        return s.r == 0 ? rem : rem;
    }
    compact_zeros(s);
    return 0;
}

static void flip_burst(Scheme &s, Rng &rng, Stats &S, int nflip) {
    for (int k = 0; k < nflip; k++) {
        if (apply_flip(s, rng))
            S.flips.fetch_add(1, std::memory_order_relaxed);
        else
            break;
        int rem = reduce_if_drops(s);
        if (rem) S.reductions.fetch_add((u64)rem, std::memory_order_relaxed);
    }
}

static bool escape_plus(Scheme &s, Rng &rng, Stats &S, int max_rank) {
    if (s.r + 1 > max_rank) return false;
    int choice = rng.bounded(12);
    bool ok = false;
    if (choice < 5)
        ok = plus_arai(s, rng);
    else if (choice < 8)
        ok = split_term(s, rng);
    else if (choice < 10)
        ok = canceling_pair_flip(s, rng);
    else if (s.r + 2 <= max_rank)
        ok = structured_rank2_split(s, rng);
    else
        ok = split_term(s, rng);
    if (!ok) return false;
    S.pluses.fetch_add(1, std::memory_order_relaxed);
    if (choice >= 5 && choice < 8) S.splits.fetch_add(1, std::memory_order_relaxed);
    // Explore the higher-rank component before collapsing back.
    flip_burst(s, rng, S, 48 + rng.bounded(80));
    int rem = reduce_if_drops(s);
    if (rem) S.reductions.fetch_add((u64)rem, std::memory_order_relaxed);
    return true;
}

static void island_step(Scheme &s, Rng &rng, Stats &S, int max_rank) {
    compact_zeros(s);
    int rem = reduce_if_drops(s);
    if (rem) S.reductions.fetch_add((u64)rem, std::memory_order_relaxed);

    if (shared_factor_pairs(s) > 0) {
        flip_burst(s, rng, S, 8 + rng.bounded(24));
        // Occasional rank-increasing jump even from a flippable scheme:
        // 47 -> 48 -> 49 -> 47/46 and 48 -> 49 -> 48/47.
        if (rng.bounded(80) == 0) escape_plus(s, rng, S, max_rank);
    } else {
        escape_plus(s, rng, S, max_rank);
    }
}

static Scheme naive64() {
    Scheme s;
    s.r = 0;
    for (int i = 0; i < 4; i++)
        for (int j = 0; j < 4; j++)
            for (int k = 0; k < 4; k++) {
                u16 u = (u16)(1u << (4 * i + j));
                u16 v = (u16)(1u << (4 * j + k));
                u16 w = (u16)(1u << (4 * i + k));
                s.t[s.r++] = Term{u, v, w};
            }
    return s;
}

static int selftest() {
    Scheme s2 = strassen2();
    if (s2.r != 49) {
        std::fprintf(stderr, "selftest: strassen2 rank %d != 49\n", s2.r);
        return 1;
    }
    if (!verify_brent(s2)) {
        std::fprintf(stderr, "selftest: strassen2 failed Brent\n");
        return 1;
    }
    Rng rng(1);
    Scheme t = s2;
    for (int i = 0; i < 200; i++) {
        if (!apply_flip(t, rng)) {
            split_term(t, rng);
        }
        reduce_scheme(t);
        if (!verify_brent(t)) {
            std::fprintf(stderr, "selftest: flip/reduce broke Brent at i=%d rank=%d\n", i, t.r);
            return 1;
        }
    }
    t = s2;
    for (int i = 0; i < 50; i++) {
        plus_arai(t, rng);
        if (!verify_brent(t)) {
            std::fprintf(stderr, "selftest: plus_arai broke Brent\n");
            return 1;
        }
        reduce_scheme(t);
        if (!verify_brent(t)) {
            std::fprintf(stderr, "selftest: reduce after plus broke Brent\n");
            return 1;
        }
    }
    t = s2;
    for (int i = 0; i < 20; i++) {
        random_isotropy(t, rng);
        if (!verify_brent(t)) {
            std::fprintf(stderr, "selftest: isotropy broke Brent at i=%d\n", i);
            return 1;
        }
    }
    t = s2;
    split_term(t, rng);
    if (!verify_brent(t)) {
        std::fprintf(stderr, "selftest: split broke Brent\n");
        return 1;
    }
    t = s2;
    canceling_pair_flip(t, rng);
    if (!verify_brent(t)) {
        std::fprintf(stderr, "selftest: canceling pair broke Brent rank=%d\n", t.r);
        return 1;
    }
    std::printf("selftest OK: Strassen^2 rank 49, flips/plus/split/isotropy preserve Brent\n");
    return 0;
}

int main(int argc, char **argv) {
    std::string seed_dir = "seeds";
    std::string outdir = "logs";
    double seconds = 1200.0;
    int max_rank = 53;
    u64 seed0 = 0xC0FFEEULL;
    bool do_selftest = false;
    for (int i = 1; i < argc; i++) {
        std::string a = argv[i];
        if (a == "--selftest")
            do_selftest = true;
        else if (a == "--seconds" && i + 1 < argc)
            seconds = std::atof(argv[++i]);
        else if (a == "--seed-dir" && i + 1 < argc)
            seed_dir = argv[++i];
        else if (a == "--out" && i + 1 < argc)
            outdir = argv[++i];
        else if (a == "--max-rank" && i + 1 < argc)
            max_rank = std::atoi(argv[++i]);
        else if (a == "--rng" && i + 1 < argc)
            seed0 = std::strtoull(argv[++i], nullptr, 10);
    }
    if (do_selftest) return selftest();

    std::vector<Scheme> seeds;
    Scheme s2 = strassen2();
    if (!verify_brent(s2)) {
        std::fprintf(stderr, "generated Strassen^2 failed Brent\n");
        return 1;
    }
    seeds.push_back(s2);
    Scheme n64 = naive64();
    if (!verify_brent(n64)) {
        std::fprintf(stderr, "naive 64 failed Brent\n");
        return 1;
    }
    seeds.push_back(n64);
    auto add_file = [&](const std::string &p) {
        Scheme s = load_json_file(p);
        if (s.r && verify_brent(s)) seeds.push_back(s);
        else if (s.r)
            std::fprintf(stderr, "warning: seed %s failed Brent (rank %d)\n", p.c_str(), s.r);
    };
    auto add_jsonl = [&](const std::string &p) {
        auto v = load_jsonl(p);
        int ok = 0;
        for (auto &s : v) {
            if (verify_brent(s)) {
                seeds.push_back(s);
                ok++;
            }
        }
        std::fprintf(stderr, "loaded %d/%zu verified seeds from %s\n", ok, v.size(), p.c_str());
    };
    add_file(seed_dir + "/strassen2.json");
    add_jsonl(seed_dir + "/rank47.jsonl");
    add_jsonl(seed_dir + "/rank48.jsonl");
    add_jsonl(seed_dir + "/rank49.jsonl");
    if (seeds.empty()) {
        std::fprintf(stderr, "no seeds\n");
        return 1;
    }
    std::fprintf(stderr, "total verified seeds: %zu\n", seeds.size());

    Stats S;
    GlobalBest G;
    G.best = seeds[0];
    G.best_rank = seeds[0].r;
    for (auto &s : seeds) {
        if (s.r < G.best_rank) {
            G.best = s;
            G.best_rank = s.r;
        }
        if (s.r == 47) {
            G.sig47.insert(rank_signature(s));
            G.hash47.insert(scheme_hash(s));
        }
    }
    S.best_rank.store(G.best_rank);

    auto t0 = std::chrono::steady_clock::now();
    std::atomic<int> stop{0};

    int nthreads = 1;
#ifdef _OPENMP
    nthreads = omp_get_max_threads();
#endif
    std::fprintf(stderr, "starting siege: threads=%d seconds=%.1f seeds=%zu max_rank=%d\n", nthreads,
                 seconds, seeds.size(), max_rank);

    // checkpoint thread via master
#ifdef _OPENMP
#pragma omp parallel
#endif
    {
        int tid = 0;
#ifdef _OPENMP
        tid = omp_get_thread_num();
#endif
        Rng rng(seed0 + 0x9e3779b97f4a7c15ULL * (u64)(tid + 1));
        Scheme cur = seeds[tid % (int)seeds.size()];
        random_isotropy(cur, rng);
        S.isotropy.fetch_add(1);
        int stall = 0;
        int last_rank = cur.r;
        int last_dens = density_score(cur);
        u64 local_steps = 0;
        double last_ckpt = 0;

        while (!stop.load(std::memory_order_relaxed)) {
            island_step(cur, rng, S, max_rank);
            local_steps++;
            int dens = density_score(cur);
            if (cur.r < last_rank || (cur.r == last_rank && dens > last_dens)) {
                stall = 0;
                last_rank = cur.r;
                last_dens = dens;
            } else {
                stall++;
            }
            if (cur.r < S.best_rank.load(std::memory_order_relaxed) ||
                (cur.r == 47 && (local_steps & 255ULL) == 0) || cur.r <= TARGET_RANK)
                consider_best(G, S, cur, outdir);

            if (stall > 4000) {
                // island restart: isotropy + maybe jump seed
                if (rng.bounded(3) == 0) {
                    cur = seeds[rng.bounded((int)seeds.size())];
                } else {
                    std::lock_guard<std::mutex> lock(G.mu);
                    cur = G.best;
                }
                random_isotropy(cur, rng);
                S.isotropy.fetch_add(1, std::memory_order_relaxed);
                // C5-style escape: force plus/split burst, then flip before reducing.
                for (int k = 0; k < 2 && cur.r + 1 <= max_rank; k++) escape_plus(cur, rng, S, max_rank);
                stall = 0;
                last_rank = cur.r;
                last_dens = density_score(cur);
            }

            if ((local_steps & 2047ULL) == 0) {
                if (!verify_brent(cur)) {
                    S.verify_fail.fetch_add(1);
                    cur = seeds[rng.bounded((int)seeds.size())];
                }
                auto now = std::chrono::steady_clock::now();
                double elapsed = std::chrono::duration<double>(now - t0).count();
                if (elapsed >= seconds) stop.store(1);
                if (S.hit46.load()) stop.store(1);
#ifdef _OPENMP
                if (tid == 0 && elapsed - last_ckpt >= 60.0) {
#else
                if (elapsed - last_ckpt >= 60.0) {
#endif
                    last_ckpt = elapsed;
                    u64 flips = S.flips.load();
                    double fps = elapsed > 0 ? flips / elapsed : 0;
                    int nsig, nhash, br, bd;
                    {
                        std::lock_guard<std::mutex> lock(G.mu);
                        nsig = (int)G.sig47.size();
                        nhash = (int)G.hash47.size();
                        br = G.best_rank;
                        bd = G.best_density;
                    }
                    std::printf("CHECKPOINT t=%.1fs best_rank=%d density=%d unique_r47_sig=%d "
                                "unique_r47_hash=%d flips=%llu flips_per_sec=%.0f plus=%llu "
                                "splits=%llu reductions=%llu isotropy=%llu verify_fail=%llu\n",
                                elapsed, br, bd, nsig, nhash, (unsigned long long)flips, fps,
                                (unsigned long long)S.pluses.load(),
                                (unsigned long long)S.splits.load(),
                                (unsigned long long)S.reductions.load(),
                                (unsigned long long)S.isotropy.load(),
                                (unsigned long long)S.verify_fail.load());
                    std::fflush(stdout);
                    std::ofstream ck(outdir + "/checkpoints.log", std::ios::app);
                    ck << "t=" << elapsed << " best_rank=" << br << " density=" << bd
                       << " unique_r47_sig=" << nsig << " unique_r47_hash=" << nhash
                       << " flips=" << flips << " flips_per_sec=" << fps
                       << " plus=" << S.pluses.load() << " reductions=" << S.reductions.load()
                       << "\n";
                }
            }
        }
    }

    auto now = std::chrono::steady_clock::now();
    double elapsed = std::chrono::duration<double>(now - t0).count();
    Scheme best;
    int br, nsig, nhash;
    std::vector<std::pair<std::string, Scheme>> saved;
    {
        std::lock_guard<std::mutex> lock(G.mu);
        best = G.best;
        br = G.best_rank;
        nsig = (int)G.sig47.size();
        nhash = (int)G.hash47.size();
        saved = G.saved47;
    }
    bool ok = verify_brent(best);
    write_scheme_json(outdir + "/best_final.json", best, "best_final");
    {
        std::ofstream sf(outdir + "/rank47_discovered.jsonl");
        for (auto &p : saved) {
            sf << "{\"sig\":\"" << p.first << "\",\"rank\":" << p.second.r << ",\"terms\":[";
            for (int i = 0; i < p.second.r; i++) {
                if (i) sf << ",";
                sf << "[" << p.second.t[i].u << "," << p.second.t[i].v << "," << p.second.t[i].w << "]";
            }
            sf << "]}\n";
        }
    }
    std::printf("FINAL t=%.1fs best_rank=%d verified=%d unique_r47_sig=%d unique_r47_hash=%d "
                "flips=%llu plus=%llu reductions=%llu verify_fail=%llu hit46=%d\n",
                elapsed, br, (int)ok, nsig, nhash, (unsigned long long)S.flips.load(),
                (unsigned long long)S.pluses.load(), (unsigned long long)S.reductions.load(),
                (unsigned long long)S.verify_fail.load(), S.hit46.load());
    return ok ? 0 : 2;
}
