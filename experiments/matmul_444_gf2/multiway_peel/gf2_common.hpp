// Shared GF(2) <4,4,4> primitives for the multi-way collapse and peeling engines.
// Factors are 16-bit masks, row-major: bit (i*4+j) is entry (i,j).
#pragma once

#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <fstream>
#include <functional>
#include <mutex>
#include <random>
#include <sstream>
#include <string>
#include <utility>
#include <vector>

static constexpr int MAXR = 96;

struct Scheme {
    int r = 0;
    uint16_t u[MAXR]{};
    uint16_t v[MAXR]{};
    uint16_t w[MAXR]{};
};

struct Rng {
    std::mt19937_64 g;
    explicit Rng(uint64_t seed) : g(seed) {}
    uint64_t u64() { return g(); }
    int operator()(int n) { return n <= 1 ? 0 : (int)(g() % (uint64_t)n); }
    uint16_t nz16() {
        uint16_t x;
        do { x = (uint16_t)(g() & 0xffffu); } while (x == 0);
        return x;
    }
};

inline int pop16(uint16_t x) { return __builtin_popcount((unsigned)x); }

inline bool load_sch(const std::string& path, Scheme& S) {
    std::ifstream in(path);
    if (!in) return false;
    S = Scheme{};
    std::string line;
    bool saw_header = false;
    while (std::getline(in, line)) {
        if (line.empty() || line[0] == '#') continue;
        if (line.rfind("GF2SCH", 0) == 0) {
            int m = 0, n = 0, p = 0, r = 0;
            if (std::sscanf(line.c_str(), "GF2SCH %d %d %d %d", &m, &n, &p, &r) == 4) {
                if (m != 4 || n != 4 || p != 4) return false;
            }
            saw_header = true;
            continue;
        }
        std::stringstream ss(line);
        unsigned uu, vv, ww;
        if (!(ss >> std::hex >> uu >> vv >> ww)) return false;
        if (S.r >= MAXR) return false;
        S.u[S.r] = (uint16_t)uu;
        S.v[S.r] = (uint16_t)vv;
        S.w[S.r] = (uint16_t)ww;
        S.r++;
    }
    (void)saw_header;
    return S.r > 0;
}

inline bool save_sch(const std::string& path, const Scheme& S, const std::string& comment = "") {
    std::ofstream out(path);
    if (!out) return false;
    if (!comment.empty()) out << "# " << comment << "\n";
    out << "GF2SCH 4 4 4 " << S.r << "\n";
    char buf[64];
    for (int i = 0; i < S.r; i++) {
        std::snprintf(buf, sizeof(buf), "%04x %04x %04x\n", S.u[i], S.v[i], S.w[i]);
        out << buf;
    }
    return true;
}

inline void save_json_scheme(const std::string& path, const Scheme& S, const std::string& note) {
    std::ofstream out(path);
    out << "{\n  \"m\": 4, \"n\": 4, \"p\": 4, \"field\": \"Z2\", \"rank\": " << S.r
        << ", \"convention\": \"standard\",\n";
    auto dump = [&](const char* name, const uint16_t* f) {
        out << "  \"" << name << "\": [\n";
        for (int s = 0; s < S.r; s++) {
            out << "    [";
            for (int i = 0; i < 4; i++) {
                out << "[";
                for (int j = 0; j < 4; j++) {
                    int bit = (f[s] >> (i * 4 + j)) & 1;
                    out << bit << (j == 3 ? "" : ", ");
                }
                out << "]" << (i == 3 ? "" : ", ");
            }
            out << "]" << (s + 1 == S.r ? "\n" : ",\n");
        }
        out << "  ]";
    };
    dump("u", S.u); out << ",\n";
    dump("v", S.v); out << ",\n";
    dump("w", S.w); out << ",\n";
    out << "  \"meta\": {\"note\": \"" << note << "\"}\n}\n";
}

// Tensor as 16 U-slices, each a 16 x 16 W-row indexed by V. slice[u][v] bit w.
struct Tensor {
    uint16_t s[16][16]{};
    void clear() { std::memset(s, 0, sizeof(s)); }
    void xor_term(uint16_t u, uint16_t v, uint16_t w) {
        for (int i = 0; i < 16; i++) if ((u >> i) & 1)
            for (int j = 0; j < 16; j++) if ((v >> j) & 1)
                s[i][j] ^= w;
    }
    bool is_zero() const {
        for (int i = 0; i < 16; i++)
            for (int j = 0; j < 16; j++)
                if (s[i][j]) return false;
        return true;
    }
    int weight() const {
        int t = 0;
        for (int i = 0; i < 16; i++)
            for (int j = 0; j < 16; j++)
                t += pop16(s[i][j]);
        return t;
    }
};

inline void matmul_tensor(Tensor& T) {
    T.clear();
    // Brent: U[i,j] V[k,l] W[a,b] = 1 iff j==k, i==a, l==b
    for (int i = 0; i < 4; i++)
        for (int j = 0; j < 4; j++)
            for (int l = 0; l < 4; l++) {
                int ij = i * 4 + j;
                int kl = j * 4 + l; // k == j
                int ab = i * 4 + l;
                T.s[ij][kl] ^= (uint16_t)(1u << ab);
            }
}

inline void scheme_tensor(const Scheme& S, Tensor& T) {
    T.clear();
    for (int t = 0; t < S.r; t++) T.xor_term(S.u[t], S.v[t], S.w[t]);
}

inline bool scheme_equals_matmul(const Scheme& S) {
    Tensor A, B;
    scheme_tensor(S, A);
    matmul_tensor(B);
    for (int i = 0; i < 16; i++)
        for (int j = 0; j < 16; j++)
            if (A.s[i][j] != B.s[i][j]) return false;
    return true;
}

inline int brent_failures(const Scheme& S) {
    Tensor A, B;
    scheme_tensor(S, A);
    matmul_tensor(B);
    int bad = 0;
    for (int i = 0; i < 16; i++)
        for (int j = 0; j < 16; j++)
            bad += pop16((uint16_t)(A.s[i][j] ^ B.s[i][j]));
    return bad;
}

// Rank of a set of 16-bit vectors (at most n of them). Gaussian elimination.
inline int rank_bits(const uint16_t* vec, int n) {
    uint16_t a[64];
    int m = 0;
    for (int i = 0; i < n; i++) if (vec[i]) a[m++] = vec[i];
    int r = 0;
    for (int bit = 15; bit >= 0; bit--) {
        int piv = -1;
        for (int i = r; i < m; i++) if ((a[i] >> bit) & 1) { piv = i; break; }
        if (piv < 0) continue;
        std::swap(a[r], a[piv]);
        for (int i = 0; i < m; i++) if (i != r && ((a[i] >> bit) & 1)) a[i] ^= a[r];
        r++;
        if (r == m) break;
    }
    return r;
}

inline int span_dim_u(const Scheme& S, const int* idx, int k) {
    uint16_t v[8];
    for (int i = 0; i < k; i++) v[i] = S.u[idx[i]];
    return rank_bits(v, k);
}
inline int span_dim_v(const Scheme& S, const int* idx, int k) {
    uint16_t v[8];
    for (int i = 0; i < k; i++) v[i] = S.v[idx[i]];
    return rank_bits(v, k);
}
inline int span_dim_w(const Scheme& S, const int* idx, int k) {
    uint16_t v[8];
    for (int i = 0; i < k; i++) v[i] = S.w[idx[i]];
    return rank_bits(v, k);
}

// 16x16 GF(2) matrix stored as 16 rows of 16 column-bits.
struct Mat16 {
    uint16_t row[16]{};
};

inline int mat16_rank(Mat16 M) {
    int r = 0;
    for (int col = 0; col < 16; col++) {
        int piv = -1;
        for (int i = r; i < 16; i++) if ((M.row[i] >> col) & 1) { piv = i; break; }
        if (piv < 0) continue;
        std::swap(M.row[r], M.row[piv]);
        for (int i = 0; i < 16; i++) if (i != r && ((M.row[i] >> col) & 1)) M.row[i] ^= M.row[r];
        r++;
    }
    return r;
}

// Decompose M into rank(M) rank-1 matrices left_i (row mask) x right_i (col mask).
inline int mat16_rank1_decomp(Mat16 M, uint16_t* left, uint16_t* right) {
    int r = 0;
    while (r < 16) {
        int pr = -1, pc = -1;
        for (int i = 0; i < 16 && pr < 0; i++)
            if (M.row[i]) { pr = i; pc = __builtin_ctz(M.row[i]); }
        if (pr < 0) break;
        uint16_t L = 0, R = M.row[pr];
        for (int i = 0; i < 16; i++) if ((M.row[i] >> pc) & 1) L |= (uint16_t)(1u << i);
        left[r] = L;
        right[r] = R;
        for (int i = 0; i < 16; i++) if ((L >> i) & 1) M.row[i] ^= R;
        r++;
    }
    return r;
}

inline void drop_zeros(Scheme& S) {
    int n = 0;
    for (int i = 0; i < S.r; i++) {
        if (S.u[i] && S.v[i] && S.w[i]) {
            S.u[n] = S.u[i]; S.v[n] = S.v[i]; S.w[n] = S.w[i];
            n++;
        }
    }
    S.r = n;
}

// Merge identical (u,v) by xoring w, and cancel equal triples. Repeat a bit.
inline void pairwise_reduce(Scheme& S) {
    drop_zeros(S);
    bool changed = true;
    while (changed) {
        changed = false;
        drop_zeros(S);
        for (int i = 0; i < S.r; i++) {
            for (int j = i + 1; j < S.r; j++) {
                if (S.u[i] == S.u[j] && S.v[i] == S.v[j]) {
                    S.w[i] ^= S.w[j];
                    S.u[j] = S.v[j] = S.w[j] = 0;
                    changed = true;
                } else if (S.u[i] == S.u[j] && S.w[i] == S.w[j]) {
                    S.v[i] ^= S.v[j];
                    S.u[j] = S.v[j] = S.w[j] = 0;
                    changed = true;
                } else if (S.v[i] == S.v[j] && S.w[i] == S.w[j]) {
                    S.u[i] ^= S.u[j];
                    S.u[j] = S.v[j] = S.w[j] = 0;
                    changed = true;
                }
            }
        }
        drop_zeros(S);
    }
}

// If several terms share one identical factor, the complementary matrix may have
// smaller rank than the number of terms. Replace the cluster by a rank decomposition.
inline bool cluster_collapse(Scheme& S) {
    pairwise_reduce(S);
    bool any = false;
    // mode U shared
    for (int pass = 0; pass < 3; pass++) {
        bool local = false;
        Scheme out{};
        std::vector<char> used(S.r, 0);
        for (int i = 0; i < S.r; i++) {
            if (used[i]) continue;
            int idx[MAXR];
            int k = 0;
            idx[k++] = i;
            used[i] = 1;
            for (int j = i + 1; j < S.r; j++) {
                if (used[j]) continue;
                bool same = (pass == 0 && S.u[j] == S.u[i]) ||
                            (pass == 1 && S.v[j] == S.v[i]) ||
                            (pass == 2 && S.w[j] == S.w[i]);
                if (same) { idx[k++] = j; used[j] = 1; }
            }
            if (k == 1) {
                out.u[out.r] = S.u[i]; out.v[out.r] = S.v[i]; out.w[out.r] = S.w[i];
                out.r++;
                continue;
            }
            Mat16 M{};
            if (pass == 0) {
                for (int t = 0; t < k; t++) {
                    uint16_t vv = S.v[idx[t]], ww = S.w[idx[t]];
                    for (int a = 0; a < 16; a++) if ((vv >> a) & 1) M.row[a] ^= ww;
                }
                uint16_t L[16], R[16];
                int rr = mat16_rank1_decomp(M, L, R);
                if (rr < k) local = true;
                for (int t = 0; t < rr; t++) {
                    if (!L[t] || !R[t]) continue;
                    out.u[out.r] = S.u[i]; out.v[out.r] = L[t]; out.w[out.r] = R[t];
                    out.r++;
                }
            } else if (pass == 1) {
                // shared V: matrix rows indexed by U, cols by W
                for (int t = 0; t < k; t++) {
                    uint16_t uu = S.u[idx[t]], ww = S.w[idx[t]];
                    for (int a = 0; a < 16; a++) if ((uu >> a) & 1) M.row[a] ^= ww;
                }
                uint16_t L[16], R[16];
                int rr = mat16_rank1_decomp(M, L, R);
                if (rr < k) local = true;
                for (int t = 0; t < rr; t++) {
                    if (!L[t] || !R[t]) continue;
                    out.u[out.r] = L[t]; out.v[out.r] = S.v[i]; out.w[out.r] = R[t];
                    out.r++;
                }
            } else {
                // shared W: matrix rows U, cols V
                for (int t = 0; t < k; t++) {
                    uint16_t uu = S.u[idx[t]], vv = S.v[idx[t]];
                    for (int a = 0; a < 16; a++) if ((uu >> a) & 1) M.row[a] ^= vv;
                }
                uint16_t L[16], R[16];
                int rr = mat16_rank1_decomp(M, L, R);
                if (rr < k) local = true;
                for (int t = 0; t < rr; t++) {
                    if (!L[t] || !R[t]) continue;
                    out.u[out.r] = L[t]; out.v[out.r] = R[t]; out.w[out.r] = S.w[i];
                    out.r++;
                }
            }
        }
        if (local) { S = out; any = true; pairwise_reduce(S); }
        else {
            // still adopt rewritten clusters? rr==k rewrite is optional; keep original
            // to avoid pointless churn. Only replace when rank drops.
        }
    }
    drop_zeros(S);
    return any;
}

inline void full_reduce(Scheme& S) {
    for (int i = 0; i < 8; i++) {
        int before = S.r;
        pairwise_reduce(S);
        cluster_collapse(S);
        pairwise_reduce(S);
        if (S.r == before) break;
    }
}

// Classic flip. mode 0: shared U; 1: shared V; 2: shared W.
inline bool try_flip(Scheme& S, int i, int j, int mode) {
    if (i == j) return false;
    if (mode == 0) {
        if (S.u[i] != S.u[j]) return false;
        uint16_t v1 = S.v[i], w1 = S.w[i], v2 = S.v[j], w2 = S.w[j];
        S.v[i] = (uint16_t)(v1 ^ v2); S.w[i] = w1;
        S.v[j] = v2; S.w[j] = (uint16_t)(w1 ^ w2);
    } else if (mode == 1) {
        if (S.v[i] != S.v[j]) return false;
        uint16_t u1 = S.u[i], w1 = S.w[i], u2 = S.u[j], w2 = S.w[j];
        S.u[i] = (uint16_t)(u1 ^ u2); S.w[i] = w1;
        S.u[j] = u2; S.w[j] = (uint16_t)(w1 ^ w2);
    } else {
        if (S.w[i] != S.w[j]) return false;
        uint16_t u1 = S.u[i], v1 = S.v[i], u2 = S.u[j], v2 = S.v[j];
        S.u[i] = (uint16_t)(u1 ^ u2); S.v[i] = v1;
        S.u[j] = u2; S.v[j] = (uint16_t)(v1 ^ v2);
    }
    return true;
}

inline bool random_flip(Scheme& S, Rng& rng) {
    if (S.r < 2) return false;
    for (int tries = 0; tries < 64; tries++) {
        int i = rng(S.r), j = rng(S.r);
        if (i == j) continue;
        int mode = rng(3);
        if (try_flip(S, i, j, mode)) return true;
    }
    // force a flip by xoring a partner factor into a random pair (plus-style rewrite)
    int i = rng(S.r), j = rng(S.r);
    if (i == j) j = (i + 1) % S.r;
    int mode = rng(3);
    if (mode == 0) {
        // (u_i, v_i, w_i) + (u_j, v_j, w_j) =
        // (u_i, v_i, w_i+w_j) + (u_i+u_j, v_j, w_j)   if v_i == v_j, else a 3-term rewrite:
        // use the identity
        // u1 v1 w1 + u2 v2 w2 = u1 v1 (w1+w2) + u1 (v1+v2) w2 + (u1+u2) v2 w2
        // which is a 2 -> 3 expansion, not a flip. Caller handles expansion separately.
        return false;
    }
    return false;
}

// 2 -> 3 expansion that preserves the tensor and can leave a flip-free basin.
inline bool expand_two_to_three(Scheme& S, Rng& rng) {
    if (S.r + 1 > MAXR || S.r < 2) return false;
    int i = rng(S.r), j = rng(S.r);
    if (i == j) return false;
    uint16_t u1 = S.u[i], v1 = S.v[i], w1 = S.w[i];
    uint16_t u2 = S.u[j], v2 = S.v[j], w2 = S.w[j];
    uint16_t w12 = (uint16_t)(w1 ^ w2);
    uint16_t v12 = (uint16_t)(v1 ^ v2);
    uint16_t u12 = (uint16_t)(u1 ^ u2);
    if (!w12 || !v12 || !u12) return false;
    // replace i,j with three terms
    S.u[i] = u1; S.v[i] = v1; S.w[i] = w12;
    S.u[j] = u1; S.v[j] = v12; S.w[j] = w2;
    S.u[S.r] = u12; S.v[S.r] = v2; S.w[S.r] = w2;
    S.r++;
    return true;
}

// ---------- small tensors for multi-way collapse ----------

struct SmallTen {
    int a = 0, b = 0, c = 0;
    uint8_t t[6][6][6]{};
    void clear() { std::memset(t, 0, sizeof(t)); a = b = c = 0; }
    bool zero() const {
        for (int i = 0; i < a; i++)
            for (int j = 0; j < b; j++)
                for (int k = 0; k < c; k++)
                    if (t[i][j][k]) return false;
        return true;
    }
};

struct SmallDec {
    int r = 0;
    uint8_t u[8]{}, v[8]{}, w[8]{};
};

inline int rank_u8(const uint8_t* vec, int n, int bits) {
    uint8_t a[16];
    int m = 0;
    for (int i = 0; i < n; i++) if (vec[i]) a[m++] = vec[i];
    int r = 0;
    for (int bit = bits - 1; bit >= 0; bit--) {
        int piv = -1;
        for (int i = r; i < m; i++) if ((a[i] >> bit) & 1) { piv = i; break; }
        if (piv < 0) continue;
        std::swap(a[r], a[piv]);
        for (int i = 0; i < m; i++) if (i != r && ((a[i] >> bit) & 1)) a[i] ^= a[r];
        r++;
    }
    return r;
}

inline int flatten_rank_u(const SmallTen& T) {
    // a vectors of length b*c <= 36, pack into two uint32? use simple GE on byte rows of bits.
    // Represent each U-slice as a bitmask in uint64.
    uint64_t rows[6]{};
    for (int i = 0; i < T.a; i++) {
        uint64_t m = 0;
        int p = 0;
        for (int j = 0; j < T.b; j++)
            for (int k = 0; k < T.c; k++, p++)
                if (T.t[i][j][k]) m |= 1ull << p;
        rows[i] = m;
    }
    int r = 0, m = T.a;
    for (int col = 0; col < T.b * T.c; col++) {
        int piv = -1;
        for (int i = r; i < m; i++) if ((rows[i] >> col) & 1ull) { piv = i; break; }
        if (piv < 0) continue;
        std::swap(rows[r], rows[piv]);
        for (int i = 0; i < m; i++) if (i != r && ((rows[i] >> col) & 1ull)) rows[i] ^= rows[r];
        r++;
    }
    return r;
}

inline int flatten_rank_v(const SmallTen& T) {
    uint64_t rows[6]{};
    for (int j = 0; j < T.b; j++) {
        uint64_t m = 0; int p = 0;
        for (int i = 0; i < T.a; i++)
            for (int k = 0; k < T.c; k++, p++)
                if (T.t[i][j][k]) m |= 1ull << p;
        rows[j] = m;
    }
    int r = 0, m = T.b;
    for (int col = 0; col < T.a * T.c; col++) {
        int piv = -1;
        for (int i = r; i < m; i++) if ((rows[i] >> col) & 1ull) { piv = i; break; }
        if (piv < 0) continue;
        std::swap(rows[r], rows[piv]);
        for (int i = 0; i < m; i++) if (i != r && ((rows[i] >> col) & 1ull)) rows[i] ^= rows[r];
        r++;
    }
    return r;
}

inline int flatten_rank_w(const SmallTen& T) {
    uint64_t rows[6]{};
    for (int k = 0; k < T.c; k++) {
        uint64_t m = 0; int p = 0;
        for (int i = 0; i < T.a; i++)
            for (int j = 0; j < T.b; j++, p++)
                if (T.t[i][j][k]) m |= 1ull << p;
        rows[k] = m;
    }
    int r = 0, m = T.c;
    for (int col = 0; col < T.a * T.b; col++) {
        int piv = -1;
        for (int i = r; i < m; i++) if ((rows[i] >> col) & 1ull) { piv = i; break; }
        if (piv < 0) continue;
        std::swap(rows[r], rows[piv]);
        for (int i = 0; i < m; i++) if (i != r && ((rows[i] >> col) & 1ull)) rows[i] ^= rows[r];
        r++;
    }
    return r;
}

inline int max_flatten(const SmallTen& T) {
    return std::max(flatten_rank_u(T), std::max(flatten_rank_v(T), flatten_rank_w(T)));
}

inline void small_xor_term(SmallTen& T, uint8_t u, uint8_t v, uint8_t w) {
    for (int i = 0; i < T.a; i++) if ((u >> i) & 1)
        for (int j = 0; j < T.b; j++) if ((v >> j) & 1)
            for (int k = 0; k < T.c; k++) if ((w >> k) & 1)
                T.t[i][j][k] ^= 1;
}

inline bool first_nonzero(const SmallTen& T, int& i0, int& j0, int& k0) {
    for (int i = 0; i < T.a; i++)
        for (int j = 0; j < T.b; j++)
            for (int k = 0; k < T.c; k++)
                if (T.t[i][j][k]) { i0 = i; j0 = j; k0 = k; return true; }
    return false;
}

inline bool is_rank1(const SmallTen& T, uint8_t& u, uint8_t& v, uint8_t& w) {
    int i0, j0, k0;
    if (!first_nonzero(T, i0, j0, k0)) { u = v = w = 0; return true; }
    u = v = w = 0;
    for (int i = 0; i < T.a; i++) {
        bool nz = false;
        for (int j = 0; j < T.b && !nz; j++)
            for (int k = 0; k < T.c; k++) if (T.t[i][j][k]) nz = true;
        if (nz) u |= (uint8_t)(1u << i);
    }
    for (int j = 0; j < T.b; j++) {
        bool nz = false;
        for (int i = 0; i < T.a && !nz; i++)
            for (int k = 0; k < T.c; k++) if (T.t[i][j][k]) nz = true;
        if (nz) v |= (uint8_t)(1u << j);
    }
    for (int k = 0; k < T.c; k++) {
        bool nz = false;
        for (int i = 0; i < T.a && !nz; i++)
            for (int j = 0; j < T.b; j++) if (T.t[i][j][k]) nz = true;
        if (nz) w |= (uint8_t)(1u << k);
    }
    SmallTen R = T;
    small_xor_term(R, u, v, w);
    return R.zero();
}

// Exact search: find a decomposition with at most `target` terms.
inline bool small_rank_search(SmallTen T, int target, SmallDec& out, int& nodes, int node_limit) {
    if (++nodes > node_limit) return false;
    if (T.zero()) { out.r = 0; return true; }
    if (target <= 0) return false;
    int mf = max_flatten(T);
    if (mf > target) return false;
    if (target == 1 || mf <= 1) {
        uint8_t u, v, w;
        if (!is_rank1(T, u, v, w)) return false;
        if (!u) { out.r = 0; return true; }
        out.r = 1; out.u[0] = u; out.v[0] = v; out.w[0] = w;
        return true;
    }
    int i0 = 0, j0 = 0, k0 = 0;
    if (!first_nonzero(T, i0, j0, k0)) { out.r = 0; return true; }
    int umax = 1 << T.a, vmax = 1 << T.b, wmax = 1 << T.c;
    for (int u = 1; u < umax; u++) {
        if (((u >> i0) & 1) == 0) continue;
        for (int v = 1; v < vmax; v++) {
            if (((v >> j0) & 1) == 0) continue;
            for (int w = 1; w < wmax; w++) {
                if (((w >> k0) & 1) == 0) continue;
                SmallTen R = T;
                small_xor_term(R, (uint8_t)u, (uint8_t)v, (uint8_t)w);
                SmallDec sub{};
                if (small_rank_search(R, target - 1, sub, nodes, node_limit)) {
                    out = sub;
                    out.u[out.r] = (uint8_t)u;
                    out.v[out.r] = (uint8_t)v;
                    out.w[out.r] = (uint8_t)w;
                    out.r++;
                    return true;
                }
                if (nodes > node_limit) return false;
            }
        }
    }
    return false;
}

inline bool small_rank_heuristic(const SmallTen& T, int target, SmallDec& out, Rng& rng, int trials) {
    if (T.zero()) { out.r = 0; return true; }
    int umax = (1 << T.a) - 1, vmax = (1 << T.b) - 1, wmax = (1 << T.c) - 1;
    if (umax <= 0 || vmax <= 0 || wmax <= 0) return false;
    for (int tr = 0; tr < trials; tr++) {
        SmallTen R = T;
        SmallDec cand{};
        bool bad = false;
        for (int t = 0; t < target - 1; t++) {
            uint8_t u = (uint8_t)(1 + rng(umax));
            uint8_t v = (uint8_t)(1 + rng(vmax));
            uint8_t w = (uint8_t)(1 + rng(wmax));
            cand.u[cand.r] = u; cand.v[cand.r] = v; cand.w[cand.r] = w; cand.r++;
            small_xor_term(R, u, v, w);
        }
        uint8_t u, v, w;
        if (R.zero()) { out = cand; return cand.r <= target; }
        if (is_rank1(R, u, v, w) && u) {
            cand.u[cand.r] = u; cand.v[cand.r] = v; cand.w[cand.r] = w; cand.r++;
            out = cand;
            return true;
        }
        (void)bad;
    }
    return false;
}

// Build local bases and the small tensor of a subset.
struct LocalMap {
    int du = 0, dv = 0, dw = 0;
    uint16_t ub[6]{}, vb[6]{}, wb[6]{};
};

inline bool make_basis(const uint16_t* src, int k, uint16_t* basis, int& dim) {
    uint16_t tmp[8];
    int m = 0;
    for (int i = 0; i < k; i++) if (src[i]) tmp[m++] = src[i];
    dim = 0;
    for (int bit = 0; bit < 16; bit++) {
        int piv = -1;
        for (int i = dim; i < m; i++) if ((tmp[i] >> bit) & 1) { piv = i; break; }
        if (piv < 0) continue;
        std::swap(tmp[dim], tmp[piv]);
        for (int i = 0; i < m; i++) if (i != dim && ((tmp[i] >> bit) & 1)) tmp[i] ^= tmp[dim];
        dim++;
    }
    if (dim > 6) return false;
    for (int i = 0; i < dim; i++) basis[i] = tmp[i];
    return true;
}

inline bool coords_in_basis(uint16_t x, const uint16_t* basis, int dim, uint8_t& out) {
    // Solve basis combination = x. Basis is RREF-like but not necessarily on low bits.
    // Brute force for dim<=6.
    out = 0;
    int lim = 1 << dim;
    for (int m = 0; m < lim; m++) {
        uint16_t y = 0;
        for (int i = 0; i < dim; i++) if ((m >> i) & 1) y ^= basis[i];
        if (y == x) { out = (uint8_t)m; return true; }
    }
    return x == 0;
}

inline uint16_t from_coords(uint8_t c, const uint16_t* basis, int dim) {
    uint16_t y = 0;
    for (int i = 0; i < dim; i++) if ((c >> i) & 1) y ^= basis[i];
    return y;
}

inline bool subset_small_tensor(const Scheme& S, const int* idx, int k, SmallTen& T, LocalMap& M) {
    uint16_t us[8], vs[8], ws[8];
    for (int i = 0; i < k; i++) {
        us[i] = S.u[idx[i]]; vs[i] = S.v[idx[i]]; ws[i] = S.w[idx[i]];
    }
    if (!make_basis(us, k, M.ub, M.du)) return false;
    if (!make_basis(vs, k, M.vb, M.dv)) return false;
    if (!make_basis(ws, k, M.wb, M.dw)) return false;
    if (M.du == 0 || M.dv == 0 || M.dw == 0) {
        T.clear();
        return true;
    }
    T.clear();
    T.a = M.du; T.b = M.dv; T.c = M.dw;
    for (int t = 0; t < k; t++) {
        uint8_t cu, cv, cw;
        if (!coords_in_basis(us[t], M.ub, M.du, cu)) return false;
        if (!coords_in_basis(vs[t], M.vb, M.dv, cv)) return false;
        if (!coords_in_basis(ws[t], M.wb, M.dw, cw)) return false;
        small_xor_term(T, cu, cv, cw);
    }
    return true;
}

inline void apply_small_dec(Scheme& S, const int* idx, int k, const SmallDec& D, const LocalMap& M) {
    // Remove the k subset terms (high index first) and append D terms.
    int mark[MAXR]{};
    for (int i = 0; i < k; i++) mark[idx[i]] = 1;
    Scheme out{};
    for (int i = 0; i < S.r; i++) if (!mark[i]) {
        out.u[out.r] = S.u[i]; out.v[out.r] = S.v[i]; out.w[out.r] = S.w[i];
        out.r++;
    }
    for (int t = 0; t < D.r; t++) {
        uint16_t u = from_coords(D.u[t], M.ub, M.du);
        uint16_t v = from_coords(D.v[t], M.vb, M.dv);
        uint16_t w = from_coords(D.w[t], M.wb, M.dw);
        if (!u || !v || !w) continue;
        out.u[out.r] = u; out.v[out.r] = v; out.w[out.r] = w;
        out.r++;
    }
    S = out;
}

// Try to collapse one subset. Returns true if rank dropped.
inline bool try_collapse_subset(Scheme& S, const int* idx, int k, Rng& rng, int node_limit, bool heuristic) {
    SmallTen T;
    LocalMap M;
    if (!subset_small_tensor(S, idx, k, T, M)) return false;
    int mf = T.zero() ? 0 : max_flatten(T);
    if (mf >= k) return false; // cannot drop
    SmallDec D{};
    int nodes = 0;
    bool found = false;
    int target = k - 1;
    // Prefer exact search when the local tensor is small enough.
    int vol = M.du * M.dv * M.dw;
    bool exact_ok = (k <= 4) || (std::min(M.du, std::min(M.dv, M.dw)) <= 3 && vol <= 48) || (vol <= 27);
    if (exact_ok) found = small_rank_search(T, target, D, nodes, node_limit);
    if (!found && heuristic) found = small_rank_heuristic(T, target, D, rng, k <= 4 ? 400 : 800);
    if (!found) return false;
    if (D.r >= k) return false;
    Scheme backup = S;
    apply_small_dec(S, idx, k, D, M);
    full_reduce(S);
    if (S.r >= backup.r) { S = backup; return false; }
    return true;
}

// Scan subsets. For k=3 exhaustive; k=4 exhaustive if r small; else sampled.
inline int collapse_scan(Scheme& S, Rng& rng, int max_k, int sample5, int sample6, int node_limit) {
    int drops = 0;
    full_reduce(S);
    auto consider = [&](int* idx, int k, bool heur) {
        if (try_collapse_subset(S, idx, k, rng, node_limit, heur)) {
            drops++;
            return true;
        }
        return false;
    };

    bool again = true;
    int guard = 0;
    while (again && guard++ < 6) {
        again = false;
        int r = S.r;
        // k = 3 exhaustive
        for (int i = 0; i < r; i++)
            for (int j = i + 1; j < r; j++)
                for (int k = j + 1; k < r; k++) {
                    int idx[3] = {i, j, k};
                    if (consider(idx, 3, true)) { again = true; goto next_round; }
                }
        // k = 4
        if (max_k >= 4) {
            int r4 = S.r;
            bool exh = r4 <= 50;
            if (exh) {
                for (int a = 0; a < r4; a++)
                    for (int b = a + 1; b < r4; b++)
                        for (int c = b + 1; c < r4; c++)
                            for (int d = c + 1; d < r4; d++) {
                                int idx[4] = {a, b, c, d};
                                // cheap span filter: skip if all spans have dim 4 and we are sampling? exhaustive anyway
                                if (consider(idx, 4, false)) { again = true; goto next_round; }
                            }
            }
        }
        if (max_k >= 5) {
            for (int s = 0; s < sample5; s++) {
                int idx[5];
                // sample distinct
                for (int t = 0; t < 5; t++) {
                    int x;
                    bool ok;
                    do {
                        x = rng(S.r); ok = true;
                        for (int q = 0; q < t; q++) if (idx[q] == x) ok = false;
                    } while (!ok);
                    idx[t] = x;
                }
                std::sort(idx, idx + 5);
                int du = span_dim_u(S, idx, 5), dv = span_dim_v(S, idx, 5), dw = span_dim_w(S, idx, 5);
                bool small = (du <= 3 || dv <= 3 || dw <= 3);
                if (!small && (s & 3)) continue;
                if (consider(idx, 5, true)) { again = true; goto next_round; }
            }
        }
        if (max_k >= 6) {
            for (int s = 0; s < sample6; s++) {
                int idx[6];
                for (int t = 0; t < 6; t++) {
                    int x; bool ok;
                    do {
                        x = rng(S.r); ok = true;
                        for (int q = 0; q < t; q++) if (idx[q] == x) ok = false;
                    } while (!ok);
                    idx[t] = x;
                }
                std::sort(idx, idx + 6);
                int du = span_dim_u(S, idx, 6), dv = span_dim_v(S, idx, 6), dw = span_dim_w(S, idx, 6);
                if (!(du <= 3 || dv <= 3 || dw <= 3) && (s & 3)) continue;
                if (consider(idx, 6, true)) { again = true; goto next_round; }
            }
        }
        next_round:;
    }
    full_reduce(S);
    return drops;
}

// Same-rank rewrite of a small subset: replace k terms by a different k-term decomposition.
inline bool rewrite_subset_same_rank(Scheme& S, Rng& rng, int k) {
    if (S.r < k) return false;
    int idx[6];
    for (int t = 0; t < k; t++) {
        int x; bool ok;
        do {
            x = rng(S.r); ok = true;
            for (int q = 0; q < t; q++) if (idx[q] == x) ok = false;
        } while (!ok);
        idx[t] = x;
    }
    SmallTen T; LocalMap M;
    if (!subset_small_tensor(S, idx, k, T, M)) return false;
    if (T.zero()) return false;
    SmallDec D{};
    if (!small_rank_heuristic(T, k, D, rng, 200)) return false;
    if (D.r == 0 || D.r > k) return false;
    Scheme backup = S;
    apply_small_dec(S, idx, k, D, M);
    full_reduce(S);
    // accept even if rank stays, as long as the scheme changed
    if (S.r > backup.r) { S = backup; return false; }
    return true;
}

// ---------- isotropy ----------

struct Mat4 {
    uint16_t r[4]{}; // row bits, 4 bits each stored in low nibble
};

inline uint8_t mat4_rowbits(const Mat4& A, int i) { return (uint8_t)(A.r[i] & 15); }

inline Mat4 mat4_mul(const Mat4& A, const Mat4& B) {
    Mat4 C{};
    for (int i = 0; i < 4; i++) {
        uint8_t row = 0;
        for (int k = 0; k < 4; k++) if ((A.r[i] >> k) & 1) row ^= (uint8_t)(B.r[k] & 15);
        C.r[i] = row;
    }
    return C;
}

inline Mat4 mat4_T(const Mat4& A) {
    Mat4 C{};
    for (int i = 0; i < 4; i++)
        for (int j = 0; j < 4; j++)
            if ((A.r[i] >> j) & 1) C.r[j] |= (uint16_t)(1u << i);
    return C;
}

inline bool mat4_inv(const Mat4& A, Mat4& Inv) {
    uint8_t m[4], inv[4];
    for (int i = 0; i < 4; i++) { m[i] = (uint8_t)(A.r[i] & 15); inv[i] = (uint8_t)(1u << i); }
    for (int col = 0; col < 4; col++) {
        int piv = -1;
        for (int i = col; i < 4; i++) if ((m[i] >> col) & 1) { piv = i; break; }
        if (piv < 0) return false;
        std::swap(m[col], m[piv]); std::swap(inv[col], inv[piv]);
        for (int i = 0; i < 4; i++) if (i != col && ((m[i] >> col) & 1)) { m[i] ^= m[col]; inv[i] ^= inv[col]; }
    }
    for (int i = 0; i < 4; i++) Inv.r[i] = inv[i];
    return true;
}

inline Mat4 random_invertible(Rng& rng) {
    Mat4 A{}, Inv{};
    for (int tries = 0; tries < 1000; tries++) {
        for (int i = 0; i < 4; i++) A.r[i] = (uint16_t)(rng.u64() & 15u);
        if (mat4_inv(A, Inv)) return A;
    }
    Mat4 I{};
    for (int i = 0; i < 4; i++) I.r[i] = (uint16_t)(1u << i);
    return I;
}

inline uint16_t mat_from_factor(uint16_t f, Mat4& out) {
    for (int i = 0; i < 4; i++) {
        uint8_t row = 0;
        for (int j = 0; j < 4; j++) if ((f >> (i * 4 + j)) & 1) row |= (uint8_t)(1u << j);
        out.r[i] = row;
    }
    return f;
}

inline uint16_t factor_from_mat(const Mat4& A) {
    uint16_t f = 0;
    for (int i = 0; i < 4; i++)
        for (int j = 0; j < 4; j++)
            if ((A.r[i] >> j) & 1) f |= (uint16_t)(1u << (i * 4 + j));
    return f;
}

// Apply U' = X U Y^{-1}, V' = Y V Z^{-1}, W' = Z W X^{-1}. Returns false if Brent fails.
inline bool apply_isotropy_variant(Scheme& S, const Mat4& X, const Mat4& Y, const Mat4& Z, int variant) {
    Mat4 Xi, Yi, Zi;
    if (!mat4_inv(X, Xi) || !mat4_inv(Y, Yi) || !mat4_inv(Z, Zi)) return false;
    Scheme T = S;
    for (int s = 0; s < S.r; s++) {
        Mat4 U{}, V{}, W{};
        mat_from_factor(S.u[s], U);
        mat_from_factor(S.v[s], V);
        mat_from_factor(S.w[s], W);
        Mat4 Un{}, Vn{}, Wn{};
        // Verified action on the standard Brent convention:
        //   U' = X U Y,  V' = Y^{-1} V Z,  W' = X^{-T} W Z^{-T}.
        (void)variant;
        Un = mat4_mul(mat4_mul(X, U), Y);
        Vn = mat4_mul(mat4_mul(Yi, V), Z);
        Wn = mat4_mul(mat4_mul(mat4_T(Xi), W), mat4_T(Zi));
        T.u[s] = factor_from_mat(Un);
        T.v[s] = factor_from_mat(Vn);
        T.w[s] = factor_from_mat(Wn);
    }
    if (!scheme_equals_matmul(T)) return false;
    S = T;
    return true;
}

inline int g_isotropy_variant = -1;

inline bool detect_isotropy_variant(const Scheme& seed, Rng& rng) {
    Scheme S = seed;
    Mat4 X = random_invertible(rng), Y = random_invertible(rng), Z = random_invertible(rng);
    if (apply_isotropy_variant(S, X, Y, Z, 0)) {
        g_isotropy_variant = 0;
        return true;
    }
    return false;
}

inline bool random_isotropy(Scheme& S, Rng& rng) {
    if (g_isotropy_variant < 0) return false;
    Scheme T = S;
    Mat4 X = random_invertible(rng), Y = random_invertible(rng), Z = random_invertible(rng);
    if (!apply_isotropy_variant(T, X, Y, Z, g_isotropy_variant)) return false;
    S = T;
    return true;
}

inline double now_sec() {
    using clock = std::chrono::steady_clock;
    static auto t0 = clock::now();
    return std::chrono::duration<double>(clock::now() - t0).count();
}

inline std::string slurp_ok(const std::string& path) {
    std::ifstream in(path);
    std::stringstream ss; ss << in.rdbuf();
    return ss.str();
}
