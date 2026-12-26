// Higher-order multi-way collapse engine for GF(2) <4,4,4>.
// Exact 4-to-3 / 5-to-4 / 5-to-3 / 6-to-4 / 6-to-3 / 7-to-4 decisions via
// flattening restriction and bit-parallel rank tables, plus 47->48->49
// plus-transition walks biased toward low-dimensional term subspaces.
//
// Compile: g++ -O3 -march=native -fopenmp -std=c++20 -o collapse_engine collapse_engine.cpp

#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <dirent.h>
#include <fstream>
#include <mutex>
#include <omp.h>
#include <random>
#include <string>
#include <vector>

static constexpr int MAXR = 96;
static constexpr int MAXK = 8;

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

static double now_sec() {
    using clock = std::chrono::steady_clock;
    static auto t0 = clock::now();
    return std::chrono::duration<double>(clock::now() - t0).count();
}

static int pop16(uint16_t x) { return __builtin_popcount((unsigned)x); }

// ---------------- I/O ----------------

static bool load_sch(const std::string& path, Scheme& S) {
    std::ifstream in(path);
    if (!in) return false;
    S = Scheme{};
    std::string line;
    while (std::getline(in, line)) {
        if (line.empty() || line[0] == '#') continue;
        if (line.rfind("GF2SCH", 0) == 0) continue;
        unsigned uu = 0, vv = 0, ww = 0;
        if (std::sscanf(line.c_str(), "%x %x %x", &uu, &vv, &ww) != 3) return false;
        if (S.r >= MAXR) return false;
        if (!uu || !vv || !ww) continue;
        S.u[S.r] = (uint16_t)uu;
        S.v[S.r] = (uint16_t)vv;
        S.w[S.r] = (uint16_t)ww;
        S.r++;
    }
    return S.r > 0;
}

static bool save_sch(const std::string& path, const Scheme& S, const std::string& comment) {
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

static void save_json_scheme(const std::string& path, const Scheme& S, const std::string& note) {
    std::ofstream out(path);
    out << "{\n  \"m\": 4, \"n\": 4, \"p\": 4, \"field\": \"Z2\", \"rank\": " << S.r
        << ", \"convention\": \"standard\",\n  \"terms\": [\n";
    for (int s = 0; s < S.r; s++) {
        out << "    [" << S.u[s] << ", " << S.v[s] << ", " << S.w[s] << "]"
            << (s + 1 == S.r ? "\n" : ",\n");
    }
    out << "  ],\n  \"meta\": {\"note\": \"" << note << "\"}\n}\n";
}

static std::vector<std::string> list_sch(const std::string& dir) {
    std::vector<std::string> out;
    DIR* d = opendir(dir.c_str());
    if (!d) return out;
    while (auto* e = readdir(d)) {
        std::string n = e->d_name;
        if (n.size() > 4 && n.substr(n.size() - 4) == ".sch") out.push_back(dir + "/" + n);
    }
    closedir(d);
    std::sort(out.begin(), out.end());
    return out;
}

// ---------------- Brent ----------------

struct Tensor {
    uint16_t s[16][16]{};
    void clear() { std::memset(s, 0, sizeof(s)); }
    void xor_term(uint16_t u, uint16_t v, uint16_t w) {
        for (int i = 0; i < 16; i++) if ((u >> i) & 1)
            for (int j = 0; j < 16; j++) if ((v >> j) & 1)
                s[i][j] ^= w;
    }
};

static void matmul_tensor(Tensor& T) {
    T.clear();
    for (int i = 0; i < 4; i++)
        for (int j = 0; j < 4; j++)
            for (int l = 0; l < 4; l++) {
                int ij = i * 4 + j;
                int kl = j * 4 + l;
                int ab = i * 4 + l;
                T.s[ij][kl] ^= (uint16_t)(1u << ab);
            }
}

static void scheme_tensor(const Scheme& S, Tensor& T) {
    T.clear();
    for (int t = 0; t < S.r; t++) T.xor_term(S.u[t], S.v[t], S.w[t]);
}

static int brent_failures(const Scheme& S) {
    Tensor A, B;
    scheme_tensor(S, A);
    matmul_tensor(B);
    int bad = 0;
    for (int i = 0; i < 16; i++)
        for (int j = 0; j < 16; j++)
            bad += pop16((uint16_t)(A.s[i][j] ^ B.s[i][j]));
    return bad;
}

static bool scheme_equals_matmul(const Scheme& S) { return brent_failures(S) == 0; }

// ---------------- GF(2) rank ----------------

static int rank16_abort(const uint16_t* cols, int n, int limit) {
    // Incremental basis insertion. Abort as soon as rank exceeds limit, without
    // scanning the remaining columns.
    uint16_t basis[16];
    int piv[16];
    int r = 0;
    for (int i = 0; i < n; i++) {
        uint16_t x = cols[i];
        if (!x) continue;
        for (int b = 0; b < r; b++) if ((x >> piv[b]) & 1) x ^= basis[b];
        if (!x) continue;
        int bit = __builtin_ctz((unsigned)x);
        // Keep the stored basis reduced against the new pivot.
        for (int b = 0; b < r; b++) if ((basis[b] >> bit) & 1) basis[b] ^= x;
        basis[r] = x;
        piv[r] = bit;
        r++;
        if (r > limit) return r;
    }
    return r;
}

static int span_basis16(const uint16_t* cols, int n, uint16_t* basis) {
    uint16_t a[256];
    int m = 0;
    for (int i = 0; i < n; i++) if (cols[i]) a[m++] = cols[i];
    int r = 0;
    for (int bit = 0; bit < 16 && r < m; bit++) {
        int piv = -1;
        for (int i = r; i < m; i++) if ((a[i] >> bit) & 1) { piv = i; break; }
        if (piv < 0) continue;
        std::swap(a[r], a[piv]);
        uint16_t pv = a[r];
        for (int i = 0; i < m; i++) if (i != r && ((a[i] >> bit) & 1)) a[i] ^= pv;
        r++;
    }
    for (int i = 0; i < r; i++) basis[i] = a[i];
    return r;
}

static int rank_bits_k(const uint16_t* vec, int n) {
    uint16_t a[MAXK];
    int m = 0;
    for (int i = 0; i < n; i++) if (vec[i]) a[m++] = vec[i];
    int r = 0;
    for (int bit = 0; bit < 16 && r < m; bit++) {
        int piv = -1;
        for (int i = r; i < m; i++) if ((a[i] >> bit) & 1) { piv = i; break; }
        if (piv < 0) continue;
        std::swap(a[r], a[piv]);
        for (int i = 0; i < m; i++) if (i != r && ((a[i] >> bit) & 1)) a[i] ^= a[r];
        r++;
    }
    return r;
}

static int subset_dim_sum(const Scheme& S, const int* idx, int k) {
    uint16_t uu[MAXK], vv[MAXK], ww[MAXK];
    for (int i = 0; i < k; i++) {
        uu[i] = S.u[idx[i]];
        vv[i] = S.v[idx[i]];
        ww[i] = S.w[idx[i]];
    }
    return rank_bits_k(uu, k) + rank_bits_k(vv, k) + rank_bits_k(ww, k);
}

// ---------------- pairwise / cluster reduce ----------------

static void drop_zeros(Scheme& S) {
    int n = 0;
    for (int i = 0; i < S.r; i++) {
        if (S.u[i] && S.v[i] && S.w[i]) {
            S.u[n] = S.u[i]; S.v[n] = S.v[i]; S.w[n] = S.w[i];
            n++;
        }
    }
    S.r = n;
}

static void pairwise_reduce(Scheme& S) {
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

struct Mat16 { uint16_t row[16]{}; };

static int mat16_rank1_decomp(Mat16 M, uint16_t* left, uint16_t* right) {
    int r = 0;
    while (r < 16) {
        int pr = -1, pc = -1;
        for (int i = 0; i < 16 && pr < 0; i++)
            if (M.row[i]) { pr = i; pc = __builtin_ctz(M.row[i]); }
        if (pr < 0) break;
        uint16_t L = 0, R = M.row[pr];
        for (int i = 0; i < 16; i++) if ((M.row[i] >> pc) & 1) L |= (uint16_t)(1u << i);
        left[r] = L; right[r] = R;
        for (int i = 0; i < 16; i++) if ((L >> i) & 1) M.row[i] ^= R;
        r++;
    }
    return r;
}

static bool cluster_collapse(Scheme& S) {
    pairwise_reduce(S);
    bool any = false;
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
    }
    drop_zeros(S);
    return any;
}

static void full_reduce(Scheme& S) {
    for (int i = 0; i < 8; i++) {
        int before = S.r;
        pairwise_reduce(S);
        cluster_collapse(S);
        pairwise_reduce(S);
        if (S.r == before) break;
    }
}

// ---------------- flips / plus ----------------

static bool try_flip(Scheme& S, int i, int j, int mode) {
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

static bool random_flip(Scheme& S, Rng& rng) {
    if (S.r < 2) return false;
    for (int tries = 0; tries < 80; tries++) {
        int i = rng(S.r), j = rng(S.r);
        if (i == j) continue;
        int mode = rng(3);
        if (try_flip(S, i, j, mode)) return true;
    }
    // Exhaustive fallback: rank-48/49 plus images usually have shared factors,
    // but a random sample can miss them.
    int seen = 0, bi = -1, bj = -1, bm = -1;
    for (int i = 0; i < S.r; i++) {
        for (int j = i + 1; j < S.r; j++) {
            for (int mode = 0; mode < 3; mode++) {
                bool share = (mode == 0 && S.u[i] == S.u[j]) ||
                             (mode == 1 && S.v[i] == S.v[j]) ||
                             (mode == 2 && S.w[i] == S.w[j]);
                if (!share) continue;
                seen++;
                if (rng(seen) == 0) { bi = i; bj = j; bm = mode; }
            }
        }
    }
    if (bi < 0) return false;
    return try_flip(S, bi, bj, bm);
}

// Arai plus: two terms -> three terms, rank +1. Preserves the tensor.
static bool plus_arai(Scheme& S, Rng& rng) {
    if (S.r + 1 > MAXR || S.r < 2) return false;
    for (int tries = 0; tries < 64; tries++) {
        int i = rng(S.r), j = rng(S.r);
        if (i == j) continue;
        uint16_t u1 = S.u[i], v1 = S.v[i], w1 = S.w[i];
        uint16_t u2 = S.u[j], v2 = S.v[j], w2 = S.w[j];
        if (u1 == u2 || v1 == v2 || w1 == w2) continue;
        int mode = rng(3);
        uint16_t nu0, nv0, nw0, nu1, nv1, nw1, nu2, nv2, nw2;
        if (mode == 0) {
            nu0 = u1; nv0 = (uint16_t)(v1 ^ v2); nw0 = w1;
            nu1 = u1; nv1 = v2; nw1 = (uint16_t)(w1 ^ w2);
            nu2 = (uint16_t)(u1 ^ u2); nv2 = v2; nw2 = w2;
        } else if (mode == 1) {
            nu0 = (uint16_t)(u1 ^ u2); nv0 = v1; nw0 = w1;
            nu1 = u2; nv1 = v1; nw1 = (uint16_t)(w1 ^ w2);
            nu2 = u2; nv2 = (uint16_t)(v1 ^ v2); nw2 = w2;
        } else {
            nu0 = (uint16_t)(u1 ^ u2); nv0 = v1; nw0 = w1;
            nu1 = u2; nv1 = (uint16_t)(v1 ^ v2); nw1 = w1;
            nu2 = u2; nv2 = v2; nw2 = (uint16_t)(w1 ^ w2);
        }
        if (!nu0 || !nv0 || !nw0 || !nu1 || !nv1 || !nw1 || !nu2 || !nv2 || !nw2) continue;
        S.u[i] = nu0; S.v[i] = nv0; S.w[i] = nw0;
        S.u[j] = nu1; S.v[j] = nv1; S.w[j] = nw1;
        S.u[S.r] = nu2; S.v[S.r] = nv2; S.w[S.r] = nw2;
        S.r++;
        return true;
    }
    return false;
}

static bool split_term(Scheme& S, Rng& rng) {
    if (S.r + 1 > MAXR || S.r < 1) return false;
    int i = rng(S.r);
    int axis = rng(3);
    uint16_t mask;
    if (axis == 0) {
        do { mask = rng.nz16(); } while (mask == S.u[i]);
        uint16_t u = S.u[i], v = S.v[i], w = S.w[i];
        S.u[i] = mask;
        S.u[S.r] = (uint16_t)(u ^ mask); S.v[S.r] = v; S.w[S.r] = w;
    } else if (axis == 1) {
        do { mask = rng.nz16(); } while (mask == S.v[i]);
        uint16_t u = S.u[i], v = S.v[i], w = S.w[i];
        S.v[i] = mask;
        S.u[S.r] = u; S.v[S.r] = (uint16_t)(v ^ mask); S.w[S.r] = w;
    } else {
        do { mask = rng.nz16(); } while (mask == S.w[i]);
        uint16_t u = S.u[i], v = S.v[i], w = S.w[i];
        S.w[i] = mask;
        S.u[S.r] = u; S.v[S.r] = v; S.w[S.r] = (uint16_t)(w ^ mask);
    }
    S.r++;
    return true;
}

// ---------------- isotropy ----------------

struct Mat4 { uint16_t r[4]{}; };

static Mat4 mat4_mul(const Mat4& A, const Mat4& B) {
    Mat4 C{};
    for (int i = 0; i < 4; i++) {
        uint8_t row = 0;
        for (int k = 0; k < 4; k++) if ((A.r[i] >> k) & 1) row ^= (uint8_t)(B.r[k] & 15);
        C.r[i] = row;
    }
    return C;
}

static Mat4 mat4_T(const Mat4& A) {
    Mat4 C{};
    for (int i = 0; i < 4; i++)
        for (int j = 0; j < 4; j++)
            if ((A.r[i] >> j) & 1) C.r[j] |= (uint16_t)(1u << i);
    return C;
}

static bool mat4_inv(const Mat4& A, Mat4& Inv) {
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

static Mat4 random_invertible(Rng& rng) {
    Mat4 A{}, Inv{};
    for (int tries = 0; tries < 1000; tries++) {
        for (int i = 0; i < 4; i++) A.r[i] = (uint16_t)(rng.u64() & 15u);
        if (mat4_inv(A, Inv)) return A;
    }
    Mat4 I{};
    for (int i = 0; i < 4; i++) I.r[i] = (uint16_t)(1u << i);
    return I;
}

static void mat_from_factor(uint16_t f, Mat4& out) {
    for (int i = 0; i < 4; i++) {
        uint8_t row = 0;
        for (int j = 0; j < 4; j++) if ((f >> (i * 4 + j)) & 1) row |= (uint8_t)(1u << j);
        out.r[i] = row;
    }
}

static uint16_t factor_from_mat(const Mat4& A) {
    uint16_t f = 0;
    for (int i = 0; i < 4; i++)
        for (int j = 0; j < 4; j++)
            if ((A.r[i] >> j) & 1) f |= (uint16_t)(1u << (i * 4 + j));
    return f;
}

static bool apply_isotropy(Scheme& S, const Mat4& X, const Mat4& Y, const Mat4& Z) {
    Mat4 Xi, Yi, Zi;
    if (!mat4_inv(X, Xi) || !mat4_inv(Y, Yi) || !mat4_inv(Z, Zi)) return false;
    Scheme T = S;
    for (int s = 0; s < S.r; s++) {
        Mat4 U{}, V{}, W{};
        mat_from_factor(S.u[s], U);
        mat_from_factor(S.v[s], V);
        mat_from_factor(S.w[s], W);
        Mat4 Un = mat4_mul(mat4_mul(X, U), Y);
        Mat4 Vn = mat4_mul(mat4_mul(Yi, V), Z);
        Mat4 Wn = mat4_mul(mat4_mul(mat4_T(Xi), W), mat4_T(Zi));
        T.u[s] = factor_from_mat(Un);
        T.v[s] = factor_from_mat(Vn);
        T.w[s] = factor_from_mat(Wn);
    }
    if (!scheme_equals_matmul(T)) return false;
    S = T;
    return true;
}

static bool random_isotropy(Scheme& S, Rng& rng) {
    Scheme T = S;
    if (!apply_isotropy(T, random_invertible(rng), random_invertible(rng), random_invertible(rng)))
        return false;
    S = T;
    return true;
}

// ---------------- local tensors and exact rank ----------------

struct Ten4 {
    int a = 0, b = 0, c = 0;
    uint8_t t[4][4][4]{};
    void clear() { std::memset(t, 0, sizeof(t)); a = b = c = 0; }
    bool zero() const {
        for (int i = 0; i < a; i++)
            for (int j = 0; j < b; j++)
                for (int k = 0; k < c; k++)
                    if (t[i][j][k]) return false;
        return true;
    }
};

struct LocalDec {
    int r = 0;
    uint8_t u[8]{}, v[8]{}, w[8]{};
};

static uint32_t pack333(const Ten4& T) {
    uint32_t x = 0;
    for (int i = 0; i < 3; i++)
        for (int j = 0; j < 3; j++)
            for (int k = 0; k < 3; k++)
                if (i < T.a && j < T.b && k < T.c && T.t[i][j][k])
                    x |= 1u << (i * 9 + j * 3 + k);
    return x;
}

static uint64_t pack444(const Ten4& T) {
    uint64_t x = 0;
    for (int i = 0; i < 4; i++)
        for (int j = 0; j < 4; j++)
            for (int k = 0; k < 4; k++)
                if (i < T.a && j < T.b && k < T.c && T.t[i][j][k])
                    x |= 1ull << (i * 16 + j * 4 + k);
    return x;
}

static Ten4 unpack333(uint32_t x) {
    Ten4 T; T.a = T.b = T.c = 3;
    for (int i = 0; i < 3; i++)
        for (int j = 0; j < 3; j++)
            for (int k = 0; k < 3; k++)
                T.t[i][j][k] = (uint8_t)((x >> (i * 9 + j * 3 + k)) & 1u);
    return T;
}

static Ten4 unpack444(uint64_t x) {
    Ten4 T; T.a = T.b = T.c = 4;
    for (int i = 0; i < 4; i++)
        for (int j = 0; j < 4; j++)
            for (int k = 0; k < 4; k++)
                T.t[i][j][k] = (uint8_t)((x >> (i * 16 + j * 4 + k)) & 1ull);
    return T;
}

static uint32_t r1_333(int u, int v, int w) {
    uint32_t x = 0;
    for (int i = 0; i < 3; i++) if ((u >> i) & 1)
        for (int j = 0; j < 3; j++) if ((v >> j) & 1)
            for (int k = 0; k < 3; k++) if ((w >> k) & 1)
                x |= 1u << (i * 9 + j * 3 + k);
    return x;
}

static uint64_t r1_444(int u, int v, int w) {
    uint64_t x = 0;
    for (int i = 0; i < 4; i++) if ((u >> i) & 1)
        for (int j = 0; j < 4; j++) if ((v >> j) & 1)
            for (int k = 0; k < 4; k++) if ((w >> k) & 1)
                x |= 1ull << (i * 16 + j * 4 + k);
    return x;
}

static uint32_t R1_333[512];
static uint8_t R1_333_U[512], R1_333_V[512], R1_333_W[512];
static int NR1_333 = 0;
static uint64_t R1_444[4096];
static uint8_t R1_444_U[4096], R1_444_V[4096], R1_444_W[4096];
static int NR1_444 = 0;
static uint64_t RANK2_333[1 << 21];
static uint64_t RANK3_333[1 << 21];

static void rank2_set(uint32_t x) { RANK2_333[x >> 6] |= 1ull << (x & 63); }
static bool rank2_get(uint32_t x) { return (RANK2_333[x >> 6] >> (x & 63)) & 1ull; }
static void rank3_set(uint32_t x) { RANK3_333[x >> 6] |= 1ull << (x & 63); }
static bool rank3_get(uint32_t x) { return (RANK3_333[x >> 6] >> (x & 63)) & 1ull; }

static void init_rank_tables() {
    NR1_333 = 0;
    for (int u = 1; u < 8; u++)
        for (int v = 1; v < 8; v++)
            for (int w = 1; w < 8; w++) {
                R1_333[NR1_333] = r1_333(u, v, w);
                R1_333_U[NR1_333] = (uint8_t)u;
                R1_333_V[NR1_333] = (uint8_t)v;
                R1_333_W[NR1_333] = (uint8_t)w;
                NR1_333++;
            }
    std::memset(RANK2_333, 0, sizeof(RANK2_333));
    std::memset(RANK3_333, 0, sizeof(RANK3_333));
    rank2_set(0); rank3_set(0);
    for (int i = 0; i < NR1_333; i++) { rank2_set(R1_333[i]); rank3_set(R1_333[i]); }
    for (int i = 0; i < NR1_333; i++)
        for (int j = i; j < NR1_333; j++) {
            uint32_t y = R1_333[i] ^ R1_333[j];
            rank2_set(y); rank3_set(y);
        }
    for (int i = 0; i < NR1_333; i++)
        for (int j = i; j < NR1_333; j++) {
            uint32_t ij = R1_333[i] ^ R1_333[j];
            for (int k = j; k < NR1_333; k++)
                rank3_set(ij ^ R1_333[k]);
        }

    NR1_444 = 0;
    for (int u = 1; u < 16; u++)
        for (int v = 1; v < 16; v++)
            for (int w = 1; w < 16; w++) {
                R1_444[NR1_444] = r1_444(u, v, w);
                R1_444_U[NR1_444] = (uint8_t)u;
                R1_444_V[NR1_444] = (uint8_t)v;
                R1_444_W[NR1_444] = (uint8_t)w;
                NR1_444++;
            }
}

static int flatten_u4(const Ten4& T) {
    uint16_t cols[16]{};
    int n = 0;
    for (int j = 0; j < T.b; j++)
        for (int k = 0; k < T.c; k++) {
            uint16_t col = 0;
            for (int i = 0; i < T.a; i++) if (T.t[i][j][k]) col |= (uint16_t)(1u << i);
            if (col) cols[n++] = col;
        }
    return rank16_abort(cols, n, 16);
}
static int flatten_v4(const Ten4& T) {
    uint16_t cols[16]{};
    int n = 0;
    for (int i = 0; i < T.a; i++)
        for (int k = 0; k < T.c; k++) {
            uint16_t col = 0;
            for (int j = 0; j < T.b; j++) if (T.t[i][j][k]) col |= (uint16_t)(1u << j);
            if (col) cols[n++] = col;
        }
    return rank16_abort(cols, n, 16);
}
static int flatten_w4(const Ten4& T) {
    uint16_t cols[16]{};
    int n = 0;
    for (int i = 0; i < T.a; i++)
        for (int j = 0; j < T.b; j++) {
            uint16_t col = 0;
            for (int k = 0; k < T.c; k++) if (T.t[i][j][k]) col |= (uint16_t)(1u << k);
            if (col) cols[n++] = col;
        }
    return rank16_abort(cols, n, 16);
}
static int max_flatten4(const Ten4& T) {
    return std::max(flatten_u4(T), std::max(flatten_v4(T), flatten_w4(T)));
}

static int slice_rank_u4(const Ten4& T, int i) {
    uint16_t rows[4]{};
    for (int j = 0; j < T.b; j++)
        for (int k = 0; k < T.c; k++)
            if (T.t[i][j][k]) rows[j] |= (uint16_t)(1u << k);
    return rank16_abort(rows, T.b, 16);
}
static int max_slice_rank4(const Ten4& T) {
    int m = 0;
    for (int i = 0; i < T.a; i++) m = std::max(m, slice_rank_u4(T, i));
    // V-slices
    for (int j = 0; j < T.b; j++) {
        uint16_t rows[4]{};
        for (int i = 0; i < T.a; i++)
            for (int k = 0; k < T.c; k++)
                if (T.t[i][j][k]) rows[i] |= (uint16_t)(1u << k);
        m = std::max(m, rank16_abort(rows, T.a, 16));
    }
    for (int k = 0; k < T.c; k++) {
        uint16_t rows[4]{};
        for (int i = 0; i < T.a; i++)
            for (int j = 0; j < T.b; j++)
                if (T.t[i][j][k]) rows[i] |= (uint16_t)(1u << j);
        m = std::max(m, rank16_abort(rows, T.a, 16));
    }
    return m;
}

static bool is_rank1_333(uint32_t x, uint8_t& u, uint8_t& v, uint8_t& w) {
    if (!x) { u = v = w = 0; return true; }
    Ten4 T = unpack333(x);
    u = v = w = 0;
    for (int i = 0; i < 3; i++) {
        bool nz = false;
        for (int j = 0; j < 3 && !nz; j++)
            for (int k = 0; k < 3; k++) if (T.t[i][j][k]) nz = true;
        if (nz) u |= (uint8_t)(1u << i);
    }
    for (int j = 0; j < 3; j++) {
        bool nz = false;
        for (int i = 0; i < 3 && !nz; i++)
            for (int k = 0; k < 3; k++) if (T.t[i][j][k]) nz = true;
        if (nz) v |= (uint8_t)(1u << j);
    }
    for (int k = 0; k < 3; k++) {
        bool nz = false;
        for (int i = 0; i < 3 && !nz; i++)
            for (int j = 0; j < 3; j++) if (T.t[i][j][k]) nz = true;
        if (nz) w |= (uint8_t)(1u << k);
    }
    return r1_333(u, v, w) == x;
}

static bool decompose333_le2(uint32_t x, LocalDec& D) {
    D.r = 0;
    if (!x) return true;
    uint8_t u, v, w;
    if (is_rank1_333(x, u, v, w) && u) {
        D.u[0] = u; D.v[0] = v; D.w[0] = w; D.r = 1;
        return true;
    }
    if (!rank2_get(x)) return false;
    for (int i = 0; i < NR1_333; i++) {
        uint32_t y = x ^ R1_333[i];
        if (is_rank1_333(y, u, v, w) && u) {
            D.u[0] = R1_333_U[i]; D.v[0] = R1_333_V[i]; D.w[0] = R1_333_W[i];
            D.u[1] = u; D.v[1] = v; D.w[1] = w; D.r = 2;
            return true;
        }
    }
    return false;
}

static bool decompose333_le3(uint32_t x, LocalDec& D) {
    if (decompose333_le2(x, D)) return true;
    if (!rank3_get(x)) return false;
    for (int i = 0; i < NR1_333; i++) {
        LocalDec sub{};
        if (decompose333_le2(x ^ R1_333[i], sub)) {
            D.u[0] = R1_333_U[i]; D.v[0] = R1_333_V[i]; D.w[0] = R1_333_W[i];
            for (int t = 0; t < sub.r; t++) {
                D.u[t + 1] = sub.u[t]; D.v[t + 1] = sub.v[t]; D.w[t + 1] = sub.w[t];
            }
            D.r = sub.r + 1;
            return D.r <= 3;
        }
    }
    return false;
}

static bool rank333_le4(uint32_t x) {
    if (rank3_get(x)) return true;
    for (int i = 0; i < NR1_333; i++) if (rank3_get(x ^ R1_333[i])) return true;
    return false;
}

static bool decompose333_le4(uint32_t x, LocalDec& D) {
    if (decompose333_le3(x, D)) return true;
    for (int i = 0; i < NR1_333; i++) {
        LocalDec sub{};
        if (decompose333_le3(x ^ R1_333[i], sub) && sub.r <= 3) {
            D.u[0] = R1_333_U[i]; D.v[0] = R1_333_V[i]; D.w[0] = R1_333_W[i];
            for (int t = 0; t < sub.r; t++) {
                D.u[t + 1] = sub.u[t]; D.v[t + 1] = sub.v[t]; D.w[t + 1] = sub.w[t];
            }
            D.r = sub.r + 1;
            return D.r <= 4;
        }
    }
    return false;
}

static bool restrict_to_333(const Ten4& T, Ten4& out) {
    int ru = flatten_u4(T), rv = flatten_v4(T), rw = flatten_w4(T);
    if (ru > 3 || rv > 3 || rw > 3) return false;
    // Build bases from flattening columns of T.
    uint16_t ucols[16], vcols[16], wcols[16];
    int nu = 0, nv = 0, nw = 0;
    for (int j = 0; j < T.b; j++)
        for (int k = 0; k < T.c; k++) {
            uint16_t col = 0;
            for (int i = 0; i < T.a; i++) if (T.t[i][j][k]) col |= (uint16_t)(1u << i);
            if (col) ucols[nu++] = col;
        }
    for (int i = 0; i < T.a; i++)
        for (int k = 0; k < T.c; k++) {
            uint16_t col = 0;
            for (int j = 0; j < T.b; j++) if (T.t[i][j][k]) col |= (uint16_t)(1u << j);
            if (col) vcols[nv++] = col;
        }
    for (int i = 0; i < T.a; i++)
        for (int j = 0; j < T.b; j++) {
            uint16_t col = 0;
            for (int k = 0; k < T.c; k++) if (T.t[i][j][k]) col |= (uint16_t)(1u << k);
            if (col) wcols[nw++] = col;
        }
    uint16_t ub[4], vb[4], wb[4];
    ru = span_basis16(ucols, nu, ub);
    rv = span_basis16(vcols, nv, vb);
    rw = span_basis16(wcols, nw, wb);
    if (ru > 3 || rv > 3 || rw > 3) return false;
    // Embed original axes into the <=3 bases by solving coordinates of each standard axis
    // that appears. Since T already lives in at most 4 dimensions, brute-force coords.
    auto coords = [](uint16_t x, const uint16_t* b, int d, uint8_t& c) -> bool {
        int lim = 1 << d;
        for (int m = 0; m < lim; m++) {
            uint16_t y = 0;
            for (int i = 0; i < d; i++) if ((m >> i) & 1) y ^= b[i];
            if (y == x) { c = (uint8_t)m; return true; }
        }
        return x == 0;
    };
    out.clear();
    out.a = std::max(ru, 1); out.b = std::max(rv, 1); out.c = std::max(rw, 1);
    if (T.zero()) { out.clear(); return true; }
    // Re-express T in the flattening bases by dual contraction on the small axes.
    auto duals = [](const uint16_t* b, int d, uint16_t* dual) -> bool {
        if (d == 0) return true;
        uint16_t rows[4];
        for (int i = 0; i < d; i++) rows[i] = b[i];
        int piv[4];
        int row = 0;
        uint16_t tmp[4];
        for (int i = 0; i < d; i++) tmp[i] = rows[i];
        for (int col = 0; col < 16 && row < d; col++) {
            int sel = -1;
            for (int i = row; i < d; i++) if ((tmp[i] >> col) & 1) { sel = i; break; }
            if (sel < 0) continue;
            std::swap(tmp[row], tmp[sel]);
            for (int i = 0; i < d; i++) if (i != row && ((tmp[i] >> col) & 1)) tmp[i] ^= tmp[row];
            piv[row++] = col;
        }
        if (row != d) return false;
        // pivot minor P[j][t] = bit piv[t] of original basis[j]
        uint8_t P[4][4]{}, Inv[4][4]{};
        for (int j = 0; j < d; j++)
            for (int t = 0; t < d; t++)
                P[j][t] = (uint8_t)((b[j] >> piv[t]) & 1);
        for (int i = 0; i < d; i++) Inv[i][i] = 1;
        for (int col = 0; col < d; col++) {
            int sel = -1;
            for (int i = col; i < d; i++) if (P[i][col]) { sel = i; break; }
            if (sel < 0) return false;
            if (sel != col) {
                for (int t = 0; t < d; t++) { std::swap(P[col][t], P[sel][t]); std::swap(Inv[col][t], Inv[sel][t]); }
            }
            for (int i = 0; i < d; i++) if (i != col && P[i][col]) {
                for (int t = 0; t < d; t++) { P[i][t] ^= P[col][t]; Inv[i][t] ^= Inv[col][t]; }
            }
        }
        for (int i = 0; i < d; i++) {
            dual[i] = 0;
            for (int t = 0; t < d; t++) if (Inv[t][i]) dual[i] |= (uint16_t)(1u << piv[t]);
        }
        return true;
    };
    uint16_t du[4]{}, dv[4]{}, dw[4]{};
    if (ru && !duals(ub, ru, du)) return false;
    if (rv && !duals(vb, rv, dv)) return false;
    if (rw && !duals(wb, rw, dw)) return false;
    out.clear();
    out.a = ru; out.b = rv; out.c = rw;
    for (int i = 0; i < ru; i++)
        for (int j = 0; j < rv; j++)
            for (int k = 0; k < rw; k++) {
                int bit = 0;
                for (int a = 0; a < T.a; a++) if ((du[i] >> a) & 1)
                    for (int b = 0; b < T.b; b++) if ((dv[j] >> b) & 1)
                        for (int c = 0; c < T.c; c++) if ((dw[k] >> c) & 1)
                            bit ^= T.t[a][b][c];
                out.t[i][j][k] = (uint8_t)bit;
            }
    (void)coords;
    return true;
}

static bool tensor_rank_le(const Ten4& T, int target, LocalDec& D, bool want_dec) {
    D.r = 0;
    if (T.zero()) return true;
    int mf = max_flatten4(T);
    if (mf > target) return false;
    if (max_slice_rank4(T) > target) return false;
    if (target <= 3 || mf <= 3) {
        Ten4 R;
        if (!restrict_to_333(T, R)) return false;
        uint32_t x = pack333(R);
        if (target <= 3) {
            if (!rank3_get(x)) return false;
            if (!want_dec) return true;
            LocalDec loc{};
            if (!decompose333_le3(x, loc)) return false;
            // map 333 coords back through restrict bases: rebuild bases
            // We stored R in flattening bases of T, whose axes are already the restricted coords
            // if T itself had dims <=3. restrict_to_333 rewrites into flattening bases, so
            // local factors are in those bases. Caller of tensor_rank_le expects factors in
            // T's own axes. Convert by expanding restricted coords through the same bases.
            uint16_t ucols[16], vcols[16], wcols[16];
            int nu = 0, nv = 0, nw = 0;
            for (int j = 0; j < T.b; j++)
                for (int k = 0; k < T.c; k++) {
                    uint16_t col = 0;
                    for (int i = 0; i < T.a; i++) if (T.t[i][j][k]) col |= (uint16_t)(1u << i);
                    if (col) ucols[nu++] = col;
                }
            for (int i = 0; i < T.a; i++)
                for (int k = 0; k < T.c; k++) {
                    uint16_t col = 0;
                    for (int j = 0; j < T.b; j++) if (T.t[i][j][k]) col |= (uint16_t)(1u << j);
                    if (col) vcols[nv++] = col;
                }
            for (int i = 0; i < T.a; i++)
                for (int j = 0; j < T.b; j++) {
                    uint16_t col = 0;
                    for (int k = 0; k < T.c; k++) if (T.t[i][j][k]) col |= (uint16_t)(1u << k);
                    if (col) wcols[nw++] = col;
                }
            uint16_t ub[4], vb[4], wb[4];
            int ru = span_basis16(ucols, nu, ub);
            int rv = span_basis16(vcols, nv, vb);
            int rw = span_basis16(wcols, nw, wb);
            D.r = 0;
            for (int t = 0; t < loc.r; t++) {
                uint8_t uu = 0, vv = 0, ww = 0;
                for (int i = 0; i < ru; i++) if ((loc.u[t] >> i) & 1) uu ^= (uint8_t)ub[i];
                for (int i = 0; i < rv; i++) if ((loc.v[t] >> i) & 1) vv ^= (uint8_t)vb[i];
                for (int i = 0; i < rw; i++) if ((loc.w[t] >> i) & 1) ww ^= (uint8_t)wb[i];
                if (!uu || !vv || !ww) continue;
                D.u[D.r] = uu; D.v[D.r] = vv; D.w[D.r] = ww; D.r++;
            }
            return D.r <= target;
        }
        // target == 4 and mf <= 3: rank <= 4 on the 3x3x3 restriction
        if (!rank333_le4(x)) return false;
        if (!want_dec) return true;
        LocalDec loc{};
        if (!decompose333_le4(x, loc)) return false;
        uint16_t ucols[16], vcols[16], wcols[16];
        int nu = 0, nv = 0, nw = 0;
        for (int j = 0; j < T.b; j++)
            for (int k = 0; k < T.c; k++) {
                uint16_t col = 0;
                for (int i = 0; i < T.a; i++) if (T.t[i][j][k]) col |= (uint16_t)(1u << i);
                if (col) ucols[nu++] = col;
            }
        for (int i = 0; i < T.a; i++)
            for (int k = 0; k < T.c; k++) {
                uint16_t col = 0;
                for (int j = 0; j < T.b; j++) if (T.t[i][j][k]) col |= (uint16_t)(1u << j);
                if (col) vcols[nv++] = col;
            }
        for (int i = 0; i < T.a; i++)
            for (int j = 0; j < T.b; j++) {
                uint16_t col = 0;
                for (int k = 0; k < T.c; k++) if (T.t[i][j][k]) col |= (uint16_t)(1u << k);
                if (col) wcols[nw++] = col;
            }
        uint16_t ub[4], vb[4], wb[4];
        int ru = span_basis16(ucols, nu, ub);
        int rv = span_basis16(vcols, nv, vb);
        int rw = span_basis16(wcols, nw, wb);
        D.r = 0;
        for (int t = 0; t < loc.r; t++) {
            uint8_t uu = 0, vv = 0, ww = 0;
            for (int i = 0; i < ru; i++) if ((loc.u[t] >> i) & 1) uu ^= (uint8_t)ub[i];
            for (int i = 0; i < rv; i++) if ((loc.v[t] >> i) & 1) vv ^= (uint8_t)vb[i];
            for (int i = 0; i < rw; i++) if ((loc.w[t] >> i) & 1) ww ^= (uint8_t)wb[i];
            if (!uu || !vv || !ww) continue;
            D.u[D.r] = uu; D.v[D.r] = vv; D.w[D.r] = ww; D.r++;
        }
        return D.r <= 4;
    }

    // target == 4 and mf == 4: live in at most 4x4x4. T is already expressed in
    // flattening bases of the ambient 16-space, so axes of T are a 4-dimensional
    // coordinate system. Rank-1 factors may use any nonzero 4-bit masks.
    if (target < 4) return false;
    uint64_t x = pack444(T);
    // First, if rank <= 3, succeed with shorter decomposition.
    {
        Ten4 R3;
        if (restrict_to_333(T, R3) && rank3_get(pack333(R3))) {
            return tensor_rank_le(T, 3, D, want_dec);
        }
    }
    for (int i = 0; i < NR1_444; i++) {
        // Only consider rank-1 tensors whose factors lie in the used dimensions.
        uint8_t uu = R1_444_U[i], vv = R1_444_V[i], ww = R1_444_W[i];
        if (uu >= (1u << T.a) || vv >= (1u << T.b) || ww >= (1u << T.c)) continue;
        uint64_t y = x ^ R1_444[i];
        Ten4 R = unpack444(y);
        R.a = T.a; R.b = T.b; R.c = T.c;
        // unpack444 fills 4x4x4; trim unused high axes already zero if masks were limited
        if (max_flatten4(R) > 3) continue;
        Ten4 R3;
        if (!restrict_to_333(R, R3)) continue;
        if (!rank3_get(pack333(R3))) continue;
        if (!want_dec) return true;
        LocalDec sub{};
        if (!tensor_rank_le(R, 3, sub, true)) continue;
        D.u[0] = uu; D.v[0] = vv; D.w[0] = ww;
        for (int t = 0; t < sub.r; t++) {
            D.u[t + 1] = sub.u[t]; D.v[t + 1] = sub.v[t]; D.w[t + 1] = sub.w[t];
        }
        D.r = sub.r + 1;
        return D.r <= 4;
    }
    return false;
}

// ---------------- subset collapse on a scheme ----------------

struct FlatPack {
    uint16_t ucol[256];
    uint16_t vcol[256];
    uint16_t wcol[256];
};

static void flat_clear(FlatPack& F) {
    std::memset(&F, 0, sizeof(F));
}

static void flat_xor_term(FlatPack& F, uint16_t u, uint16_t v, uint16_t w) {
    for (int b = 0; b < 16; b++) if ((v >> b) & 1)
        for (int c = 0; c < 16; c++) if ((w >> c) & 1)
            F.ucol[(b << 4) | c] ^= u;
    for (int a = 0; a < 16; a++) if ((u >> a) & 1)
        for (int c = 0; c < 16; c++) if ((w >> c) & 1)
            F.vcol[(a << 4) | c] ^= v;
    for (int a = 0; a < 16; a++) if ((u >> a) & 1)
        for (int b = 0; b < 16; b++) if ((v >> b) & 1)
            F.wcol[(a << 4) | b] ^= w;
}

static void subset_tensor16(const Scheme& S, const int* idx, int k, Tensor& T) {
    T.clear();
    for (int i = 0; i < k; i++) T.xor_term(S.u[idx[i]], S.v[idx[i]], S.w[idx[i]]);
}

static bool flatten_ranks_subset(const Scheme& S, const int* idx, int k, int limit,
                                 int& ru, int& rv, int& rw, FlatPack* keep = nullptr) {
    FlatPack F;
    flat_clear(F);
    for (int i = 0; i < k; i++) flat_xor_term(F, S.u[idx[i]], S.v[idx[i]], S.w[idx[i]]);
    ru = rank16_abort(F.ucol, 256, limit);
    if (ru > limit) { rv = rw = ru; return false; }
    rv = rank16_abort(F.vcol, 256, limit);
    if (rv > limit) { rw = rv; return false; }
    rw = rank16_abort(F.wcol, 256, limit);
    if (keep) *keep = F;
    return rw <= limit;
}

static bool restrict_scheme_tensor(const Tensor& T, Ten4& out,
                                   uint16_t* ub, uint16_t* vb, uint16_t* wb,
                                   int& ru, int& rv, int& rw) {
    uint16_t ucol[256], vcol[256], wcol[256];
    for (int j = 0; j < 16; j++)
        for (int k = 0; k < 16; k++) {
            uint16_t col = 0;
            for (int i = 0; i < 16; i++) if ((T.s[i][j] >> k) & 1) col |= (uint16_t)(1u << i);
            ucol[(j << 4) | k] = col;
        }
    for (int i = 0; i < 16; i++)
        for (int k = 0; k < 16; k++) {
            uint16_t col = 0;
            for (int j = 0; j < 16; j++) if ((T.s[i][j] >> k) & 1) col |= (uint16_t)(1u << j);
            vcol[(i << 4) | k] = col;
        }
    for (int i = 0; i < 16; i++)
        for (int j = 0; j < 16; j++) {
            wcol[(i << 4) | j] = T.s[i][j];
        }
    ru = span_basis16(ucol, 256, ub);
    rv = span_basis16(vcol, 256, vb);
    rw = span_basis16(wcol, 256, wb);
    if (ru > 4 || rv > 4 || rw > 4) return false;
    auto duals = [](const uint16_t* b, int d, uint16_t* dual) -> bool {
        if (d == 0) return true;
        uint16_t tmp[4];
        for (int i = 0; i < d; i++) tmp[i] = b[i];
        int piv[4];
        int row = 0;
        for (int col = 0; col < 16 && row < d; col++) {
            int sel = -1;
            for (int i = row; i < d; i++) if ((tmp[i] >> col) & 1) { sel = i; break; }
            if (sel < 0) continue;
            std::swap(tmp[row], tmp[sel]);
            for (int i = 0; i < d; i++) if (i != row && ((tmp[i] >> col) & 1)) tmp[i] ^= tmp[row];
            piv[row++] = col;
        }
        if (row != d) return false;
        uint8_t P[4][4]{}, Inv[4][4]{};
        for (int j = 0; j < d; j++)
            for (int t = 0; t < d; t++)
                P[j][t] = (uint8_t)((b[j] >> piv[t]) & 1);
        for (int i = 0; i < d; i++) Inv[i][i] = 1;
        for (int col = 0; col < d; col++) {
            int sel = -1;
            for (int i = col; i < d; i++) if (P[i][col]) { sel = i; break; }
            if (sel < 0) return false;
            if (sel != col)
                for (int t = 0; t < d; t++) { std::swap(P[col][t], P[sel][t]); std::swap(Inv[col][t], Inv[sel][t]); }
            for (int i = 0; i < d; i++) if (i != col && P[i][col])
                for (int t = 0; t < d; t++) { P[i][t] ^= P[col][t]; Inv[i][t] ^= Inv[col][t]; }
        }
        for (int i = 0; i < d; i++) {
            dual[i] = 0;
            for (int t = 0; t < d; t++) if (Inv[t][i]) dual[i] |= (uint16_t)(1u << piv[t]);
        }
        return true;
    };
    uint16_t du[4]{}, dv[4]{}, dw[4]{};
    if (ru && !duals(ub, ru, du)) return false;
    if (rv && !duals(vb, rv, dv)) return false;
    if (rw && !duals(wb, rw, dw)) return false;
    out.clear();
    out.a = ru; out.b = rv; out.c = rw;
    for (int i = 0; i < ru; i++)
        for (int j = 0; j < rv; j++)
            for (int k = 0; k < rw; k++) {
                int bit = 0;
                for (int a = 0; a < 16; a++) if ((du[i] >> a) & 1)
                    for (int b = 0; b < 16; b++) if ((dv[j] >> b) & 1) {
                        uint16_t ww = T.s[a][b] & dw[k];
                        bit ^= __builtin_parity((unsigned)ww);
                    }
                out.t[i][j][k] = (uint8_t)bit;
            }
    return true;
}

static uint16_t expand_mask(uint8_t c, const uint16_t* basis, int dim) {
    uint16_t y = 0;
    for (int i = 0; i < dim; i++) if ((c >> i) & 1) y ^= basis[i];
    return y;
}

struct CollapseStats {
    long long tested_3to2 = 0, trig_3to2 = 0;
    long long tested_4to3 = 0, trig_4to3 = 0;
    long long tested_5to4 = 0, trig_5to4 = 0;
    long long tested_5to3 = 0, trig_5to3 = 0;
    long long tested_6to4 = 0, trig_6to4 = 0;
    long long tested_6to3 = 0, trig_6to3 = 0;
    long long tested_7to4 = 0, trig_7to4 = 0;
    long long exact_rank_calls = 0;
    long long flatten_pass = 0;
};

static void add_stats(CollapseStats& a, const CollapseStats& b) {
    a.tested_3to2 += b.tested_3to2; a.trig_3to2 += b.trig_3to2;
    a.tested_4to3 += b.tested_4to3; a.trig_4to3 += b.trig_4to3;
    a.tested_5to4 += b.tested_5to4; a.trig_5to4 += b.trig_5to4;
    a.tested_5to3 += b.tested_5to3; a.trig_5to3 += b.trig_5to3;
    a.tested_6to4 += b.tested_6to4; a.trig_6to4 += b.trig_6to4;
    a.tested_6to3 += b.tested_6to3; a.trig_6to3 += b.trig_6to3;
    a.tested_7to4 += b.tested_7to4; a.trig_7to4 += b.trig_7to4;
    a.exact_rank_calls += b.exact_rank_calls;
    a.flatten_pass += b.flatten_pass;
}

static void count_tested(CollapseStats& st, int k, int target) {
    if (k == 3 && target == 2) st.tested_3to2++;
    else if (k == 4 && target == 3) st.tested_4to3++;
    else if (k == 5 && target == 4) st.tested_5to4++;
    else if (k == 5 && target == 3) st.tested_5to3++;
    else if (k == 6 && target == 4) st.tested_6to4++;
    else if (k == 6 && target == 3) st.tested_6to3++;
    else if (k == 7 && target == 4) st.tested_7to4++;
}
static void count_trig(CollapseStats& st, int k, int target) {
    if (k == 3 && target == 2) st.trig_3to2++;
    else if (k == 4 && target == 3) st.trig_4to3++;
    else if (k == 5 && target == 4) st.trig_5to4++;
    else if (k == 5 && target == 3) st.trig_5to3++;
    else if (k == 6 && target == 4) st.trig_6to4++;
    else if (k == 6 && target == 3) st.trig_6to3++;
    else if (k == 7 && target == 4) st.trig_7to4++;
}

static bool flats_within(const FlatPack& F, int limit, int& ru, int& rv, int& rw) {
    ru = rank16_abort(F.ucol, 256, limit);
    if (ru > limit) { rv = rw = ru; return false; }
    rv = rank16_abort(F.vcol, 256, limit);
    if (rv > limit) { rw = rv; return false; }
    rw = rank16_abort(F.wcol, 256, limit);
    return rw <= limit;
}

static void flat_from_subset(const Scheme& S, const int* idx, int k, FlatPack& F) {
    flat_clear(F);
    for (int i = 0; i < k; i++) flat_xor_term(F, S.u[idx[i]], S.v[idx[i]], S.w[idx[i]]);
}

// Exact collapse once the flattening screen has already passed.
static bool collapse_screened_subset(Scheme& S, const int* idx, int k, int target,
                                     CollapseStats& st) {
    st.flatten_pass++;
    Tensor T16;
    subset_tensor16(S, idx, k, T16);
    for (int i = 0; i < 16; i++) {
        uint16_t rows[16];
        for (int j = 0; j < 16; j++) rows[j] = T16.s[i][j];
        if (rank16_abort(rows, 16, target) > target) return false;
    }
    for (int j = 0; j < 16; j++) {
        uint16_t rows[16];
        for (int i = 0; i < 16; i++) rows[i] = T16.s[i][j];
        if (rank16_abort(rows, 16, target) > target) return false;
    }
    uint16_t ub[4], vb[4], wb[4];
    int du, dv, dw;
    Ten4 small;
    if (!restrict_scheme_tensor(T16, small, ub, vb, wb, du, dv, dw)) return false;
    st.exact_rank_calls++;
    LocalDec D{};
    if (!tensor_rank_le(small, target, D, true)) return false;
    if (D.r >= k) return false;
    Scheme backup = S;
    int mark[MAXR]{};
    for (int i = 0; i < k; i++) mark[idx[i]] = 1;
    Scheme out{};
    for (int i = 0; i < S.r; i++) if (!mark[i]) {
        out.u[out.r] = S.u[i]; out.v[out.r] = S.v[i]; out.w[out.r] = S.w[i];
        out.r++;
    }
    for (int t = 0; t < D.r; t++) {
        uint16_t u = expand_mask(D.u[t], ub, du);
        uint16_t v = expand_mask(D.v[t], vb, dv);
        uint16_t w = expand_mask(D.w[t], wb, dw);
        if (!u || !v || !w) continue;
        if (out.r >= MAXR) { S = backup; return false; }
        out.u[out.r] = u; out.v[out.r] = v; out.w[out.r] = w;
        out.r++;
    }
    S = out;
    full_reduce(S);
    if (!scheme_equals_matmul(S) || S.r >= backup.r) {
        S = backup;
        return false;
    }
    count_trig(st, k, target);
    return true;
}

// Returns true if the subset sum has tensor rank <= target, and optionally
// writes a replacement of length <= target into the scheme (rank drop).
static bool try_collapse_subset(Scheme& S, const int* idx, int k, int target,
                                CollapseStats& st, bool apply) {
    count_tested(st, k, target);
    FlatPack F;
    int ru, rv, rw;
    flat_from_subset(S, idx, k, F);
    if (!flats_within(F, target, ru, rv, rw)) return false;
    if (!apply) {
        Tensor T16;
        subset_tensor16(S, idx, k, T16);
        uint16_t ub[4], vb[4], wb[4];
        int du, dv, dw;
        Ten4 small;
        if (!restrict_scheme_tensor(T16, small, ub, vb, wb, du, dv, dw)) return false;
        LocalDec D{};
        return tensor_rank_le(small, target, D, false);
    }
    return collapse_screened_subset(S, idx, k, target, st);
}

static bool next_combination(int* idx, int k, int r);

static bool advance_combination_flat(const Scheme& S, int* idx, int* prev, int k, int r, FlatPack& F) {
    for (int i = 0; i < k; i++) prev[i] = idx[i];
    if (!next_combination(idx, k, r)) return false;
    for (int i = 0; i < k; i++) {
        if (prev[i] == idx[i]) continue;
        flat_xor_term(F, S.u[prev[i]], S.v[prev[i]], S.w[prev[i]]);
        flat_xor_term(F, S.u[idx[i]], S.v[idx[i]], S.w[idx[i]]);
    }
    return true;
}

static bool next_combination(int* idx, int k, int r) {
    int i = k - 1;
    while (i >= 0 && idx[i] == r - k + i) i--;
    if (i < 0) return false;
    idx[i]++;
    for (int j = i + 1; j < k; j++) idx[j] = idx[j - 1] + 1;
    return true;
}

struct ScanOpts {
    bool exh3 = true;
    bool exh4 = true;
    bool exh5 = true;
    bool exh6 = false;
    bool exh7 = false;
    int sample6 = 0;
    int sample7 = 0;
    bool do_5to3 = true;
    bool do_6to3 = false;
};

static int collapse_scheme(Scheme& S, CollapseStats& st, const ScanOpts& opt, Rng& rng,
                           std::atomic<bool>* hit, double t_end) {
    int drops = 0;
    full_reduce(S);
    bool again = true;
    int guard = 0;
    while (again && guard++ < 8) {
        again = false;
        int r = S.r;
        if (opt.exh3) {
            int idx[3] = {0, 1, 2};
            if (r >= 3) {
                do {
                    if (hit && hit->load()) return drops;
                    if (try_collapse_subset(S, idx, 3, 2, st, true)) {
                        drops++; again = true; goto next_round;
                    }
                } while (next_combination(idx, 3, r));
            }
        }
        if (opt.exh4 && S.r >= 4) {
            int rr = S.r;
            int idx[4] = {0, 1, 2, 3}, prev[4];
            FlatPack F; flat_from_subset(S, idx, 4, F);
            while (true) {
                if (hit && hit->load()) return drops;
                if (now_sec() > t_end) return drops;
                count_tested(st, 4, 3);
                int ru, rv, rw;
                if (flats_within(F, 3, ru, rv, rw) && collapse_screened_subset(S, idx, 4, 3, st)) {
                    drops++; again = true; goto next_round;
                }
                if (!advance_combination_flat(S, idx, prev, 4, rr, F)) break;
            }
        }
        if (opt.exh5 && S.r >= 5) {
            int rr = S.r;
            int idx[5] = {0, 1, 2, 3, 4}, prev[5];
            FlatPack F; flat_from_subset(S, idx, 5, F);
            while (true) {
                if (hit && hit->load()) return drops;
                if (now_sec() > t_end) return drops;
                int ru, rv, rw;
                flats_within(F, 4, ru, rv, rw);
                if (opt.do_5to3) {
                    count_tested(st, 5, 3);
                    if (ru <= 3 && rv <= 3 && rw <= 3 && collapse_screened_subset(S, idx, 5, 3, st)) {
                        drops++; again = true; goto next_round;
                    }
                }
                count_tested(st, 5, 4);
                if (ru <= 4 && rv <= 4 && rw <= 4 && collapse_screened_subset(S, idx, 5, 4, st)) {
                    drops++; again = true; goto next_round;
                }
                if (!advance_combination_flat(S, idx, prev, 5, rr, F)) break;
            }
        }
        if (S.r >= 6 && (opt.exh6 || opt.sample6 > 0)) {
            int rr = S.r;
            if (opt.exh6) {
                int idx[6] = {0, 1, 2, 3, 4, 5}, prev[6];
                FlatPack F; flat_from_subset(S, idx, 6, F);
                while (true) {
                    if (hit && hit->load()) return drops;
                    if (now_sec() > t_end) return drops;
                    int ru, rv, rw;
                    flats_within(F, 4, ru, rv, rw);
                    if (opt.do_6to3) {
                        count_tested(st, 6, 3);
                        if (ru <= 3 && rv <= 3 && rw <= 3 && collapse_screened_subset(S, idx, 6, 3, st)) {
                            drops++; again = true; goto next_round;
                        }
                    }
                    count_tested(st, 6, 4);
                    if (ru <= 4 && rv <= 4 && rw <= 4 && collapse_screened_subset(S, idx, 6, 4, st)) {
                        drops++; again = true; goto next_round;
                    }
                    if (!advance_combination_flat(S, idx, prev, 6, rr, F)) break;
                }
            } else {
                for (int s = 0; s < opt.sample6; s++) {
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
                    if (opt.do_6to3 && try_collapse_subset(S, idx, 6, 3, st, true)) {
                        drops++; again = true; goto next_round;
                    }
                    if (try_collapse_subset(S, idx, 6, 4, st, true)) {
                        drops++; again = true; goto next_round;
                    }
                }
            }
        }
        if (S.r >= 7 && (opt.exh7 || opt.sample7 > 0)) {
            int rr = S.r;
            if (opt.exh7) {
                int idx[7] = {0, 1, 2, 3, 4, 5, 6};
                do {
                    if (hit && hit->load()) return drops;
                    if (now_sec() > t_end) return drops;
                    if (try_collapse_subset(S, idx, 7, 4, st, true)) {
                        drops++; again = true; goto next_round;
                    }
                } while (next_combination(idx, 7, rr));
            } else {
                for (int s = 0; s < opt.sample7; s++) {
                    int idx[7];
                    for (int t = 0; t < 7; t++) {
                        int x; bool ok;
                        do {
                            x = rng(S.r); ok = true;
                            for (int q = 0; q < t; q++) if (idx[q] == x) ok = false;
                        } while (!ok);
                        idx[t] = x;
                    }
                    std::sort(idx, idx + 7);
                    if (try_collapse_subset(S, idx, 7, 4, st, true)) {
                        drops++; again = true; goto next_round;
                    }
                }
            }
        }
        next_round:;
    }
    full_reduce(S);
    return drops;
}

// Sample min dim-sum over k-subsets; used as a walk potential.
static int sample_min_dimsum(const Scheme& S, Rng& rng, int k, int samples) {
    if (S.r < k) return 99;
    int best = 99;
    for (int s = 0; s < samples; s++) {
        int idx[MAXK];
        for (int t = 0; t < k; t++) {
            int x; bool ok;
            do {
                x = rng(S.r); ok = true;
                for (int q = 0; q < t; q++) if (idx[q] == x) ok = false;
            } while (!ok);
            idx[t] = x;
        }
        best = std::min(best, subset_dim_sum(S, idx, k));
    }
    return best;
}

static int scheme_potential(const Scheme& S, Rng& rng) {
    int p4 = sample_min_dimsum(S, rng, 4, 80);
    int p5 = sample_min_dimsum(S, rng, 5, 60);
    int p6 = sample_min_dimsum(S, rng, 6, 40);
    return p4 * 10000 + p5 * 100 + p6;
}

// ---------------- global search state ----------------

struct BestState {
    std::mutex mu;
    int rank = 999;
    Scheme S{};
    std::string source;
    CollapseStats stats;
    long long plus = 0, flips = 0, splits = 0, isotropy = 0, walks = 0;
    int seeds_scanned = 0;
};

static std::atomic<bool> g_hit{false};
static std::string g_outdir = ".";
static std::string g_ckdir = "checkpoints";

static void write_hit(const Scheme& S, const std::string& why) {
    if (!scheme_equals_matmul(S) || S.r > 46) return;
    save_sch(g_outdir + "/certificates/CANDIDATE_RANK_" + std::to_string(S.r) + ".sch", S, why);
    save_json_scheme(g_outdir + "/certificates/CANDIDATE_RANK_" + std::to_string(S.r) + ".json", S, why);
    std::ofstream flag(g_outdir + "/HIT_RANK_LE_46");
    flag << S.r << " " << why << "\n";
    g_hit = true;
    std::fprintf(stderr, "HIT rank %d %s\n", S.r, why.c_str());
}

static void consider_best(BestState& B, const Scheme& S, const std::string& src) {
    if (!scheme_equals_matmul(S)) return;
    std::lock_guard<std::mutex> lk(B.mu);
    if (S.r < B.rank) {
        B.rank = S.r;
        B.S = S;
        B.source = src;
        save_sch(g_ckdir + "/best.sch", S, src);
        save_json_scheme(g_ckdir + "/best.json", S, src);
        std::fprintf(stderr, "NEW BEST rank %d from %s\n", S.r, src.c_str());
        if (S.r <= 46) write_hit(S, src);
    }
}

static void write_stats_json(const std::string& path, const BestState& B, double elapsed, const char* phase) {
    std::ofstream out(path);
    const auto& st = B.stats;
    out << "{\n"
        << "  \"phase\": \"" << phase << "\",\n"
        << "  \"elapsed_sec\": " << elapsed << ",\n"
        << "  \"best_rank\": " << B.rank << ",\n"
        << "  \"best_source\": \"" << B.source << "\",\n"
        << "  \"seeds_scanned\": " << B.seeds_scanned << ",\n"
        << "  \"walks\": " << B.walks << ",\n"
        << "  \"plus\": " << B.plus << ",\n"
        << "  \"flips\": " << B.flips << ",\n"
        << "  \"splits\": " << B.splits << ",\n"
        << "  \"isotropy\": " << B.isotropy << ",\n"
        << "  \"tested_3to2\": " << st.tested_3to2 << ", \"triggered_3to2\": " << st.trig_3to2 << ",\n"
        << "  \"tested_4to3\": " << st.tested_4to3 << ", \"triggered_4to3\": " << st.trig_4to3 << ",\n"
        << "  \"tested_5to4\": " << st.tested_5to4 << ", \"triggered_5to4\": " << st.trig_5to4 << ",\n"
        << "  \"tested_5to3\": " << st.tested_5to3 << ", \"triggered_5to3\": " << st.trig_5to3 << ",\n"
        << "  \"tested_6to4\": " << st.tested_6to4 << ", \"triggered_6to4\": " << st.trig_6to4 << ",\n"
        << "  \"tested_6to3\": " << st.tested_6to3 << ", \"triggered_6to3\": " << st.trig_6to3 << ",\n"
        << "  \"tested_7to4\": " << st.tested_7to4 << ", \"triggered_7to4\": " << st.trig_7to4 << ",\n"
        << "  \"flatten_pass\": " << st.flatten_pass << ",\n"
        << "  \"exact_rank_calls\": " << st.exact_rank_calls << "\n"
        << "}\n";
}

static void checkpoint(BestState& B, double elapsed, const char* phase) {
    write_stats_json(g_ckdir + "/checkpoint.json", B, elapsed, phase);
    std::fprintf(stderr,
                 "[ckpt] t=%.1fs phase=%s best=%d scanned=%d 4to3=%lld/%lld 5to4=%lld/%lld 5to3=%lld/%lld 6to4=%lld/%lld\n",
                 elapsed, phase, B.rank, B.seeds_scanned,
                 B.stats.trig_4to3, B.stats.tested_4to3,
                 B.stats.trig_5to4, B.stats.tested_5to4,
                 B.stats.trig_5to3, B.stats.tested_5to3,
                 B.stats.trig_6to4, B.stats.tested_6to4);
}

// ---------------- self-test ----------------

static bool selftest() {
    init_rank_tables();
    // Rank tables: a random sum of 3 rank-1 3x3x3 tensors is marked rank<=3.
    Rng rng(1);
    for (int trial = 0; trial < 200; trial++) {
        uint32_t x = 0;
        LocalDec D{};
        D.r = 3;
        for (int t = 0; t < 3; t++) {
            uint8_t u = (uint8_t)(1 + rng(7));
            uint8_t v = (uint8_t)(1 + rng(7));
            uint8_t w = (uint8_t)(1 + rng(7));
            x ^= r1_333(u, v, w);
        }
        if (!rank3_get(x)) {
            std::fprintf(stderr, "selftest: rank-3 table missed a 3-term sum\n");
            return false;
        }
        LocalDec got{};
        if (!decompose333_le3(x, got)) {
            std::fprintf(stderr, "selftest: failed to decompose a rank<=3 tensor\n");
            return false;
        }
        uint32_t y = 0;
        for (int t = 0; t < got.r; t++) y ^= r1_333(got.u[t], got.v[t], got.w[t]);
        if (y != x) {
            std::fprintf(stderr, "selftest: 333 decomposition does not reconstruct\n");
            return false;
        }
    }
    // A 4x4x4 tensor of flattening rank 4 cannot have rank <= 3.
    {
        Ten4 T; T.a = T.b = T.c = 4;
        T.t[0][0][0] = T.t[1][1][1] = T.t[2][2][2] = T.t[3][3][3] = 1;
        LocalDec D3{};
        if (tensor_rank_le(T, 3, D3, true)) {
            std::fprintf(stderr, "selftest: diagonal rank-4 accepted as rank<=3\n");
            return false;
        }
        LocalDec D4{};
        if (!tensor_rank_le(T, 4, D4, true) || D4.r != 4) {
            std::fprintf(stderr, "selftest: diagonal rank-4 not recovered, r=%d\n", D4.r);
            return false;
        }
    }
    // Plus expansion of a 3-term tensor produces a 4-term scheme whose 4-to-3
    // collapse must recover rank 3, and Brent-like local reconstruction must match.
    {
        Scheme S{};
        S.r = 3;
        S.u[0] = 0x000f; S.v[0] = 0x1111; S.w[0] = 0x00f0;
        S.u[1] = 0x00f0; S.v[1] = 0x2222; S.w[1] = 0x0f00;
        S.u[2] = 0x0f00; S.v[2] = 0x4444; S.w[2] = 0xf000;
        Tensor before; scheme_tensor(S, before);
        Rng r2(7);
        Scheme P = S;
        if (!plus_arai(P, r2)) {
            // force a deterministic plus
            P = S;
            P.r = 4;
            // manual 2->3 on terms 0,1 plus leftover term 2
            uint16_t u1 = S.u[0], v1 = S.v[0], w1 = S.w[0];
            uint16_t u2 = S.u[1], v2 = S.v[1], w2 = S.w[1];
            P.u[0] = u1; P.v[0] = (uint16_t)(v1 ^ v2); P.w[0] = w1;
            P.u[1] = u1; P.v[1] = v2; P.w[1] = (uint16_t)(w1 ^ w2);
            P.u[2] = (uint16_t)(u1 ^ u2); P.v[2] = v2; P.w[2] = w2;
            P.u[3] = S.u[2]; P.v[3] = S.v[2]; P.w[3] = S.w[2];
        }
        Tensor after; scheme_tensor(P, after);
        for (int i = 0; i < 16; i++)
            for (int j = 0; j < 16; j++)
                if (before.s[i][j] != after.s[i][j]) {
                    std::fprintf(stderr, "selftest: plus broke the local tensor\n");
                    return false;
                }
        CollapseStats st{};
        int idx[4] = {0, 1, 2, 3};
        // The 4-term rewrite of a rank-3 tensor must be recognised as rank <= 3.
        int ru, rv, rw;
        flatten_ranks_subset(P, idx, 4, 3, ru, rv, rw);
        Tensor T16; subset_tensor16(P, idx, 4, T16);
        uint16_t ub[4], vb[4], wb[4];
        int du, dv, dw;
        Ten4 small;
        if (!restrict_scheme_tensor(T16, small, ub, vb, wb, du, dv, dw)) {
            std::fprintf(stderr, "selftest: restrict failed on plus image, flats %d %d %d\n", ru, rv, rw);
            return false;
        }
        LocalDec D{};
        if (!tensor_rank_le(small, 3, D, true)) {
            std::fprintf(stderr, "selftest: 4-to-3 failed on plus expansion of rank-3 tensor; small dims %d %d %d rankdec\n",
                         small.a, small.b, small.c);
            return false;
        }
        // Reconstruct and compare tensors.
        Tensor rec; rec.clear();
        for (int t = 0; t < D.r; t++) {
            rec.xor_term(expand_mask(D.u[t], ub, du), expand_mask(D.v[t], vb, dv), expand_mask(D.w[t], wb, dw));
        }
        for (int i = 0; i < 16; i++)
            for (int j = 0; j < 16; j++)
                if (rec.s[i][j] != T16.s[i][j]) {
                    std::fprintf(stderr, "selftest: reconstructed 4-to-3 tensor mismatch\n");
                    return false;
                }
        (void)st;
    }
    std::fprintf(stderr, "selftest: rank tables, diagonal 4, and 4-to-3 reconstruction passed\n");
    std::fprintf(stderr, "selftest: NR1_333=%d NR1_444=%d\n", NR1_333, NR1_444);
    return true;
}

// ---------------- walk ----------------

static void fire_collapsers_light(Scheme& S, CollapseStats& st, Rng& rng, double t_end) {
    ScanOpts opt;
    opt.exh3 = true;
    opt.exh4 = true;
    opt.exh5 = (S.r <= 50);
    opt.exh6 = false;
    opt.sample6 = 400;
    opt.exh7 = false;
    opt.sample7 = (S.r >= 49 ? 200 : 0);
    opt.do_5to3 = true;
    opt.do_6to3 = (S.r >= 49);
    collapse_scheme(S, st, opt, rng, &g_hit, t_end);
}

static void walk_from(Scheme seed, const std::string& name, BestState& B, uint64_t seed_rng,
                      double t_end, double t0) {
    Rng rng(seed_rng);
    CollapseStats local{};
    long long plus = 0, flips = 0, splits = 0, isotropy = 0, walks = 0;
    Scheme cur = seed;
    full_reduce(cur);
    fire_collapsers_light(cur, local, rng, std::min(t_end, now_sec() + 4.0));
    consider_best(B, cur, name + "/init");
    // Rank-47 seeds in this catalogue are flip-free. Lift to rank 48/49 first so
    // the subsequent walk can actually flip, then collapse.
    if (cur.r <= 47) { plus_arai(cur, rng); plus++; }
    if (cur.r <= 48 && rng(2) == 0) { plus_arai(cur, rng); plus++; }
    int pot = scheme_potential(cur, rng);
    Scheme best_local = cur;
    int stall = 0;
    int since_collapse = 0;
    while (now_sec() < t_end && !g_hit.load()) {
        Scheme nxt = cur;
        int roll = rng(100);
        bool moved = false;
        if (cur.r <= 47) {
            if (plus_arai(nxt, rng)) { moved = true; plus++; }
            if (nxt.r <= 48 && rng(3) == 0 && plus_arai(nxt, rng)) plus++;
        } else if (roll < 12 && cur.r < 49) {
            if (plus_arai(nxt, rng)) { moved = true; plus++; }
        } else if (roll < 82) {
            if (random_flip(nxt, rng)) { moved = true; flips++; }
        } else if (roll < 92) {
            if (split_term(nxt, rng)) { moved = true; splits++; }
        } else {
            if (random_isotropy(nxt, rng)) { moved = true; isotropy++; }
        }
        if (!moved) { stall++; continue; }
        // Keep the rank-48/49 plus image intact so flips remain possible.
        // Pairwise cancellation is still removed; cluster reduction waits until
        // the collapse probe.
        pairwise_reduce(nxt);
        if (!scheme_equals_matmul(nxt)) { stall++; continue; }
        int np = scheme_potential(nxt, rng);
        since_collapse++;
        bool fire = (since_collapse >= 24) || (np + 150 < pot) || (rng(16) == 0);
        if (fire) {
            fire_collapsers_light(nxt, local, rng, t_end);
            since_collapse = 0;
        }
        if (!scheme_equals_matmul(nxt)) { stall++; continue; }
        consider_best(B, nxt, name);
        int accept = 0;
        if (nxt.r < cur.r) accept = 1;
        else if (nxt.r <= 49 && np <= pot) accept = 1;
        else if (nxt.r <= 50 && rng(10) == 0) accept = 1;
        if (accept) {
            cur = nxt;
            pot = np;
            stall = 0;
            if (cur.r < best_local.r) best_local = cur;
        } else {
            stall++;
        }
        if (cur.r > 52) cur = best_local.r ? best_local : seed;
        if (stall > 60) {
            Scheme kick = seed;
            random_isotropy(kick, rng); isotropy++;
            if (kick.r <= 47) { plus_arai(kick, rng); plus++; }
            if (kick.r <= 48) { plus_arai(kick, rng); plus++; }
            for (int i = 0; i < 16; i++) if (random_flip(kick, rng)) flips++;
            fire_collapsers_light(kick, local, rng, t_end);
            if (scheme_equals_matmul(kick)) {
                cur = kick;
                pot = scheme_potential(cur, rng);
                consider_best(B, cur, name + "/kick");
            } else {
                cur = seed;
            }
            stall = 0;
            since_collapse = 0;
        }
        walks++;
    }
    consider_best(B, cur, name + "/end");
    std::lock_guard<std::mutex> lk(B.mu);
    add_stats(B.stats, local);
    B.plus += plus;
    B.flips += flips;
    B.splits += splits;
    B.isotropy += isotropy;
    B.walks += walks;
}

// ---------------- main ----------------

int main(int argc, char** argv) {
    std::string seed_root = "seeds";
    double seconds = 60;
    int threads = 0;
    bool do_selftest = false;
    bool scan_only = false;
    bool walk_only = false;
    g_outdir = ".";
    g_ckdir = "checkpoints";
    for (int i = 1; i < argc; i++) {
        std::string a = argv[i];
        if (a == "--seeds" && i + 1 < argc) seed_root = argv[++i];
        else if (a == "--seconds" && i + 1 < argc) seconds = std::atof(argv[++i]);
        else if (a == "--threads" && i + 1 < argc) threads = std::atoi(argv[++i]);
        else if (a == "--out" && i + 1 < argc) g_outdir = argv[++i];
        else if (a == "--ckpt" && i + 1 < argc) g_ckdir = argv[++i];
        else if (a == "--selftest") do_selftest = true;
        else if (a == "--scan-only") scan_only = true;
        else if (a == "--walk-only") walk_only = true;
    }
    if (threads > 0) omp_set_num_threads(threads);

    if (do_selftest) return selftest() ? 0 : 1;

    auto mkdir_p = [](const std::string& p) {
        std::string cmd = "mkdir -p '" + p + "'";
        std::system(cmd.c_str());
    };
    mkdir_p(g_outdir);
    mkdir_p(g_ckdir);
    mkdir_p(g_outdir + "/logs");
    mkdir_p(g_outdir + "/certificates");
    mkdir_p(g_outdir + "/checkpoints");

    init_rank_tables();
    if (!selftest()) {
        std::fprintf(stderr, "internal selftest failed\n");
        return 1;
    }

    auto r47 = list_sch(seed_root + "/r47");
    auto r48 = list_sch(seed_root + "/r48");
    auto r49 = list_sch(seed_root + "/r49");
    std::fprintf(stderr, "seeds r47=%zu r48=%zu r49=%zu seconds=%.1f\n",
                 r47.size(), r48.size(), r49.size(), seconds);
    if (r47.empty()) {
        std::fprintf(stderr, "no rank-47 seeds\n");
        return 1;
    }

    // Verify a seed and isotropy.
    {
        Scheme S;
        load_sch(r47[0], S);
        if (!scheme_equals_matmul(S)) {
            std::fprintf(stderr, "seed failed Brent: %s\n", r47[0].c_str());
            return 1;
        }
        Rng rng(1);
        if (!random_isotropy(S, rng) || !scheme_equals_matmul(S)) {
            std::fprintf(stderr, "isotropy self-check failed\n");
            return 1;
        }
        Scheme P = S;
        if (!plus_arai(P, rng) || !scheme_equals_matmul(P)) {
            std::fprintf(stderr, "plus self-check failed\n");
            return 1;
        }
    }

    BestState B;
    double t0 = now_sec();
    double t_end = t0 + seconds;
    double next_ck = t0 + 60.0;

    auto scan_list = [&](const std::vector<std::string>& files, const ScanOpts& opt, const char* tag) {
        #pragma omp parallel
        {
            Rng rng(0xC0FFEEULL ^ (uint64_t)omp_get_thread_num() * 0x9e3779b97f4a7c15ULL);
            CollapseStats local{};
            #pragma omp for schedule(dynamic)
            for (int i = 0; i < (int)files.size(); i++) {
                if (g_hit.load() || now_sec() > t_end) continue;
                Scheme S;
                if (!load_sch(files[i], S)) continue;
                if (!scheme_equals_matmul(S)) continue;
                int r0 = S.r;
                collapse_scheme(S, local, opt, rng, &g_hit, t_end);
                if (scheme_equals_matmul(S)) {
                    consider_best(B, S, files[i]);
                    if (S.r < r0) {
                        #pragma omp critical
                        std::fprintf(stderr, "scan drop %d -> %d %s\n", r0, S.r, files[i].c_str());
                    }
                }
                #pragma omp atomic
                B.seeds_scanned++;
                if (now_sec() >= next_ck) {
                    #pragma omp critical
                    {
                        if (now_sec() >= next_ck) {
                            {
                                std::lock_guard<std::mutex> lk(B.mu);
                                add_stats(B.stats, local);
                            }
                            local = CollapseStats{};
                            checkpoint(B, now_sec() - t0, tag);
                            next_ck = now_sec() + 60.0;
                        }
                    }
                }
            }
            #pragma omp critical
            add_stats(B.stats, local);
        }
    };

    // Phase A: exhaustive 3/4/5 on every rank-47 seed; exhaustive 6-to-4 as well
    // because C(47,6)~10.7M flattening screens is the point of this lane.
    if (!walk_only) {
        ScanOpts opt;
        opt.exh3 = opt.exh4 = opt.exh5 = true;
        opt.exh6 = true;
        opt.do_5to3 = true;
        opt.do_6to3 = true;
        std::fprintf(stderr, "phase A: exhaustive 4/5/6 collapse on %zu rank-47 seeds\n", r47.size());
        scan_list(r47, opt, "scan_r47");
        checkpoint(B, now_sec() - t0, "scan_r47_done");
    }

    // Phase B: rank-48 seeds, exhaustive 4/5 and 6-to-4.
    if (!walk_only && !g_hit.load() && now_sec() < t_end) {
        ScanOpts opt;
        opt.exh3 = opt.exh4 = opt.exh5 = true;
        opt.exh6 = true;
        opt.do_5to3 = true;
        opt.do_6to3 = false;
        std::fprintf(stderr, "phase B: exhaustive 4/5/6 collapse on %zu rank-48 seeds\n", r48.size());
        scan_list(r48, opt, "scan_r48");
        checkpoint(B, now_sec() - t0, "scan_r48_done");
    }

    // Phase C: rank-49 seeds, 6-to-3 / 7-to-4. Exhaustive 7 is ~86M; do exhaustive
    // 6 and sampled 7 first, then exhaustive 7 if time remains.
    if (!walk_only && !g_hit.load() && now_sec() < t_end) {
        ScanOpts opt;
        opt.exh3 = opt.exh4 = opt.exh5 = true;
        opt.exh6 = true;
        opt.do_5to3 = true;
        opt.do_6to3 = true;
        opt.exh7 = false;
        opt.sample7 = 20000;
        std::fprintf(stderr, "phase C: rank-49 collapse on %zu seeds\n", r49.size());
        scan_list(r49, opt, "scan_r49");
        checkpoint(B, now_sec() - t0, "scan_r49_done");
    }

    if (scan_only) {
        checkpoint(B, now_sec() - t0, "scan_only_done");
        write_stats_json(g_outdir + "/logs/stats.json", B, now_sec() - t0, "scan_only_done");
        std::printf("best_rank %d\n", B.rank);
        return 0;
    }

    // Phase D: 47 -> 48 -> 49 plus walks biased toward low-dimensional subspaces.
    if (!g_hit.load() && now_sec() < t_end) {
        std::vector<std::string> walk_seeds = r47;
        for (size_t i = 0; i < r48.size(); i += std::max<size_t>(1, r48.size() / 40))
            walk_seeds.push_back(r48[i]);
        for (size_t i = 0; i < r49.size(); i += std::max<size_t>(1, r49.size() / 10))
            walk_seeds.push_back(r49[i]);
        std::fprintf(stderr, "phase D: plus/flip walks from %zu seeds\n", walk_seeds.size());
        #pragma omp parallel
        {
            #pragma omp for schedule(dynamic)
            for (int i = 0; i < (int)walk_seeds.size(); i++) {
                if (g_hit.load() || now_sec() >= t_end) continue;
                Scheme S;
                if (!load_sch(walk_seeds[i], S)) continue;
                if (!scheme_equals_matmul(S)) continue;
                double slice_end = std::min(t_end, now_sec() + 30.0);
                walk_from(S, walk_seeds[i], B, 0xABCDEF ^ (uint64_t)i * 1315423911u, slice_end, t0);
                if (now_sec() >= next_ck) {
                    #pragma omp critical
                    {
                        if (now_sec() >= next_ck) {
                            checkpoint(B, now_sec() - t0, "walk");
                            next_ck = now_sec() + 60.0;
                        }
                    }
                }
            }
        }
    }

    while (!g_hit.load() && now_sec() < t_end) {
        Scheme S = B.S.r < 999 ? B.S : Scheme{};
        if (S.r == 0) load_sch(r47[0], S);
        walk_from(S, "best_restart", B, (uint64_t)(now_sec() * 1e6), std::min(t_end, now_sec() + 20.0), t0);
        checkpoint(B, now_sec() - t0, "restart");
    }

    checkpoint(B, now_sec() - t0, "done");
    write_stats_json(g_outdir + "/logs/stats.json", B, now_sec() - t0, "done");
    if (B.S.r > 0) {
        save_sch(g_outdir + "/certificates/best_rank" + std::to_string(B.rank) + ".sch", B.S, B.source);
        save_json_scheme(g_outdir + "/certificates/best_rank" + std::to_string(B.rank) + ".json", B.S, B.source);
    }
    std::printf("best_rank %d source %s\n", B.rank, B.source.c_str());
    return 0;
}
