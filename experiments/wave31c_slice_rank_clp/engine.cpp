// Wave 31C: exact F3 ranks, zero subspaces, and difference-closed sets
// for the slice-rank / CLP tensor T(x,y) = 1 - F(x XOR y)^2.
//
// Compile: g++ -O3 -std=c++17 -o /tmp/wave31c_engine engine.cpp

#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <numeric>
#include <random>
#include <string>
#include <vector>

using u32 = uint32_t;
using u64 = uint64_t;

static int popcnt(u32 x) { return __builtin_popcount(x); }

static int binom_mod(int n, int k, int p) {
    if (k < 0 || k > n) return 0;
    int res = 1;
    while (n || k) {
        int ni = n % p, ki = k % p;
        if (ki > ni) return 0;
        int c = 1;
        for (int i = 0; i < ki; ++i) c = c * (ni - i) / (i + 1);
        res = (res * c) % p;
        n /= p;
        k /= p;
    }
    return res;
}

static long long binom_ll(int n, int k) {
    if (k < 0 || k > n) return 0;
    if (k > n - k) k = n - k;
    long long r = 1;
    for (int i = 1; i <= k; ++i) r = r * (n - k + i) / i;
    return r;
}

static long long sum_choose(int N, int D) {
    long long s = 0;
    for (int j = 0; j <= D && j <= N; ++j) s += binom_ll(N, j);
    return s;
}

// ---------- F2 ANF ----------
struct Poly2 {
    int N;
    std::vector<uint8_t> anf;  // size 2^N, coefficients of monomials
    std::vector<uint8_t> val;  // size 2^N, evaluations
    void init(int n) {
        N = n;
        anf.assign(1u << N, 0);
        val.assign(1u << N, 0);
    }
    void refresh_values() {
        u32 M = 1u << N;
        val = anf;
        // Möbius inversion inverse: zeta transform over the subset lattice.
        for (int i = 0; i < N; ++i) {
            for (u32 mask = 0; mask < M; ++mask) {
                if (mask & (1u << i)) val[mask] ^= val[mask ^ (1u << i)];
            }
        }
    }
    int eval(u32 x) const { return val[x]; }
};

static void anf_from_values_f2(int N, const std::vector<uint8_t>& val, std::vector<uint8_t>& anf) {
    anf = val;
    for (int i = 0; i < N; ++i) {
        for (u32 mask = 0; mask < (1u << N); ++mask) {
            if (mask & (1u << i)) anf[mask] ^= anf[mask ^ (1u << i)];
        }
    }
}

static Poly2 random_poly2(int N, int d, uint64_t seed) {
    Poly2 p;
    p.init(N);
    std::mt19937_64 rng(seed);
    for (u32 m = 1; m < (1u << N); ++m) {
        if (popcnt(m) <= d) p.anf[m] = uint8_t(rng() & 1u);
    }
    p.refresh_values();
    return p;
}

static Poly2 symmetric_poly2(int N, int d, const std::vector<int>& a2) {
    // q(x) = sum_k a2[k-1] * e_k(x) over F2, via values then ANF.
    std::vector<uint8_t> val(1u << N, 0);
    for (u32 x = 0; x < (1u << N); ++x) {
        int w = popcnt(x);
        int v = 0;
        for (int k = 1; k <= d; ++k) v ^= (a2[k - 1] & 1) & binom_mod(w, k, 2);
        val[x] = uint8_t(v);
    }
    Poly2 p;
    p.N = N;
    p.val = val;
    anf_from_values_f2(N, val, p.anf);
    return p;
}

static int eval_sym2(int d, const std::vector<int>& a2, int w) {
    int v = 0;
    for (int k = 1; k <= d; ++k) v ^= (a2[k - 1] & 1) & binom_mod(w, k, 2);
    return v;
}

static int eval_sym3(int d, const std::vector<int>& a3, int w) {
    int v = 0;
    for (int k = 1; k <= d; ++k) v = (v + a3[k - 1] * binom_mod(w, k, 3)) % 3;
    return v;
}

// two-block d=2 N=10: q = OR(parA, parB), F = wA^2 + wB^2
static int q_twoblock(u32 x) {
    int wa = popcnt(x & 31u);
    int wb = popcnt(x >> 5);
    return ((wa & 1) | (wb & 1));
}
static int F_twoblock(u32 x) {
    int wa = popcnt(x & 31u);
    int wb = popcnt(x >> 5);
    return ((wa * wa) + (wb * wb)) % 3;
}

// ---------- F3 linear algebra ----------
static int rank_f3(std::vector<std::vector<int>>& A) {
    if (A.empty()) return 0;
    int R = (int)A.size(), C = (int)A[0].size();
    int rank = 0;
    std::vector<int> col_used(C, 0);
    for (int c = 0; c < C && rank < R; ++c) {
        int piv = -1;
        for (int r = rank; r < R; ++r) {
            if (A[r][c] % 3 != 0) {
                piv = r;
                break;
            }
        }
        if (piv < 0) continue;
        std::swap(A[piv], A[rank]);
        int inv = (A[rank][c] % 3 == 1) ? 1 : 2;  // 2*2=4=1 mod 3
        for (int j = c; j < C; ++j) A[rank][j] = (A[rank][j] * inv) % 3;
        for (int r = 0; r < R; ++r) {
            if (r == rank) continue;
            int f = A[r][c] % 3;
            if (!f) continue;
            for (int j = c; j < C; ++j) {
                A[r][j] = (A[r][j] - f * A[rank][j]) % 3;
                if (A[r][j] < 0) A[r][j] += 3;
            }
        }
        ++rank;
        col_used[c] = 1;
    }
    return rank;
}

// Walsh transform over F3. chi_a(x) = (-1)^{<a,x>} in {1,2} subset F3.
static void fwht_f3(std::vector<int>& a) {
    int n = (int)a.size();
    for (int len = 1; len < n; len <<= 1) {
        for (int i = 0; i < n; i += (len << 1)) {
            for (int j = 0; j < len; ++j) {
                int u = a[i + j];
                int v = a[i + j + len];
                a[i + j] = (u + v) % 3;
                a[i + j + len] = (u + 2 * v) % 3;  // u - v
            }
        }
    }
}

static int walsh_rank_f3(const std::vector<int>& P) {
    std::vector<int> h = P;
    fwht_f3(h);
    int r = 0;
    for (int v : h)
        if (v % 3) ++r;
    return r;
}

// ---------- zero set helpers ----------
static std::vector<u32> zeros_poly2(const Poly2& q) {
    std::vector<u32> Z;
    u32 M = 1u << q.N;
    for (u32 x = 0; x < M; ++x)
        if (q.eval(x) == 0) Z.push_back(x);
    return Z;
}

static int highbit(u32 v) { return v ? 31 - __builtin_clz(v) : -1; }

// Reduce v against an RREF basis. Returns the residue (0 iff v is in the span).
static u32 reduce_against(const std::vector<u32>& basis, u32 v) {
    for (u32 b : basis) {
        int hb = highbit(b);
        if (hb >= 0 && (v & (1u << hb))) v ^= b;
    }
    return v;
}

static bool in_span(const std::vector<u32>& basis, u32 v) {
    return reduce_against(basis, v) == 0;
}

// Insert v into an RREF basis. Returns false if v was already in the span.
static bool add_basis(std::vector<u32>& basis, u32 v) {
    v = reduce_against(basis, v);
    if (!v) return false;
    int hv = highbit(v);
    for (u32& b : basis) {
        if (b & (1u << hv)) b ^= v;
    }
    basis.push_back(v);
    std::sort(basis.begin(), basis.end(), [](u32 a, u32 b) { return highbit(a) > highbit(b); });
    return true;
}

static std::vector<u32> span_enum(const std::vector<u32>& basis) {
    int k = (int)basis.size();
    std::vector<u32> S(1u << k);
    for (u32 m = 0; m < (1u << k); ++m) {
        u32 x = 0;
        for (int i = 0; i < k; ++i)
            if (m & (1u << i)) x ^= basis[i];
        S[m] = x;
    }
    return S;
}

static bool subspace_in_zeros(const Poly2& q, const std::vector<u32>& basis) {
    auto S = span_enum(basis);
    for (u32 x : S)
        if (q.eval(x) != 0) return false;
    return true;
}

// Greedy / random-restart lower bound on max zero-subspace dimension.
static int greedy_zero_dim(const Poly2& q, int restarts, uint64_t seed) {
    std::mt19937_64 rng(seed);
    auto Z = zeros_poly2(q);
    int best = 0;
    for (int t = 0; t < restarts; ++t) {
        std::shuffle(Z.begin(), Z.end(), rng);
        std::vector<u32> basis;
        std::vector<u32> span = {0};
        for (u32 v : Z) {
            if (v == 0) continue;
            if (in_span(basis, v)) continue;
            // check coset v+span is zero
            bool ok = true;
            for (u32 s : span) {
                if (q.eval(s ^ v) != 0) {
                    ok = false;
                    break;
                }
            }
            if (!ok) continue;
            add_basis(basis, v);
            size_t old = span.size();
            for (size_t i = 0; i < old; ++i) span.push_back(span[i] ^ v);
            if ((int)basis.size() > best) best = (int)basis.size();
            if (best == q.N) return best;
        }
        if ((int)basis.size() > best) best = (int)basis.size();
    }
    return best;
}

// Exact max zero subspace by DFS. Node-capped; returns -1 if the cap is hit
// before the search finishes.
static int exact_zero_dim_dfs(const Poly2& q, int node_cap = 2000000) {
    auto Z = zeros_poly2(q);
    std::vector<u32> cand;
    for (u32 z : Z)
        if (z) cand.push_back(z);
    int best = 0;
    int nodes = 0;
    bool overflow = false;
    std::vector<u32> basis;
    std::vector<u32> span = {0};
    auto dfs = [&](auto&& self, int idx) -> void {
        if (overflow) return;
        if (++nodes > node_cap) {
            overflow = true;
            return;
        }
        if ((int)basis.size() > best) best = (int)basis.size();
        int remaining_dirs = q.N - (int)basis.size();
        if ((int)basis.size() + remaining_dirs <= best) return;
        for (int i = idx; i < (int)cand.size(); ++i) {
            u32 v = cand[i];
            if (in_span(basis, v)) continue;
            bool ok = true;
            for (u32 s : span) {
                if (q.eval(s ^ v) != 0) {
                    ok = false;
                    break;
                }
            }
            if (!ok) continue;
            auto saved = basis;
            add_basis(basis, v);
            size_t old = span.size();
            for (size_t t = 0; t < old; ++t) span.push_back(span[t] ^ v);
            self(self, i + 1);
            span.resize(old);
            basis.swap(saved);
            if (best == q.N || overflow) return;
        }
    };
    dfs(dfs, 0);
    if (overflow) return -1;
    return best;
}

// Difference-closed S: S XOR S subset Z(q), 0 in S so S subset Z.
static bool can_add_to_S(const std::vector<uint8_t>& isZ, const std::vector<u32>& S, u32 x) {
    if (!isZ[x]) return false;
    for (u32 s : S)
        if (!isZ[s ^ x]) return false;
    return true;
}

static int greedy_diff_closed(const Poly2& q, int restarts, uint64_t seed) {
    u32 M = 1u << q.N;
    std::vector<uint8_t> isZ(M, 0);
    std::vector<u32> Z;
    for (u32 x = 0; x < M; ++x) {
        if (q.eval(x) == 0) {
            isZ[x] = 1;
            Z.push_back(x);
        }
    }
    std::mt19937_64 rng(seed);
    int best = 1;
    for (int t = 0; t < restarts; ++t) {
        std::shuffle(Z.begin(), Z.end(), rng);
        std::vector<u32> S = {0};
        std::vector<uint8_t> inS(M, 0);
        inS[0] = 1;
        for (u32 x : Z) {
            if (inS[x]) continue;
            if (can_add_to_S(isZ, S, x)) {
                S.push_back(x);
                inS[x] = 1;
            }
        }
        if ((int)S.size() > best) best = (int)S.size();
    }
    return best;
}

// Grow S starting from a greedy subspace, then add extra points.
static int subspace_then_extend(const Poly2& q, int restarts, uint64_t seed) {
    int dim = greedy_zero_dim(q, restarts, seed);
    // rebuild one subspace of that dim
    std::mt19937_64 rng(seed ^ 0x9e3779b97f4a7c15ULL);
    auto Z = zeros_poly2(q);
    std::vector<u32> best_span;
    for (int t = 0; t < restarts; ++t) {
        std::shuffle(Z.begin(), Z.end(), rng);
        std::vector<u32> basis;
        std::vector<u32> span = {0};
        for (u32 v : Z) {
            if (!v || in_span(basis, v)) continue;
            bool ok = true;
            for (u32 s : span)
                if (q.eval(s ^ v) != 0) {
                    ok = false;
                    break;
                }
            if (!ok) continue;
            add_basis(basis, v);
            size_t old = span.size();
            for (size_t i = 0; i < old; ++i) span.push_back(span[i] ^ v);
        }
        if ((int)basis.size() >= dim) {
            best_span = span;
            dim = (int)basis.size();
            break;
        }
    }
    u32 M = 1u << q.N;
    std::vector<uint8_t> isZ(M, 0);
    for (u32 x = 0; x < M; ++x) isZ[x] = q.eval(x) == 0;
    std::vector<u32> S = best_span.empty() ? std::vector<u32>{0} : best_span;
    std::vector<uint8_t> inS(M, 0);
    for (u32 s : S) inS[s] = 1;
    std::shuffle(Z.begin(), Z.end(), rng);
    for (u32 x : Z) {
        if (inS[x]) continue;
        if (can_add_to_S(isZ, S, x)) {
            S.push_back(x);
            inS[x] = 1;
        }
    }
    return (int)S.size();
}

// Exact max |S| for N <= 8 by DFS.
static int exact_diff_closed(const Poly2& q, int node_cap = 2000000) {
    u32 M = 1u << q.N;
    std::vector<uint8_t> isZ(M, 0);
    std::vector<u32> Z;
    for (u32 x = 0; x < M; ++x) {
        if (q.eval(x) == 0) {
            isZ[x] = 1;
            if (x) Z.push_back(x);
        }
    }
    int best = 1;
    int nodes = 0;
    bool overflow = false;
    std::vector<u32> S = {0};
    auto dfs = [&](auto&& self, int idx) -> void {
        if (overflow) return;
        if (++nodes > node_cap) {
            overflow = true;
            return;
        }
        if ((int)S.size() > best) best = (int)S.size();
        if ((int)S.size() + ((int)Z.size() - idx) <= best) return;
        for (int i = idx; i < (int)Z.size(); ++i) {
            u32 x = Z[i];
            if (!can_add_to_S(isZ, S, x)) continue;
            S.push_back(x);
            self(self, i + 1);
            S.pop_back();
            if (overflow) return;
        }
    };
    dfs(dfs, 0);
    if (overflow) return -best;  // negative magnitude means incomplete lower bound
    return best;
}

// Restricted F3 rank of T(x,y) = 1 - F(x XOR y)^2 on point list.
template <class Ffun>
static int restricted_T_rank(const std::vector<u32>& pts, Ffun F) {
    int n = (int)pts.size();
    std::vector<std::vector<int>> A(n, std::vector<int>(n));
    for (int i = 0; i < n; ++i) {
        for (int j = 0; j < n; ++j) {
            int fv = F(pts[i] ^ pts[j]);
            int t = (1 - (fv * fv) % 3) % 3;
            if (t < 0) t += 3;
            A[i][j] = t;
        }
    }
    return rank_f3(A);
}

static std::vector<int> P_from_F_values(int N, const std::vector<int>& Fv) {
    std::vector<int> P(1u << N);
    for (u32 x = 0; x < (1u << N); ++x) {
        int fv = Fv[x] % 3;
        int t = (1 - (fv * fv) % 3) % 3;
        if (t < 0) t += 3;
        P[x] = t;
    }
    return P;
}

// Degree of a F3 function on the cube via ANF (max weight of nonzero coeff).
static int f3_degree(int N, std::vector<int> val) {
    for (int i = 0; i < N; ++i) {
        for (u32 mask = 0; mask < (1u << N); ++mask) {
            if (mask & (1u << i)) {
                int a = val[mask] - val[mask ^ (1u << i)];
                a %= 3;
                if (a < 0) a += 3;
                val[mask] = a;
            }
        }
    }
    int deg = 0;
    for (u32 m = 0; m < (1u << N); ++m)
        if (val[m] % 3) deg = std::max(deg, popcnt(m));
    return deg;
}

// Evaluation rank of monomials of degree <= D on a point set, over F3.
static int eval_rank_on_points(int N, int D, const std::vector<u32>& pts) {
    std::vector<u32> mons;
    for (u32 m = 0; m < (1u << N); ++m)
        if (popcnt(m) <= D) mons.push_back(m);
    int R = (int)pts.size(), C = (int)mons.size();
    // rank of R x C matrix; if R < C, transpose conceptually by ranking smaller side
    if (R <= C) {
        std::vector<std::vector<int>> A(R, std::vector<int>(C));
        for (int i = 0; i < R; ++i)
            for (int j = 0; j < C; ++j)
                A[i][j] = ((pts[i] & mons[j]) == mons[j]) ? 1 : 0;
        return rank_f3(A);
    } else {
        std::vector<std::vector<int>> A(C, std::vector<int>(R));
        for (int j = 0; j < C; ++j)
            for (int i = 0; i < R; ++i)
                A[j][i] = ((pts[i] & mons[j]) == mons[j]) ? 1 : 0;
        return rank_f3(A);
    }
}

static int origin_degree_bruteforce_upto(int N, const std::vector<u32>& Z, int maxD) {
    // least D such that origin indicator on Z is in the degree-<=D span on Z.
    // Equivalent: rank of eval_<=D on Z equals rank of eval_<=D on Z plus the
    // extra constraint... more simply: check whether the vector e_0 is in the
    // column span of the evaluation matrix of monomials on Z.
    for (int D = 0; D <= maxD; ++D) {
        std::vector<u32> mons;
        for (u32 m = 0; m < (1u << N); ++m)
            if (popcnt(m) <= D) mons.push_back(m);
        int R = (int)Z.size(), C = (int)mons.size();
        std::vector<std::vector<int>> A(R, std::vector<int>(C + 1));
        int origin_row = -1;
        for (int i = 0; i < R; ++i) {
            if (Z[i] == 0) origin_row = i;
            for (int j = 0; j < C; ++j)
                A[i][j] = ((Z[i] & mons[j]) == mons[j]) ? 1 : 0;
            A[i][C] = (Z[i] == 0) ? 1 : 0;
        }
        if (origin_row < 0) return -1;
        // Check consistency: rank(A without last col) == rank(A)
        auto B = A;
        for (auto& row : B) row.pop_back();
        int rB = rank_f3(B);
        int rA = rank_f3(A);
        if (rA == rB) return D;
    }
    return maxD + 1;
}

// Flattening rank of trilinear T(x,y,z)=1-F(x^y^z)^2 on a point set.
template <class Ffun>
static int trilinear_flatten_rank(const std::vector<u32>& pts, Ffun F) {
    int n = (int)pts.size();
    // matrix n x n^2 , rows x, columns (y,z)
    std::vector<std::vector<int>> A(n, std::vector<int>(n * n));
    for (int i = 0; i < n; ++i) {
        for (int j = 0; j < n; ++j) {
            for (int k = 0; k < n; ++k) {
                int fv = F(pts[i] ^ pts[j] ^ pts[k]);
                int t = (1 - (fv * fv) % 3) % 3;
                if (t < 0) t += 3;
                A[i][j * n + k] = t;
            }
        }
    }
    return rank_f3(A);
}

static void cmd_selftest() {
    // XOR over F3: x + y + x y
    for (int x = 0; x <= 1; ++x)
        for (int y = 0; y <= 1; ++y) {
            int xr = x ^ y;
            int f3 = (x + y + x * y) % 3;
            if (xr != f3) {
                std::printf("SELFTEST_FAIL xor\n");
                std::exit(1);
            }
        }
    // Walsh rank of origin indicator on 3 bits is 8? delta_0 has all Walsh 1, rank 8.
    {
        int N = 3;
        std::vector<int> P(8, 0);
        P[0] = 1;
        int r = walsh_rank_f3(P);
        if (r != 8) {
            std::printf("SELFTEST_FAIL walsh delta rank %d\n", r);
            std::exit(1);
        }
    }
    // Constant 1 has Walsh rank 1.
    {
        std::vector<int> P(8, 1);
        int r = walsh_rank_f3(P);
        if (r != 1) {
            std::printf("SELFTEST_FAIL walsh const rank %d\n", r);
            std::exit(1);
        }
    }
    // Quadratic vanishing subspace: q = x0 x1 on N=4 vanishes on x0=0, dim 3.
    {
        Poly2 q;
        q.init(4);
        q.anf[0b0011] = 1;
        q.refresh_values();
        int dim = exact_zero_dim_dfs(q);
        if (dim < 3) {
            std::printf("SELFTEST_FAIL quad dim %d\n", dim);
            std::exit(1);
        }
        // two-block N=10 zeros are a codimension-2 subspace
        {
            Poly2 t;
            std::vector<uint8_t> qv(1u << 10);
            for (u32 x = 0; x < (1u << 10); ++x) qv[x] = uint8_t(q_twoblock(x));
            t.N = 10;
            t.val = qv;
            anf_from_values_f2(10, qv, t.anf);
            int g = greedy_zero_dim(t, 20, 1);
            if (g != 8) {
                std::printf("SELFTEST_FAIL twoblock greedy dim %d\n", g);
                std::exit(1);
            }
        }
    }
    std::printf("SELFTEST_OK\n");
}

static void print_rank_row(const char* name, int N, int d, int walsh, int binom, int restZ,
                           int restV, int vdim, int Ssz, int odeg) {
    std::printf(
        "RANK name=%s N=%d d=%d walsh=%d binom=%d rankZ=%d rankV=%d vdim=%d S=%d odeg=%d\n",
        name, N, d, walsh, binom, restZ, restV, vdim, Ssz, odeg);
}

int main(int argc, char** argv) {
    std::string cmd = argc >= 2 ? argv[1] : "selftest";
    if (cmd == "selftest") {
        cmd_selftest();
        return 0;
    }

    if (cmd == "xor") {
        for (int x = 0; x <= 1; ++x)
            for (int y = 0; y <= 1; ++y)
                std::printf("xor %d %d -> %d f3 %d\n", x, y, x ^ y, (x + y + x * y) % 3);
        return 0;
    }

    if (cmd == "binom") {
        int N = std::atoi(argv[2]), D = std::atoi(argv[3]);
        std::printf("%lld\n", sum_choose(N, D));
        return 0;
    }

    if (cmd == "witness-d2") {
        int N = 10, d = 2;
        std::vector<int> Fv(1u << N), Pv;
        std::vector<uint8_t> qv(1u << N);
        for (u32 x = 0; x < (1u << N); ++x) {
            qv[x] = uint8_t(q_twoblock(x));
            Fv[x] = F_twoblock(x);
        }
        // verify weak-OR
        for (u32 x = 1; x < (1u << N); ++x) {
            if (qv[x] == 0 && Fv[x] == 0) {
                std::printf("WITNESS_FAIL d2 common zero %u\n", x);
                return 1;
            }
        }
        Pv = P_from_F_values(N, Fv);
        int wr = walsh_rank_f3(Pv);
        int bn = (int)sum_choose(N, 2 * d);
        Poly2 q;
        q.N = N;
        q.val = qv;
        anf_from_values_f2(N, qv, q.anf);
        auto Z = zeros_poly2(q);
        int vdim = greedy_zero_dim(q, 40, 5);
        int Ssz = greedy_diff_closed(q, 40, 1);
        int Ssub = subspace_then_extend(q, 20, 2);
        if (Ssub > Ssz) Ssz = Ssub;
        // subspace basis via greedy rebuild
        int gdim = greedy_zero_dim(q, 30, 3);
        std::vector<u32> Vpts;
        {
            // take coordinate-like: zeros of q include both parity-0 blocks? 
            // Use DFS-found dimension by reconstructing via greedy with many restarts
            std::mt19937_64 rng(4);
            std::vector<u32> best;
            for (int t = 0; t < 40; ++t) {
                auto ZZ = Z;
                std::shuffle(ZZ.begin(), ZZ.end(), rng);
                std::vector<u32> basis, span = {0};
                for (u32 v : ZZ) {
                    if (!v || in_span(basis, v)) continue;
                    bool ok = true;
                    for (u32 s : span)
                        if (q.eval(s ^ v)) {
                            ok = false;
                            break;
                        }
                    if (!ok) continue;
                    add_basis(basis, v);
                    size_t old = span.size();
                    for (size_t i = 0; i < old; ++i) span.push_back(span[i] ^ v);
                }
                if (span.size() > best.size()) best = span;
            }
            Vpts = best;
            gdim = 0;
            while ((1 << gdim) < (int)Vpts.size()) ++gdim;
        }
        int rankZ = restricted_T_rank(Z, [](u32 x) { return F_twoblock(x); });
        int rankV = restricted_T_rank(Vpts, [](u32 x) { return F_twoblock(x); });
        int odeg = origin_degree_bruteforce_upto(N, Z, 8);
        int degP = f3_degree(N, Pv);
        int flatV = trilinear_flatten_rank(Vpts, [](u32 x) { return F_twoblock(x); });
        std::printf("WITNESS d=2 N=10 |Z|=%zu vdim_exact=%d vdim_greedy=%d |S|>=%d "
                    "walsh=%d binom=%d rankZ=%d rankV=%d |V|=%zu odeg=%d degP=%d flattenV=%d\n",
                    Z.size(), vdim, gdim, Ssz, wr, bn, rankZ, rankV, Vpts.size(), odeg, degP,
                    flatV);
        print_rank_row("d2n10", N, d, wr, bn, rankZ, rankV, gdim, Ssz, odeg);
        return 0;
    }

    if (cmd == "witness-sym") {
        int d = std::atoi(argv[2]);
        int N = std::atoi(argv[3]);
        std::vector<int> a2(d), a3(d);
        int idx = 4;
        for (int i = 0; i < d; ++i) a2[i] = std::atoi(argv[idx++]);
        for (int i = 0; i < d; ++i) a3[i] = std::atoi(argv[idx++]);
        if (N > 16) {
            std::printf("N too large for full cube tables\n");
            return 1;
        }
        std::vector<int> Fv(1u << N);
        std::vector<uint8_t> qv(1u << N);
        for (u32 x = 0; x < (1u << N); ++x) {
            int w = popcnt(x);
            qv[x] = uint8_t(eval_sym2(d, a2, w));
            Fv[x] = eval_sym3(d, a3, w);
        }
        for (u32 x = 1; x < (1u << N); ++x) {
            if (qv[x] == 0 && Fv[x] == 0) {
                std::printf("WITNESS_FAIL sym d=%d N=%d common zero w=%d\n", d, N, popcnt(x));
                return 1;
            }
        }
        auto Pv = P_from_F_values(N, Fv);
        int wr = walsh_rank_f3(Pv);
        int bn = (int)sum_choose(N, 2 * d);
        Poly2 q;
        q.N = N;
        q.val = qv;
        anf_from_values_f2(N, qv, q.anf);
        auto Z = zeros_poly2(q);
        int vdim = (N <= 8) ? exact_zero_dim_dfs(q) : greedy_zero_dim(q, 80, 11);
        if (vdim < 0) vdim = greedy_zero_dim(q, 80, 11);
        int Ssz = greedy_diff_closed(q, N <= 12 ? 30 : 12, 12);
        int Ssub = subspace_then_extend(q, 30, 13);
        if (Ssub > Ssz) Ssz = Ssub;
        // rebuild V
        std::vector<u32> Vpts;
        {
            std::mt19937_64 rng(14);
            std::vector<u32> best = {0};
            int restarts = N <= 12 ? 50 : 20;
            for (int t = 0; t < restarts; ++t) {
                auto ZZ = Z;
                std::shuffle(ZZ.begin(), ZZ.end(), rng);
                std::vector<u32> basis, span = {0};
                for (u32 v : ZZ) {
                    if (!v || in_span(basis, v)) continue;
                    bool ok = true;
                    for (u32 s : span)
                        if (q.eval(s ^ v)) {
                            ok = false;
                            break;
                        }
                    if (!ok) continue;
                    add_basis(basis, v);
                    size_t old = span.size();
                    for (size_t i = 0; i < old; ++i) span.push_back(span[i] ^ v);
                }
                if (span.size() > best.size()) best = span;
            }
            Vpts = best;
        }
        int gdim = 0;
        while ((1 << gdim) < (int)Vpts.size()) ++gdim;
        int rankZ = -1, rankV = -1, flatV = -1, odeg = -1;
        if ((int)Z.size() <= 900) {
            rankZ = restricted_T_rank(Z, [&](u32 x) { return Fv[x]; });
            odeg = origin_degree_bruteforce_upto(N, Z, std::min(N, 2 * d + 2));
        }
        if ((int)Vpts.size() <= 512) {
            rankV = restricted_T_rank(Vpts, [&](u32 x) { return Fv[x]; });
        }
        if ((int)Vpts.size() <= 32) {
            flatV = trilinear_flatten_rank(Vpts, [&](u32 x) { return Fv[x]; });
        }
        int degP = f3_degree(N, Pv);
        int evalZ = -1;
        if ((int)Z.size() <= 700) evalZ = eval_rank_on_points(N, 2 * d, Z);
        std::printf("WITNESS d=%d N=%d |Z|=%zu vdim=%d |S|>=%d walsh=%d binom=%d "
                    "rankZ=%d rankV=%d |V|=%zu odeg=%d degP=%d flattenV=%d evalZ_2d=%d\n",
                    d, N, Z.size(), vdim, Ssz, wr, bn, rankZ, rankV, Vpts.size(), odeg, degP,
                    flatV, evalZ);
        return 0;
    }

    if (cmd == "scan-subspace") {
        int N = std::atoi(argv[2]);
        int d = std::atoi(argv[3]);
        int samples = std::atoi(argv[4]);
        int min_dim = N, max_dim = 0;
        int min_S = 1 << N, max_S = 0;
        long long sum_dim = 0;
        int exact = (N <= 9);
        for (int s = 0; s < samples; ++s) {
            Poly2 q = random_poly2(N, d, 1000 + 17 * s + 91 * d + N);
            int dim = exact ? exact_zero_dim_dfs(q) : greedy_zero_dim(q, 24, 50 + s);
            if (dim < 0) dim = greedy_zero_dim(q, 40, 50 + s);
            int Ssz = greedy_diff_closed(q, N <= 10 ? 16 : 6, 80 + s);
            int Sext = subspace_then_extend(q, N <= 10 ? 12 : 6, 90 + s);
            if (Sext > Ssz) Ssz = Sext;
            if ((1 << dim) > Ssz) Ssz = 1 << dim;
            min_dim = std::min(min_dim, dim);
            max_dim = std::max(max_dim, dim);
            min_S = std::min(min_S, Ssz);
            max_S = std::max(max_S, Ssz);
            sum_dim += dim;
        }
        std::printf("SCAN N=%d d=%d samples=%d exact=%d min_k=%d max_k=%d avg_k=%.3f min_S=%d max_S=%d binom=%lld\n",
                    N, d, samples, exact, min_dim, max_dim, samples ? double(sum_dim) / samples : 0.0,
                    min_S, max_S, sum_choose(N, 2 * d));
        return 0;
    }

    if (cmd == "sym-subspace") {
        int d = std::atoi(argv[2]);
        int N = std::atoi(argv[3]);
        std::vector<int> a2(d, 1);
        if (argc > 4) {
            for (int i = 0; i < d; ++i) a2[i] = std::atoi(argv[4 + i]);
        }
        Poly2 q = symmetric_poly2(N, d, a2);
        int dim = (N <= 8) ? exact_zero_dim_dfs(q) : greedy_zero_dim(q, N <= 14 ? 60 : 25, 7);
        if (dim < 0) dim = greedy_zero_dim(q, 60, 7);
        int Ssz = greedy_diff_closed(q, N <= 12 ? 24 : 8, 8);
        int Sext = subspace_then_extend(q, N <= 12 ? 20 : 8, 9);
        auto Z = zeros_poly2(q);
        std::printf("SYM d=%d N=%d |Z|=%zu k=%d |S|>=%d extend>=%d exact=%d\n", d, N, Z.size(),
                    dim, Ssz, Sext, N <= 10);
        return 0;
    }

    if (cmd == "sym-large") {
        // Symmetric q,F evaluated from Hamming weight. N may exceed 16.
        int d = std::atoi(argv[2]);
        int N = std::atoi(argv[3]);
        std::vector<int> a2(d), a3(d);
        int idx = 4;
        for (int i = 0; i < d; ++i) a2[i] = std::atoi(argv[idx++]);
        for (int i = 0; i < d; ++i) a3[i] = std::atoi(argv[idx++]);
        if (N > 27) {
            std::printf("N>27 not supported in this mode\n");
            return 1;
        }
        u32 M = 1u << N;
        std::vector<uint8_t> isZ(M, 0);
        std::vector<u32> Z;
        int common = 0;
        for (u32 x = 0; x < M; ++x) {
            int w = popcnt(x);
            int qv = eval_sym2(d, a2, w);
            int fv = eval_sym3(d, a3, w);
            if (qv == 0) {
                isZ[x] = 1;
                Z.push_back(x);
            }
            if (x && qv == 0 && fv == 0) ++common;
        }
        if (common) {
            std::printf("WITNESS_FAIL sym-large common zeros %d\n", common);
            return 1;
        }
        // greedy zero subspace with restarts; values from weight
        std::mt19937_64 rng(21);
        int bestk = 0;
        std::vector<u32> bestspan = {0};
        int restarts = (N <= 20) ? 40 : 12;
        for (int t = 0; t < restarts; ++t) {
            std::shuffle(Z.begin(), Z.end(), rng);
            std::vector<u32> basis, span = {0};
            for (u32 v : Z) {
                if (!v || in_span(basis, v)) continue;
                bool ok = true;
                for (u32 s : span) {
                    if (!isZ[s ^ v]) {
                        ok = false;
                        break;
                    }
                }
                if (!ok) continue;
                add_basis(basis, v);
                size_t old = span.size();
                for (size_t i = 0; i < old; ++i) span.push_back(span[i] ^ v);
            }
            if ((int)basis.size() > bestk) {
                bestk = (int)basis.size();
                bestspan = span;
            }
        }
        // extend to a difference-closed set
        std::vector<u32> S = bestspan;
        std::vector<uint8_t> inS(M, 0);
        for (u32 s : S) inS[s] = 1;
        std::shuffle(Z.begin(), Z.end(), rng);
        for (u32 x : Z) {
            if (inS[x]) continue;
            if (can_add_to_S(isZ, S, x)) {
                S.push_back(x);
                inS[x] = 1;
            }
        }
        long long bn = sum_choose(N, 2 * d);
        std::printf("SYMLARGE d=%d N=%d |Z|=%zu k>=%d |V|=%zu |S|>=%zu binom=%lld fire=%d\n", d, N,
                    Z.size(), bestk, bestspan.size(), S.size(), bn,
                    (long long)bestspan.size() > bn || (long long)S.size() > bn);
        return 0;
    }

    if (cmd == "interp-small") {
        int N = std::atoi(argv[2]);
        int d = std::atoi(argv[3]);
        int samples = std::atoi(argv[4]);
        int min_od = N, max_od = 0;
        for (int s = 0; s < samples; ++s) {
            Poly2 q = random_poly2(N, d, 777 + 13 * s + 5 * d);
            auto Z = zeros_poly2(q);
            int od = origin_degree_bruteforce_upto(N, Z, N);
            int k = (N <= 8) ? exact_zero_dim_dfs(q) : greedy_zero_dim(q, 20, 4 + s);
            if (k < 0) k = greedy_zero_dim(q, 30, 4 + s);
            int er = eval_rank_on_points(N, 2 * d, Z);
            std::printf("INTERP sample=%d N=%d d=%d |Z|=%zu k=%d odeg=%d evalrank_2d=%d binom=%lld\n",
                        s, N, d, Z.size(), k, od, er, sum_choose(N, 2 * d));
            min_od = std::min(min_od, od);
            max_od = std::max(max_od, od);
        }
        std::printf("INTERPSUM N=%d d=%d samples=%d min_odeg=%d max_odeg=%d\n", N, d, samples,
                    min_od, max_od);
        return 0;
    }

    if (cmd == "exact-small") {
        int N = std::atoi(argv[2]);
        int d = std::atoi(argv[3]);
        int samples = std::atoi(argv[4]);
        int minS = 1 << N, maxS = 0, minK = N, maxK = 0;
        for (int s = 0; s < samples; ++s) {
            Poly2 q = random_poly2(N, d, 333 + 19 * s + 7 * d);
            int k = exact_zero_dim_dfs(q);
            if (k < 0) k = greedy_zero_dim(q, 40, 3 + s);
            int S = exact_diff_closed(q);
            int Sabs = S < 0 ? -S : S;
            minK = std::min(minK, k);
            maxK = std::max(maxK, k);
            minS = std::min(minS, Sabs);
            maxS = std::max(maxS, Sabs);
            std::printf("EXACT sample=%d N=%d d=%d k=%d |S|=%d exactS=%d 2^k=%d\n", s, N, d, k,
                        Sabs, S >= 0, 1 << k);
        }
        std::printf("EXACTSUM N=%d d=%d samples=%d min_k=%d max_k=%d min_S=%d max_S=%d\n", N, d,
                    samples, minK, maxK, minS, maxS);
        return 0;
    }

    if (cmd == "walsh-vs-gauss") {
        // Cross-check Walsh rank against Gaussian rank of T on the full cube.
        int N = std::atoi(argv[2]);
        if (N > 6) {
            std::printf("N>6 too big for dense Gauss\n");
            return 1;
        }
        Poly2 q = random_poly2(N, 2, 42);
        // Build a cheap F: F = 1 - q_as_f3 on zeros? Use F(x) = 1 for all x, then P=0.
        // Better: F(x) = q(x) in {0,1} subset F3, then P=1-F^2 is 1 on zeros of q.
        std::vector<int> Fv(1u << N);
        std::vector<u32> pts;
        for (u32 x = 0; x < (1u << N); ++x) {
            Fv[x] = q.eval(x);  // 0 or 1
            pts.push_back(x);
        }
        auto P = P_from_F_values(N, Fv);
        int wr = walsh_rank_f3(P);
        int gr = restricted_T_rank(pts, [&](u32 x) { return Fv[x]; });
        std::printf("WALSHGAUSS N=%d walsh=%d gauss=%d match=%d\n", N, wr, gr, wr == gr);
        return wr == gr ? 0 : 1;
    }

    if (cmd == "identity-check") {
        // On a zero subspace of the d=2 witness, T is identity over F3.
        int N = 10;
        Poly2 q;
        std::vector<uint8_t> qv(1u << N);
        for (u32 x = 0; x < (1u << N); ++x) qv[x] = uint8_t(q_twoblock(x));
        q.N = N;
        q.val = qv;
        anf_from_values_f2(N, qv, q.anf);
        int dim = greedy_zero_dim(q, 20, 1);
        // rebuild
        auto Z = zeros_poly2(q);
        std::vector<u32> span = {0}, basis;
        for (u32 v : Z) {
            if (!v || in_span(basis, v)) continue;
            bool ok = true;
            for (u32 s : span)
                if (q.eval(s ^ v)) {
                    ok = false;
                    break;
                }
            if (!ok) continue;
            add_basis(basis, v);
            size_t old = span.size();
            for (size_t i = 0; i < old; ++i) span.push_back(span[i] ^ v);
        }
        int n = (int)span.size();
        int offdiag_nonzero = 0, diag_fail = 0;
        for (int i = 0; i < n; ++i)
            for (int j = 0; j < n; ++j) {
                int fv = F_twoblock(span[i] ^ span[j]);
                int t = (1 - fv * fv) % 3;
                if (t < 0) t += 3;
                if (i == j && t != 1) ++diag_fail;
                if (i != j && t != 0) ++offdiag_nonzero;
            }
        int rk = restricted_T_rank(span, [](u32 x) { return F_twoblock(x); });
        std::printf("IDENTITY |V|=%d dim=%d greedy_dim=%d rank=%d diag_fail=%d offdiag=%d\n", n,
                    (int)basis.size(), dim, rk, diag_fail, offdiag_nonzero);
        return 0;
    }

    std::printf("unknown command\n");
    return 1;
}
