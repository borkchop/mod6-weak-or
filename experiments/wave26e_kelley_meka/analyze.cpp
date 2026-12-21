// Wave 26E: Kelley–Meka / Sanders Bogolyubov test on Z(q).
// Compile: g++ -O3 -std=c++17 analyze.cpp -o /tmp/wave26e_analyze
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <numeric>
#include <string>
#include <vector>

using std::vector;

static int popcnt(int x) { return __builtin_popcount((unsigned)x); }

static int degree_f2(const vector<int>& f, int N) {
    vector<int> c = f;
    int size = 1 << N;
    for (int i = 0; i < N; ++i) {
        int bit = 1 << i;
        for (int mask = 0; mask < size; ++mask) {
            if (mask & bit) c[mask] ^= c[mask ^ bit];
        }
    }
    int deg = 0;
    for (int mask = 0; mask < size; ++mask) {
        if (c[mask] & 1) deg = std::max(deg, popcnt(mask));
    }
    return deg;
}

static int degree_f3(const vector<int>& f, int N) {
    vector<int> c(f.size());
    for (size_t i = 0; i < f.size(); ++i) c[i] = (f[i] % 3 + 3) % 3;
    int size = 1 << N;
    for (int i = 0; i < N; ++i) {
        int bit = 1 << i;
        for (int mask = 0; mask < size; ++mask) {
            if (mask & bit) c[mask] = (c[mask] - c[mask ^ bit] + 3) % 3;
        }
    }
    int deg = 0;
    for (int mask = 0; mask < size; ++mask) {
        if (c[mask] % 3) deg = std::max(deg, popcnt(mask));
    }
    return deg;
}

static vector<char> sumset(const vector<char>& A) {
    int size = (int)A.size();
    vector<int> pts;
    pts.reserve(size);
    for (int x = 0; x < size; ++x)
        if (A[x]) pts.push_back(x);
    vector<char> out(size, 0);
    for (int a : pts) {
        for (int b : pts) out[a ^ b] = 1;
    }
    return out;
}

static int card(const vector<char>& A) {
    int s = 0;
    for (char v : A) s += v;
    return s;
}

static bool closed_under_xor(const vector<char>& A) {
    int size = (int)A.size();
    if (!A[0]) return false;
    for (int x = 0; x < size; ++x) if (A[x]) {
        for (int y = 0; y < size; ++y) if (A[y]) {
            if (!A[x ^ y]) return false;
        }
    }
    return true;
}

static int log2_exact(int n) {
    int d = 0;
    while ((1 << d) < n) ++d;
    return ((1 << d) == n) ? d : -1;
}

// Maximum dimension of a linear subspace contained in S. Exact for the
// small cubes used here: DFS over independent extensions, with an
// immediate return when S is a subspace.
static int max_subspace_dim(const vector<char>& S, int N, long long node_cap, bool* exact) {
    int size = 1 << N;
    *exact = true;
    if (!S[0]) return -1;
    if (closed_under_xor(S)) {
        int c = card(S);
        int d = log2_exact(c);
        if (d >= 0) return d;
    }
    vector<int> pts;
    for (int x = 1; x < size; ++x)
        if (S[x]) pts.push_back(x);
    int best = 0;
    long long nodes = 0;
    vector<int> span;
    span.push_back(0);

    auto rec = [&](auto&& self, int start) -> void {
        if (nodes > node_cap) return;
        int dim = 0;
        for (int t = (int)span.size(); t > 1; t >>= 1) ++dim;
        best = std::max(best, dim);
        if (best == N) return;
        for (int i = start; i < (int)pts.size(); ++i) {
            int v = pts[i];
            bool in_span = false;
            for (int s : span)
                if (s == v) {
                    in_span = true;
                    break;
                }
            if (in_span) continue;
            bool ok = true;
            for (int s : span) {
                if (!S[s ^ v]) {
                    ok = false;
                    break;
                }
            }
            if (!ok) continue;
            ++nodes;
            if (nodes > node_cap) return;
            int old = (int)span.size();
            for (int j = 0; j < old; ++j) span.push_back(span[j] ^ v);
            self(self, i + 1);
            span.resize(old);
            if (best == N || nodes > node_cap) return;
        }
    };
    rec(rec, 0);
    if (nodes > node_cap) *exact = false;
    return best;
}

static vector<int> walsh(const vector<char>& A) {
    int size = (int)A.size();
    vector<int> a(size);
    for (int i = 0; i < size; ++i) a[i] = A[i] ? 1 : 0;
    for (int h = 1; h < size; h <<= 1) {
        for (int i = 0; i < size; i += h << 1) {
            for (int j = 0; j < h; ++j) {
                int x = a[i + j], y = a[i + j + h];
                a[i + j] = x + y;
                a[i + j + h] = x - y;
            }
        }
    }
    return a;
}

struct Bogo {
    int spec = 0;
    int vsize = 0;
    int dim = -1;
    int fzeros = 0;
    bool in_four = false;
    bool in_Z = false;
};

static Bogo classical_bogolyubov(const vector<char>& Z, const vector<char>& four,
                                 const vector<int>* F, int N) {
    int size = 1 << N;
    auto hat = walsh(Z);
    double alpha = card(Z) / double(size);
    // Parseval threshold |hat| >= alpha^2 |G|
    double thr = alpha * alpha * size;
    vector<int> spec;
    for (int xi = 0; xi < size; ++xi) {
        if (std::abs(hat[xi]) + 1e-9 >= thr) spec.push_back(xi);
    }
    vector<char> V(size, 0);
    int vsize = 0;
    for (int x = 0; x < size; ++x) {
        bool ok = true;
        for (int xi : spec) {
            if (popcnt(x & xi) & 1) {
                ok = false;
                break;
            }
        }
        if (ok) {
            V[x] = 1;
            ++vsize;
        }
    }
    Bogo b;
    b.spec = (int)spec.size();
    b.vsize = vsize;
    b.dim = log2_exact(vsize);
    b.in_four = true;
    b.in_Z = true;
    for (int x = 0; x < size; ++x) if (V[x]) {
        if (!four[x]) b.in_four = false;
        if (!Z[x]) b.in_Z = false;
        if (F && x != 0 && (*F)[x] == 0) ++b.fzeros;
    }
    return b;
}

static void tb_pair(int N, vector<int>& q, vector<int>& F) {
    int size = 1 << N;
    q.assign(size, 0);
    F.assign(size, 0);
    int half = N / 2;
    for (int m = 0; m < size; ++m) {
        int s = popcnt(m);
        int pairs = 0;
        for (int i = 0; i < half; ++i) {
            if (((m >> i) & 1) && ((m >> (N - 1 - i)) & 1)) ++pairs;
        }
        int H = (s + 5 * pairs) % 6;
        q[m] = H % 2;
        F[m] = H % 3;
    }
}

static void weight_pair(int N, int modq, int modF, vector<int>& q, vector<int>& F) {
    int size = 1 << N;
    q.assign(size, 0);
    F.assign(size, 0);
    for (int m = 0; m < size; ++m) {
        int w = popcnt(m);
        q[m] = (w % modq == 0) ? 0 : 1;
        F[m] = (w % modF == 0) ? 0 : 1;
    }
}

static int common_zeros(const vector<int>& q, const vector<int>& F) {
    int c = 0;
    for (size_t i = 0; i < q.size(); ++i)
        if (q[i] == 0 && F[i] == 0) ++c;
    return c;
}

static vector<char> zero_set(const vector<int>& q) {
    vector<char> Z(q.size());
    for (size_t i = 0; i < q.size(); ++i) Z[i] = (q[i] == 0);
    return Z;
}

static long long binom(int n, int k) {
    if (k < 0 || k > n) return 0;
    long long r = 1;
    for (int i = 1; i <= k; ++i) r = r * (n - k + i) / i;
    return r;
}

static long long counting_budget(int N, int d) {
    long long s = 0;
    for (int j = 0; j <= 2 * d && j <= N; ++j) s += binom(N, j);
    return s;
}

static int max_k_with_pow_le(int N, long long budget) {
    int k = 0;
    long long p = 1;
    while (k < N) {
        if (p > budget / 2) break;
        p *= 2;
        if (p > budget) break;
        ++k;
    }
    return k;
}

static double log2_counting_budget_ub(int N, int d) {
    // Paper envelope: log2 sum_{j<=2d} binom(N,j) <= log2(2d+1) + 2d log2 N.
    int k = std::min(2 * d, N);
    return std::log2(k + 1.0) + k * std::log2((double)N);
}

struct PairStats {
    std::string name;
    int N = 0, dq = 0, dF = 0, d = 0;
    int cz = 0;
    int zc = 0, two = 0, four = 0;
    int dens_ok = 0;
    int z_closed = 0, four_closed = 0;
    int four_minus_z = 0;
    int fzeros_Z = 0, fzeros_four = 0, fzeros_four_minus_Z = 0;
    int maxsub_Z = -1, maxsub_four = -1;
    int maxsub_Z_exact = 0, maxsub_four_exact = 0;
    int xor_pairs = 0, xor_Fzero = 0, xor_lands_in_Z = 0;
    Bogo bogo;
    int budget_k = 0;
};

static PairStats analyze_pair(const std::string& name, int N, const vector<int>& q,
                              const vector<int>& F, bool do_maxsub) {
    PairStats st;
    st.name = name;
    st.N = N;
    st.dq = degree_f2(q, N);
    st.dF = degree_f3(F, N);
    st.d = std::max(st.dq, st.dF);
    st.cz = common_zeros(q, F);
    auto Z = zero_set(q);
    auto two = sumset(Z);
    auto four = sumset(two);
    st.zc = card(Z);
    st.two = card(two);
    st.four = card(four);
    st.dens_ok = st.zc >= (1 << std::max(N - st.dq, 0));
    st.z_closed = closed_under_xor(Z);
    st.four_closed = closed_under_xor(four);
    int size = 1 << N;
    for (int x = 0; x < size; ++x) {
        if (Z[x] && F[x] == 0) ++st.fzeros_Z;
        if (four[x] && !Z[x]) ++st.four_minus_z;
        if (four[x] && F[x] == 0) ++st.fzeros_four;
        if (four[x] && !Z[x] && F[x] == 0) ++st.fzeros_four_minus_Z;
    }
        if (do_maxsub && N <= 10) {
        bool ez = false, ef = false;
        st.maxsub_Z = max_subspace_dim(Z, N, 50000000LL, &ez);
        st.maxsub_Z_exact = ez;
        if (st.four == size) {
            st.maxsub_four = N;
            st.maxsub_four_exact = 1;
        } else if (st.four_closed) {
            st.maxsub_four = log2_exact(st.four);
            st.maxsub_four_exact = st.maxsub_four >= 0;
        } else {
            st.maxsub_four = max_subspace_dim(four, N, 50000000LL, &ef);
            st.maxsub_four_exact = ef;
        }
    }
    vector<int> Zpts;
    for (int x = 0; x < size; ++x)
        if (Z[x]) Zpts.push_back(x);
    for (int x : Zpts) {
        for (int y : Zpts) {
            int s = x ^ y;
            if (s == 0) continue;
            ++st.xor_pairs;
            if (F[s] == 0) ++st.xor_Fzero;
            if (q[s] == 0) ++st.xor_lands_in_Z;
        }
    }
    st.bogo = classical_bogolyubov(Z, four, &F, N);
    long long budget = counting_budget(N, st.dF);
    st.budget_k = max_k_with_pow_le(N, budget);
    return st;
}

static void print_stats(const PairStats& st) {
    std::printf(
        "PAIR %s N=%d dq=%d dF=%d d=%d cz=%d weakOR=%d |Z|=%d dens_ge_2^{N-dq}=%d "
        "|2Z|=%d |4Z|=%d Z_closed=%d 4Z_closed=%d |4Z\\Z|=%d "
        "Fzeros_Z=%d Fzeros_4Z=%d Fzeros_4Z\\Z=%d "
        "maxsub_Z=%d/%d maxsub_4Z=%d/%d "
        "xor_pairs=%d xor_Fzero=%d xor_lands_Z=%d "
        "bogo_spec=%d bogo_|V|=%d bogo_dim=%d bogo_in_4Z=%d bogo_in_Z=%d bogo_Fzeros=%d "
        "counting_k_cap=%d\n",
        st.name.c_str(), st.N, st.dq, st.dF, st.d, st.cz, st.cz == 1, st.zc, st.dens_ok,
        st.two, st.four, st.z_closed, st.four_closed, st.four_minus_z, st.fzeros_Z,
        st.fzeros_four, st.fzeros_four_minus_Z, st.maxsub_Z, st.maxsub_Z_exact,
        st.maxsub_four, st.maxsub_four_exact, st.xor_pairs, st.xor_Fzero, st.xor_lands_in_Z,
        st.bogo.spec, st.bogo.vsize, st.bogo.dim, st.bogo.in_four, st.bogo.in_Z,
        st.bogo.fzeros, st.budget_k);
}

static int xor_f3_k(const vector<int>& bits) {
    int v = 0;
    for (int b : bits) v = (v + b + v * b) % 3;
    return v;
}

static void check_xor_identities() {
    int fail = 0;
    for (int k = 1; k <= 6; ++k) {
        for (int mask = 0; mask < (1 << k); ++mask) {
            vector<int> bits(k);
            int xr = 0;
            for (int i = 0; i < k; ++i) {
                bits[i] = (mask >> i) & 1;
                xr ^= bits[i];
            }
            if (xor_f3_k(bits) != xr) ++fail;
        }
    }
    // degree of k-fold XOR as an F_3 polynomial
    for (int k = 2; k <= 5; ++k) {
        vector<int> f(1 << k);
        for (int mask = 0; mask < (1 << k); ++mask) {
            vector<int> bits(k);
            for (int i = 0; i < k; ++i) bits[i] = (mask >> i) & 1;
            f[mask] = xor_f3_k(bits);
        }
        int deg = degree_f3(f, k);
        std::printf("XOR_F3 k=%d degree=%d expected=%d\n", k, deg, k);
        if (deg != k) ++fail;
    }
    std::printf("XOR_IDENTITY fail=%d\n", fail);
}

static void check_composition_degree() {
    // TB pair on N=4: deg F(x XOR y) should be <= 2 deg F.
    int N = 4;
    vector<int> q, F;
    tb_pair(N, q, F);
    int dF = degree_f3(F, N);
    vector<int> comp(1 << (2 * N));
    for (int x = 0; x < (1 << N); ++x)
        for (int y = 0; y < (1 << N); ++y)
            comp[x | (y << N)] = F[x ^ y];
    int dc = degree_f3(comp, 2 * N);
    std::printf("COMPOSITION N=4 degF=%d deg_Fxor=%d bound=%d ok=%d\n", dF, dc, 2 * dF,
                dc <= 2 * dF);

    // 4-fold on N=3
    N = 3;
    tb_pair(N, q, F);
    dF = degree_f3(F, N);
    int M = 4 * N;
    vector<int> comp4(1 << M);
    for (int a = 0; a < (1 << N); ++a)
        for (int b = 0; b < (1 << N); ++b)
            for (int c = 0; c < (1 << N); ++c)
                for (int d = 0; d < (1 << N); ++d) {
                    int idx = a | (b << N) | (c << (2 * N)) | (d << (3 * N));
                    comp4[idx] = F[a ^ b ^ c ^ d];
                }
    int dc4 = degree_f3(comp4, M);
    std::printf("COMPOSITION4 N=3 degF=%d deg_Fxor4=%d bound=%d ok=%d\n", dF, dc4, 4 * dF,
                dc4 <= 4 * dF);
}

static void random_density_and_sumset() {
    // Linear congruential deterministic bits, not cryptographic.
    uint32_t rng = 1;
    auto next = [&]() {
        rng = rng * 1664525u + 1013904223u;
        return rng;
    };
    for (int N : {8, 10, 12}) {
        for (int d : {2, 3}) {
            int size = 1 << N;
            vector<int> coeff(size, 0);
            for (int mask = 1; mask < size; ++mask) {
                if (popcnt(mask) <= d) coeff[mask] = next() & 1;
            }
            vector<int> q(size, 0);
            for (int x = 0; x < size; ++x) {
                int s = 0;
                int sub = x;
                while (true) {
                    s ^= coeff[sub];
                    if (sub == 0) break;
                    sub = (sub - 1) & x;
                }
                q[x] = s;
            }
            q[0] = 0;
            auto Z = zero_set(q);
            int zc = card(Z);
            int dq = degree_f2(q, N);
            auto four = sumset(sumset(Z));
            std::printf("RAND N=%d d_req=%d dq=%d |Z|=%d min=%d dens_ok=%d |4Z|=%d full=%d\n",
                        N, d, dq, zc, 1 << std::max(N - dq, 0), zc >= (1 << std::max(N - dq, 0)),
                        card(four), card(four) == size);
        }
    }

    // Random dense set of density 1/4, not a polynomial zero set.
    for (int N : {8, 10, 12}) {
        int size = 1 << N;
        vector<char> A(size, 0);
        A[0] = 1;
        int target = size / 4;
        int have = 1;
        while (have < target) {
            int x = next() & (size - 1);
            if (!A[x]) {
                A[x] = 1;
                ++have;
            }
        }
        auto four = sumset(sumset(A));
        std::printf("RANDSET N=%d |A|=%d |4A|=%d full=%d\n", N, card(A), card(four),
                    card(four) == size);
    }
}

static void arithmetic_table() {
    std::printf("ARITHMETIC Sanders-scale vs counting engine\n");
    std::printf("  envelope uses C=8 in codim <= C d^4, an optimistic stand-in for O(d^4)\n");
    for (long long N : {1LL << 16, 1LL << 18, 1LL << 20, 1LL << 24, 1LL << 28}) {
        int d = 0;
        while ((1LL << (d + 1)) <= N) ++d;  // floor log2 N
        long long d4 = 1LL * d * d * d * d;
        long long dimV = N - 8 * d4;
        double kcap = log2_counting_budget_ub((int)std::min(N, 1LL << 30), d);
        int would = dimV > kcap;
        std::printf("  N=%lld d=floor_log2=%d d^4=%lld dimV_if_C=8=%lld "
                    "counting_k_ub=%.1f lift_would_contradict=%d\n",
                    N, d, d4, dimV, kcap, would);
    }
    std::printf("ARITHMETIC d=ceil(N^{1/4}) makes codimension O(d^4) comparable to N\n");
    for (int N : {64, 256, 1024, 4096, 1 << 16, 1 << 20}) {
        int d = 1;
        while (1LL * d * d * d * d < N) ++d;
        std::printf("  N=%d ceil_N^{1/4}=%d logN=%.1f\n", N, d, std::log2((double)N));
    }
}

int main() {
    check_xor_identities();
    check_composition_degree();
    random_density_and_sumset();
    arithmetic_table();

    vector<PairStats> rows;
    for (int N : {5, 6, 8, 9, 10}) {
        vector<int> q, F;
        tb_pair(N, q, F);
        rows.push_back(analyze_pair("tb_quad", N, q, F, true));
    }
    for (int N : {5, 8, 10, 12}) {
        vector<int> q, F;
        weight_pair(N, 2, 3, q, F);
        rows.push_back(analyze_pair("parity_wt3", N, q, F, N <= 10));
    }
    for (int N : {8, 10, 12, 14}) {
        vector<int> q, F;
        weight_pair(N, 4, 3, q, F);
        rows.push_back(analyze_pair("wt4_wt3", N, q, F, N <= 10));
    }
    // BBR: least max-degree pair with 2^a 3^b > N, q=0 iff 2^a | wt, F=0 iff 3^b | wt.
    for (int N : {8, 10, 12, 16}) {
        int best_d = 1e9, ba = 1, bb = 1;
        vector<int> bq, bF;
        for (int a = 0; a <= 5; ++a) {
            for (int b = 0; b <= 4; ++b) {
                if (a == 0 && b == 0) continue;
                long long mod = (1LL << a);
                for (int t = 0; t < b; ++t) mod *= 3;
                if (mod <= N) continue;
                vector<int> q, F;
                int modF = 1;
                for (int t = 0; t < b; ++t) modF *= 3;
                weight_pair(N, 1 << a, modF, q, F);
                int d = std::max(degree_f2(q, N), degree_f3(F, N));
                if (d < best_d) {
                    best_d = d;
                    ba = a;
                    bb = b;
                    bq = q;
                    bF = F;
                }
            }
        }
        char buf[64];
        std::snprintf(buf, sizeof(buf), "bbr_a%d_b%d", ba, bb);
        rows.push_back(analyze_pair(buf, N, bq, bF, N <= 10));
    }

    int weak_fail_lift = 0;
    int weak_pairs = 0;
    for (const auto& st : rows) {
        print_stats(st);
        if (st.cz == 1) {
            ++weak_pairs;
            bool four_escapes_Z = st.four > st.zc;
            bool F_vanishes_off_Z = st.fzeros_four_minus_Z > 0;
            bool xor_fails = st.xor_Fzero > 0;
            bool bogo_fails = st.bogo.in_four && !st.bogo.in_Z && st.bogo.fzeros > 0;
            if (four_escapes_Z && F_vanishes_off_Z && xor_fails) ++weak_fail_lift;
            std::printf("  LIFT_CHECK four_escapes_Z=%d F_vanishes_on_4Z_minus_Z=%d "
                        "Fxor_vanishes=%d bogo_F_vanishes=%d counting_blocks_full_space=%d\n",
                        four_escapes_Z, F_vanishes_off_Z, xor_fails, bogo_fails,
                        st.N > st.budget_k);
        }
    }
    std::printf("SUMMARY weak_pairs=%d lift_fails_on=%d\n", weak_pairs, weak_fail_lift);

    // Converse illustration: TB N=10, any subspace of dim > counting cap has an F-zero.
    {
        vector<int> q, F;
        tb_pair(10, q, F);
        int dF = degree_f3(F, 10);
        int kcap = max_k_with_pow_le(10, counting_budget(10, dF));
        int even_zeros = 0;
        int even_size = 0;
        for (int x = 0; x < 1024; ++x) if ((popcnt(x) & 1) == 0) {
            ++even_size;
            if (F[x] == 0) ++even_zeros;
        }
        std::printf("CONVERSE tb_N10 dF=%d kcap=%d even_hyperplane_dim=9 even_Fzeros=%d "
                    "full_Fzeros=%d\n",
                    dF, kcap, even_zeros, [&] {
                        int z = 0;
                        for (int x = 0; x < 1024; ++x)
                            if (F[x] == 0) ++z;
                        return z;
                    }());
        (void)even_size;
    }
    return 0;
}
