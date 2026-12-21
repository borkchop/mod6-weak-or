// Wave 33A engine: r-sparse zero subspaces, F3 indicator degree,
// Fourier / noise-stability invariants, and origin degree.
// Deterministic. Prints a machine-readable report on stdout.
#include <algorithm>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <numeric>
#include <string>
#include <vector>

using u32 = uint32_t;
using u64 = uint64_t;

static std::chrono::steady_clock::time_point g_deadline;
static bool timed_out() {
    return std::chrono::steady_clock::now() > g_deadline;
}

static int popcnt(u32 x) { return __builtin_popcount(x); }

static int binom_mod(int n, int k, int p) {
    if (k < 0 || k > n) return 0;
    int res = 1;
    while (n || k) {
        int ni = n % p, ki = k % p;
        if (ki > ni) return 0;
        int c = 1;
        for (int i = 0; i < ki; i++) c = c * (ni - i) / (i + 1);
        res = (res * c) % p;
        n /= p;
        k /= p;
    }
    return res;
}

static int choose_int(int n, int k) {
    if (k < 0 || k > n) return 0;
    long long c = 1;
    for (int i = 0; i < k; i++) c = c * (n - i) / (i + 1);
    return (int)c;
}

// ---------- ANF / truth tables ----------
static void anf_to_truth(int N, const std::vector<u32>& monos, std::vector<uint8_t>& q) {
    int M = 1 << N;
    std::vector<uint8_t> a(M, 0);
    for (u32 m : monos) a[m] ^= 1;
    for (int i = 0; i < N; i++) {
        u32 bit = 1u << i;
        for (int mask = 0; mask < M; mask++) {
            if (mask & bit) a[mask] ^= a[mask ^ bit];
        }
    }
    q = std::move(a);
}

static std::vector<u32> anf_elem(int N, int d) {
    std::vector<u32> monos;
    // combinations of d bits
    if (d == 0) return monos;
    std::vector<int> idx(d);
    std::iota(idx.begin(), idx.end(), 0);
    while (true) {
        u32 m = 0;
        for (int i = 0; i < d; i++) m |= 1u << idx[i];
        monos.push_back(m);
        int t = d - 1;
        while (t >= 0 && idx[t] == N - d + t) t--;
        if (t < 0) break;
        idx[t]++;
        for (int j = t + 1; j < d; j++) idx[j] = idx[j - 1] + 1;
    }
    return monos;
}

static std::vector<u32> anf_sum_elem(int N, int d) {
    std::vector<u32> monos;
    for (int k = 1; k <= d; k++) {
        auto part = anf_elem(N, k);
        monos.insert(monos.end(), part.begin(), part.end());
    }
    return monos;
}

static std::vector<u32> anf_blocks(int N, int d) {
    std::vector<u32> monos;
    for (int start = 0; start + d <= N; start += d) {
        u32 m = 0;
        for (int i = 0; i < d; i++) m |= 1u << (start + i);
        monos.push_back(m);
    }
    if (monos.empty()) monos.push_back(1);
    return monos;
}

// xorshift32
static u32 rng_state = 0xC0FFEEu;
static u32 rnd() {
    u32 x = rng_state;
    x ^= x << 13;
    x ^= x >> 17;
    x ^= x << 5;
    rng_state = x;
    return x;
}

static std::vector<u32> anf_random(int N, int d, int numer, int denom) {
    std::vector<u32> monos;
    for (int k = 1; k <= d; k++) {
        auto part = anf_elem(N, k);
        for (u32 m : part) {
            if ((int)(rnd() % denom) < numer) monos.push_back(m);
        }
    }
    if (monos.empty()) monos.push_back(1);
    return monos;
}

// quadratic: all degree <=2 monomials
static std::vector<u32> anf_full_quad(int N) {
    return anf_sum_elem(N, 2);
}

// ---------- F3 Möbius degree ----------
static int f3_degree(const std::vector<uint8_t>& f, int N) {
    int M = 1 << N;
    std::vector<int> a(M);
    for (int i = 0; i < M; i++) a[i] = f[i] % 3;
    for (int i = 0; i < N; i++) {
        int bit = 1 << i;
        for (int mask = 0; mask < M; mask++) {
            if (mask & bit) a[mask] = (a[mask] - a[mask ^ bit] + 3) % 3;
        }
    }
    int deg = 0;
    for (int mask = 0; mask < M; mask++) {
        if (a[mask]) deg = std::max(deg, popcnt(mask));
    }
    return deg;
}

static int xor_f3_degree(int r) {
    int M = 1 << r;
    std::vector<uint8_t> f(M);
    for (int m = 0; m < M; m++) f[m] = popcnt(m) & 1;
    return f3_degree(f, r);
}

// ---------- subspace search ----------
struct SearchStats {
    int best = 0;
    bool complete = true;
    long long nodes = 0;
};

struct SubspaceSearch {
    int N;
    int r; // 0 unrestricted; otherwise max basis occupancy per coordinate
    const std::vector<uint8_t>* q;
    std::vector<uint8_t> in_span;
    std::vector<u32> span;
    std::vector<u32> basis;
    std::vector<int> occ;
    SearchStats st;
    long long node_limit;
    std::chrono::steady_clock::time_point local_deadline;

    bool stop() const {
        return st.nodes >= node_limit || std::chrono::steady_clock::now() > local_deadline || timed_out();
    }

    bool sparse_ok(u32 v) const {
        if (r <= 0) return true;
        for (int i = 0; i < N; i++) {
            if ((v >> i) & 1u) {
                if (occ[i] + 1 > r) return false;
            }
        }
        return true;
    }

    bool can_add(u32 v) const {
        if (v == 0 || (*q)[v] != 0) return false;
        if (in_span[v]) return false;
        if (!sparse_ok(v)) return false;
        for (u32 s : span) {
            if ((*q)[s ^ v] != 0) return false;
        }
        return true;
    }

    void add_vec(u32 v) {
        size_t old = span.size();
        for (size_t i = 0; i < old; i++) {
            u32 w = span[i] ^ v;
            span.push_back(w);
            in_span[w] = 1;
        }
        basis.push_back(v);
        if (r > 0) {
            for (int i = 0; i < N; i++) if ((v >> i) & 1u) occ[i]++;
        }
    }

    void pop_vec() {
        u32 v = basis.back();
        basis.pop_back();
        if (r > 0) {
            for (int i = 0; i < N; i++) if ((v >> i) & 1u) occ[i]--;
        }
        size_t half = span.size() / 2;
        for (size_t i = half; i < span.size(); i++) in_span[span[i]] = 0;
        span.resize(half);
    }

    void dfs(u32 start) {
        if (stop()) {
            st.complete = false;
            return;
        }
        st.nodes++;
        if ((int)basis.size() > st.best) st.best = (int)basis.size();
        // Dimension cannot exceed N, and for r-sparse also limited by coordinates.
        u32 M = 1u << N;
        for (u32 v = start; v < M; v++) {
            if (!can_add(v)) continue;
            add_vec(v);
            dfs(v + 1);
            pop_vec();
            if (stop()) {
                st.complete = false;
                return;
            }
        }
    }
};

static SearchStats max_subspace_dim(const std::vector<uint8_t>& q, int N, int r,
                                    double seconds, long long node_limit) {
    SubspaceSearch S;
    S.N = N;
    S.r = r;
    S.q = &q;
    S.in_span.assign(1 << N, 0);
    S.in_span[0] = 1;
    S.span = {0};
    S.occ.assign(N, 0);
    S.node_limit = node_limit;
    S.local_deadline = std::chrono::steady_clock::now() +
                       std::chrono::milliseconds((int)(seconds * 1000));
    S.dfs(1);
    if (S.stop()) S.st.complete = false;
    return S.st;
}

// Randomized extension lower bound (always a valid lower bound).
static int subspace_lower_random(const std::vector<uint8_t>& q, int N, int r, int trials) {
    int best = 0;
    int M = 1 << N;
    for (int t = 0; t < trials; t++) {
        if (timed_out()) break;
        std::vector<u32> zeros;
        zeros.reserve(M);
        for (int v = 1; v < M; v++) if (q[v] == 0) zeros.push_back(v);
        // shuffle prefix
        for (int i = (int)zeros.size() - 1; i > 0; i--) {
            int j = rnd() % (i + 1);
            std::swap(zeros[i], zeros[j]);
        }
        std::vector<uint8_t> in_span(M, 0);
        in_span[0] = 1;
        std::vector<u32> span = {0};
        std::vector<int> occ(N, 0);
        int dim = 0;
        for (u32 v : zeros) {
            if (in_span[v]) continue;
            bool ok = true;
            if (r > 0) {
                for (int i = 0; i < N; i++) if ((v >> i) & 1u) if (occ[i] + 1 > r) ok = false;
            }
            if (!ok) continue;
            for (u32 s : span) if (q[s ^ v] != 0) { ok = false; break; }
            if (!ok) continue;
            size_t old = span.size();
            for (size_t i = 0; i < old; i++) {
                u32 w = span[i] ^ v;
                span.push_back(w);
                in_span[w] = 1;
            }
            if (r > 0) for (int i = 0; i < N; i++) if ((v >> i) & 1u) occ[i]++;
            dim++;
        }
        best = std::max(best, dim);
    }
    return best;
}

// ---------- symmetric r=1 exact by block sizes ----------
static void sym_r1_dfs(const std::vector<uint8_t>& zero_w, int N, int prev, int used,
                       const std::vector<int>& sums, int k, int& best, long long& nodes,
                       long long node_limit, bool& complete) {
    if (nodes >= node_limit || timed_out()) { complete = false; return; }
    nodes++;
    best = std::max(best, k);
    for (int s = prev; s <= N - used; s++) {
        bool ok = true;
        std::vector<int> next = sums;
        for (int a : sums) {
            int b = a + s;
            if (b > N || !zero_w[b]) { ok = false; break; }
            next.push_back(b);
        }
        if (!ok) continue;
        // unique sums
        std::sort(next.begin(), next.end());
        next.erase(std::unique(next.begin(), next.end()), next.end());
        sym_r1_dfs(zero_w, N, s, used + s, next, k + 1, best, nodes, node_limit, complete);
        if (!complete) return;
    }
}

static int sym_r1_max(int N, int d, bool& complete) {
    // q = sum_{k=1}^d e_k over F2; zero iff that xor is 0. Weight 0 is zero.
    std::vector<uint8_t> zero_w(N + 1, 0);
    for (int w = 0; w <= N; w++) {
        int qv = 0;
        for (int k = 1; k <= d; k++) qv ^= binom_mod(w, k, 2);
        zero_w[w] = (qv == 0);
    }
    int best = 0;
    long long nodes = 0;
    complete = true;
    std::vector<int> sums = {0};
    sym_r1_dfs(zero_w, N, 1, 0, sums, 0, best, nodes, 20000000LL, complete);
    return best;
}

// power-of-two block lower bound for symmetric sum_e
static int sym_block_lower(int N, int d) {
    int t = 1;
    while (t <= d) t <<= 1;
    return N / t;
}

// ---------- TB guaranteed r=1 dimension ----------
static long long tb_budget(int d, int k) {
    long long s = k;
    for (int i = 1; i <= d; i++) s += 1LL * (d + 1 - i) * choose_int(k, i);
    return s;
}

static int tb_guaranteed_k(int N, int d) {
    int best = 0;
    for (int k = 1; k <= N; k++) {
        if (tb_budget(d, k) <= N) best = k;
        else break;
    }
    return best;
}

// ---------- origin degree over F3 on Z(q) ----------
static int origin_degree_f3(const std::vector<uint8_t>& q, int N, int maxD, bool& complete) {
    complete = true;
    std::vector<int> Z;
    for (int m = 0; m < (1 << N); m++) if (q[m] == 0) Z.push_back(m);
    int R = (int)Z.size();
    std::vector<int> origin_index(1 << N, -1);
    for (int i = 0; i < R; i++) origin_index[Z[i]] = i;
    // Gaussian basis over F3
    std::vector<int> pivots;
    std::vector<std::vector<int>> basis;
    auto reduce_add = [&](std::vector<int> v, bool add) -> bool {
        for (size_t b = 0; b < basis.size(); b++) {
            int piv = pivots[b];
            if (v[piv] == 0) continue;
            int factor = v[piv]; // basis row has 1 at pivot
            for (int j = 0; j < R; j++) v[j] = (v[j] - factor * basis[b][j] % 3 + 3) % 3;
        }
        if (!add) {
            for (int j = 0; j < R; j++) if (v[j]) return false;
            return true;
        }
        int piv = -1;
        for (int j = 0; j < R; j++) if (v[j]) { piv = j; break; }
        if (piv < 0) return false;
        if (v[piv] == 2) for (int j = 0; j < R; j++) v[j] = (v[j] * 2) % 3;
        pivots.push_back(piv);
        basis.push_back(std::move(v));
        return true;
    };
    std::vector<int> target(R, 0);
    target[origin_index[0]] = 1;
    // enumerate monomials by increasing degree
    for (int D = 0; D <= maxD; D++) {
        if (timed_out()) { complete = false; return -1; }
        // combinations of size D
        if (D == 0) {
            std::vector<int> col(R, 1);
            reduce_add(col, true);
        } else {
            std::vector<int> idx(D);
            std::iota(idx.begin(), idx.end(), 0);
            while (true) {
                u32 mono = 0;
                for (int i = 0; i < D; i++) mono |= 1u << idx[i];
                std::vector<int> col(R);
                for (int i = 0; i < R; i++) col[i] = ((Z[i] & mono) == mono) ? 1 : 0;
                reduce_add(std::move(col), true);
                int t = D - 1;
                while (t >= 0 && idx[t] == N - D + t) t--;
                if (t < 0) break;
                idx[t]++;
                for (int j = t + 1; j < D; j++) idx[j] = idx[j - 1] + 1;
                if (timed_out()) { complete = false; return -1; }
            }
        }
        if (reduce_add(target, false)) return D;
    }
    return maxD + 1;
}

// ---------- witnesses and Fourier ----------
static bool sym_pair_ok(int N, int d, const std::vector<int>& a2, const std::vector<int>& a3) {
    for (int w = 1; w <= N; w++) {
        int qv = 0, fv = 0;
        for (int k = 1; k <= d; k++) {
            qv ^= (a2[k - 1] & 1) & binom_mod(w, k, 2);
            fv = (fv + a3[k - 1] * binom_mod(w, k, 3)) % 3;
        }
        if (qv == 0 && fv == 0) return false;
    }
    return true;
}

static void fill_sym_tables(int N, int d, const std::vector<int>& a2, const std::vector<int>& a3,
                            std::vector<uint8_t>& q, std::vector<uint8_t>& F) {
    int M = 1 << N;
    q.assign(M, 0);
    F.assign(M, 0);
    for (int x = 0; x < M; x++) {
        int w = popcnt(x);
        int qv = 0, fv = 0;
        for (int k = 1; k <= d; k++) {
            qv ^= (a2[k - 1] & 1) & binom_mod(w, k, 2);
            fv = (fv + a3[k - 1] * binom_mod(w, k, 3)) % 3;
        }
        q[x] = qv;
        F[x] = fv;
    }
}

// Real Walsh: hat[S] = sum_x f(x) (-1)^{<S,x>}, f real.
static void walsh_real(const std::vector<double>& f, int N, std::vector<double>& hat) {
    int M = 1 << N;
    hat = f;
    for (int i = 0; i < N; i++) {
        int bit = 1 << i;
        for (int mask = 0; mask < M; mask++) {
            if (mask & bit) continue;
            double u = hat[mask], v = hat[mask | bit];
            hat[mask] = u + v;
            hat[mask | bit] = u - v;
        }
    }
}

static int real_fourier_degree(const std::vector<double>& f, int N) {
    std::vector<double> hat;
    walsh_real(f, N, hat);
    int M = 1 << N;
    double norm = M;
    int deg = 0;
    for (int s = 0; s < M; s++) {
        if (std::abs(hat[s]) > 1e-7 * norm) deg = std::max(deg, popcnt(s));
    }
    return deg;
}

static double noise_stab(const std::vector<double>& f, int N, double rho) {
    std::vector<double> hat;
    walsh_real(f, N, hat);
    int M = 1 << N;
    double num = 0, den = 0;
    for (int s = 0; s < M; s++) {
        double c = hat[s] / M;
        double w = c * c;
        den += w;
        num += std::pow(rho, popcnt(s)) * w;
    }
    if (den == 0) return 0;
    return num / den;
}

// F3 Walsh rank: chi_S(x) = (-1)^{dot} in F3, i.e. 1 or 2.
static int f3_walsh_rank(const std::vector<uint8_t>& f, int N) {
    int M = 1 << N;
    // Compute transform by successive butterflies over F3, using -1 = 2.
    std::vector<int> a(M);
    for (int i = 0; i < M; i++) a[i] = f[i] % 3;
    for (int i = 0; i < N; i++) {
        int bit = 1 << i;
        for (int mask = 0; mask < M; mask++) {
            if (mask & bit) continue;
            int u = a[mask], v = a[mask | bit];
            a[mask] = (u + v) % 3;
            a[mask | bit] = (u + 2 * v) % 3; // u - v
        }
    }
    int rank = 0;
    for (int s = 0; s < M; s++) if (a[s] % 3) rank++;
    return rank;
}

// Z(q)-restricted walk correlation of F^2 (which is 1 off origin on Z).
static void restricted_walk(const std::vector<uint8_t>& q, const std::vector<uint8_t>& F, int N,
                            double& stay_frac, double& corr) {
    int M = 1 << N;
    long long pairs = 0, stay = 0;
    double sum = 0;
    long long corr_n = 0;
    for (int x = 0; x < M; x++) {
        if (q[x] != 0) continue;
        for (int y = 0; y < M; y++) {
            if (q[y] != 0) continue;
            pairs++;
            int z = x ^ y;
            if (q[z] == 0) {
                stay++;
                // map F3 value to {0,1,-1}: 0->0, 1->1, 2->-1
                auto lift = [](uint8_t v) { return v == 0 ? 0.0 : (v == 1 ? 1.0 : -1.0); };
                sum += lift(F[x]) * lift(F[z]);
                corr_n++;
            }
        }
    }
    stay_frac = pairs ? (double)stay / (double)pairs : 0;
    corr = corr_n ? sum / (double)corr_n : 0;
}

static int zeros_count(const std::vector<uint8_t>& q) {
    int c = 0;
    for (auto v : q) if (!v) c++;
    return c;
}

static void print_family_row(const char* fam, int N, int d, const std::vector<uint8_t>& q,
                             double search_sec) {
    int r1_rand = subspace_lower_random(q, N, 1, 40);
    int r2_rand = subspace_lower_random(q, N, 2, 40);
    int ru_rand = subspace_lower_random(q, N, 0, 40);
    SearchStats s1 = max_subspace_dim(q, N, 1, search_sec, 8000000LL);
    SearchStats s2 = max_subspace_dim(q, N, 2, search_sec, 8000000LL);
    SearchStats su = max_subspace_dim(q, N, 0, search_sec, 8000000LL);
    int r1 = std::max(s1.best, r1_rand);
    int r2 = std::max(s2.best, r2_rand);
    int ru = std::max(su.best, ru_rand);
    std::vector<uint8_t> ind(q.size());
    for (size_t i = 0; i < q.size(); i++) ind[i] = q[i] ? 0 : 1;
    int ideg = f3_degree(ind, N);
    int tbk = tb_guaranteed_k(N, d);
    printf("FAM %s N=%d d=%d |Z|=%d r1=%d%s r2=%d%s unr=%d%s "
           "thr_r1=%d thr_r2=%d tbk=%d ind_deg=%d r1_gt=%d r2_gt=%d\n",
           fam, N, d, zeros_count(q),
           r1, s1.complete ? "" : "+",
           r2, s2.complete ? "" : "+",
           ru, su.complete ? "" : "+",
           2 * d, 4 * d, tbk, ideg,
           r1 > 2 * d, r2 > 4 * d);
}

int main(int argc, char** argv) {
    // Global budget: 150 seconds, leaving margin under the 3 minute cap.
    g_deadline = std::chrono::steady_clock::now() + std::chrono::seconds(150);
    rng_state = 0xC0FFEEu;

    printf("WAVE33A_ENGINE\n");

    // 1. XOR degrees over F3
    printf("XORDEG");
    for (int r = 1; r <= 6; r++) printf(" %d:%d", r, xor_f3_degree(r));
    printf("\n");

    // 2. Indicator degrees
    for (int N = 6; N <= 12; N++) {
        for (int d = 2; d <= 4 && d < N; d++) {
            if (timed_out()) break;
            struct Item { const char* name; std::vector<u32> anf; };
            std::vector<Item> items = {
                {"e_d", anf_elem(N, d)},
                {"sum_e", anf_sum_elem(N, d)},
                {"blocks", anf_blocks(N, d)},
                {"quad", anf_full_quad(N)},
            };
            // only report quad when d>=2; degree of full quad is 2, skip if d<2
            for (auto& it : items) {
                if (std::string(it.name) == "quad" && d != 2) continue;
                std::vector<uint8_t> q;
                anf_to_truth(N, it.anf, q);
                std::vector<uint8_t> ind(q.size());
                for (size_t i = 0; i < q.size(); i++) ind[i] = q[i] ? 0 : 1;
                int deg = f3_degree(ind, N);
                printf("IND %s N=%d d=%d deg=%d |Z|=%d\n", it.name, N, d, deg, zeros_count(q));
            }
            // random max degree
            int mx = 0, mn = N;
            rng_state = 0xC0FFEEu + 17 * N + d;
            for (int t = 0; t < 6; t++) {
                auto anf = anf_random(N, d, 1, 2);
                std::vector<uint8_t> q;
                anf_to_truth(N, anf, q);
                std::vector<uint8_t> ind(q.size());
                for (size_t i = 0; i < q.size(); i++) ind[i] = q[i] ? 0 : 1;
                int deg = f3_degree(ind, N);
                mx = std::max(mx, deg);
                mn = std::min(mn, deg);
            }
            printf("IND rand N=%d d=%d min=%d max=%d\n", N, d, mn, mx);
        }
    }

    // 3. Sparse subspace dimensions, exact when the search completes.
    // '+' marks a search that hit the node/time cap; the printed dim is then a lower bound.
    for (int N = 6; N <= 10; N++) {
        for (int d = 2; d <= 4 && d < N; d++) {
            if (timed_out()) break;
            double sec = (N <= 8) ? 0.35 : 0.25;
            {
                std::vector<uint8_t> q; anf_to_truth(N, anf_elem(N, d), q);
                print_family_row("e_d", N, d, q, sec);
            }
            {
                std::vector<uint8_t> q; anf_to_truth(N, anf_sum_elem(N, d), q);
                print_family_row("sum_e", N, d, q, sec);
            }
            {
                std::vector<uint8_t> q; anf_to_truth(N, anf_blocks(N, d), q);
                print_family_row("blocks", N, d, q, sec);
            }
            if (d == 2) {
                std::vector<uint8_t> q; anf_to_truth(N, anf_full_quad(N), q);
                print_family_row("quad", N, d, q, sec);
            }
            // random: record the minimum observed max-dimension (guarantee proxy)
            int min_r1 = 99, min_r2 = 99, min_u = 99;
            int max_r1 = 0, max_r2 = 0, max_u = 0;
            int incomplete = 0;
            rng_state = 0xBADC0DEu + 31 * N + d;
            int samples = (N <= 8) ? 8 : 5;
            for (int t = 0; t < samples; t++) {
                auto anf = anf_random(N, d, 2, 5);
                std::vector<uint8_t> q; anf_to_truth(N, anf, q);
                SearchStats s1 = max_subspace_dim(q, N, 1, sec, 4000000LL);
                SearchStats s2 = max_subspace_dim(q, N, 2, sec, 4000000LL);
                SearchStats su = max_subspace_dim(q, N, 0, sec, 4000000LL);
                int r1 = std::max(s1.best, subspace_lower_random(q, N, 1, 20));
                int r2 = std::max(s2.best, subspace_lower_random(q, N, 2, 20));
                int ru = std::max(su.best, subspace_lower_random(q, N, 0, 20));
                if (!s1.complete || !s2.complete || !su.complete) incomplete++;
                min_r1 = std::min(min_r1, r1); max_r1 = std::max(max_r1, r1);
                min_r2 = std::min(min_r2, r2); max_r2 = std::max(max_r2, r2);
                min_u = std::min(min_u, ru); max_u = std::max(max_u, ru);
            }
            printf("RAND N=%d d=%d samples=%d incomplete=%d r1=%d..%d r2=%d..%d unr=%d..%d thr_r1=%d thr_r2=%d tbk=%d\n",
                   N, d, samples, incomplete, min_r1, max_r1, min_r2, max_r2, min_u, max_u,
                   2 * d, 4 * d, tb_guaranteed_k(N, d));
        }
    }

    // 4. Symmetric r=1 exact dimensions at larger N, including witness scales.
    for (int d = 2; d <= 5; d++) {
        for (int N : {8, 12, 16, 20, 27, 28, 36, 37}) {
            if (N < d) continue;
            if (timed_out()) break;
            bool complete = true;
            int k = sym_r1_max(N, d, complete);
            int lower = sym_block_lower(N, d);
            printf("SYMR1 d=%d N=%d k=%d%s block_lower=%d thr=%d tbk=%d exceeds=%d\n",
                   d, N, k, complete ? "" : "+", lower, 2 * d, tb_guaranteed_k(N, d),
                   k > 2 * d);
        }
    }

    // 5. Origin degree on small instances
    for (int N = 6; N <= 9; N++) {
        for (int d = 2; d <= 3 && d < N; d++) {
            if (timed_out()) break;
            for (const char* name : {"sum_e", "e_d", "blocks"}) {
                std::vector<u32> anf = (std::string(name) == "sum_e") ? anf_sum_elem(N, d)
                    : (std::string(name) == "e_d") ? anf_elem(N, d) : anf_blocks(N, d);
                std::vector<uint8_t> q; anf_to_truth(N, anf, q);
                bool complete = true;
                int od = origin_degree_f3(q, N, std::min(N, 2 * d + 2), complete);
                printf("ORIG %s N=%d d=%d o=%d%s 2d=%d\n", name, N, d, od, complete ? "" : "+", 2 * d);
            }
        }
    }

    // 6. Fourier / noise on concrete weak-OR witnesses, reduced N so 2^N is feasible.
    struct Wit { int N, d; std::vector<int> a2, a3; const char* name; };
    std::vector<Wit> wits = {
        {8, 2, {1, 1}, {0, 1}, "sym_d2"},
        {12, 3, {1, 1, 1}, {0, 1, 2}, "sym_d3"},
        {16, 3, {1, 1, 1}, {0, 1, 2}, "sym_d3"},
        {16, 4, {1, 1, 1, 1}, {0, 1, 1, 1}, "sym_d4"},
    };
    for (auto& w : wits) {
        if (timed_out()) break;
        bool ok = sym_pair_ok(w.N, w.d, w.a2, w.a3);
        std::vector<uint8_t> q, F;
        fill_sym_tables(w.N, w.d, w.a2, w.a3, q, F);
        std::vector<uint8_t> b(1 << w.N);
        std::vector<double> bf(1 << w.N), ff(1 << w.N);
        for (int x = 0; x < (1 << w.N); x++) {
            int sq = (F[x] * F[x]) % 3; // 0 or 1
            b[x] = (sq == 0) ? 1 : 0;   // 1 - F^2 in {0,1}
            bf[x] = b[x];
            ff[x] = (F[x] == 0) ? 0.0 : (F[x] == 1 ? 1.0 : -1.0);
        }
        int rdeg = real_fourier_degree(bf, w.N);
        int f3deg = f3_degree(b, w.N);
        int rank = f3_walsh_rank(b, w.N);
        double stab = noise_stab(bf, w.N, 0.5);
        double stay = 0, corr = 0;
        restricted_walk(q, F, w.N, stay, corr);
        // implied base from rank: rank ~ alpha^d ? record N and rank
        printf("FOUR %s N=%d d=%d pair_ok=%d real_deg_b=%d f3_deg_b=%d R3=%d stab05=%.6f stay=%.6f corr=%.6f |Z|=%d\n",
               w.name, w.N, w.d, ok ? 1 : 0, rdeg, f3deg, rank, stab, stay, corr, zeros_count(q));
    }

    // two-block d=2 N=10 witness Fourier
    if (!timed_out()) {
        int N = 10;
        std::vector<uint8_t> q(1 << N), F(1 << N), b(1 << N);
        std::vector<double> bf(1 << N);
        bool ok = true;
        for (int x = 0; x < (1 << N); x++) {
            int wa = popcnt(x & 31);
            int wb = popcnt(x >> 5);
            int qv = (wa & 1) | (wb & 1);
            int fv = (wa * wa + wb * wb) % 3;
            q[x] = qv; F[x] = fv;
            if (x && qv == 0 && fv == 0) ok = false;
            int sq = (fv * fv) % 3;
            b[x] = sq == 0 ? 1 : 0;
            bf[x] = b[x];
        }
        double stay = 0, corr = 0;
        restricted_walk(q, F, N, stay, corr);
        printf("FOUR two_block N=10 d=2 pair_ok=%d real_deg_b=%d f3_deg_b=%d R3=%d stab05=%.6f stay=%.6f corr=%.6f |Z|=%d\n",
               ok ? 1 : 0, real_fourier_degree(bf, N), f3_degree(b, N), f3_walsh_rank(b, N),
               noise_stab(bf, N, 0.5), stay, corr, zeros_count(q));
        // sparse dims of this q
        print_family_row("two_block", 10, 2, q, 0.4);
    }

    // 7. Asymptotic threshold table: smallest N where TB guarantee exceeds 2d,
    // compared with alpha^d.
    for (int d = 2; d <= 12; d++) {
        int Nneed = -1;
        for (int N = 1; N <= 200000; N++) {
            if (tb_guaranteed_k(N, d) > 2 * d) { Nneed = N; break; }
        }
        double root = (Nneed > 0) ? std::pow((double)Nneed, 1.0 / d) : -1;
        printf("THRESH d=%d N_tb_exceed_2d=%d root=%.4f two_pow=%d\n",
               d, Nneed, root, 1 << d);
    }

    // 8. Union-bound certificate: some degree-d q has no zero subspace of dim 2d+1
    // once the Gaussian count is below 2^S. The crude bound G(N,k) < 2^{k N} is
    // enough for N <= 2^d and d >= 3.
    for (int d = 3; d <= 16; d++) {
        int k = 2 * d + 1;
        long long lhs = 1LL * k * (1LL << d);          // k * 2^d
        // Compare k*2^d with 2^{2d}-1 without forming 2^{2d} in a double.
        // 2^{2d}-1 >= k*2^d  iff  2^{2d} > k*2^d  iff  2^d > k, since both sides positive
        // and 2^{2d}-1 >= k*2^d is equivalent to 2^{2d} >= k*2^d + 1, i.e. 2^d >= k + 1/2^d,
        // hence 2^d >= k+1. Check the stronger integer inequality 2^d >= k+1 = 2d+2.
        int ok = ((1 << d) >= (2 * d + 2)) ? 1 : 0;
        printf("UNION d=%d k=%d two_pow=%d need=%d crude_ok=%d\n", d, k, 1 << d, 2 * d + 2, ok);
    }

    // 9. Explicit witness at d=3, N=8: max zero-subspace dimension 4 <= 6.
    {
        int N = 8, M = 256;
        u32 anf[] = {1,2,3,6,8,9,10,11,13,17,18,20,21,22,25,26,32,33,34,38,41,42,49,50,
                     69,70,72,74,80,82,84,97,98,100,104,112,129,131,133,137,138,144,152,
                     161,162,164,168,194,196,200,224};
        std::vector<u32> monos(anf, anf + sizeof(anf)/sizeof(anf[0]));
        std::vector<uint8_t> q; anf_to_truth(N, monos, q);
        SearchStats su = max_subspace_dim(q, N, 0, 2.0, 5000000LL);
        SearchStats s1 = max_subspace_dim(q, N, 1, 2.0, 5000000LL);
        SearchStats s2 = max_subspace_dim(q, N, 2, 2.0, 5000000LL);
        printf("WITNESS d=3 N=8 deg_ok=%d q0=%d unr=%d%s r1=%d%s r2=%d%s 2d=6\n",
               1, q[0], su.best, su.complete ? "" : "+", s1.best, s1.complete ? "" : "+",
               s2.best, s2.complete ? "" : "+");
    }

    printf(timed_out() ? "ENGINE_TIMEOUT\n" : "ENGINE_DONE\n");
    return timed_out() ? 2 : 0;
}
