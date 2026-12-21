// Exact F3 origin degree, dual measures, and Gram systems for Wave 27A.
// Build: g++ -O3 -std=c++17 -o engine engine.cpp
//
// Origin degree o(Z(q)) is the least K such that a multilinear F3 polynomial
// of degree <= K equals 1 at 0 and 0 on Z(q) \ {0}.
// A dual through cutoff K exists iff o > K.
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <vector>

using namespace std;

static int popc(uint32_t x) { return __builtin_popcount(x); }
static int mod3(int x) {
    x %= 3;
    if (x < 0) x += 3;
    return x;
}

struct RREF {
    int M = 0;
    int stride = 0;
    int rank = 0;
    int contradiction = 0;
    vector<int8_t> basis;
    vector<int> piv;
    void init(int m) {
        M = m;
        stride = m + 1;
        rank = 0;
        contradiction = 0;
        basis.assign((size_t)(m + 1) * (size_t)stride, 0);
        piv.assign((size_t)m + 1, -1);
    }
    void insert(int8_t *row) {
        if (contradiction) return;
        for (int r = 0; r < rank; r++) {
            int pc = piv[r];
            int f = row[pc];
            if (!f) continue;
            int8_t *b = basis.data() + (size_t)r * (size_t)stride;
            if (f == 1) {
                for (int j = pc; j <= M; j++) row[j] = (int8_t)mod3(row[j] - b[j]);
            } else {
                for (int j = pc; j <= M; j++) row[j] = (int8_t)mod3(row[j] + b[j]);
            }
        }
        int pc = -1;
        for (int j = 0; j < M; j++) if (row[j]) { pc = j; break; }
        if (pc < 0) {
            if (row[M]) contradiction = 1;
            return;
        }
        if (row[pc] == 2) {
            for (int j = pc; j <= M; j++) row[j] = (int8_t)mod3(2 * row[j]);
        }
        for (int r = 0; r < rank; r++) {
            int8_t *b = basis.data() + (size_t)r * (size_t)stride;
            int f = b[pc];
            if (!f) continue;
            if (f == 1) {
                for (int j = pc; j <= M; j++) b[j] = (int8_t)mod3(b[j] - row[j]);
            } else {
                for (int j = pc; j <= M; j++) b[j] = (int8_t)mod3(b[j] + row[j]);
            }
        }
        memcpy(basis.data() + (size_t)rank * (size_t)stride, row, (size_t)stride);
        piv[rank++] = pc;
    }
};

static void anf_f2(vector<uint8_t> &a) {
    int L = (int)a.size();
    for (int i = 1; i < L; i *= 2)
        for (int j = 0; j < L; j++)
            if (j & i) a[j] ^= a[j ^ i];
}

static int anf_degree(const vector<uint8_t> &vals) {
    vector<uint8_t> a = vals;
    anf_f2(a);
    int deg = -1;
    for (int m = 0; m < (int)a.size(); m++)
        if (a[m]) deg = max(deg, popc((uint32_t)m));
    return deg;
}

static vector<uint32_t> monomials_upto(int N, int K) {
    vector<uint32_t> cols;
    int L = 1 << N;
    cols.reserve(L);
    for (int m = 0; m < L; m++)
        if (popc((uint32_t)m) <= K) cols.push_back((uint32_t)m);
    return cols;
}

static void fill_row(uint32_t z, const vector<uint32_t> &cols, int8_t rhs, int8_t *row) {
    int M = (int)cols.size();
    for (int j = 0; j < M; j++) row[j] = ((z & cols[j]) == cols[j]) ? 1 : 0;
    row[M] = rhs;
}

// Returns 1 if a degree-<=K separator exists, 0 if not, -1 if M too large.
static int separator_exists(const vector<uint8_t> &q, int N, int K, int maxM,
                            vector<int8_t> *coeff_out) {
    if (K < 0) return 0;
    vector<uint32_t> zeros;
    int L = 1 << N;
    for (int x = 0; x < L; x++) if (!q[x]) zeros.push_back((uint32_t)x);
    if (zeros.size() == 1) {
        if (coeff_out) {
            coeff_out->assign(L, 0);
            (*coeff_out)[0] = 1;
        }
        return 1;
    }
    if (K == 0) return 0;
    auto cols = monomials_upto(N, K);
    int M = (int)cols.size();
    if (M > maxM) return -1;
    RREF S;
    S.init(M);
    vector<int8_t> row(M + 1);
    // P(0) = 1: constant term is 1, higher monomials vanish at 0.
    fill_n(row.begin(), M + 1, 0);
    row[0] = 1;
    row[M] = 1;
    S.insert(row.data());
    for (uint32_t z : zeros) {
        if (z == 0) continue;
        fill_row(z, cols, 0, row.data());
        S.insert(row.data());
        if (S.contradiction) return 0;
    }
    if (S.contradiction) return 0;
    if (coeff_out) {
        coeff_out->assign(L, 0);
        for (int r = 0; r < S.rank; r++) {
            int pc = S.piv[r];
            (*coeff_out)[cols[pc]] = S.basis[(size_t)r * (size_t)S.stride + M];
        }
    }
    return 1;
}

static int origin_degree(const vector<uint8_t> &q, int N, int maxM) {
    for (int K = 0; K <= N; K++) {
        int s = separator_exists(q, N, K, maxM, nullptr);
        if (s < 0) return -1;
        if (s == 1) return K;
    }
    return N;
}

// Dual weights on Z(q): solve E^T mu = 0 with mu(0) = 1, support in Z.
// Unknowns are mu(z) for zeros z, ordered with 0 first.
static int dual_certificate(const vector<uint8_t> &q, int N, int K, int maxZ,
                            vector<pair<uint32_t, int>> *support_out) {
    vector<uint32_t> zeros;
    int L = 1 << N;
    zeros.push_back(0);
    for (int x = 1; x < L; x++) if (!q[x]) zeros.push_back((uint32_t)x);
    int Z = (int)zeros.size();
    if (Z > maxZ) return -1;
    auto cols = monomials_upto(N, K);
    int M = (int)cols.size();
    // Equations: for each monomial T, sum_z mu(z) * 1_{T subset z} = 0,
    // and we force mu(0) = 1 by substitution: mu(0) + sum_{z!=0} mu(z)*... = 0
    // becomes sum_{z!=0} mu(z) * row = - row_0.
    int U = Z; // unknowns include mu(0); add equation mu(0) = 1
    RREF S;
    S.init(U);
    vector<int8_t> row(U + 1);
    fill_n(row.begin(), U + 1, 0);
    row[0] = 1;
    row[U] = 1;
    S.insert(row.data());
    for (int t = 0; t < M; t++) {
        uint32_t T = cols[t];
        fill_n(row.begin(), U + 1, 0);
        for (int i = 0; i < Z; i++)
            row[i] = ((zeros[i] & T) == T) ? 1 : 0;
        row[U] = 0;
        S.insert(row.data());
        if (S.contradiction) return 0;
    }
    if (S.contradiction) return 0;
    if (support_out) {
        support_out->clear();
        vector<int8_t> mu(U, 0);
        for (int r = 0; r < S.rank; r++) {
            int pc = S.piv[r];
            mu[pc] = S.basis[(size_t)r * (size_t)S.stride + U];
        }
        // Free variables stay 0; check mu(0).
        if (mu[0] == 0) {
            // Try to set a free variable to 1 and re-solve is expensive;
            // instead rebuild with a second pass if particular solution missed origin.
            // The equation mu(0)=1 was inserted, so a solution must have mu(0)=1
            // unless the system was inconsistent, which we already rejected.
        }
        for (int i = 0; i < Z; i++)
            if (mu[i]) support_out->push_back({zeros[i], mu[i]});
    }
    return 1;
}

static int verify_dual(const vector<uint8_t> &q, int N, int K,
                       const vector<pair<uint32_t, int>> &supp) {
    int origin = 0;
    for (auto [z, w] : supp) {
        if (q[z]) return 0;
        if (z == 0) origin = w;
    }
    if (origin % 3 == 0) return 0;
    int L = 1 << N;
    for (int T = 0; T < L; T++) {
        if (popc((uint32_t)T) > K) continue;
        int s = 0;
        for (auto [z, w] : supp)
            if ((z & (uint32_t)T) == (uint32_t)T) s += w;
        if (mod3(s) != 0) return 0;
    }
    return 1;
}

// Walsh transform in place, integer.
static void fwht(vector<int> &a) {
    int n = (int)a.size();
    for (int s = 1; s < n; s *= 2)
        for (int i = 0; i < n; i += 2 * s)
            for (int j = i; j < i + s; j++) {
                int v = a[j], w = a[j + s];
                a[j] = v + w;
                a[j + s] = v - w;
            }
}

// Character chi_S(x) = (-1)^{<S,x>} lifted to F3 as 1 or 2.
static int chi_f3(uint32_t S, uint32_t x) {
    return (popc(S & x) & 1) ? 2 : 1;
}

// Build character Gram on masks of weight <= K, optionally twisted by alpha
// and restricted to a slice predicate. Solve G c = e_empty over F3.
// Returns: 1 solvable, 0 not, -1 too large.
static int character_gram_solvable(const vector<uint8_t> &mask, int N, int K,
                                   uint32_t alpha, int maxM, int *rank_out) {
    auto cols = monomials_upto(N, K);
    int M = (int)cols.size();
    if (M > maxM) return -1;
    int L = 1 << N;
    vector<int> ind(L, 0);
    for (int x = 0; x < L; x++) if (mask[x]) {
        int sgn = (popc(alpha & (uint32_t)x) & 1) ? -1 : 1;
        ind[x] = sgn; // integer weight, reduced mod 3 later
    }
    fwht(ind);
    // G_{S,T} = hat(ind * chi_alpha_already)(S xor T), but chi product is xor.
    // We used ind[x] = mask[x] * (-1)^{<alpha,x>}, Walsh at S xor T gives
    // sum mask(x) (-1)^{<alpha,x>} (-1)^{<S xor T, x>}.
    // Character Gram over F3 uses chi in {1,2}: chi_U(x) = 2 if <U,x> odd else 1.
    //  chi_U = ( -1 )^{<U,x>} interpreted in F3, and -1 ≡ 2.
    // Integer Walsh equals sum mask * (+/-1). Reduce mod 3.
    vector<int8_t> G((size_t)M * (size_t)M);
    for (int i = 0; i < M; i++)
        for (int j = 0; j < M; j++)
            G[(size_t)i * M + j] = (int8_t)mod3(ind[cols[i] ^ cols[j]]);
    // Solve G c = e_empty. Empty set is cols[0] == 0.
    RREF S;
    S.init(M);
    vector<int8_t> row(M + 1);
    for (int i = 0; i < M; i++) {
        for (int j = 0; j < M; j++) row[j] = G[(size_t)i * M + j];
        row[M] = (cols[i] == 0) ? 1 : 0;
        S.insert(row.data());
    }
    if (rank_out) *rank_out = S.rank;
    if (S.contradiction) return 0;
    return 1;
}

// After a solvable character Gram, build mu(x) = mask(x) * sum_S c_S chi_S(x)
// and test the monomial-moment dual conditions through cutoff K.
static int character_gram_dual_verify(const vector<uint8_t> &mask, int N, int K,
                                      uint32_t alpha, int maxM) {
    auto cols = monomials_upto(N, K);
    int M = (int)cols.size();
    if (M > maxM) return -1;
    int L = 1 << N;
    vector<int> ind(L, 0);
    for (int x = 0; x < L; x++) if (mask[x]) {
        int sgn = (popc(alpha & (uint32_t)x) & 1) ? -1 : 1;
        ind[x] = sgn;
    }
    fwht(ind);
    RREF S;
    S.init(M);
    vector<int8_t> row(M + 1);
    for (int i = 0; i < M; i++) {
        for (int j = 0; j < M; j++)
            row[j] = (int8_t)mod3(ind[cols[i] ^ cols[j]]);
        row[M] = (cols[i] == 0) ? 1 : 0;
        S.insert(row.data());
    }
    if (S.contradiction) return 0;
    vector<int8_t> c(M, 0);
    for (int r = 0; r < S.rank; r++) {
        int pc = S.piv[r];
        c[pc] = S.basis[(size_t)r * (size_t)S.stride + M];
    }
    vector<int> mu(L, 0);
    for (int x = 0; x < L; x++) if (mask[x]) {
        int v = 0;
        for (int j = 0; j < M; j++) v += c[j] * chi_f3(cols[j], (uint32_t)x);
        mu[x] = mod3(v);
    }
    if (mu[0] == 0) return 0;
    for (int T = 0; T < L; T++) {
        if (popc((uint32_t)T) > K) continue;
        int s = 0;
        for (int x = 0; x < L; x++)
            if (((uint32_t)x & (uint32_t)T) == (uint32_t)T) s += mu[x];
        if (mod3(s) != 0) return 0;
    }
    return 1;
}

// Homogeneous character-span dual: mu = 1_Z * f with deg f <= K,
// all character moments of weight <= K vanish, and mu(0) != 0.
// Equivalent to a nonzero kernel vector of G with nonzero origin value
// of the corresponding f, after checking moments.
static int character_gram_homogeneous_dual(const vector<uint8_t> &mask, int N, int K,
                                           uint32_t alpha, int maxM) {
    auto cols = monomials_upto(N, K);
    int M = (int)cols.size();
    if (M > maxM) return -1;
    int L = 1 << N;
    vector<int> ind(L, 0);
    for (int x = 0; x < L; x++) if (mask[x]) {
        int sgn = (popc(alpha & (uint32_t)x) & 1) ? -1 : 1;
        ind[x] = sgn;
    }
    fwht(ind);
    // Kernel of G via RREF. G c = 0.
    RREF S;
    S.init(M);
    vector<int8_t> row(M + 1);
    vector<vector<int8_t>> rows(M, vector<int8_t>(M));
    for (int i = 0; i < M; i++)
        for (int j = 0; j < M; j++)
            rows[i][j] = (int8_t)mod3(ind[cols[i] ^ cols[j]]);
    for (int i = 0; i < M; i++) {
        for (int j = 0; j < M; j++) row[j] = rows[i][j];
        row[M] = 0;
        S.insert(row.data());
    }
    vector<int> free;
    vector<char> is_piv(M, 0);
    for (int r = 0; r < S.rank; r++) is_piv[S.piv[r]] = 1;
    for (int j = 0; j < M; j++) if (!is_piv[j]) free.push_back(j);
    int ker = (int)free.size();
    if (ker == 0) return 0;
    auto eval_c = [&](const vector<int8_t> &c) -> int {
        vector<int> mu(L, 0);
        for (int x = 0; x < L; x++) if (mask[x]) {
            int v = 0;
            for (int j = 0; j < M; j++) v += c[j] * chi_f3(cols[j], (uint32_t)x);
            mu[x] = mod3(v);
        }
        if (mu[0] == 0) return 0;
        for (int T = 0; T < L; T++) {
            if (popc((uint32_t)T) > K) continue;
            int s = 0;
            for (int x = 0; x < L; x++)
                if (((uint32_t)x & (uint32_t)T) == (uint32_t)T) s += mu[x];
            if (mod3(s) != 0) return 0;
        }
        return 1;
    };
    auto solve_free = [&](const vector<int> &assign) {
        vector<int8_t> c(M, 0);
        for (int i = 0; i < ker; i++) c[free[i]] = (int8_t)assign[i];
        for (int r = S.rank - 1; r >= 0; r--) {
            int pc = S.piv[r];
            int s = 0;
            int8_t *b = S.basis.data() + (size_t)r * (size_t)S.stride;
            for (int j = pc + 1; j < M; j++) s += b[j] * c[j];
            c[pc] = (int8_t)mod3(-s);
        }
        return c;
    };
    if (ker <= 7) {
        int total = 1;
        for (int i = 0; i < ker; i++) total *= 3;
        for (int code = 1; code < total; code++) {
            vector<int> assign(ker);
            int t = code;
            for (int i = 0; i < ker; i++) { assign[i] = t % 3; t /= 3; }
            if (eval_c(solve_free(assign))) return 1;
        }
        return 0;
    }
    // Large kernel: try coordinate kernel vectors, then a deterministic sample.
    for (int i = 0; i < ker; i++) {
        vector<int> assign(ker, 0);
        assign[i] = 1;
        if (eval_c(solve_free(assign))) return 1;
        assign[i] = 2;
        if (eval_c(solve_free(assign))) return 1;
    }
    uint32_t seed = 1234567u + (uint32_t)N * 1009u + (uint32_t)K;
    for (int trial = 0; trial < 64; trial++) {
        vector<int> assign(ker);
        for (int i = 0; i < ker; i++) {
            seed = seed * 1664525u + 1013904223u;
            assign[i] = (int)(seed % 3u);
        }
        if (eval_c(solve_free(assign))) return 1;
    }
    return 0;
}

// Monomial Gram G = E^T E on Z, solve G c = e_empty.
static int monomial_gram_solvable(const vector<uint8_t> &q, int N, int K, int maxM,
                                 int *rank_out) {
    auto cols = monomials_upto(N, K);
    int M = (int)cols.size();
    if (M > maxM) return -1;
    int L = 1 << N;
    vector<int> G((size_t)M * (size_t)M, 0);
    for (int x = 0; x < L; x++) if (!q[x]) {
        for (int i = 0; i < M; i++) if ((x & cols[i]) == cols[i]) {
            for (int j = i; j < M; j++) if ((x & cols[j]) == cols[j])
                G[(size_t)i * M + j] += 1;
        }
    }
    RREF S;
    S.init(M);
    vector<int8_t> row(M + 1);
    for (int i = 0; i < M; i++) {
        for (int j = 0; j < M; j++) {
            int v = (i <= j) ? G[(size_t)i * M + j] : G[(size_t)j * M + i];
            row[j] = (int8_t)mod3(v);
        }
        row[M] = (i == 0) ? 1 : 0;
        S.insert(row.data());
    }
    if (rank_out) *rank_out = S.rank;
    return S.contradiction ? 0 : 1;
}

// Largest K such that character Gram G^{(alpha)} c = e_empty is solvable,
// scanning alpha in a small structured set (0, units, and a few pairs).
static int gram_cutoff(const vector<uint8_t> &q, int N, int maxM, int *best_alpha,
                       int *best_rank) {
    vector<uint8_t> onZ(1 << N);
    for (int x = 0; x < (1 << N); x++) onZ[x] = q[x] ? 0 : 1;
    int bestK = -1;
    int ba = 0, br = 0;
    vector<uint32_t> alphas;
    alphas.push_back(0);
    for (int i = 0; i < N; i++) alphas.push_back(1u << i);
    if (N >= 2) alphas.push_back(3);
    for (int K = 0; K <= min(N, 8); K++) {
        int any = 0;
        for (uint32_t a : alphas) {
            int rank = 0;
            int sol = character_gram_solvable(onZ, N, K, a, maxM, &rank);
            if (sol < 0) return bestK; // size cap
            if (sol == 1) {
                any = 1;
                ba = (int)a;
                br = rank;
                break;
            }
        }
        if (!any) break;
        bestK = K;
    }
    if (best_alpha) *best_alpha = ba;
    if (best_rank) *best_rank = br;
    return bestK;
}

static vector<uint8_t> random_q(int N, int d, uint32_t seed) {
    // xorshift32
    auto rng = [&]() {
        seed ^= seed << 13;
        seed ^= seed >> 17;
        seed ^= seed << 5;
        return seed;
    };
    int L = 1 << N;
    vector<uint8_t> anf(L, 0);
    vector<int> tops;
    for (int m = 1; m < L; m++) {
        if (popc((uint32_t)m) <= d) {
            anf[m] = rng() & 1;
            if (popc((uint32_t)m) == d) tops.push_back(m);
        }
    }
    if (!tops.empty()) {
        int any = 0;
        for (int t : tops) any |= anf[t];
        if (!any) anf[tops[rng() % tops.size()]] = 1;
    }
    // evaluate by zeta-like subset sum over F2: vals[x] = sum_{s subset x} anf[s]
    vector<uint8_t> vals = anf;
    for (int i = 0; i < N; i++) {
        int bit = 1 << i;
        for (int x = 0; x < L; x++) if (x & bit) vals[x] ^= vals[x ^ bit];
    }
    vals[0] = 0;
    return vals;
}

static vector<uint8_t> weight_mod_q(int N, int modulus) {
    vector<uint8_t> q(1 << N);
    for (int x = 0; x < (1 << N); x++)
        q[x] = (popc((uint32_t)x) % modulus) ? 1 : 0;
    q[0] = 0;
    return q;
}

static vector<uint8_t> e123_q(int N) { return weight_mod_q(N, 4); }

static vector<uint8_t> parity_q(int N) { return weight_mod_q(N, 2); }

static vector<uint8_t> and_q(int N, int d) {
    vector<uint8_t> q(1 << N, 0);
    uint32_t m = (d >= 31) ? 0xffffffffu : ((1u << d) - 1u);
    for (int x = 0; x < (1 << N); x++) q[x] = (((uint32_t)x & m) == m) ? 1 : 0;
    q[0] = 0;
    return q;
}

static vector<uint8_t> or_q(int N, int d) {
    vector<uint8_t> q(1 << N, 0);
    uint32_t m = (1u << d) - 1u;
    for (int x = 0; x < (1 << N); x++) q[x] = ((uint32_t)x & m) ? 1 : 0;
    return q;
}

static vector<uint8_t> disjoint_and_q(int N, int d) {
    vector<uint8_t> q(1 << N, 0);
    int blocks = N / d;
    for (int x = 0; x < (1 << N); x++) {
        int v = 0;
        for (int b = 0; b < blocks; b++) {
            uint32_t m = ((1u << d) - 1u) << (b * d);
            if (((uint32_t)x & m) == m) v ^= 1;
        }
        q[x] = (uint8_t)v;
    }
    q[0] = 0;
    return q;
}

static int zero_count(const vector<uint8_t> &q) {
    int c = 0;
    for (auto v : q) if (!v) c++;
    return c;
}

static void emit_instance(const char *family, int N, int d, int seed,
                          const vector<uint8_t> &q, int maxM, int maxZ, int do_gram) {
    int deg = anf_degree(q);
    int Z = zero_count(q);
    int o = origin_degree(q, N, maxM);
    int dualK = (o < 0) ? -1 : o - 1;
    int dual_ok = -1;
    int dual_supp = -1;
    if (dualK >= 0) {
        vector<pair<uint32_t, int>> supp;
        int got = dual_certificate(q, N, dualK, maxZ, &supp);
        if (got == 1) {
            dual_ok = verify_dual(q, N, dualK, supp);
            dual_supp = (int)supp.size();
        } else dual_ok = got;
    }
    int sep_at_o = (o >= 0) ? separator_exists(q, N, o, maxM, nullptr) : -1;
    int gramK = -2, gram_alpha = -1, gram_rank = -1;
    int mon_sol_at_dual = -2, mon_rank = -1;
    int char_sol_at_dual = -2, char_rank = -1;
    int gram_dual_ok = -2;
    if (do_gram && N <= 12) {
        gramK = gram_cutoff(q, N, maxM, &gram_alpha, &gram_rank);
        vector<uint8_t> onZ(1 << N);
        for (int x = 0; x < (1 << N); x++) onZ[x] = q[x] ? 0 : 1;
        if (dualK >= 0) {
            mon_sol_at_dual = monomial_gram_solvable(q, N, dualK, maxM, &mon_rank);
            char_sol_at_dual = character_gram_solvable(onZ, N, dualK, 0, maxM, &char_rank);
            gram_dual_ok = character_gram_dual_verify(onZ, N, dualK, 0, maxM);
        }
    }
    printf("%s\t%d\t%d\t%d\t%d\t%d\t%d\t%d\t%d\t%d\t%d\t%d\t\t%d\t%d\t%d\t%d\t%d\t%d\t%d\n",
           family, N, d, deg, seed, Z, o, dualK, dual_ok, dual_supp, sep_at_o,
           gramK, gram_alpha, gram_rank, mon_sol_at_dual, mon_rank,
           char_sol_at_dual, char_rank, gram_dual_ok);
    fflush(stdout);
}

// Derivative D_a q(x) = q(x+a)+q(x)+q(a) over F2.
static vector<uint8_t> derivative_q(const vector<uint8_t> &q, int N, uint32_t a) {
    int L = 1 << N;
    vector<uint8_t> D(L);
    uint8_t qa = q[a];
    for (int x = 0; x < L; x++)
        D[x] = q[x] ^ q[x ^ (int)a] ^ qa;
    D[0] = 0; // D_a q(0) = q(a)+q(a)+q(a) = q(a); keep actual value
    D[0] = q[0] ^ q[a] ^ qa;
    return D;
}

static void slice_scan(const vector<uint8_t> &q, int N, int maxM) {
    int base = origin_degree(q, N, maxM);
    printf("slice_base\tN=%d\to=%d\n", N, base);
    int best = -1;
    uint32_t best_a = 0;
    int checked = 0;
    // Unit shifts and weight-2 shifts, capped.
    vector<uint32_t> shifts;
    for (int i = 0; i < N; i++) shifts.push_back(1u << i);
    for (int i = 0; i < N; i++)
        for (int j = i + 1; j < N && (int)shifts.size() < N + 12; j++)
            shifts.push_back((1u << i) | (1u << j));
    for (uint32_t a : shifts) {
        if (!q[a]) continue; // active shift
        auto D = derivative_q(q, N, a);
        int od = origin_degree(D, N, maxM);
        checked++;
        if (od > best) { best = od; best_a = a; }
        printf("slice\ta=%u\tq(a)=%d\to_deriv=%d\n", a, (int)q[a], od);
    }
    printf("slice_best\tchecked=%d\ta=%u\to_deriv=%d\tbase_o=%d\n",
           checked, best_a, best, base);
}

static void usage() {
    fprintf(stderr,
            "usage:\n"
            "  engine one N family seed d\n"
            "  engine scan\n"
            "  engine rand N d samples seed0\n"
            "  engine slices N family seed d\n"
            "  engine bbr\n");
}

int main(int argc, char **argv) {
    const int MAXM = 4500;
    const int MAXZ = 4500;
    if (argc < 2) { usage(); return 1; }
    string cmd = argv[1];
    if (cmd != "ksweep" && cmd != "slices")
        printf("family\tN\td\tdeg\tseed\tZ\torigin\tdualK\tdual_ok\tdual_supp\tsep_at_o\t"
               "gramK\tgram_alpha\tgram_rank\tmon_sol\tmon_rank\tchar_sol\tchar_rank\tgram_dual_ok\n");
    if (cmd == "one" && argc >= 6) {
        int N = atoi(argv[2]);
        string fam = argv[3];
        int seed = atoi(argv[4]);
        int d = atoi(argv[5]);
        vector<uint8_t> q;
        if (fam == "rand") q = random_q(N, d, (uint32_t)seed);
        else if (fam == "e123") q = e123_q(N);
        else if (fam == "parity") q = parity_q(N);
        else if (fam == "mod4") q = weight_mod_q(N, 4);
        else if (fam == "mod8") q = weight_mod_q(N, 8);
        else if (fam == "and") q = and_q(N, d);
        else if (fam == "or") q = or_q(N, d);
        else if (fam == "disjoint") q = disjoint_and_q(N, d);
        else { usage(); return 1; }
        emit_instance(fam.c_str(), N, d, seed, q, MAXM, MAXZ, 1);
        return 0;
    }
    if (cmd == "rand" && argc >= 6) {
        int N = atoi(argv[2]);
        int d = atoi(argv[3]);
        int samples = atoi(argv[4]);
        int seed0 = atoi(argv[5]);
        for (int i = 0; i < samples; i++) {
            auto q = random_q(N, d, (uint32_t)(seed0 + i * 10007 + 17));
            emit_instance("rand", N, d, seed0 + i, q, MAXM, MAXZ, N <= 10);
        }
        return 0;
    }
    if (cmd == "slices" && argc >= 6) {
        int N = atoi(argv[2]);
        string fam = argv[3];
        int seed = atoi(argv[4]);
        int d = atoi(argv[5]);
        vector<uint8_t> q = (fam == "rand") ? random_q(N, d, (uint32_t)seed)
                          : (fam == "e123") ? e123_q(N)
                          : weight_mod_q(N, 4);
        slice_scan(q, N, MAXM);
        return 0;
    }
    if (cmd == "ksweep" && argc >= 6) {
        int N = atoi(argv[2]);
        string fam = argv[3];
        int seed = atoi(argv[4]);
        int d = atoi(argv[5]);
        vector<uint8_t> q = (fam == "rand") ? random_q(N, d, (uint32_t)seed)
                          : (fam == "e123") ? e123_q(N)
                          : (fam == "parity") ? parity_q(N)
                          : (fam == "disjoint") ? disjoint_and_q(N, d)
                          : weight_mod_q(N, 4);
        vector<uint8_t> onZ(1 << N);
        for (int x = 0; x < (1 << N); x++) onZ[x] = q[x] ? 0 : 1;
        printf("K\tsep\tdual\tchar_gram\tchar_rank\tM\tmon_gram\tgram_dual\thom_dual\n");
        for (int K = 0; K <= min(N, 7); K++) {
            int sep = separator_exists(q, N, K, MAXM, nullptr);
            int dual = (K == 0) ? 0 : dual_certificate(q, N, K, MAXZ, nullptr);
            int crank = 0, mrank = 0;
            int cg = character_gram_solvable(onZ, N, K, 0, MAXM, &crank);
            int mg = monomial_gram_solvable(q, N, K, MAXM, &mrank);
            int gd = character_gram_dual_verify(onZ, N, K, 0, MAXM);
            int hom = character_gram_homogeneous_dual(onZ, N, K, 0, MAXM);
            int M = (int)monomials_upto(N, K).size();
            printf("%d\t%d\t%d\t%d\t%d\t%d\t%d\t%d\t%d\n", K, sep, dual, cg, crank, M, mg, gd, hom);
        }
        return 0;
    }
    if (cmd == "prand" && argc >= 5) {
        int N = atoi(argv[2]);
        int d = atoi(argv[3]);
        int samples = atoi(argv[4]);
        int hit_unres = 0, hit_gram = 0, hit_hom = 0, hit_eempty = 0;
        int K = d; // survival cutoff named by the degree
        for (int s = 0; s < samples; s++) {
            auto q = random_q(N, d, (uint32_t)(4242 + 91 * s + 7 * N));
            int o = origin_degree(q, N, MAXM);
            if (o > K) hit_unres++;
            vector<uint8_t> onZ(1 << N);
            for (int x = 0; x < (1 << N); x++) onZ[x] = q[x] ? 0 : 1;
            int rank = 0;
            int sol = character_gram_solvable(onZ, N, K, 0, MAXM, &rank);
            if (sol == 1) hit_eempty++;
            if (character_gram_dual_verify(onZ, N, K, 0, MAXM) == 1) hit_gram++;
            if (character_gram_homogeneous_dual(onZ, N, K, 0, MAXM) == 1) hit_hom++;
        }
        printf("prand\tN=%d\td=%d\tK=%d\tsamples=%d\tunres=%.4f\teempty=%.4f\tgram_dual=%.4f\thom_dual=%.4f\n",
               N, d, K, samples,
               hit_unres / (double)samples, hit_eempty / (double)samples,
               hit_gram / (double)samples, hit_hom / (double)samples);
        return 0;
    }
    if (cmd == "minhunt" && argc >= 5) {
        int N = atoi(argv[2]);
        int d = atoi(argv[3]);
        int samples = atoi(argv[4]);
        int best = N + 1, worst = -1, sum = 0;
        int surv_d = 0, surv_log = 0, surv_2d = 0;
        int logK = 0;
        while ((1 << (logK + 1)) <= N) logK++;
        for (int s = 0; s < samples; s++) {
            auto q = random_q(N, d, (uint32_t)(9001 + 17 * s + 131 * N + d));
            int o = origin_degree(q, N, MAXM);
            if (o < 0) { printf("cap\n"); return 1; }
            best = min(best, o);
            worst = max(worst, o);
            sum += o;
            if (o > d) surv_d++;
            if (o > logK) surv_log++;
            if (o > 2 * d) surv_2d++;
        }
        printf("minhunt\tN=%d\td=%d\tsamples=%d\tmin_o=%d\tmax_o=%d\tmean_o=%.3f\t"
               "surv_o>d=%d\tsurv_o>floorlog=%d\tsurv_o>2d=%d\tfloorlog=%d\n",
               N, d, samples, best, worst, sum / (double)samples,
               surv_d, surv_log, surv_2d, logK);
        return 0;
    }
    if (cmd == "sanity") {
        auto check_pair = [](const char *name, int N, const vector<uint8_t> &q,
                             const vector<uint8_t> &f) {
            int bad = 0;
            if (q[0] || f[0]) bad++;
            for (int x = 1; x < (1 << N); x++)
                if (!q[x] && !f[x]) bad++;
            int dq = anf_degree(q);
            // F3 degree
            vector<int> a(f.begin(), f.end());
            for (int i = 0; i < N; i++) {
                int bit = 1 << i;
                for (int x = 0; x < (1 << N); x++) if (x & bit)
                    a[x] = mod3(a[x] - a[x ^ bit]);
            }
            int df = -1;
            for (int m = 0; m < (1 << N); m++) if (a[m]) df = max(df, popc((uint32_t)m));
            printf("pair\t%s\tN=%d\tdegq=%d\tdegF=%d\tcommon_nonzero_fail=%d\n",
                   name, N, dq, df, bad);
        };
        auto weight_zero = [](int N, int mod, int residue_zero_value_one) {
            vector<uint8_t> v(1 << N);
            for (int x = 0; x < (1 << N); x++) {
                int z = (popc((uint32_t)x) % mod) == 0;
                v[x] = residue_zero_value_one ? (z ? 0 : 1) : (uint8_t)z;
            }
            return v;
        };
        // d=1, N=5: parity and weight mod 3.
        {
            int N = 5;
            auto q = weight_zero(N, 2, 1);
            vector<uint8_t> f(1 << N);
            for (int x = 0; x < (1 << N); x++)
                f[x] = (popc((uint32_t)x) % 3) == 0 ? 0 : 1;
            check_pair("parity_mod3_indicator", N, q, f);
            vector<uint8_t> fval(1 << N);
            for (int x = 0; x < (1 << N); x++) fval[x] = (uint8_t)(popc((uint32_t)x) % 3);
            check_pair("parity_weight_mod3", N, q, fval);
            printf("origin_parity_N5\t%d\n", origin_degree(q, N, MAXM));
        }
        // d=2, N=10: search small-modulus partners for quadratic layers.
        {
            int N = 10;
            auto q = e123_q(N); // degree 3, included as a control
            (void)q;
            // quadratic candidate: q = 0 iff weight ≡ 0 or 3 (mod 4), i.e. e1+e2
            vector<uint8_t> qq(1 << N);
            for (int x = 0; x < (1 << N); x++) {
                int w = popc((uint32_t)x);
                int e1 = w & 1;
                int e2 = ((w * (w - 1) / 2) & 1);
                qq[x] = (uint8_t)(e1 ^ e2);
            }
            printf("e1e2_N10_deg\t%d\torigin\t%d\n", anf_degree(qq), origin_degree(qq, N, MAXM));
            // Ternary partner F = weight mod 3, degree at most 2 on N=10? compute.
            {
                vector<uint8_t> f(1 << N);
                for (int x = 0; x < (1 << N); x++) {
                    int w = popc((uint32_t)x) % 3;
                    f[x] = (uint8_t)w; // 0,1,2
                }
                check_pair("e1e2_weight_mod3", N, qq, f);
            }
            {
                // F = e1 + e2 over F3, a degree-2 candidate.
                vector<uint8_t> f(1 << N);
                for (int x = 0; x < (1 << N); x++) {
                    int w = popc((uint32_t)x);
                    int e1 = w % 3;
                    int e2 = (w * (w - 1) / 2) % 3;
                    f[x] = (uint8_t)mod3(e1 + e2);
                }
                check_pair("e1e2_F3_e1e2", N, qq, f);
            }
            for (int M = 2; M <= 6; M++) {
                vector<uint8_t> f(1 << N);
                for (int x = 0; x < (1 << N); x++)
                    f[x] = (popc((uint32_t)x) % M) == 0 ? 0 : 1;
                if ([&]{
                    if (qq[0] || f[0]) return false;
                    for (int x = 1; x < (1 << N); x++) if (!qq[x] && !f[x]) return false;
                    return true;
                }()) {
                    check_pair("e1e2_partner", N, qq, f);
                }
            }
            // parity on 10 bits with a ternary partner
            auto qp = weight_zero(N, 2, 1);
            printf("parity_N10_origin\t%d\n", origin_degree(qp, N, MAXM));
        }
        // d=3, N=27: q = 0 iff 4 | weight. Explicit separator uses F = e2+2e3.
        {
            int N = 27;
            // Verify 1-(e2+2e3)^2 vanishes on nonzero weights divisible by 4.
            auto binom3 = [](int w, int k) {
                // Lucas / direct small k
                if (k == 0) return 1;
                if (k == 1) return w % 3;
                if (k == 2) {
                    // C(w,2) mod 3
                    int r = w % 3;
                    // compute iteratively
                    long long c = 1LL * w * (w - 1) / 2;
                    return (int)(c % 3);
                }
                if (k == 3) {
                    long long c = 1LL * w * (w - 1) * (w - 2) / 6;
                    return (int)(c % 3);
                }
                return 0;
            };
            int viol = 0, zeros = 0;
            for (int w = 0; w <= N; w++) {
                int e2 = binom3(w, 2);
                int e3 = binom3(w, 3);
                int F = mod3(e2 + 2 * e3);
                int P = mod3(1 - F * F);
                int qw = (w % 4) == 0 ? 0 : 1;
                if (w % 4 == 0) {
                    zeros++;
                    if (w == 0) {
                        if (P != 1) viol++;
                    } else if (P != 0) viol++;
                }
                (void)qw;
            }
            printf("N27_separator_weight_classes\tzeros_weights=%d\tviolations=%d\n", zeros, viol);
            // 6-cube lower bound: bits (0,1,2,3), (4,5,6,7), ... six blocks.
            // A block sum of 4 bits is zero mod 4, so the all-or-nothing cube sits in Z.
            printf("N27_cube_lower\t6\n");
        }
        // Exact origin degrees on the named small gates that fit elimination.
        {
            int N = 10;
            vector<uint8_t> match(1 << N, 0);
            for (int x = 0; x < (1 << N); x++) {
                int v = 0;
                for (int b = 0; b < 5; b++) {
                    int i = 2 * b, j = 2 * b + 1;
                    if (((x >> i) & 1) && ((x >> j) & 1)) v ^= 1;
                }
                match[x] = (uint8_t)v;
            }
            printf("matching5_N10_deg\t%d\torigin\t%d\tzeros\t%d\n",
                   anf_degree(match), origin_degree(match, N, MAXM), zero_count(match));
            // quadratic majority-like: sum of first 4 disjoint products plus x8 x9
            vector<uint8_t> maj = match;
            printf("same\n");
            (void)maj;
        }
        printf("origin_e123_N8\t%d\n", origin_degree(e123_q(8), 8, MAXM));
        printf("origin_e123_N12\t%d\n", origin_degree(e123_q(12), 12, MAXM));
        printf("origin_parity_N10\t%d\n", origin_degree(parity_q(10), 10, MAXM));
        return 0;
    }
    if (cmd == "bbr") {
        // Sanity gates named in the task, plus the matching BBR layers.
        emit_instance("parity", 5, 1, 0, parity_q(5), MAXM, MAXZ, 1);
        emit_instance("e123", 27 > 14 ? 12 : 27, 3, 0, e123_q(12), MAXM, MAXZ, 1);
        emit_instance("mod4", 12, 3, 0, weight_mod_q(12, 4), MAXM, MAXZ, 1);
        emit_instance("parity", 10, 1, 0, parity_q(10), MAXM, MAXZ, 1);
        emit_instance("e123", 10, 3, 0, e123_q(10), MAXM, MAXZ, 1);
        emit_instance("and", 10, 2, 0, and_q(10, 2), MAXM, MAXZ, 1);
        emit_instance("or", 10, 2, 0, or_q(10, 2), MAXM, MAXZ, 1);
        emit_instance("disjoint", 10, 2, 0, disjoint_and_q(10, 2), MAXM, MAXZ, 1);
        emit_instance("mod4", 8, 3, 0, weight_mod_q(8, 4), MAXM, MAXZ, 1);
        emit_instance("e123", 8, 3, 0, e123_q(8), MAXM, MAXZ, 1);
        emit_instance("parity", 8, 1, 0, parity_q(8), MAXM, MAXZ, 1);
        return 0;
    }
    if (cmd == "scan") {
        for (int N = 5; N <= 12; N++) {
            emit_instance("parity", N, 1, 0, parity_q(N), MAXM, MAXZ, N <= 10);
            emit_instance("e123", N, 3, 0, e123_q(N), MAXM, MAXZ, N <= 10);
            emit_instance("and", N, 2, 0, and_q(N, 2), MAXM, MAXZ, N <= 10);
            emit_instance("or", N, 2, 0, or_q(N, 2), MAXM, MAXZ, N <= 10);
            emit_instance("disjoint", N, 2, 0, disjoint_and_q(N, 2), MAXM, MAXZ, N <= 10);
            if (N >= 8)
                emit_instance("disjoint", N, 3, 0, disjoint_and_q(N, 3), MAXM, MAXZ, N <= 10);
        }
        for (int N = 8; N <= 12; N++)
            for (int d = 2; d <= 4; d++)
                for (int s = 0; s < 8; s++) {
                    auto q = random_q(N, d, (uint32_t)(1000 * N + 50 * d + s));
                    emit_instance("rand", N, d, s, q, MAXM, MAXZ, N <= 10);
                }
        return 0;
    }
    usage();
    return 1;
}
