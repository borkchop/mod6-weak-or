// Wave 15D: exact F3 origin-separator oracle and algebraic non-symmetric search.
//
// Convention (repo origin separator, cf. experiments/coeff_correlation/verify.py):
//   q in F2[x], q(0)=0; P in F3[x], P(0)=1;
//   for every x != 0, q(x)=0 (mod 2) implies P(x)=0 (mod 3).
// o(Z(q)) is the least K such that some P of degree <= K satisfies this.
//
// Build:
//   g++ -O3 -std=c++17 -mavx2 scripts/wave15d_f3_oracle.cpp -o /tmp/wave15d_oracle
//
// The F3 kernel stores each trit as a 2-bit plane pair (value 1 / value 2)
// packed 64 trits per uint64 word, with AVX2 row updates when available.

#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <functional>
#include <iostream>
#include <numeric>
#include <random>
#include <sstream>
#include <string>
#include <utility>
#include <vector>

#if defined(__AVX2__)
#include <immintrin.h>
#endif

using namespace std;

static double now_s() {
    using clock = chrono::steady_clock;
    static const auto t0 = clock::now();
    return chrono::duration<double>(clock::now() - t0).count();
}

static int popcnt(uint32_t x) { return __builtin_popcount(x); }

// -------------------- packed F3 rows (2-bit planes, 64 trits/word) ----------

struct F3Row {
    int len = 0;
    int words = 0;
    vector<uint64_t> one, two;

    void resize(int L) {
        len = L;
        words = (L + 63) >> 6;
        one.assign(words, 0);
        two.assign(words, 0);
    }
    void clear() {
        fill(one.begin(), one.end(), 0);
        fill(two.begin(), two.end(), 0);
    }
    int get(int i) const {
        uint64_t b = uint64_t(1) << (i & 63);
        return int((one[i >> 6] & b) != 0) + 2 * int((two[i >> 6] & b) != 0);
    }
    void set(int i, int v) {
        uint64_t b = uint64_t(1) << (i & 63);
        one[i >> 6] &= ~b;
        two[i >> 6] &= ~b;
        if (v == 1) one[i >> 6] |= b;
        else if (v == 2) two[i >> 6] |= b;
    }
    int first_nz() const {
        for (int w = 0; w < words; ++w) {
            uint64_t bits = one[w] | two[w];
            if (bits) return w * 64 + __builtin_ctzll(bits);
        }
        return -1;
    }
};

// row := row - f * piv  over F3.
static void sub_scaled(F3Row &row, const F3Row &piv, int f) {
    if (!f) return;
    int w = 0;
#if defined(__AVX2__)
    for (; w + 4 <= row.words; w += 4) {
        __m256i p = _mm256_loadu_si256((const __m256i *)&row.one[w]);
        __m256i m = _mm256_loadu_si256((const __m256i *)&row.two[w]);
        __m256i s = _mm256_loadu_si256((const __m256i *)&piv.one[w]);
        __m256i t = _mm256_loadu_si256((const __m256i *)&piv.two[w]);
        if (f == 1) {
            __m256i tmp = s;
            s = t;
            t = tmp;
        }
        __m256i z = _mm256_andnot_si256(_mm256_or_si256(p, m), _mm256_set1_epi64x(-1));
        __m256i ww = _mm256_andnot_si256(_mm256_or_si256(s, t), _mm256_set1_epi64x(-1));
        __m256i one = _mm256_or_si256(_mm256_or_si256(_mm256_and_si256(p, ww), _mm256_and_si256(m, t)),
                                      _mm256_and_si256(z, s));
        __m256i two = _mm256_or_si256(_mm256_or_si256(_mm256_and_si256(m, ww), _mm256_and_si256(p, s)),
                                      _mm256_and_si256(z, t));
        _mm256_storeu_si256((__m256i *)&row.one[w], one);
        _mm256_storeu_si256((__m256i *)&row.two[w], two);
    }
#endif
    for (; w < row.words; ++w) {
        uint64_t p = row.one[w], m = row.two[w];
        uint64_t s = piv.one[w], t = piv.two[w];
        // f=1: subtract piv = add 2*piv; f=2: subtract 2*piv = add piv.
        if (f == 1) swap(s, t);
        uint64_t z = ~(p | m), ww = ~(s | t);
        row.one[w] = (p & ww) | (m & t) | (z & s);
        row.two[w] = (m & ww) | (p & s) | (z & t);
    }
}

static void scale_row(F3Row &row, int inv) {
    if (inv == 1) return;
    swap(row.one, row.two);
}

// -------------------- monomials and degrees --------------------------------

static vector<uint32_t> monomials_upto(int N, int K) {
    vector<uint32_t> mons;
    mons.push_back(0);  // constant, index 0
    // combinations by increasing degree, lex masks
    for (int d = 1; d <= K; ++d) {
        vector<int> idx(d);
        iota(idx.begin(), idx.end(), 0);
        while (true) {
            uint32_t m = 0;
            for (int i = 0; i < d; ++i) m |= 1u << idx[i];
            mons.push_back(m);
            int p = d - 1;
            while (p >= 0 && idx[p] == N - d + p) --p;
            if (p < 0) break;
            ++idx[p];
            for (int j = p + 1; j < d; ++j) idx[j] = idx[j - 1] + 1;
        }
    }
    return mons;
}

static int anf_degree_f2(vector<uint8_t> v, int N) {
    int M = 1 << N;
    for (int b = 1; b < M; b <<= 1)
        for (int x = 0; x < M; ++x)
            if (x & b) v[x] ^= v[x ^ b];
    int deg = -1;
    for (int s = 0; s < M; ++s)
        if (v[s] & 1) deg = max(deg, popcnt((uint32_t)s));
    return deg;
}

static vector<uint8_t> anf_f2(const vector<uint8_t> &truth, int N) {
    vector<uint8_t> v = truth;
    int M = 1 << N;
    for (int b = 1; b < M; b <<= 1)
        for (int x = 0; x < M; ++x)
            if (x & b) v[x] ^= v[x ^ b];
    return v;
}

static vector<uint8_t> anf_f3(const vector<uint8_t> &truth, int N) {
    vector<uint8_t> v = truth;
    int M = 1 << N;
    for (int b = 1; b < M; b <<= 1)
        for (int x = 0; x < M; ++x)
            if (x & b) v[x] = (uint8_t)((v[x] + 2 * v[x ^ b]) % 3);
    return v;
}

static int degree_anf_f3(const vector<uint8_t> &anf) {
    int deg = -1;
    for (int s = 0; s < (int)anf.size(); ++s)
        if (anf[s] % 3) deg = max(deg, popcnt((uint32_t)s));
    return deg;
}

static void mobius_truth_f2(vector<uint8_t> &anf_or_truth, int N) {
    // Same butterfly converts ANF -> truth and truth -> ANF over F2.
    int M = 1 << N;
    for (int b = 1; b < M; b <<= 1)
        for (int x = 0; x < M; ++x)
            if (x & b) anf_or_truth[x] ^= anf_or_truth[x ^ b];
}

// -------------------- exact F3 feasibility ---------------------------------

struct SepResult {
    bool feasible = false;
    int K = -1;
    int zeros = 0;          // |Z(q)| including origin
    int rank = 0;
    int constraints = 0;
    vector<uint8_t> P;      // truth table, empty if infeasible
    vector<int> coeff;      // coefficients aligned with monomials_upto(N,K), constant first
};

// Test whether Z(q) admits an origin separator of degree <= K.
// If want_witness, recover one P with free variables set to 0.
static SepResult separate(const vector<uint8_t> &q, int N, int K, bool want_witness) {
    SepResult res;
    int M = 1 << N;
    vector<uint32_t> mons = monomials_upto(N, K);
    int D = (int)mons.size();          // includes constant
    int cols = D;                      // unknowns: all monomials; constant fixed by equation at... 
    // We fix constant = 1 and solve for the remaining D-1 coefficients.
    // Row length = (D-1) + 1 RHS.
    int nunk = D - 1;
    int rowlen = nunk + 1;

    // Precompute, for speed, nothing else.

    vector<F3Row> pivots(nunk);
    vector<int> lead_of(nunk, -1);
    vector<int> pivot_order;
    int rank = 0;

    F3Row row;
    row.resize(rowlen);

    auto reduce = [&](F3Row &r) {
        for (int pi = 0; pi < rank; ++pi) {
            int lead = pivot_order[pi];
            int f = r.get(lead);
            if (f) sub_scaled(r, pivots[lead], f);
        }
    };

    int zeros = 0;
    int constraints = 0;
    bool ok = true;
    if (q[0] != 0) {
        res.feasible = false;
        return res;
    }
    zeros = 1;
    for (int x = 1; x < M && ok; ++x) {
        if (q[x] & 1) continue;
        ++zeros;
        ++constraints;
        row.clear();
        // 1 + sum_{m subset x, m!=0} c_m  == 0  =>  sum c_m = 2
        for (int j = 1; j < D; ++j) {
            uint32_t m = mons[j];
            if ((uint32_t(x) & m) == m) row.set(j - 1, 1);
        }
        row.set(nunk, 2);
        reduce(row);
        int lead = -1;
        for (int j = 0; j < nunk; ++j) {
            if (row.get(j)) {
                lead = j;
                break;
            }
        }
        if (lead < 0) {
            if (row.get(nunk)) ok = false;
            continue;
        }
        int inv = row.get(lead) == 1 ? 1 : 2;
        scale_row(row, inv);
        // Keep RREF so recovery is a direct read of pivot RHS after free vars = 0.
        // Eliminate this lead from previous pivots.
        if (want_witness) {
            for (int pi = 0; pi < rank; ++pi) {
                int pl = pivot_order[pi];
                int f = pivots[pl].get(lead);
                if (f) sub_scaled(pivots[pl], row, f);
            }
        }
        pivots[lead] = row;
        lead_of[lead] = rank;
        pivot_order.push_back(lead);
        ++rank;
    }

    res.zeros = zeros;
    res.rank = rank;
    res.constraints = constraints;
    res.K = K;
    res.feasible = ok;
    if (!ok || !want_witness) return res;

    vector<int> coeff(D, 0);
    coeff[0] = 1;
    for (int j = 0; j < nunk; ++j) {
        if (lead_of[j] >= 0) coeff[j + 1] = pivots[j].get(nunk);
        else coeff[j + 1] = 0;
    }
    // Build truth table and verify.
    vector<uint8_t> P(M, 0);
    for (int x = 0; x < M; ++x) {
        int v = 0;
        for (int j = 0; j < D; ++j) {
            uint32_t m = mons[j];
            if ((uint32_t(x) & m) == m) v += coeff[j];
        }
        P[x] = (uint8_t)(v % 3);
    }
    if (P[0] != 1) {
        // Numerical / RREF bug: refuse the witness.
        res.feasible = false;
        res.P.clear();
        return res;
    }
    for (int x = 1; x < M; ++x) {
        if ((q[x] & 1) == 0 && P[x] != 0) {
            res.feasible = false;
            res.P.clear();
            return res;
        }
    }
    // Degree must be <= K by construction; recompute to be sure.
    auto anf = anf_f3(P, N);
    int deg = degree_anf_f3(anf);
    if (deg > K) {
        res.feasible = false;
        res.P.clear();
        return res;
    }
    res.P = std::move(P);
    res.coeff = std::move(coeff);
    return res;
}

static int origin_degree(const vector<uint8_t> &q, int N, int maxK, SepResult *witness_out) {
    for (int K = 0; K <= maxK; ++K) {
        SepResult r = separate(q, N, K, witness_out != nullptr);
        if (r.feasible) {
            if (witness_out) *witness_out = std::move(r);
            return K;
        }
    }
    return -1;
}

// -------------------- finite fields ----------------------------------------

struct GF {
    int n = 0;
    uint32_t mask = 0;
    uint32_t red = 0;  // low bits of primitive polynomial, without x^n

    uint32_t mul(uint32_t a, uint32_t b) const {
        uint32_t r = 0;
        while (b) {
            if (b & 1) r ^= a;
            b >>= 1;
            uint32_t hi = a & (1u << (n - 1));
            a = (a << 1) & mask;
            if (hi) a ^= red;
        }
        return r;
    }
    uint32_t sqr(uint32_t a) const { return mul(a, a); }
    uint32_t pow(uint32_t a, uint32_t e) const {
        uint32_t r = 1;
        while (e) {
            if (e & 1) r = mul(r, a);
            a = mul(a, a);
            e >>= 1;
        }
        return r;
    }
    uint32_t trace(uint32_t a) const {
        uint32_t t = 0, x = a;
        for (int i = 0; i < n; ++i) {
            t ^= x;
            x = sqr(x);
        }
        return t & 1u;
    }
};

static vector<uint32_t> factor_small(uint32_t m) {
    vector<uint32_t> f;
    for (uint32_t p = 2; p * p <= m; ++p) {
        if (m % p == 0) {
            f.push_back(p);
            while (m % p == 0) m /= p;
        }
    }
    if (m > 1) f.push_back(m);
    return f;
}

static bool is_primitive(const GF &gf) {
    uint32_t order = gf.mask;  // 2^n - 1
    auto primes = factor_small(order);
    // x must have order 2^n-1
    uint32_t x = 2;  // polynomial x
    if (gf.pow(x, order) != 1) return false;
    for (uint32_t p : primes) {
        if (gf.pow(x, order / p) == 1) return false;
    }
    return true;
}

static GF make_gf(int n) {
    // Candidate reduction polynomials (x^n + red), tried until primitive.
    vector<uint32_t> cands;
    auto add = [&](uint32_t r) { cands.push_back(r); };
    // Known common primitive polynomials, plus a small search fallback.
    if (n == 6) add(0b000011);          // x^6+x+1
    if (n == 7) add(0b0000011);         // x^7+x+1
    if (n == 8) add(0b0011101);         // x^8+x^4+x^3+x^2+1
    if (n == 9) add(0b0010001);         // x^9+x^4+1
    if (n == 12) add(0b000001010011);   // x^12+x^6+x^4+x+1
    if (n == 14) add(0b10001000011);    // placeholder, fallback search if not primitive
    if (n == 15) add(0b000000000000011); // x^15+x+1
    if (n == 16) add(0b000000000101101); // x^16+x^5+x^3+x^2+1
    if (n == 17) add(0b000000000001001); // x^17+x^3+1
    if (n == 18) add(0b000000010000001); // try x^18+x^7+1 then search
    // Always allow a search of sparse polynomials.
    GF gf;
    gf.n = n;
    gf.mask = (n == 32) ? 0xffffffffu : ((1u << n) - 1u);
    for (uint32_t red : cands) {
        gf.red = red & gf.mask;
        if (is_primitive(gf)) return gf;
    }
    // Search trinomials / pentanomials: red has bit 0 set (constant term 1) and low weight.
    for (int a = 0; a < n; ++a) {
        gf.red = (1u << a) | 1u;
        if (a != 0 && is_primitive(gf)) return gf;
    }
    for (int a = 1; a < n; ++a)
        for (int b = 1; b < a; ++b)
            for (int c = 1; c < b; ++c) {
                gf.red = (1u << a) | (1u << b) | (1u << c) | 1u;
                if (is_primitive(gf)) return gf;
            }
    fprintf(stderr, "no primitive polynomial for n=%d\n", n);
    exit(2);
}

// Identify field element with Boolean vector: bit i is coefficient of x^i.
static uint32_t bits_of(int x) { return (uint32_t)x; }

// -------------------- q builders -------------------------------------------

static vector<uint8_t> eval_sym_sum(int N, const vector<int> &ks) {
    int M = 1 << N;
    vector<uint8_t> q(M);
    for (int x = 0; x < M; ++x) {
        int w = popcnt((uint32_t)x);
        int v = 0;
        for (int k : ks) {
            // C(w,k) mod 2 via Lucas: bits of k subset of bits of w.
            if ((w & k) == k) v ^= 1;
        }
        q[x] = (uint8_t)v;
    }
    q[0] = 0;
    return q;
}

static vector<uint8_t> eval_trace_power(const GF &gf, uint32_t alpha, uint32_t expn) {
    int N = gf.n;
    int M = 1 << N;
    vector<uint8_t> q(M);
    for (int x = 0; x < M; ++x) {
        uint32_t a = bits_of(x);
        uint32_t p = gf.pow(a, expn);
        q[x] = (uint8_t)gf.trace(gf.mul(alpha, p));
    }
    q[0] = 0;  // Tr(0)=0 always, but keep the invariant explicit
    return q;
}

// Maiorana-McFarland: variables [0..m) = x, [m..2m) = y, N=2m.
// q = <x, pi(y)> + g(y), pi(y) = y^e over GF(2^m), g optional trace.
static vector<uint8_t> eval_mm(const GF &gf, uint32_t pi_exp, uint32_t g_alpha, uint32_t g_exp, int g_mode) {
    int m = gf.n;
    int N = 2 * m;
    int M = 1 << N;
    uint32_t mask = gf.mask;
    vector<uint8_t> q(M);
    for (int pt = 0; pt < M; ++pt) {
        uint32_t x = (uint32_t)pt & mask;
        uint32_t y = ((uint32_t)pt >> m) & mask;
        uint32_t pi = gf.pow(y, pi_exp);
        uint32_t ip = gf.mul(x, pi);  // not the bilinear form we want
        // Inner product <x, pi> = Tr(x * pi) is the field form; the coordinate
        // dot product is popcount(x & pi) mod 2. Both are valid MM maps.
        // Use the coordinate dot product so the construction stays Boolean-linear in x.
        (void)ip;
        int dot = popcnt(x & pi) & 1;
        int g = 0;
        if (g_mode == 1) g = (int)gf.trace(gf.mul(g_alpha, gf.pow(y, g_exp)));
        else if (g_mode == 2) g = popcnt(y) & 1;
        else if (g_mode == 3) g = (popcnt(y) >= 1) ? 1 : 0;
        q[pt] = (uint8_t)(dot ^ g);
    }
    q[0] = 0;
    return q;
}

static uint8_t parity_dot(uint32_t a, uint32_t x) { return (uint8_t)(popcnt(a & x) & 1); }

// q = L1 * Q + L3, with Q a sparse quadratic.
static vector<uint8_t> eval_factored(int N, uint32_t L1, uint32_t L3, const vector<pair<int, int>> &quads,
                                    uint32_t qlin) {
    int M = 1 << N;
    vector<uint8_t> q(M);
    for (int x = 0; x < M; ++x) {
        int l1 = parity_dot(L1, (uint32_t)x);
        int l3 = parity_dot(L3, (uint32_t)x);
        int Q = parity_dot(qlin, (uint32_t)x);
        for (auto [i, j] : quads) Q ^= ((x >> i) & 1) & ((x >> j) & 1);
        q[x] = (uint8_t)((l1 & Q) ^ l3);
    }
    q[0] = 0;
    return q;
}

// (1+L1)(1+L2)(1+L3)+1 plus optional sparse cubic monomials.
static vector<uint8_t> eval_almost_factored(int N, uint32_t L1, uint32_t L2, uint32_t L3,
                                           const vector<uint32_t> &cubics) {
    int M = 1 << N;
    vector<uint8_t> q(M);
    for (int x = 0; x < M; ++x) {
        int a = parity_dot(L1, (uint32_t)x);
        int b = parity_dot(L2, (uint32_t)x);
        int c = parity_dot(L3, (uint32_t)x);
        int v = (a | b | c);  // (1+a)(1+b)(1+c)+1 = 1 iff at least one of a,b,c is 1? 
        // Compute exactly over F2.
        int p = ((1 ^ a) & (1 ^ b) & (1 ^ c)) ^ 1;
        v = p;
        for (uint32_t m : cubics) {
            if (((uint32_t)x & m) == m) v ^= 1;
        }
        q[x] = (uint8_t)v;
    }
    q[0] = 0;
    return q;
}

// e1+e4 on the first n0 variables, plus extra degree-4 monomials on N variables.
static vector<uint8_t> eval_glued_e14(int N, int n0, const vector<uint32_t> &extra) {
    int M = 1 << N;
    uint32_t mask0 = (n0 >= 32) ? 0xffffffffu : ((1u << n0) - 1u);
    vector<uint8_t> q(M);
    for (int x = 0; x < M; ++x) {
        int w = popcnt((uint32_t)x & mask0);
        int v = 0;
        if ((w & 1) == 1) v ^= 1;          // e1
        if ((w & 4) == 4) v ^= 1;          // e4
        for (uint32_t m : extra) {
            if (((uint32_t)x & m) == m) v ^= 1;
        }
        q[x] = (uint8_t)v;
    }
    q[0] = 0;
    return q;
}

// Block form: e1(block A) + e4(block B) + listed cross monomials.
static vector<uint8_t> eval_block_e1_e4(int N, uint32_t maskA, uint32_t maskB, const vector<uint32_t> &cross) {
    int M = 1 << N;
    vector<uint8_t> q(M);
    for (int x = 0; x < M; ++x) {
        int wa = popcnt((uint32_t)x & maskA);
        int wb = popcnt((uint32_t)x & maskB);
        int v = 0;
        if (wa & 1) v ^= 1;
        if ((wb & 4) == 4) v ^= 1;
        for (uint32_t m : cross)
            if (((uint32_t)x & m) == m) v ^= 1;
        q[x] = (uint8_t)v;
    }
    q[0] = 0;
    return q;
}

// -------------------- JSON helpers -----------------------------------------

static string json_escape(const string &s) {
    string o;
    for (char c : s) {
        if (c == '"' || c == '\\') {
            o.push_back('\\');
            o.push_back(c);
        } else o.push_back(c);
    }
    return o;
}

struct Witness {
    string id;
    string family;
    int N = 0, d = 0, K = 0;
    int zeros = 0;
    bool symmetric_baseline = false;
    vector<uint32_t> q_mons;
    vector<pair<uint32_t, int>> P_mons;  // mask, coeff
};

static void q_mons_from_truth(const vector<uint8_t> &q, int N, vector<uint32_t> &out) {
    auto anf = anf_f2(q, N);
    out.clear();
    for (int s = 1; s < (1 << N); ++s)
        if (anf[s] & 1) out.push_back((uint32_t)s);
}

static void P_mons_from_truth(const vector<uint8_t> &P, int N, vector<pair<uint32_t, int>> &out) {
    auto anf = anf_f3(P, N);
    out.clear();
    for (int s = 0; s < (1 << N); ++s)
        if (anf[s] % 3) out.push_back({(uint32_t)s, anf[s] % 3});
}

static void write_mask_array(ostream &o, uint32_t m, int N) {
    o << "[";
    bool first = true;
    for (int i = 0; i < N; ++i)
        if (m & (1u << i)) {
            if (!first) o << ",";
            first = false;
            o << i;
        }
    o << "]";
}

static void write_witnesses(const string &path, const vector<Witness> &ws) {
    ofstream o(path);
    o << "{\n  \"convention\": \"origin-separator: q(0)=0, P(0)=1, and for all x!=0, q(x)=0 mod 2 implies P(x)=0 mod 3\",\n";
    o << "  \"witnesses\": [\n";
    for (size_t i = 0; i < ws.size(); ++i) {
        const auto &w = ws[i];
        o << "    {\n";
        o << "      \"id\": \"" << json_escape(w.id) << "\",\n";
        o << "      \"family\": \"" << json_escape(w.family) << "\",\n";
        o << "      \"N\": " << w.N << ",\n";
        o << "      \"d\": " << w.d << ",\n";
        o << "      \"K\": " << w.K << ",\n";
        o << "      \"zeros\": " << w.zeros << ",\n";
        o << "      \"symmetric_baseline\": " << (w.symmetric_baseline ? "true" : "false") << ",\n";
        o << "      \"q_mons\": [";
        for (size_t j = 0; j < w.q_mons.size(); ++j) {
            if (j) o << ",";
            write_mask_array(o, w.q_mons[j], w.N);
        }
        o << "],\n";
        o << "      \"P_mons\": [";
        for (size_t j = 0; j < w.P_mons.size(); ++j) {
            if (j) o << ",";
            o << "{\"vars\":";
            write_mask_array(o, w.P_mons[j].first, w.N);
            o << ",\"c\":" << w.P_mons[j].second << "}";
        }
        o << "]\n";
        o << "    }" << (i + 1 < ws.size() ? "," : "") << "\n";
    }
    o << "  ]\n}\n";
}

// -------------------- search driver ----------------------------------------

struct ScanRow {
    string family;
    string detail;
    int N, d, Ktarget;
    int deg;
    int zeros;
    int feasible;  // 1 yes, 0 no, -1 skipped
    int o_exact;   // -1 if not computed
};

static vector<ScanRow> g_rows;
static vector<Witness> g_wits;
static int g_tested = 0;
static int g_feasible_hits = 0;

static bool time_up(double deadline) { return now_s() >= deadline; }

static void consider(const string &family, const string &detail, const vector<uint8_t> &q, int N,
                     int d_expect, int Ktarget, int maxK_exact, bool baseline, double deadline) {
    if (time_up(deadline)) return;
    int deg = anf_degree_f2(q, N);
    ScanRow row;
    row.family = family;
    row.detail = detail;
    row.N = N;
    row.Ktarget = Ktarget;
    row.deg = deg;
    row.d = deg;
    row.zeros = 0;
    row.feasible = -1;
    row.o_exact = -1;
    if (q[0] != 0 || deg < 1) {
        row.feasible = -1;
        g_rows.push_back(row);
        return;
    }
    // Count zeros quickly.
    int zeros = 0;
    for (uint8_t v : q) zeros += (v & 1) == 0;
    row.zeros = zeros;

    SepResult sep = separate(q, N, Ktarget, true);
    ++g_tested;
    row.feasible = sep.feasible ? 1 : 0;
    if (sep.feasible) {
        ++g_feasible_hits;
        // Exact degree of recovered P may be < Ktarget; record the true separator degree
        // of THIS P, then optionally tighten o.
        auto Panf = anf_f3(sep.P, N);
        int K = degree_anf_f3(Panf);
        row.o_exact = K;
        Witness w;
        w.id = family + "_N" + to_string(N) + "_" + detail;
        w.family = family + ":" + detail;
        w.N = N;
        w.d = deg;
        w.K = K;
        w.zeros = zeros;
        w.symmetric_baseline = baseline;
        q_mons_from_truth(q, N, w.q_mons);
        P_mons_from_truth(sep.P, N, w.P_mons);
        g_wits.push_back(std::move(w));
        printf("HIT family=%s detail=%s N=%d deg=%d K<=%d Pdeg=%d zeros=%d\n",
               family.c_str(), detail.c_str(), N, deg, Ktarget, K, zeros);
        fflush(stdout);
    }
    if (baseline && maxK_exact >= 0) {
        SepResult wit;
        int o = origin_degree(q, N, maxK_exact, &wit);
        row.o_exact = o;
        printf("BASE family=%s detail=%s N=%d deg=%d zeros=%d o=%d\n",
               family.c_str(), detail.c_str(), N, deg, zeros, o);
        fflush(stdout);
        if (o >= 0 && !sep.feasible) {
            Witness w;
            w.id = family + "_N" + to_string(N) + "_" + detail;
            w.family = family + ":" + detail;
            w.N = N;
            w.d = deg;
            w.K = o;
            w.zeros = zeros;
            w.symmetric_baseline = true;
            q_mons_from_truth(q, N, w.q_mons);
            P_mons_from_truth(wit.P, N, w.P_mons);
            g_wits.push_back(std::move(w));
        }
    }
    g_rows.push_back(row);
    (void)d_expect;
}

static void write_scan_log(const string &path) {
    ofstream o(path);
    o << "family\tdetail\tN\tdeg\tKtarget\tzeros\tfeasible\tK_or_o\n";
    for (const auto &r : g_rows) {
        o << r.family << "\t" << r.detail << "\t" << r.N << "\t" << r.deg << "\t"
          << r.Ktarget << "\t" << r.zeros << "\t" << r.feasible << "\t" << r.o_exact << "\n";
    }
}

static void usage() {
    fprintf(stderr,
            "usage: wave15d_f3_oracle MODE [--seconds S] [--out-prefix PATH]\n"
            "  MODE = selftest | baselines | scan12 | scan14 | scan15 | scan16 | scan1718 | glued\n");
}

int main(int argc, char **argv) {
    if (argc < 2) {
        usage();
        return 1;
    }
    string mode = argv[1];
    double seconds = 150;
    string prefix = "experiments/wave15d/run";
    for (int i = 2; i < argc; ++i) {
        string a = argv[i];
        if (a == "--seconds" && i + 1 < argc) seconds = atof(argv[++i]);
        else if (a == "--out-prefix" && i + 1 < argc) prefix = argv[++i];
    }
    double deadline = now_s() + seconds;

    if (mode == "selftest") {
        // e1+e4 on N=14 must admit the known degree-2 separator, and e1+e2+e3
        // on N=12 must reject K=2.
        auto q14 = eval_sym_sum(14, {1, 4});
        auto r2 = separate(q14, 14, 2, true);
        auto q12 = eval_sym_sum(12, {1, 2, 3});
        auto r12 = separate(q12, 12, 2, false);
        auto r12b = separate(q12, 12, 3, true);
        printf("selftest e14_N14_K2 feasible=%d Pdeg_check=%d\n", (int)r2.feasible,
               r2.feasible ? degree_anf_f3(anf_f3(r2.P, 14)) : -1);
        printf("selftest e123_N12_K2 feasible=%d\n", (int)r12.feasible);
        printf("selftest e123_N12_K3 feasible=%d\n", (int)r12b.feasible);
        GF gf = make_gf(12);
        printf("selftest gf12 primitive red=0x%x trace1=%u\n", gf.red, gf.trace(1));
        bool ok = r2.feasible && !r12.feasible && r12b.feasible;
        printf(ok ? "SELFTEST_OK\n" : "SELFTEST_FAIL\n");
        return ok ? 0 : 2;
    }

    if (mode == "baselines") {
        // Symmetric benchmarks quoted by the wave brief, recomputed exactly.
        // maxK stays small: the claimed floors are o<=4 on this range.
        for (int N : {9, 10, 11, 12, 13, 14, 15, 16}) {
            auto q = eval_sym_sum(N, {1, 2, 3});
            consider("e1+e2+e3", "sym", q, N, 3, /*Ktarget*/ 0, /*maxK*/ 5, true, deadline);
        }
        for (int N : {12, 14, 15, 16}) {
            auto q = eval_sym_sum(N, {1, 4});
            consider("e1+e4", "sym", q, N, 4, 0, 5, true, deadline);
        }
        for (int N : {14, 15, 16}) {
            auto q = eval_sym_sum(N, {1, 4, 5});
            consider("e1+e4+e5", "sym", q, N, 5, 0, 5, true, deadline);
        }
        write_witnesses(prefix + "_witnesses.json", g_wits);
        write_scan_log(prefix + "_scan.tsv");
        printf("DONE tested=%d hits=%d rows=%zu wits=%zu t=%.2f\n",
               g_tested, g_feasible_hits, g_rows.size(), g_wits.size(), now_s());
        return 0;
    }

    mt19937 rng(20261221);

    auto scan_traces = [&](int N, int d_expect, int Ktarget, int alpha_limit) {
        GF gf = make_gf(N);
        vector<uint32_t> exps;
        if (d_expect == 3) exps = {7, 11, 13, 14, 19, 21, 22, 25, 26, 28, 31, 35, 37, 41};
        else exps = {15, 23, 27, 29, 30, 39, 43, 45, 46, 51, 53, 54, 57};
        // Keep exponents whose power map is not a field automorphism times a quadratic,
        // but still evaluate; the oracle records the true degree.
        vector<uint32_t> alphas;
        alphas.push_back(1);
        uint32_t g = 2;
        for (int i = 0; i < min(alpha_limit, (1 << N) - 1); ++i) {
            alphas.push_back(gf.pow(g, (uint32_t)i));
        }
        // Also all weight-1 alphas (coordinate shifts).
        for (int i = 0; i < N; ++i) alphas.push_back(1u << i);
        sort(alphas.begin(), alphas.end());
        alphas.erase(unique(alphas.begin(), alphas.end()), alphas.end());
        for (uint32_t e : exps) {
            if (time_up(deadline)) return;
            // Skip exponents that collapse for this field size: gcd(e, 2^N-1) issues
            // are recorded via the measured degree.
            for (uint32_t a : alphas) {
                if (time_up(deadline)) return;
                if (a == 0) continue;
                auto q = eval_trace_power(gf, a, e);
                string detail = "exp" + to_string(e) + "_a" + to_string(a);
                consider("trace", detail, q, N, d_expect, Ktarget, -1, false, deadline);
            }
        }
    };

    auto scan_mm = [&](int N, int Ktarget) {
        if (N % 2) return;
        int m = N / 2;
        GF gf = make_gf(m);
        vector<uint32_t> pies = {3, 5, 7, 9, 11, 13};
        for (uint32_t pe : pies) {
            for (int gmode = 0; gmode <= 3; ++gmode) {
                if (time_up(deadline)) return;
                uint32_t ga = 1, ge = (gmode == 1 ? 3 : 1);
                auto q = eval_mm(gf, pe, ga, ge, gmode);
                string detail = "pi" + to_string(pe) + "_g" + to_string(gmode);
                consider("mm", detail, q, N, 3, Ktarget, -1, false, deadline);
            }
        }
    };

    auto scan_factored = [&](int N, int Ktarget, int trials) {
        uniform_int_distribution<uint32_t> dist(1, (1u << N) - 1u);
        for (int t = 0; t < trials; ++t) {
            if (time_up(deadline)) return;
            uint32_t L1 = dist(rng), L3 = dist(rng), qlin = dist(rng);
            vector<pair<int, int>> quads;
            int nq = 1 + (int)(rng() % 6);
            for (int i = 0; i < nq; ++i) {
                int a = (int)(rng() % N), b = (int)(rng() % N);
                if (a == b) continue;
                if (a > b) swap(a, b);
                quads.push_back({a, b});
            }
            auto q = eval_factored(N, L1, L3, quads, qlin);
            consider("factored", "t" + to_string(t), q, N, 3, Ktarget, -1, false, deadline);
        }
        for (int t = 0; t < trials; ++t) {
            if (time_up(deadline)) return;
            uint32_t L1 = dist(rng), L2 = dist(rng), L3 = dist(rng);
            vector<uint32_t> cubics;
            int nc = (int)(rng() % 4);
            for (int i = 0; i < nc; ++i) {
                int a = (int)(rng() % N), b = (int)(rng() % N), c = (int)(rng() % N);
                if (a == b || a == c || b == c) continue;
                cubics.push_back((1u << a) | (1u << b) | (1u << c));
            }
            auto q = eval_almost_factored(N, L1, L2, L3, cubics);
            consider("almost_factored", "t" + to_string(t), q, N, 3, Ktarget, -1, false, deadline);
        }
    };

    auto scan_blocks = [&](int N, int Ktarget, int trials) {
        // e1 on a prefix block + e4 on the complementary block, plus a few cross terms.
        for (int cut = 1; cut < N; ++cut) {
            if (time_up(deadline)) return;
            uint32_t maskA = (cut == 32) ? 0xffffffffu : ((1u << cut) - 1u);
            uint32_t maskB = ((1u << N) - 1u) ^ maskA;
            auto q0 = eval_block_e1_e4(N, maskA, maskB, {});
            consider("block_e1_e4", "cut" + to_string(cut), q0, N, 4, Ktarget, -1, false, deadline);
        }
        uniform_int_distribution<int> bit(0, N - 1);
        for (int t = 0; t < trials; ++t) {
            if (time_up(deadline)) return;
            int cut = 1 + (int)(rng() % (N - 1));
            uint32_t maskA = (1u << cut) - 1u;
            uint32_t maskB = ((1u << N) - 1u) ^ maskA;
            vector<uint32_t> cross;
            int nc = 1 + (int)(rng() % 5);
            for (int i = 0; i < nc; ++i) {
                uint32_t m = 0;
                int wt = 3 + (int)(rng() % 2);  // degree 3 or 4 cross terms
                while (popcnt(m) < wt) m |= 1u << bit(rng);
                cross.push_back(m);
            }
            auto q = eval_block_e1_e4(N, maskA, maskB, cross);
            consider("block_e1_e4_cross", "t" + to_string(t), q, N, 4, Ktarget, -1, false, deadline);
        }
    };

    auto scan_glued = [&](int N, int Ktarget, int trials) {
        // Pad e1+e4 from 14 variables and add degree-4 terms that touch the new variables.
        int n0 = min(14, N);
        auto qpad = eval_glued_e14(N, n0, {});
        consider("glued_e14", "pad_n0_" + to_string(n0), qpad, N, 4, Ktarget, -1, false, deadline);
        // Full symmetric e1+e4 on N variables.
        auto qsym = eval_sym_sum(N, {1, 4});
        consider("e1+e4", "sym", qsym, N, 4, Ktarget, 6, true, deadline);

        uniform_int_distribution<int> bit(0, N - 1);
        for (int t = 0; t < trials; ++t) {
            if (time_up(deadline)) return;
            vector<uint32_t> extra;
            int nc = 1 + (int)(rng() % 4);
            for (int i = 0; i < nc; ++i) {
                // Force the monomial to use a variable outside the base block when N>14.
                uint32_t m = 0;
                if (N > n0) m |= 1u << (n0 + (int)(rng() % (N - n0)));
                int wt = 4;
                while (popcnt(m) < wt) m |= 1u << bit(rng);
                extra.push_back(m);
            }
            auto q = eval_glued_e14(N, n0, extra);
            consider("glued_e14", "t" + to_string(t), q, N, 4, Ktarget, -1, false, deadline);
        }
        // Also glue by adding e4-style terms on overlapping windows.
        for (int shift = 1; shift <= N - 4 && !time_up(deadline); ++shift) {
            vector<uint32_t> extra;
            // add all weight-4 monomials inside a shifted window of 6 variables — may raise degree past 4? e4 is degree 4.
            int lo = shift;
            int hi = min(N, shift + 6);
            for (int a = lo; a < hi; ++a)
                for (int b = a + 1; b < hi; ++b)
                    for (int c = b + 1; c < hi; ++c)
                        for (int d = c + 1; d < hi; ++d)
                            extra.push_back((1u << a) | (1u << b) | (1u << c) | (1u << d));
            auto q = eval_glued_e14(N, n0, extra);
            consider("glued_e14_window", "sh" + to_string(shift), q, N, 4, Ktarget, -1, false, deadline);
        }
    };

    auto binom_mod3 = [](int w, int k) -> int {
        if (k < 0 || k > w) return 0;
        long num = 1, den = 1;
        for (int i = 0; i < k; ++i) {
            num *= (w - i);
            den *= (i + 1);
        }
        return (int)((num / den) % 3);
    };

    // Minimum degree of an F2 polynomial q with q(0)=0 and q=1 on every
    // point of `forced` (the nonzero points where a candidate separator is
    // nonzero). Returns -1 if no degree <= max_d polynomial exists.
    auto cover_degree = [&](int N, const vector<int> &forced, int max_d, vector<uint8_t> *q_out) -> int {
        if (forced.empty()) return -1;
        for (int d = 1; d <= max_d; ++d) {
            if (time_up(deadline)) return -1;
            auto mons = monomials_upto(N, d);
            int nunk = (int)mons.size() - 1;
            int W = (nunk + 1 + 63) >> 6;
            vector<vector<uint64_t>> piv(nunk);
            vector<char> has(nunk, 0);
            bool ok = true;
            vector<uint64_t> row(W);
            for (int x : forced) {
                fill(row.begin(), row.end(), 0);
                for (int j = 1; j < (int)mons.size(); ++j) {
                    uint32_t m = mons[j];
                    if ((uint32_t(x) & m) == m) row[(j - 1) >> 6] |= uint64_t(1) << ((j - 1) & 63);
                }
                row[nunk >> 6] |= uint64_t(1) << (nunk & 63);  // RHS = 1
                for (int j = 0; j < nunk; ++j) {
                    if (((row[j >> 6] >> (j & 63)) & 1) && has[j]) {
                        for (int w = 0; w < W; ++w) row[w] ^= piv[j][w];
                    }
                }
                int lead = -1;
                for (int j = 0; j < nunk; ++j) {
                    if ((row[j >> 6] >> (j & 63)) & 1) {
                        lead = j;
                        break;
                    }
                }
                if (lead < 0) {
                    if ((row[nunk >> 6] >> (nunk & 63)) & 1) {
                        ok = false;
                        break;
                    }
                    continue;
                }
                piv[lead] = row;
                has[lead] = 1;
            }
            if (!ok) continue;
            vector<int> coeff(nunk, 0);
            for (int j = nunk - 1; j >= 0; --j) {
                if (!has[j]) continue;
                int rhs = (piv[j][nunk >> 6] >> (nunk & 63)) & 1;
                for (int k = j + 1; k < nunk; ++k) {
                    if ((piv[j][k >> 6] >> (k & 63)) & 1) rhs ^= coeff[k];
                }
                coeff[j] = rhs;
            }
            int M = 1 << N;
            vector<uint8_t> q(M, 0);
            for (int x = 0; x < M; ++x) {
                int v = 0;
                for (int j = 0; j < nunk; ++j) {
                    if (!coeff[j]) continue;
                    uint32_t m = mons[j + 1];
                    if ((uint32_t(x) & m) == m) v ^= 1;
                }
                q[x] = (uint8_t)v;
            }
            bool good = q[0] == 0;
            for (int x : forced)
                if (q[x] != 1) good = false;
            if (!good) continue;
            int deg = anf_degree_f2(q, N);
            if (q_out) *q_out = std::move(q);
            return deg;
        }
        return -1;
    };

    auto attack_block_dual = [&](int N, int K, int max_d, int cap_S) {
        // Partitions of {0..N-1} into contiguous blocks. Coefficients of P
        // depend only on which blocks a monomial meets, so P is constant on
        // block-weight vectors.
        vector<vector<int>> parts;
        parts.push_back({N});
        for (int a = 1; a < N; ++a) parts.push_back({a, N - a});
        if (N >= 6) {
            for (int a = 1; a <= N / 3; ++a)
                for (int b = a; b <= (N - a) / 2; ++b) {
                    int c = N - a - b;
                    if (c < b) continue;
                    parts.push_back({a, b, c});
                }
        }
        // Only a sample of 3-block splits: the balanced ones, to stay inside the cap.
        if (parts.size() > 40) {
            vector<vector<int>> keep;
            for (auto &p : parts)
                if (p.size() < 3 || (p.size() == 3 && p[0] >= N / 5)) keep.push_back(p);
            if (keep.size() > 24) keep.resize(24);
            parts.swap(keep);
        }
        int tried_P = 0, solved = 0, smallS = 0;
        for (const auto &part : parts) {
            if (time_up(deadline)) break;
            int B = (int)part.size();
            vector<int> bid(N), off(B + 1, 0);
            for (int b = 0; b < B; ++b) {
                off[b + 1] = off[b] + part[b];
                for (int i = off[b]; i < off[b + 1]; ++i) bid[i] = b;
            }
            // Parameter vector in F3:
            // linear[B], quad_within[B], quad_cross C(B,2), and if K>=3:
            // cubic_within[B].
            int nparam = B + B + B * (B - 1) / 2;
            if (K >= 3) nparam += B;
            int nconf = 1;
            for (int i = 0; i < nparam; ++i) nconf *= 3;
            if (nconf > 2000 && B >= 3) nconf = 2000;  // cap 3-block enumeration
            string part_name;
            for (int b = 0; b < B; ++b) {
                if (b) part_name += "x";
                part_name += to_string(part[b]);
            }
            for (int conf = 0; conf < nconf; ++conf) {
                if (time_up(deadline)) break;
                int tmp = conf;
                vector<int> param(nparam);
                for (int i = 0; i < nparam; ++i) {
                    param[i] = tmp % 3;
                    tmp /= 3;
                }
                int li = 0;
                vector<int> lin(B), qin(B), qcr;
                for (int i = 0; i < B; ++i) lin[i] = param[li++];
                for (int i = 0; i < B; ++i) qin[i] = param[li++];
                int ncross = B * (B - 1) / 2;
                qcr.resize(ncross);
                for (int i = 0; i < ncross; ++i) qcr[i] = param[li++];
                vector<int> cin(B, 0);
                if (K >= 3)
                    for (int i = 0; i < B; ++i) cin[i] = param[li++];
                ++tried_P;
                vector<int> forced;
                forced.reserve(1024);
                int M = 1 << N;
                int cap_here = (B == 1) ? M : cap_S;
                bool too_big = false;
                for (int x = 1; x < M; ++x) {
                    int wts[4] = {0, 0, 0, 0};
                    uint32_t xx = (uint32_t)x;
                    while (xx) {
                        int i = __builtin_ctz(xx);
                        wts[bid[i]]++;
                        xx &= xx - 1;
                    }
                    int v = 1;
                    int ci = 0;
                    for (int b = 0; b < B; ++b) v += lin[b] * wts[b];
                    for (int b = 0; b < B; ++b) v += qin[b] * binom_mod3(wts[b], 2);
                    for (int b = 0; b < B; ++b)
                        for (int c = b + 1; c < B; ++c) v += qcr[ci++] * wts[b] * wts[c];
                    if (K >= 3)
                        for (int b = 0; b < B; ++b) v += cin[b] * binom_mod3(wts[b], 3);
                    v %= 3;
                    if (v < 0) v += 3;
                    if (v != 0) {
                        forced.push_back(x);
                        if ((int)forced.size() > cap_here) {
                            too_big = true;
                            break;
                        }
                    }
                }
                if (too_big || forced.empty()) continue;
                ++smallS;
                vector<uint8_t> q;
                int deg = cover_degree(N, forced, max_d, &q);
                if (B == 1) {
                    printf("SYM_P N=%d |S|=%zu cover_deg=%d conf=%d\n",
                           N, forced.size(), deg, conf);
                    fflush(stdout);
                }
                if (deg < 1) continue;
                ++solved;
                // The block polynomial P has degree <= K and separates Z(q)
                // by construction. Confirm with the exact oracle and keep the
                // witness only when the ratio beats 1.75 or the symmetric floor.
                SepResult sep = separate(q, N, K, true);
                ++g_tested;
                bool beat = false;
                int o = -1;
                if (sep.feasible) {
                    o = degree_anf_f3(anf_f3(sep.P, N));
                    double ratio = (double)N / (double)(deg * max(o, 1));
                    bool cubic_floor = (deg == 3 && ((N == 12 && o <= 2) || (N == 14 && o <= 2) ||
                                                     (N == 16 && o <= 3) || (N == 15 && o <= 2)));
                    bool quartic_floor = (deg == 4 && ((N >= 15 && o <= 2) || (N == 16 && o <= 3)));
                    beat = ratio > 1.75 + 1e-9 || cubic_floor || quartic_floor;
                    printf("DUAL N=%d part=%s |S|=%zu deg=%d o<=%d ratio=%.4f beat=%d conf=%d\n",
                           N, part_name.c_str(), forced.size(), deg, o, ratio, (int)beat, conf);
                    fflush(stdout);
                    if (beat) {
                        Witness w;
                        w.id = "dual_N" + to_string(N) + "_" + part_name + "_c" + to_string(conf);
                        w.family = "block_dual:" + part_name;
                        w.N = N;
                        w.d = deg;
                        w.K = o;
                        int zeros = 0;
                        for (uint8_t b : q) zeros += (b & 1) == 0;
                        w.zeros = zeros;
                        w.symmetric_baseline = false;
                        q_mons_from_truth(q, N, w.q_mons);
                        P_mons_from_truth(sep.P, N, w.P_mons);
                        g_wits.push_back(std::move(w));
                        ++g_feasible_hits;
                    }
                }
                ScanRow row;
                row.family = "dual";
                row.detail = part_name + "_c" + to_string(conf);
                row.N = N;
                row.deg = deg;
                row.d = deg;
                row.Ktarget = K;
                row.zeros = 0;
                for (uint8_t b : q) row.zeros += (b & 1) == 0;
                row.feasible = sep.feasible ? 1 : 0;
                row.o_exact = o;
                g_rows.push_back(row);
            }
        }
        printf("DUAL_SUM N=%d K=%d triedP=%d smallS=%d solved=%d\n", N, K, tried_P, smallS, solved);
        fflush(stdout);
    };

    if (mode == "attack") {
        // 1. Embed a small symmetric polynomial into more variables.
        for (int N = 12; N <= 16 && !time_up(deadline); ++N) {
            for (int m = 6; m <= N; ++m) {
                auto q3 = eval_sym_sum(m, {1, 2, 3});
                q3.resize(1 << N, 0);
                // eval_sym_sum(m) has length 2^m. Points of the big cube with
                // high bits set are NOT copies of the small function unless we
                // recompute. Rebuild properly.
            }
        }
        for (int N = 12; N <= 16 && !time_up(deadline); ++N) {
            for (int m = 8; m <= N; ++m) {
                vector<uint8_t> q3(1 << N), q4(1 << N);
                uint32_t mask = (1u << m) - 1u;
                for (int x = 0; x < (1 << N); ++x) {
                    int w = popcnt((uint32_t)x & mask);
                    q3[x] = (uint8_t)(((w & 1) == 1) ^ ((w & 2) == 2) ^ ((w & 3) == 3));
                    // e1+e2+e3 via Lucas on the masked weight: bits 0 and 1.
                    // Recompute honestly:
                    int e1 = (w & 1) ? 1 : 0;
                    int e2 = (w & 2) ? 1 : 0;
                    int e3 = ((w & 3) == 3) ? 1 : 0;
                    q3[x] = (uint8_t)(e1 ^ e2 ^ e3);
                    int e4 = (w & 4) ? 1 : 0;
                    q4[x] = (uint8_t)(e1 ^ e4);
                }
                SepResult s3;
                int o3 = origin_degree(q3, N, 4, &s3);
                int d3 = anf_degree_f2(q3, N);
                printf("EMBED e123 m=%d N=%d deg=%d o=%d zeros=%d\n", m, N, d3, o3, s3.zeros);
                SepResult s4;
                int o4 = origin_degree(q4, N, 4, &s4);
                int d4 = anf_degree_f2(q4, N);
                printf("EMBED e14 m=%d N=%d deg=%d o=%d zeros=%d\n", m, N, d4, o4, s4.zeros);
                fflush(stdout);
                auto maybe_save = [&](const string &fam, const vector<uint8_t> &q, int deg, int o, const SepResult &s) {
                    if (o < 0 || deg < 1) return;
                    double ratio = (double)N / (double)(deg * o);
                    bool beat = ratio > 1.75 + 1e-9;
                    if (deg == 3 && N >= 12 && o < N / 4) beat = true;
                    if (deg == 4 && N >= 15 && o <= 2) beat = true;
                    if (!beat) return;
                    Witness w;
                    w.id = fam + "_m_in_N" + to_string(N);
                    w.family = fam;
                    w.N = N;
                    w.d = deg;
                    w.K = o;
                    w.zeros = s.zeros;
                    w.symmetric_baseline = (m == N);
                    q_mons_from_truth(q, N, w.q_mons);
                    P_mons_from_truth(s.P, N, w.P_mons);
                    g_wits.push_back(std::move(w));
                    ++g_feasible_hits;
                    printf("EMBED_HIT %s N=%d deg=%d o=%d ratio=%.4f\n", fam.c_str(), N, deg, o, ratio);
                };
                maybe_save("embed_e123_m" + to_string(m), q3, d3, o3, s3);
                maybe_save("embed_e14_m" + to_string(m), q4, d4, o4, s4);
            }
        }

        // 2. Exhaustive single degree-4 monomials glued onto e1+e4 on 14 bits.
        for (int N : {15, 16}) {
            if (time_up(deadline)) break;
            int n0 = 14;
            // All weight-4 masks that meet the new variables.
            vector<uint32_t> extras;
            vector<int> idx(4);
            iota(idx.begin(), idx.end(), 0);
            while (true) {
                uint32_t m = 0;
                for (int i = 0; i < 4; ++i) m |= 1u << idx[i];
                if (m >> n0) extras.push_back(m);
                int p = 3;
                while (p >= 0 && idx[p] == N - 4 + p) --p;
                if (p < 0) break;
                ++idx[p];
                for (int j = p + 1; j < 4; ++j) idx[j] = idx[j - 1] + 1;
            }
            printf("GLUE_EXHAUST N=%d monomials=%zu\n", N, extras.size());
            fflush(stdout);
            int t = 0;
            for (uint32_t extra : extras) {
                if (time_up(deadline)) break;
                auto q = eval_glued_e14(N, n0, {extra});
                consider("glue1", "m" + to_string(extra), q, N, 4, 2, -1, false, deadline);
                if ((++t % 200) == 0) {
                    printf("GLUE_PROGRESS N=%d t=%d/%zu hits=%d\n", N, t, extras.size(), g_feasible_hits);
                    fflush(stdout);
                }
            }
            // Structured multipliers: y * e_k on the base block, and e_k on all N.
            for (int k = 1; k <= 4; ++k) {
                vector<uint32_t> mons;
                // y * (every weight-k monomial on the base), y = bit n0, and if N>15 also higher bits one at a time.
                for (int ybit = n0; ybit < N; ++ybit) {
                    vector<int> id(k);
                    if (k > n0) continue;
                    iota(id.begin(), id.end(), 0);
                    while (true) {
                        uint32_t m = 1u << ybit;
                        for (int i = 0; i < k; ++i) m |= 1u << id[i];
                        mons.push_back(m);
                        int p = k - 1;
                        while (p >= 0 && id[p] == n0 - k + p) --p;
                        if (p < 0) break;
                        ++id[p];
                        for (int j = p + 1; j < k; ++j) id[j] = id[j - 1] + 1;
                    }
                }
                auto q = eval_glued_e14(N, n0, mons);
                consider("glue_yek", "k" + to_string(k), q, N, k + 1, 2, 4, false, deadline);
            }
        }

        // 3. Sparse random cubics / quartics.
        uniform_int_distribution<int> bit12(0, 11);
        for (int trial = 0; trial < 8000 && !time_up(deadline); ++trial) {
            vector<uint32_t> mons;
            int nmon = 4 + (int)(rng() % 20);
            for (int i = 0; i < nmon; ++i) {
                int a = bit12(rng), b = bit12(rng), c = bit12(rng);
                if (a == b || a == c || b == c) continue;
                mons.push_back((1u << a) | (1u << b) | (1u << c));
            }
            if (mons.empty()) continue;
            vector<uint8_t> anf(1 << 12, 0);
            for (uint32_t m : mons) anf[m] ^= 1;
            vector<uint8_t> q = anf;
            mobius_truth_f2(q, 12);
            consider("sparse_cubic", "t" + to_string(trial), q, 12, 3, 2, -1, false, deadline);
        }

        // 4. Dual: degree-2 block separators, cover by degree <=4 (and <=3).
        attack_block_dual(15, 2, 4, 12000);
        if (!time_up(deadline)) attack_block_dual(12, 2, 3, 2500);
        if (!time_up(deadline)) attack_block_dual(16, 2, 4, 12000);
        if (!time_up(deadline)) attack_block_dual(14, 2, 4, 8000);
    } else if (mode == "scan12") {
        scan_traces(12, 3, 2, 80);
        scan_mm(12, 2);
        scan_factored(12, 2, 400);
        scan_blocks(12, 2, 80);
        // Also ask whether any cubic reaches K=2; quartic e14 style at N=12 with K=1.
        scan_glued(12, 2, 40);
    } else if (mode == "scan14") {
        scan_traces(14, 3, 2, 40);
        scan_mm(14, 2);
        scan_factored(14, 2, 200);
        scan_glued(14, 2, 60);
        scan_blocks(14, 2, 40);
    } else if (mode == "scan15") {
        // Headline: (N=15, d=4, K=2) => 15/8 = 1.875
        scan_glued(15, 2, 200);
        scan_blocks(15, 2, 80);
        scan_traces(15, 4, 2, 30);
        scan_factored(15, 2, 80);
    } else if (mode == "scan16") {
        // (N=16,d=3,K=3) beats symmetric floor o=4; (N=16,d=4,K=2 or 3) beats o=4.
        scan_glued(16, 2, 80);
        scan_glued(16, 3, 40);
        scan_blocks(16, 2, 40);
        scan_traces(16, 3, 3, 12);
        scan_mm(16, 3);
        scan_factored(16, 3, 40);
        scan_traces(16, 4, 3, 8);
    } else if (mode == "scan1718") {
        scan_glued(17, 2, 40);
        scan_glued(18, 2, 20);
        scan_blocks(17, 2, 20);
        if (!time_up(deadline)) scan_traces(17, 4, 3, 6);
    } else if (mode == "glued") {
        for (int N : {15, 16, 17, 18}) {
            scan_glued(N, 2, 120);
        }
    } else {
        usage();
        return 1;
    }

    write_witnesses(prefix + "_witnesses.json", g_wits);
    write_scan_log(prefix + "_scan.tsv");
    printf("DONE mode=%s tested=%d hits=%d rows=%zu wits=%zu t=%.2f\n",
           mode.c_str(), g_tested, g_feasible_hits, g_rows.size(), g_wits.size(), now_s());
    return 0;
}
