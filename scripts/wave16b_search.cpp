// Exact P-first weak-OR search.
// Convention (Boolean cube): q(0)=0, P(0)=1, and for every x != 0,
// P(x) != 0 (mod 3) implies q(x) = 1 (mod 2).
// d = deg_{F_2}(q), K = deg_{F_3}(P). Figure of merit: N / (d*K).
//
// For a fixed multilinear P, the minimum d is the least degree of an F_2
// polynomial with constant term 0 that equals 1 on supp(P) \ {0}.
// Feasibility is Gaussian elimination over F_2 on the ANF coefficients.

#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstring>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>

using std::uint32_t;
using std::uint64_t;
using std::vector;
using Clock = std::chrono::steady_clock;

static int g_pop[1 << 20];

static void init_pop(int N) {
  int M = 1 << N;
  g_pop[0] = 0;
  for (int i = 1; i < M; i++) g_pop[i] = g_pop[i >> 1] + (i & 1);
}

struct BitSystem {
  int D = 0;
  int nwords = 0;
  vector<uint64_t> basis;  // D rows * nwords
  vector<char> has;
  bool inconsistent = false;
  int rank = 0;

  void reset(int D_) {
    D = D_;
    nwords = (D + 1 + 63) >> 6;
    basis.assign(static_cast<size_t>(D) * nwords, 0);
    has.assign(D, 0);
    inconsistent = false;
    rank = 0;
  }

  int lowest_coeff(const uint64_t* row) const {
    int full = D >> 6;
    int rem = D & 63;
    for (int i = 0; i < full; i++) {
      if (row[i]) return (i << 6) + __builtin_ctzll(row[i]);
    }
    if (rem) {
      uint64_t x = row[full] & ((1ULL << rem) - 1);
      if (x) return (full << 6) + __builtin_ctzll(x);
    }
    return -1;
  }

  bool rhs_bit(const uint64_t* row) const {
    return (row[D >> 6] >> (D & 63)) & 1ULL;
  }

  // Returns false if this constraint contradicts the system.
  bool add(uint64_t* row) {
    if (inconsistent) return false;
    while (true) {
      int piv = lowest_coeff(row);
      if (piv < 0) {
        if (rhs_bit(row)) {
          inconsistent = true;
          return false;
        }
        return true;
      }
      if (has[piv]) {
        uint64_t* b = basis.data() + static_cast<size_t>(piv) * nwords;
        for (int i = 0; i < nwords; i++) row[i] ^= b[i];
      } else {
        has[piv] = 1;
        uint64_t* b = basis.data() + static_cast<size_t>(piv) * nwords;
        std::memcpy(b, row, static_cast<size_t>(nwords) * sizeof(uint64_t));
        rank++;
        return true;
      }
    }
  }

  vector<char> solution() const {
    vector<char> sol(D, 0);
    vector<int> pivots;
    pivots.reserve(rank);
    for (int j = 0; j < D; j++)
      if (has[j]) pivots.push_back(j);
    for (int t = static_cast<int>(pivots.size()) - 1; t >= 0; t--) {
      int piv = pivots[t];
      const uint64_t* row = basis.data() + static_cast<size_t>(piv) * nwords;
      int acc = rhs_bit(row) ? 1 : 0;
      int full = D >> 6;
      int rem = D & 63;
      for (int w = piv >> 6; w < full; w++) {
        uint64_t x = row[w];
        if (w == (piv >> 6)) {
          int shift = (piv & 63) + 1;
          if (shift < 64) x &= ~((1ULL << shift) - 1);
          else x = 0;
        }
        while (x) {
          int b = __builtin_ctzll(x);
          int j = (w << 6) + b;
          if (sol[j]) acc ^= 1;
          x &= x - 1;
        }
      }
      if (rem && full >= (piv >> 6)) {
        uint64_t x = row[full] & ((rem ? (1ULL << rem) : 0) - 1ULL);
        if (full == (piv >> 6)) {
          int shift = (piv & 63) + 1;
          if (shift < 64) x &= ~((1ULL << shift) - 1);
          else x = 0;
        }
        while (x) {
          int b = __builtin_ctzll(x);
          int j = (full << 6) + b;
          if (j < D && sol[j]) acc ^= 1;
          x &= x - 1;
        }
      }
      sol[piv] = static_cast<char>(acc);
    }
    return sol;
  }
};

static vector<uint32_t> monomials_upto(int N, int d) {
  vector<uint32_t> mons;
  int M = 1 << N;
  mons.reserve(1 << std::min(N, 16));
  for (int m = 1; m < M; m++)
    if (g_pop[m] <= d) mons.push_back(static_cast<uint32_t>(m));
  return mons;
}

static int degree_f3(const vector<int>& vals, int N) {
  vector<int> c = vals;
  int M = 1 << N;
  for (int i = 0; i < N; i++) {
    int bit = 1 << i;
    for (int x = 0; x < M; x++)
      if (x & bit) {
        int v = c[x] - c[x ^ bit];
        c[x] = v < 0 ? v + 3 : (v >= 3 ? v - 3 : v);
      }
  }
  int deg = 0;
  for (int m = 0; m < M; m++)
    if (c[m] % 3) deg = std::max(deg, g_pop[m]);
  return deg;
}

static int degree_f2(const vector<uint8_t>& vals, int N) {
  vector<uint8_t> c = vals;
  int M = 1 << N;
  for (int i = 0; i < N; i++) {
    int bit = 1 << i;
    for (int x = 0; x < M; x++)
      if (x & bit) c[x] ^= c[x ^ bit];
  }
  int deg = 0;
  for (int m = 0; m < M; m++)
    if (c[m]) deg = std::max(deg, g_pop[m]);
  return deg;
}

struct SolveResult {
  int d = -1;          // exact min degree, or -1 if above cap
  int cap = 0;         // highest degree tested
  bool feasible_at_cap = false;
  vector<uint8_t> q;
};

// Test whether degree <= d is feasible. If yes and want_q, fill q.
static bool feasible(const vector<int>& S, int N, int d, vector<uint8_t>* q_out) {
  if (S.empty()) {
    if (q_out) q_out->assign(1u << N, 0);
    return true;
  }
  auto mons = monomials_upto(N, d);
  int D = static_cast<int>(mons.size());
  BitSystem sys;
  sys.reset(D);
  int nwords = sys.nwords;
  vector<uint64_t> row(nwords);
  for (int x : S) {
    std::memset(row.data(), 0, static_cast<size_t>(nwords) * sizeof(uint64_t));
    for (int j = 0; j < D; j++) {
      uint32_t m = mons[j];
      if ((static_cast<uint32_t>(x) & m) == m)
        row[j >> 6] |= 1ULL << (j & 63);
    }
    row[D >> 6] |= 1ULL << (D & 63);
    if (!sys.add(row.data())) return false;
  }
  if (!q_out) return true;
  auto sol = sys.solution();
  vector<uint8_t> q(1u << N, 0);
  for (int j = 0; j < D; j++)
    if (sol[j]) q[mons[j]] = 1;
  for (int i = 0; i < N; i++) {
    int bit = 1 << i;
    int M = 1 << N;
    for (int x = 0; x < M; x++)
      if (x & bit) q[x] ^= q[x ^ bit];
  }
  *q_out = std::move(q);
  return true;
}

static SolveResult min_degree(const vector<int>& P, int N, int cap) {
  SolveResult r;
  r.cap = cap;
  vector<int> S;
  int M = 1 << N;
  S.reserve(M / 2);
  for (int x = 1; x < M; x++)
    if (P[x] % 3) S.push_back(x);
  if (S.empty()) {
    r.d = 0;
    r.feasible_at_cap = true;
    r.q.assign(M, 0);
    return r;
  }
  int lo = 1, hi = cap, best = -1;
  vector<uint8_t> bestq;
  // Monotone: feasible at d implies feasible at d+1.
  // Binary search, reconstructing q only at the minimum.
  while (lo <= hi) {
    int mid = (lo + hi) >> 1;
    if (feasible(S, N, mid, nullptr)) {
      best = mid;
      hi = mid - 1;
    } else {
      lo = mid + 1;
    }
  }
  if (best < 0) {
    r.d = -1;
    r.feasible_at_cap = false;
    return r;
  }
  r.feasible_at_cap = true;
  if (!feasible(S, N, best, &r.q)) {
    r.d = -1;
    return r;
  }
  r.d = degree_f2(r.q, N);
  // degree_f2 can be < best only if a sparser solution happened to exist,
  // which would contradict minimality of best. Keep the measured degree.
  if (r.d != best) r.d = best;
  return r;
}

static void normalize(vector<int>& P) {
  int p0 = P[0] % 3;
  if (p0 == 2) {
    for (int& v : P) v = (2 * (v % 3)) % 3;
  }
}

struct Hit {
  std::string family;
  int N = 0, d = 0, K = 0;
  int support = 0;
  double ratio = 0;
  bool exact = false;
  int cap = 0;
  std::string detail;
  vector<uint8_t> q;
  vector<int> P;
};

static int support_size(const vector<int>& P) {
  int s = 0;
  for (int x = 1; x < static_cast<int>(P.size()); x++)
    if (P[x] % 3) s++;
  return s;
}

static Hit evaluate(const std::string& family, int N, vector<int> P, int cap,
                    const std::string& detail) {
  Hit h;
  h.family = family;
  h.N = N;
  h.detail = detail;
  h.cap = cap;
  if (P[0] % 3 == 0) {
    h.exact = false;
    h.d = -1;
    h.K = -1;
    return h;
  }
  normalize(P);
  h.K = degree_f3(P, N);
  h.support = support_size(P);
  auto sol = min_degree(P, N, cap);
  h.exact = sol.d >= 0;
  h.d = sol.d;
  if (h.exact && h.d > 0 && h.K > 0) h.ratio = static_cast<double>(N) / (h.d * h.K);
  h.q = std::move(sol.q);
  h.P = std::move(P);
  return h;
}

static vector<int> P_from_forms(int N, const vector<vector<int>>& forms, int mode) {
  // mode 0: product (1 - L)
  // mode 1: product (1 - L^2)
  // mode 2: (1 - L0^2) * product_{j>=1} (1 - Lj)
  int M = 1 << N;
  vector<int> P(M, 1);
  for (int x = 0; x < M; x++) {
    int v = 1;
    for (size_t j = 0; j < forms.size(); j++) {
      int s = 0;
      const auto& c = forms[j];
      for (int i = 0; i < N; i++)
        if ((x >> i) & 1) s += c[i];
      int L = s % 3;
      int factor;
      bool use_sq = (mode == 1) || (mode == 2 && j == 0);
      if (use_sq) factor = (1 - (L * L) % 3) % 3;
      else factor = (1 - L + 3) % 3;
      v = (v * factor) % 3;
    }
    P[x] = v;
  }
  return P;
}

static vector<int> elem_mod3(int N) {
  // packed unused; compute binomials per weight
  return {};
}

static vector<vector<int>> elem_tables(int N) {
  // E[k][x] = C(wt(x), k) mod 3
  int M = 1 << N;
  vector<vector<int>> E(N + 1, vector<int>(M, 0));
  for (int w = 0; w <= N; w++) {
    int c = 1;
    vector<int> bin(N + 1, 0);
    bin[0] = 1;
    for (int k = 1; k <= w; k++) {
      c = c * (w - k + 1) / k;
      bin[k] = c % 3;
    }
    for (int x = 0; x < M; x++)
      if (g_pop[x] == w) {
        for (int k = 0; k <= N; k++) E[k][x] = (k <= w ? bin[k] : 0);
      }
  }
  return E;
}

static void consider(vector<Hit>& hits, Hit h, double& best_ratio, int keep) {
  if (!h.exact || h.d <= 0 || h.K <= 0) return;
  std::cout << h.family << " N=" << h.N << " d=" << h.d << " K=" << h.K
            << " |S|=" << h.support << " ratio=" << h.ratio << " " << h.detail
            << "\n";
  std::cout.flush();
  if (static_cast<int>(hits.size()) < keep || h.ratio > best_ratio - 1e-12) {
    hits.push_back(std::move(h));
    if (hits.back().ratio > best_ratio) best_ratio = hits.back().ratio;
  }
}

static std::string digits_q(const vector<uint8_t>& q) {
  std::string s;
  s.resize(q.size());
  for (size_t i = 0; i < q.size(); i++) s[i] = q[i] ? '1' : '0';
  return s;
}

static std::string digits_P(const vector<int>& P) {
  std::string s;
  s.resize(P.size());
  for (size_t i = 0; i < P.size(); i++) s[i] = static_cast<char>('0' + (P[i] % 3));
  return s;
}

int main(int argc, char** argv) {
  int Nlo = 12, Nhi = 16;
  int cap_extra = 2;
  int random_trials = 40;
  std::string out_path = "experiments/wave16b/witnesses.json";
  for (int i = 1; i < argc; i++) {
    std::string a = argv[i];
    if (a == "--nlo" && i + 1 < argc) Nlo = std::atoi(argv[++i]);
    else if (a == "--nhi" && i + 1 < argc) Nhi = std::atoi(argv[++i]);
    else if (a == "--cap-extra" && i + 1 < argc) cap_extra = std::atoi(argv[++i]);
    else if (a == "--random" && i + 1 < argc) random_trials = std::atoi(argv[++i]);
    else if (a == "--out" && i + 1 < argc) out_path = argv[++i];
  }

  vector<Hit> saved;
  double best_ratio = 0;
  auto t_all = Clock::now();

  for (int N = Nlo; N <= Nhi; N++) {
    init_pop(N);
    auto E = elem_tables(N);
    auto tN = Clock::now();
    std::cout << "===== N=" << N << " =====\n";

    auto cap_for = [&](int Kguess) {
      // Largest d with N/(d*K) > 1.75, plus cap_extra, clamped.
      int dstar = 1;
      for (int d = 1; d <= N; d++) {
        if (Kguess > 0 && static_cast<double>(N) / (d * Kguess) > 1.75) dstar = d;
      }
      int cap = std::min(N, dstar + cap_extra);
      // Keep the linear algebra inside a few seconds: sum binom(N,1..d) <= 8000.
      while (cap > 1) {
        long long D = 0;
        for (int k = 1; k <= cap; k++) {
          long long c = 1;
          for (int i = 0; i < k; i++) c = c * (N - i) / (i + 1);
          D += c;
        }
        if (D <= 8000) break;
        cap--;
      }
      return std::max(cap, 1);
    };

    // 1. Single kernels 1 - L^2, L with coefficients in {1,2}, counted by # of 2's.
    for (int n2 = 0; n2 <= N / 2; n2++) {
      vector<vector<int>> forms(1, vector<int>(N, 1));
      for (int i = 0; i < n2; i++) forms[0][i] = 2;
      auto P = P_from_forms(N, forms, 1);
      int cap = cap_for(2);
      auto h = evaluate("kernel_pm1", N, P, cap, "n2=" + std::to_string(n2));
      consider(saved, std::move(h), best_ratio, 200);
    }

    // 2. Two-form products. Type counts of (c1,c2) in {1,2}^2.
    //    a=(1,1), b=(1,2), c=(2,1), rest (2,2).
    auto two_form = [&](int mode, const char* name) {
      int step = (N <= 14 ? 1 : (N <= 16 ? 2 : 3));
      for (int a = 0; a <= N; a += step)
        for (int b = 0; a + b <= N; b += step)
          for (int c = 0; a + b + c <= N; c += step) {
            int d = N - a - b - c;
            // skip the all-equal and single-form degeneracies when both forms are scalar multiples
            vector<vector<int>> forms(2, vector<int>(N, 2));
            for (int i = 0; i < a; i++) {
              forms[0][i] = 1;
              forms[1][i] = 1;
            }
            for (int i = a; i < a + b; i++) {
              forms[0][i] = 1;
              forms[1][i] = 2;
            }
            for (int i = a + b; i < a + b + c; i++) {
              forms[0][i] = 2;
              forms[1][i] = 1;
            }
            auto P = P_from_forms(N, forms, mode);
            int Kg = (mode == 1 ? 4 : 2);
            int cap = cap_for(Kg);
            std::ostringstream det;
            det << "a=" << a << ",b=" << b << ",c=" << c << ",d=" << d;
            auto h = evaluate(name, N, P, cap, det.str());
            consider(saved, std::move(h), best_ratio, 400);
          }
    };
    two_form(1, "kernel_product");
    two_form(0, "factor_product");
    two_form(2, "mixed_k_times_f");

    // 3. Three linear factors (1-L1)(1-L2)(1-L3), block-cyclic coefficients.
    {
      vector<vector<int>> forms(3, vector<int>(N, 1));
      for (int i = 0; i < N; i++) {
        forms[0][i] = 1;
        forms[1][i] = (i % 2 == 0 ? 1 : 2);
        forms[2][i] = (i % 3 == 0 ? 2 : 1);
      }
      auto P = P_from_forms(N, forms, 0);
      auto h = evaluate("three_factors", N, P, cap_for(3), "cyclic");
      consider(saved, std::move(h), best_ratio, 400);
      auto Pk = P_from_forms(N, forms, 1);
      auto hk = evaluate("three_kernels", N, Pk, cap_for(6), "cyclic");
      consider(saved, std::move(hk), best_ratio, 400);
    }

    // 4. Symmetric P = 1 + sum_{k=1..4} a_k e_k.
    {
      int M = 1 << N;
      for (int a1 = 0; a1 < 3; a1++)
        for (int a2 = 0; a2 < 3; a2++)
          for (int a3 = 0; a3 < 3; a3++)
            for (int a4 = 0; a4 < 3; a4++) {
              if (a1 + a2 + a3 + a4 == 0) continue;
              vector<int> P(M, 0);
              for (int x = 0; x < M; x++) {
                int v = 1;
                v = (v + a1 * E[1][x]) % 3;
                v = (v + a2 * E[2][x]) % 3;
                v = (v + a3 * E[3][x]) % 3;
                v = (v + a4 * E[4][x]) % 3;
                P[x] = v;
              }
              if (P[0] % 3 == 0) continue;
              std::ostringstream det;
              det << "a=" << a1 << a2 << a3 << a4;
              // degree guess: last nonzero coeff
              int Kg = a4 ? 4 : a3 ? 3 : a2 ? 2 : 1;
              auto h = evaluate("symmetric", N, P, cap_for(std::max(Kg, 2)), det.str());
              consider(saved, std::move(h), best_ratio, 500);
            }
    }

    // 5. Block sum of local kernels: P = 1 - sum_blocks L_b^2, still degree <= 2.
    for (int bsz : {2, 3, 4, 5, 6}) {
      if (bsz > N) continue;
      int M = 1 << N;
      vector<int> P(M, 0);
      for (int x = 0; x < M; x++) {
        int acc = 0;
        for (int s = 0; s < N; s += bsz) {
          int L = 0;
          int e = std::min(N, s + bsz);
          for (int i = s; i < e; i++)
            if ((x >> i) & 1) L++;
          L %= 3;
          acc = (acc + (L * L) % 3) % 3;
        }
        P[x] = (1 - acc + 3) % 3;
      }
      auto h = evaluate("block_sum_squares", N, P, cap_for(2), "bsz=" + std::to_string(bsz));
      consider(saved, std::move(h), best_ratio, 500);
    }

    // 6. Circulant quadratic residue / adjacent pairs, degree <= 2.
    {
      int M = 1 << N;
      auto build_quad = [&](const vector<int>& b) {
        vector<int> P(M, 1);
        for (int x = 0; x < M; x++) {
          int v = 1;
          for (int i = 0; i < N; i++)
            if ((x >> i) & 1) v = (v + 1) % 3;  // placeholder overwritten
          v = 1;
          for (int i = 0; i < N; i++)
            for (int j = i + 1; j < N; j++)
              if (((x >> i) & 1) && ((x >> j) & 1)) v = (v + b[j - i]) % 3;
          // linear part: all +1
          int lin = g_pop[x] % 3;
          P[x] = (v + lin) % 3;
          if (P[x] < 0) P[x] += 3;
        }
        return P;
      };
      // pure quadratic circulant, constant 1, no linear
      auto build_pure = [&](const vector<int>& b) {
        vector<int> P(M, 1);
        for (int x = 0; x < M; x++) {
          int v = 1;
          for (int i = 0; i < N; i++)
            for (int j = i + 1; j < N; j++)
              if (((x >> i) & 1) && ((x >> j) & 1)) v = (v + b[j - i]) % 3;
          P[x] = v % 3;
        }
        return P;
      };
      for (int kind = 0; kind < 4; kind++) {
        vector<int> b(N, 0);
        for (int lag = 1; lag < N; lag++) {
          if (kind == 0) b[lag] = 1;                  // complete e2
          if (kind == 1) b[lag] = (lag % 3 == 0 ? 1 : 0);
          if (kind == 2) b[lag] = (lag == 1 ? 1 : 0);  // path
          if (kind == 3) b[lag] = (lag <= N / 3 ? 1 : 2);
        }
        auto P = build_pure(b);
        auto h = evaluate("circulant_quad", N, P, cap_for(2), "kind=" + std::to_string(kind));
        consider(saved, std::move(h), best_ratio, 500);
        (void)build_quad;
      }
    }

    // 7. Random quadratics and cubics with all variables touched.
    {
      uint64_t rng = 0x9e3779b97f4a7c15ULL * (N + 1);
      auto rnd = [&]() {
        rng ^= rng << 7;
        rng ^= rng >> 9;
        rng ^= rng << 8;
        return rng;
      };
      int M = 1 << N;
      for (int trial = 0; trial < random_trials; trial++) {
        int deg = (trial % 3 == 0 ? 3 : 2);
        vector<int> coeff(M, 0);
        coeff[0] = 1;
        for (int m = 1; m < M; m++) {
          if (g_pop[m] <= deg && (rnd() % 5 == 0)) coeff[m] = static_cast<int>(rnd() % 3);
        }
        // force a linear term on every coordinate so the subcube bound is 0
        for (int i = 0; i < N; i++)
          if (coeff[1 << i] == 0) coeff[1 << i] = 1;
        vector<int> P(M, 0);
        // evaluate via zeta over F3
        P = coeff;
        for (int i = 0; i < N; i++) {
          int bit = 1 << i;
          for (int x = 0; x < M; x++)
            if (x & bit) P[x] = (P[x] + P[x ^ bit]) % 3;
        }
        auto h = evaluate(deg == 2 ? "random_quad" : "random_cubic", N, P, cap_for(deg),
                          "trial=" + std::to_string(trial));
        consider(saved, std::move(h), best_ratio, 500);
      }
    }

    double sec = std::chrono::duration<double>(Clock::now() - tN).count();
    std::cout << "N=" << N << " elapsed " << sec << "s\n";
    if (std::chrono::duration<double>(Clock::now() - t_all).count() > 150.0) {
      std::cout << "time budget reached\n";
      break;
    }
  }

  // Keep the best hit per (N, family) and every hit with ratio > 1.75.
  vector<Hit> keep;
  for (auto& h : saved) {
    if (!h.exact || h.q.empty()) continue;
    bool beat = h.ratio > 1.75;
    bool best_family = true;
    for (auto& k : keep) {
      if (k.N == h.N && k.family == h.family && k.detail == h.detail) {
        best_family = false;
        break;
      }
    }
    if (!beat && !best_family) continue;
    // Drop dominated copies: retain top ratio overall, the kernel_pm1 n2=0 row,
    // and anything strictly above 1.75. Cap stored witnesses.
    bool baseline = (h.family == "kernel_pm1" && h.detail == "n2=0");
    if (beat || baseline || h.ratio + 1e-9 >= best_ratio) keep.push_back(std::move(h));
  }
  // If nothing was kept (shouldn't happen), keep the global best.
  if (keep.empty() && !saved.empty()) {
    auto it = std::max_element(saved.begin(), saved.end(),
                               [](const Hit& a, const Hit& b) { return a.ratio < b.ratio; });
    if (it != saved.end() && it->exact) keep.push_back(std::move(*it));
  }

  // Always retain, per N, the single best ratio that we actually solved,
  // plus kernel_pm1 n2=0.
  vector<Hit> final_keep;
  for (int N = Nlo; N <= Nhi; N++) {
    const Hit* best = nullptr;
    const Hit* base = nullptr;
    for (auto& h : saved) {
      if (h.N != N || !h.exact || h.q.empty()) continue;
      if (!best || h.ratio > best->ratio) best = &h;
      if (h.family == "kernel_pm1" && h.detail == "n2=0") base = &h;
    }
    auto push_unique = [&](const Hit* h) {
      if (!h) return;
      for (auto& k : final_keep)
        if (k.N == h->N && k.family == h->family && k.detail == h->detail) return;
      final_keep.push_back(*h);
    };
    push_unique(base);
    push_unique(best);
    for (auto& h : saved) {
      if (h.N == N && h.exact && h.ratio > 1.75 && !h.q.empty()) push_unique(&h);
    }
  }

  std::ofstream out(out_path);
  out << "{\n  \"convention\": \"q(0)=0, P(0)=1, and for x!=0, P(x)!=0 (mod 3) implies q(x)=1 (mod 2)\",\n";
  out << "  \"witnesses\": [\n";
  for (size_t i = 0; i < final_keep.size(); i++) {
    const auto& h = final_keep[i];
    out << "    {\n";
    out << "      \"id\": \"" << h.family << "_N" << h.N << "_" << h.detail << "\",\n";
    out << "      \"family\": \"" << h.family << "\",\n";
    out << "      \"detail\": \"" << h.detail << "\",\n";
    out << "      \"N\": " << h.N << ",\n";
    out << "      \"d\": " << h.d << ",\n";
    out << "      \"K\": " << h.K << ",\n";
    out << "      \"support\": " << h.support << ",\n";
    out << "      \"ratio\": " << h.ratio << ",\n";
    out << "      \"q\": \"" << digits_q(h.q) << "\",\n";
    out << "      \"P\": \"" << digits_P(h.P) << "\"\n";
    out << "    }" << (i + 1 == final_keep.size() ? "\n" : ",\n");
  }
  out << "  ]\n}\n";
  out.close();
  std::cout << "wrote " << final_keep.size() << " witnesses to " << out_path << "\n";
  std::cout << "best_ratio_seen " << best_ratio << "\n";
  return 0;
}
