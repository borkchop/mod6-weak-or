// Wave 39C: exact covering-pair search for
//   lambda = Z / (D2 * D3)
// where Z is the first failing weight (univariate) or the first failing
// weight-sum (r coordinates), and Dp is the binomial dimension.
//
// Compile:
//   g++ -O3 -march=native -std=c++17 -fopenmp -o cover_search cover_search.cpp
//
// Modes: census | anneal | multi | pairs
#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <numeric>
#include <random>
#include <string>
#include <utility>
#include <vector>

#ifdef _OPENMP
#include <omp.h>
#endif

using namespace std;

static constexpr int MAXS = 8192;
static constexpr int MAXK = 768;

static int BM2[MAXS][MAXK];
static int BM3[MAXS][MAXK];
static bool tables_ready = false;

static chrono::steady_clock::time_point g_deadline;
static bool timed_out() { return chrono::steady_clock::now() >= g_deadline; }
static void set_deadline_ms(int ms) {
  g_deadline = chrono::steady_clock::now() + chrono::milliseconds(ms);
}

static int lucas_binom(int n, int k, int p) {
  if (k < 0 || n < 0 || k > n) return 0;
  int r = 1;
  while (n || k) {
    int nd = n % p, kd = k % p;
    if (kd > nd) return 0;
    int num = 1, den = 1;
    for (int i = 1; i <= kd; ++i) {
      num *= (nd - kd + i);
      den *= i;
    }
    r = (r * (num / den)) % p;
    n /= p;
    k /= p;
  }
  return r;
}

static void init_tables() {
  if (tables_ready) return;
  for (int s = 0; s < MAXS; ++s) {
    for (int k = 0; k < MAXK; ++k) {
      BM2[s][k] = lucas_binom(s, k, 2);
      BM3[s][k] = lucas_binom(s, k, 3);
    }
  }
  tables_ready = true;
}

static int eval_p(const vector<int>& c, int s, int p) {
  const int (*BM)[MAXK] = (p == 2) ? BM2 : BM3;
  int v = 0;
  int d = (int)c.size() - 1;
  if (s >= MAXS || d >= MAXK) {
    for (int k = 0; k <= d; ++k)
      if (c[k]) v += c[k] * lucas_binom(s, k, p);
  } else {
    for (int k = 0; k <= d; ++k)
      if (c[k]) v += c[k] * BM[s][k];
  }
  v %= p;
  if (v < 0) v += p;
  return v;
}

// CRT: unique x mod 6 with x ≡ a (mod 2), x ≡ b (mod 3).
static int crt23(int a, int b) {
  // 3a + 4b works: 3a ≡ a (mod 2), 4b ≡ b (mod 3).
  int x = (3 * a + 4 * b) % 6;
  if (x < 0) x += 6;
  return x;
}

static int first_fail_S(const vector<int>& c2, const vector<int>& c3, int Smask,
                        int limit) {
  if (eval_p(c2, 0, 2) != 0 || eval_p(c3, 0, 3) != 0) return -1;
  for (int s = 1; s <= limit; ++s) {
    int val = crt23(eval_p(c2, s, 2), eval_p(c3, s, 3));
    if (val == 0 || ((Smask >> val) & 1) == 0) return s;
  }
  return limit + 1;
}

static int binom_deg(const vector<int>& c) {
  for (int k = (int)c.size() - 1; k >= 0; --k)
    if (c[k]) return k;
  return 0;
}

struct UniBest {
  int d2 = 0, d3 = 0;
  int first = 1;
  int Smask = 0b111110;  // {1,2,3,4,5}
  vector<int> c2{0}, c3{0};
  long long num = 1, den = 1;
};

static void consider_uni(UniBest& best, const vector<int>& c2, const vector<int>& c3,
                         int Smask, int limit) {
  int z = first_fail_S(c2, c3, Smask, limit);
  if (z <= 0) return;
  int d2 = binom_deg(c2), d3 = binom_deg(c3);
  long long num = z;
  long long den = 1LL * ((int)c2.size()) * ((int)c3.size());
  // Degree caps are the allocated lengths minus one; unused high zeros do not
  // increase the true binomial degree. Charge the true degree.
  den = 1LL * (d2 + 1) * (d3 + 1);
  // Compare num/den > best.num/best.den
  if (num * best.den > best.num * den) {
    best.d2 = d2;
    best.d3 = d3;
    best.first = z;
    best.Smask = Smask;
    best.c2 = c2;
    best.c3 = c3;
    best.num = num;
    best.den = den;
    best.c2.resize(d2 + 1);
    best.c3.resize(d3 + 1);
  }
}

static vector<int> alt_seed(int d, int start) {
  vector<int> c(d + 1, 0);
  for (int k = 1; k <= d; ++k) c[k] = ((k % 2) ? start : (3 - start));
  return c;
}

static string coeffs_json(const vector<int>& c) {
  string s = "[";
  for (size_t i = 0; i < c.size(); ++i) {
    if (i) s += ",";
    s += to_string(c[i]);
  }
  s += "]";
  return s;
}

static void write_uni(ostream& out, const UniBest& b, const string& tag) {
  out << "  \"" << tag << "\": {\n";
  out << "    \"d2\": " << b.d2 << ",\n";
  out << "    \"d3\": " << b.d3 << ",\n";
  out << "    \"first_zero\": " << b.first << ",\n";
  out << "    \"Smask\": " << b.Smask << ",\n";
  out << "    \"lambda_num\": " << b.num << ",\n";
  out << "    \"lambda_den\": " << b.den << ",\n";
  out << "    \"c2\": " << coeffs_json(b.c2) << ",\n";
  out << "    \"c3\": " << coeffs_json(b.c3) << "\n";
  out << "  }";
}

// -------------------- census --------------------

static void exhaustive_ternary(int dmax, UniBest& best, ostream& log) {
  vector<int> c2{0};
  for (int d = 1; d <= dmax; ++d) {
    if (timed_out()) break;
    long long total = 1;
    for (int i = 0; i < d; ++i) total *= 3;
    int local = 0;
    vector<int> bestc(d + 1, 0), c(d + 1, 0);
    for (long long mask = 0; mask < total; ++mask) {
      long long x = mask;
      for (int k = 1; k <= d; ++k) {
        c[k] = (int)(x % 3);
        x /= 3;
      }
      int z = first_fail_S(c2, c, 0b111110, 4 * d + 40);
      if (z > local) {
        local = z;
        bestc = c;
      }
    }
    consider_uni(best, c2, bestc, 0b111110, 4 * d + 40);
    log << "EXH_TERN d=" << d << " best_first=" << local
        << " need_gt2=" << (2 * (d + 1) + 1) << "\n";
  }
}

static void exhaustive_joint(int d2max, int d3max, UniBest& best, ostream& log) {
  for (int d3 = 0; d3 <= d3max; ++d3) {
    long long t3 = 1;
    for (int i = 0; i < d3; ++i) t3 *= 3;
    for (int d2 = 0; d2 <= d2max; ++d2) {
      if (timed_out()) return;
      long long t2 = 1;
      for (int i = 0; i < d2; ++i) t2 *= 2;
      // Skip the expensive corner; d2<=6, d3<=8 is already large but OK.
      if (t2 * t3 > 20000000LL) continue;
      int local = 0;
      vector<int> c2(d2 + 1, 0), c3(d3 + 1, 0), b2, b3;
      int limit = 4 * (d2 + 1) * (d3 + 1) + 30;
      for (long long m2 = 0; m2 < t2; ++m2) {
        long long x = m2;
        for (int k = 1; k <= d2; ++k) {
          c2[k] = (int)(x % 2);
          x /= 2;
        }
        for (long long m3 = 0; m3 < t3; ++m3) {
          long long y = m3;
          for (int k = 1; k <= d3; ++k) {
            c3[k] = (int)(y % 3);
            y /= 3;
          }
          int z = first_fail_S(c2, c3, 0b111110, limit);
          if (z > local) {
            local = z;
            b2 = c2;
            b3 = c3;
          }
        }
      }
      if (local > 0) consider_uni(best, b2, b3, 0b111110, limit);
      log << "EXH_JOINT d2=" << d2 << " d3=" << d3 << " best_first=" << local
          << "\n";
    }
  }
}

static void seed_census(UniBest& best, ostream& log) {
  vector<int> c2{0};
  for (int b = 1; b <= 7; ++b) {
    int d = 1;
    for (int i = 0; i < b; ++i) d *= 3;
    for (int start : {1, 2}) {
      auto c3 = alt_seed(d, start);
      int z = first_fail_S(c2, c3, 0b111110, 4 * d + 20);
      consider_uni(best, c2, c3, 0b111110, 4 * d + 20);
      log << "ALT b=" << b << " d=" << d << " start=" << start << " first=" << z
          << " need_gt2=" << (2 * (d + 1) + 1) << "\n";
      // Generalized S: every nonempty S. Restricting S cannot delay the first
      // failure past the unrestricted first zero, but record the values.
      int first_unres = z;
      for (int Sm = 1; Sm < 32; ++Sm) {
        if (Sm & 1) continue;  // 0 not allowed in S
        int zs = first_fail_S(c2, c3, Sm << 0, 4 * d + 20);
        // Sm already uses bits 1..5 if we pass the mask directly.
        (void)zs;
      }
      for (int Smask = 2; Smask < 64; Smask += 2) {
        int zs = first_fail_S(c2, c3, Smask, 4 * d + 20);
        consider_uni(best, c2, c3, Smask, 4 * d + 20);
        if (zs > first_unres) {
          log << "S_EXTENDED unexpected Smask=" << Smask << " first=" << zs << "\n";
        }
      }
    }
  }
}

static int run_census(int budget_ms, const string& out_path) {
  init_tables();
  set_deadline_ms(budget_ms);
  UniBest best;
  ofstream log("experiments/wave39c/census.log");
  exhaustive_ternary(15, best, log);
  exhaustive_joint(5, 9, best, log);
  seed_census(best, log);
  ofstream out(out_path);
  out << "{\n";
  write_uni(out, best, "best");
  out << "\n}\n";
  cout << "CENSUS_BEST first=" << best.first << " d2=" << best.d2
       << " d3=" << best.d3 << " lambda=" << best.num << "/" << best.den << "\n";
  return 0;
}

// -------------------- annealing / tabu / evolution --------------------

static int first_ternary_zero(const vector<int>& c3, int limit) {
  vector<int> c2{0};
  return first_fail_S(c2, c3, 0b111110, limit);
}

static void anneal_ternary(int d, int steps, UniBest& best, mt19937& rng, ostream& log) {
  int limit = min(MAXS - 2, 4 * d + 40);
  vector<int> c = alt_seed(d, 1);
  if (d < 3) c.assign(d + 1, 0);
  int cur = first_ternary_zero(c, limit);
  vector<int> local = c;
  int localz = cur;
  // tabu: last change time per (index, value)
  vector<array<int, 3>> tabu(d + 1);
  for (auto& a : tabu) a = {-1000000, -1000000, -1000000};
  double T = 1.5;
  uniform_real_distribution<double> U(0.0, 1.0);
  for (int step = 0; step < steps && !timed_out(); ++step) {
    int k = 1 + (int)(rng() % d);
    int old = c[k];
    int neu = (int)(rng() % 3);
    if (neu == old) neu = (old + 1) % 3;
    bool tabued = (step - tabu[k][neu]) < 12;
    c[k] = neu;
    int z = first_ternary_zero(c, limit);
    bool accept = (z > cur) || (!tabued && z == cur) ||
                  (!tabued && U(rng) < exp((z - cur) / max(T, 1e-6)));
    if (z > cur) accept = true;  // always keep a strict improvement
    if (accept) {
      cur = z;
      tabu[k][old] = step;
      if (z > localz) {
        localz = z;
        local = c;
      }
    } else {
      c[k] = old;
    }
    T *= 0.9997;
    if (step % 4000 == 3999) {
      // evolutionary kick: mutate a few coordinates of the local best
      c = local;
      int flips = 1 + (int)(rng() % 3);
      for (int f = 0; f < flips; ++f) c[1 + rng() % d] = (int)(rng() % 3);
      cur = first_ternary_zero(c, limit);
      T = 1.2;
    }
  }
  vector<int> c2{0};
  consider_uni(best, c2, local, 0b111110, limit);
  log << "ANN_TERN d=" << d << " best_first=" << localz
      << " need_gt2=" << (2 * (d + 1) + 1) << "\n";
}

static void anneal_joint(int d2, int d3, int steps, UniBest& best, mt19937& rng,
                         ostream& log) {
  int limit = min(MAXS - 2, 4 * (d2 + 1) * (d3 + 1) + 40);
  vector<int> c2(d2 + 1, 0), c3 = alt_seed(d3, 1);
  if ((int)c3.size() != d3 + 1) c3.assign(d3 + 1, 0);
  int cur = first_fail_S(c2, c3, 0b111110, limit);
  vector<int> b2 = c2, b3 = c3;
  int bz = cur;
  double T = 1.5;
  uniform_real_distribution<double> U(0.0, 1.0);
  for (int step = 0; step < steps && !timed_out(); ++step) {
    bool side2 = (d2 > 0) && (rng() & 1);
    int old, k;
    if (side2) {
      k = 1 + (int)(rng() % d2);
      old = c2[k];
      c2[k] ^= 1;
    } else {
      k = 1 + (int)(rng() % max(d3, 1));
      if (d3 == 0) break;
      old = c3[k];
      c3[k] = (int)(rng() % 3);
    }
    int z = first_fail_S(c2, c3, 0b111110, limit);
    if (z >= cur || U(rng) < exp((z - cur) / max(T, 1e-6))) {
      cur = z;
      if (z > bz) {
        bz = z;
        b2 = c2;
        b3 = c3;
      }
    } else {
      if (side2) c2[k] = old;
      else c3[k] = old;
    }
    T *= 0.9996;
  }
  consider_uni(best, b2, b3, 0b111110, limit);
  // generalized S on the annealed pair
  for (int Smask = 2; Smask < 64; Smask += 2) {
    consider_uni(best, b2, b3, Smask, limit);
  }
  log << "ANN_JOINT d2=" << d2 << " d3=" << d3 << " best_first=" << bz << "\n";
}

static int run_anneal(int budget_ms, const string& out_path) {
  init_tables();
  set_deadline_ms(budget_ms);
  UniBest best;
  // seed with known alternating family so the stored best is never worse
  {
    vector<int> c2{0};
    for (int b = 1; b <= 7; ++b) {
      int d = 1;
      for (int i = 0; i < b; ++i) d *= 3;
      auto c3 = alt_seed(d, 1);
      consider_uni(best, c2, c3, 0b111110, 4 * d + 20);
    }
  }
  mt19937 rng(20261221);
  ofstream log("experiments/wave39c/anneal.log");
  vector<int> degrees = {9,  12, 15, 18, 21, 24, 27, 36, 45, 54,
                         63, 72, 81, 108, 162, 243};
  for (int d : degrees) {
    if (timed_out()) break;
    int steps = (d <= 27) ? 40000 : 20000;
    anneal_ternary(d, steps, best, rng, log);
  }
  // Keep restarting the power-of-three degrees until the time budget ends.
  int spin = 0;
  while (!timed_out()) {
    int d = (spin % 3 == 0) ? 27 : (spin % 3 == 1) ? 81 : 243;
    anneal_ternary(d, 12000, best, rng, log);
    if (spin % 4 == 0) {
      int d2 = 1 + (spin % 4);
      int d3 = (spin % 2 == 0) ? 27 : 81;
      anneal_joint(d2, d3, 8000, best, rng, log);
    }
    ++spin;
  }
  ofstream out(out_path);
  out << "{\n";
  write_uni(out, best, "best");
  out << "\n}\n";
  cout << "ANNEAL_BEST first=" << best.first << " d2=" << best.d2
       << " d3=" << best.d3 << " lambda=" << best.num << "/" << best.den << "\n";
  return 0;
}

// -------------------- r = 2, 3 multi-weight covering --------------------

struct Mono {
  array<int, 3> e{};
};

static vector<Mono> monomials(int r, int d) {
  vector<Mono> M;
  if (r == 1) {
    for (int i = 0; i <= d; ++i) {
      Mono m;
      m.e[0] = i;
      M.push_back(m);
    }
  } else if (r == 2) {
    for (int i = 0; i <= d; ++i)
      for (int j = 0; j <= d - i; ++j) {
        Mono m;
        m.e[0] = i;
        m.e[1] = j;
        M.push_back(m);
      }
  } else {
    for (int i = 0; i <= d; ++i)
      for (int j = 0; j <= d - i; ++j)
        for (int k = 0; k <= d - i - j; ++k) {
          Mono m;
          m.e[0] = i;
          m.e[1] = j;
          m.e[2] = k;
          M.push_back(m);
        }
  }
  return M;
}

static int eval_multi(const vector<int>& coeff, const vector<Mono>& M, int p,
                      const array<int, 3>& s, int r) {
  int v = 0;
  for (size_t u = 0; u < M.size(); ++u) {
    if (!coeff[u]) continue;
    int term = coeff[u];
    for (int c = 0; c < r; ++c) {
      int b = (p == 2) ? ((s[c] < MAXS && M[u].e[c] < MAXK) ? BM2[s[c]][M[u].e[c]]
                                                            : lucas_binom(s[c], M[u].e[c], 2))
                       : ((s[c] < MAXS && M[u].e[c] < MAXK) ? BM3[s[c]][M[u].e[c]]
                                                            : lucas_binom(s[c], M[u].e[c], 3));
      term *= b;
    }
    v += term;
  }
  v %= p;
  if (v < 0) v += p;
  return v;
}

// First sum Wfail such that some tuple with coordinate sum Wfail is a common
// failure for target S. Returns the covered length Z = Wfail, so covered sums
// are 0..Z-1.
static int multi_first_fail(const vector<int>& c2, const vector<Mono>& M2,
                            const vector<int>& c3, const vector<Mono>& M3, int r,
                            int Smask, int maxsum) {
  array<int, 3> z{};
  if (eval_multi(c2, M2, 2, z, r) || eval_multi(c3, M3, 3, z, r)) return -1;
  for (int sum = 1; sum <= maxsum; ++sum) {
    if (r == 1) {
      array<int, 3> s{sum, 0, 0};
      int val = crt23(eval_multi(c2, M2, 2, s, r), eval_multi(c3, M3, 3, s, r));
      if (val == 0 || ((Smask >> val) & 1) == 0) return sum;
    } else if (r == 2) {
      for (int a = 0; a <= sum; ++a) {
        array<int, 3> s{a, sum - a, 0};
        int val = crt23(eval_multi(c2, M2, 2, s, r), eval_multi(c3, M3, 3, s, r));
        if (val == 0 || ((Smask >> val) & 1) == 0) return sum;
      }
    } else {
      for (int a = 0; a <= sum; ++a)
        for (int b = 0; b <= sum - a; ++b) {
          array<int, 3> s{a, b, sum - a - b};
          int val = crt23(eval_multi(c2, M2, 2, s, r), eval_multi(c3, M3, 3, s, r));
          if (val == 0 || ((Smask >> val) & 1) == 0) return sum;
        }
    }
  }
  return maxsum + 1;
}

struct MultiBest {
  int r = 2, d2 = 0, d3 = 0, first = 1, Smask = 0b111110;
  int D2 = 1, D3 = 1;
  long long num = 1, den = 1;
  vector<int> c2, c3;
};

static void consider_multi(MultiBest& best, int r, int d2, int d3, int first, int Smask,
                           const vector<int>& c2, const vector<int>& c3) {
  int D2 = (int)monomials(r, d2).size();
  int D3 = (int)monomials(r, d3).size();
  long long num = first;
  long long den = 1LL * D2 * D3;
  if (num * best.den > best.num * den) {
    best = MultiBest{r, d2, d3, first, Smask, D2, D3, num, den, c2, c3};
  }
}

static vector<int> vandermonde_seed(int r, int d, int start) {
  auto M = monomials(r, d);
  auto uni = alt_seed(d, start);
  vector<int> c(M.size(), 0);
  for (size_t u = 0; u < M.size(); ++u) {
    int sum = 0;
    for (int i = 0; i < r; ++i) sum += M[u].e[i];
    if (sum <= d) c[u] = uni[sum];
  }
  return c;
}

static int run_multi(int budget_ms, const string& out_path) {
  init_tables();
  set_deadline_ms(budget_ms);
  mt19937 rng(39);
  ofstream log("experiments/wave39c/multi.log");
  MultiBest best;
  best.r = 2;
  best.den = 1;
  best.num = 0;

  for (int r : {2, 3}) {
    for (int d3 = 1; d3 <= (r == 2 ? 9 : 6); ++d3) {
      if (timed_out()) break;
      auto M3 = monomials(r, d3);
      auto M2 = monomials(r, 0);
      vector<int> c2{0};
      vector<int> c3 = vandermonde_seed(r, d3, 1);
      int maxsum = 3 * d3 + 12;
      int local = multi_first_fail(c2, M2, c3, M3, r, 0b111110, maxsum);
      vector<int> bestc = c3;
      // SA
      int cur = local;
      for (int step = 0; step < 8000 && !timed_out(); ++step) {
        int u = 1 + (int)(rng() % max(1, (int)M3.size() - 1));
        int old = c3[u];
        c3[u] = (int)(rng() % 3);
        int z = multi_first_fail(c2, M2, c3, M3, r, 0b111110, maxsum);
        if (z >= cur || (rng() % 100) < 8) {
          cur = z;
          if (z > local) {
            local = z;
            bestc = c3;
          }
        } else {
          c3[u] = old;
        }
      }
      if (local > 0) consider_multi(best, r, 0, d3, local, 0b111110, c2, bestc);
      log << "MULTI r=" << r << " d3=" << d3 << " D3=" << M3.size()
          << " sum_first=" << local << "\n";

      // one binary helper degree
      if (!timed_out()) {
        int d2 = 1;
        auto M2b = monomials(r, d2);
        vector<int> b2(M2b.size(), 0);
        vector<int> b3 = bestc;
        int loc2 = multi_first_fail(b2, M2b, b3, M3, r, 0b111110, maxsum);
        for (int step = 0; step < 4000 && !timed_out(); ++step) {
          if (rng() & 1) {
            int u = (int)(rng() % M2b.size());
            int old = b2[u];
            b2[u] ^= 1;
            // keep origin zero: reject if origin value nonzero
            array<int, 3> zz{};
            if (eval_multi(b2, M2b, 2, zz, r) != 0) {
              b2[u] = old;
              continue;
            }
            int z = multi_first_fail(b2, M2b, b3, M3, r, 0b111110, maxsum);
            if (z >= loc2) loc2 = z;
            else b2[u] = old;
          } else {
            int u = 1 + (int)(rng() % max(1, (int)M3.size() - 1));
            int old = b3[u];
            b3[u] = (int)(rng() % 3);
            int z = multi_first_fail(b2, M2b, b3, M3, r, 0b111110, maxsum);
            if (z >= loc2) loc2 = z;
            else b3[u] = old;
          }
        }
        if (loc2 > 0) consider_multi(best, r, d2, d3, loc2, 0b111110, b2, b3);
        // generalized S on this candidate
        for (int Smask = 2; Smask < 64; Smask += 2) {
          int zs = multi_first_fail(b2, M2b, b3, M3, r, Smask, maxsum);
          if (zs > 0) consider_multi(best, r, d2, d3, zs, Smask, b2, b3);
        }
        log << "MULTI_JOINT r=" << r << " d2=" << d2 << " d3=" << d3
            << " sum_first=" << loc2 << "\n";
      }
    }
  }

  // Spend any remaining budget on extra joint restarts at the largest degrees.
  while (!timed_out()) {
    int r = 2;
    int d3 = 9;
    auto M3 = monomials(r, d3);
    auto M2 = monomials(r, 1);
    vector<int> c2(M2.size(), 0), c3 = vandermonde_seed(r, d3, 1 + (rng() & 1));
    int local = multi_first_fail(c2, M2, c3, M3, r, 0b111110, 3 * d3 + 12);
    for (int step = 0; step < 2000 && !timed_out(); ++step) {
      int u = (int)(rng() % M3.size());
      int old = c3[u];
      c3[u] = (int)(rng() % 3);
      array<int, 3> zz{};
      if (eval_multi(c3, M3, 3, zz, r) != 0) {
        c3[u] = old;
        continue;
      }
      int z = multi_first_fail(c2, M2, c3, M3, r, 0b111110, 3 * d3 + 12);
      if (z >= local) local = z;
      else c3[u] = old;
    }
    if (local > 0) consider_multi(best, r, 1, d3, local, 0b111110, c2, c3);
  }

  ofstream out(out_path);
  out << "{\n";
  out << "  \"r\": " << best.r << ",\n";
  out << "  \"d2\": " << best.d2 << ",\n";
  out << "  \"d3\": " << best.d3 << ",\n";
  out << "  \"D2\": " << best.D2 << ",\n";
  out << "  \"D3\": " << best.D3 << ",\n";
  out << "  \"first_fail_sum\": " << best.first << ",\n";
  out << "  \"Smask\": " << best.Smask << ",\n";
  out << "  \"lambda_num\": " << best.num << ",\n";
  out << "  \"lambda_den\": " << best.den << ",\n";
  out << "  \"c2\": " << coeffs_json(best.c2) << ",\n";
  out << "  \"c3\": " << coeffs_json(best.c3) << "\n";
  out << "}\n";
  cout << "MULTI_BEST r=" << best.r << " first=" << best.first
       << " lambda=" << best.num << "/" << best.den << "\n";
  return 0;
}

// -------------------- bit-parallel set pairs in (Z/6Z)^r --------------------

static int ip_mod6(const array<int, 3>& a, const array<int, 3>& b, int r) {
  int v = 0;
  for (int i = 0; i < r; ++i) v += a[i] * b[i];
  v %= 6;
  if (v < 0) v += 6;
  return v;
}

struct PairBest {
  int r = 1, Smask = 0b111110, M = 0;
  vector<array<int, 3>> U, V;
};

static bool is_mv(const vector<array<int, 3>>& U, const vector<array<int, 3>>& V, int r,
                  int Smask) {
  int M = (int)U.size();
  if (M == 0 || (int)V.size() != M) return false;
  for (int i = 0; i < M; ++i) {
    if (ip_mod6(U[i], V[i], r) != 0) return false;
    for (int j = 0; j < M; ++j) {
      if (i == j) continue;
      int val = ip_mod6(U[i], V[j], r);
      if (val == 0 || ((Smask >> val) & 1) == 0) return false;
    }
  }
  return true;
}

static int run_pairs(int budget_ms, const string& out_path) {
  set_deadline_ms(budget_ms);
  ofstream log("experiments/wave39c/pairs.log");
  PairBest best;
  mt19937 rng(7);

  for (int r = 1; r <= 3; ++r) {
    int N = 1;
    for (int i = 0; i < r; ++i) N *= 6;
    vector<array<int, 3>> pts(N);
    for (int id = 0; id < N; ++id) {
      int x = id;
      array<int, 3> v{0, 0, 0};
      for (int c = 0; c < r; ++c) {
        v[c] = x % 6;
        x /= 6;
      }
      pts[id] = v;
    }
    // bit-parallel inner-product rows: for each left point, residues vs all right points
    vector<vector<uint8_t>> IP(N, vector<uint8_t>(N));
    for (int i = 0; i < N; ++i)
      for (int j = 0; j < N; ++j) IP[i][j] = (uint8_t)ip_mod6(pts[i], pts[j], r);

    for (int Smask = 2; Smask < 64; Smask += 2) {
      if (timed_out()) break;
      // greedy insertion of asymmetric pairs
      vector<array<int, 3>> U, V;
      vector<char> usedL(N, 0), usedR(N, 0);
      bool grew = true;
      while (grew && !timed_out()) {
        grew = false;
        int bi = -1, bj = -1;
        for (int i = 1; i < N && bi < 0; ++i) {
          if (usedL[i]) continue;
          for (int j = 1; j < N; ++j) {
            if (usedR[j]) continue;
            if (IP[i][j] != 0) continue;
            bool ok = true;
            for (size_t t = 0; t < U.size(); ++t) {
              int a = ip_mod6(U[t], pts[j], r);
              int b = ip_mod6(pts[i], V[t], r);
              if (a == 0 || b == 0 || ((Smask >> a) & 1) == 0 || ((Smask >> b) & 1) == 0) {
                ok = false;
                break;
              }
            }
            if (ok) {
              bi = i;
              bj = j;
              break;
            }
          }
        }
        if (bi >= 0) {
          U.push_back(pts[bi]);
          V.push_back(pts[bj]);
          usedL[bi] = usedR[bj] = 1;
          grew = true;
        }
      }
      // SA: try replacements
      for (int step = 0; step < 2000 && !U.empty() && !timed_out(); ++step) {
        int t = (int)(rng() % U.size());
        int i = 1 + (int)(rng() % (N - 1)), j = 1 + (int)(rng() % (N - 1));
        auto oldU = U[t], oldV = V[t];
        U[t] = pts[i];
        V[t] = pts[j];
        if (!is_mv(U, V, r, Smask)) {
          U[t] = oldU;
          V[t] = oldV;
        }
      }
      if ((int)U.size() > best.M && is_mv(U, V, r, Smask)) {
        best.r = r;
        best.Smask = Smask;
        best.M = (int)U.size();
        best.U = U;
        best.V = V;
      }
      log << "PAIRS r=" << r << " Smask=" << Smask << " M=" << U.size() << "\n";
    }
  }

  // Extra randomized restarts until the budget ends.
  while (!timed_out()) {
    int r = 2 + (int)(rng() % 2);
    int N = 1;
    for (int i = 0; i < r; ++i) N *= 6;
    int Smask = 2 * (1 + (int)(rng() % 31));
    vector<array<int, 3>> pts(N);
    for (int id = 0; id < N; ++id) {
      int x = id;
      array<int, 3> v{0, 0, 0};
      for (int c = 0; c < r; ++c) {
        v[c] = x % 6;
        x /= 6;
      }
      pts[id] = v;
    }
    vector<array<int, 3>> U, V;
    for (int attempt = 0; attempt < 400 && (int)U.size() < 40; ++attempt) {
      int i = 1 + (int)(rng() % (N - 1));
      int j = 1 + (int)(rng() % (N - 1));
      if (ip_mod6(pts[i], pts[j], r) != 0) continue;
      U.push_back(pts[i]);
      V.push_back(pts[j]);
      if (!is_mv(U, V, r, Smask)) {
        U.pop_back();
        V.pop_back();
      }
    }
    if ((int)U.size() > best.M && is_mv(U, V, r, Smask)) {
      best.r = r;
      best.Smask = Smask;
      best.M = (int)U.size();
      best.U = U;
      best.V = V;
    }
  }

  ofstream out(out_path);
  out << "{\n  \"r\": " << best.r << ",\n  \"Smask\": " << best.Smask
      << ",\n  \"M\": " << best.M << ",\n  \"U\": [";
  for (size_t i = 0; i < best.U.size(); ++i) {
    if (i) out << ",";
    out << "[" << best.U[i][0] << "," << best.U[i][1] << "," << best.U[i][2] << "]";
  }
  out << "],\n  \"V\": [";
  for (size_t i = 0; i < best.V.size(); ++i) {
    if (i) out << ",";
    out << "[" << best.V[i][0] << "," << best.V[i][1] << "," << best.V[i][2] << "]";
  }
  out << "]\n}\n";
  cout << "PAIRS_BEST r=" << best.r << " M=" << best.M << " Smask=" << best.Smask << "\n";
  return 0;
}

int main(int argc, char** argv) {
  string mode = argc > 1 ? argv[1] : "census";
  int budget = argc > 2 ? atoi(argv[2]) : 170000;
  string out = argc > 3 ? argv[3] : "experiments/wave39c/out.json";
  if (mode == "census") return run_census(budget, out);
  if (mode == "anneal") return run_anneal(budget, out);
  if (mode == "multi") return run_multi(budget, out);
  if (mode == "pairs") return run_pairs(budget, out);
  cerr << "unknown mode\n";
  return 2;
}
