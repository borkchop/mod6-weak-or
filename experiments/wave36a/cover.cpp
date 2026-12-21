// Wave 36A covering-pair search with Lucas binomials.
// Standard CRT accounting: lambda = (W+1)/((d2+1)(d3+1)).
// lambda > 2 is the threshold for c > 1/2. Other moduli are diagnostic only.
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <functional>
#include <random>
#include <string>
#include <utility>
#include <vector>

using namespace std;

static chrono::steady_clock::time_point g_deadline;
static bool timed_out() { return chrono::steady_clock::now() >= g_deadline; }

static int modp(long long x, int p) {
  int r = int(x % p);
  return r < 0 ? r + p : r;
}

// Lucas theorem: C(n,k) mod p for prime p.
static int binom_mod_prime(int n, int k, int p) {
  if (k < 0 || k > n || n < 0) return 0;
  int res = 1;
  while (n > 0 || k > 0) {
    int ni = n % p, ki = k % p;
    if (ki > ni) return 0;
    // C(ni, ki) with ni < p
    int num = 1, den = 1;
    for (int i = 1; i <= ki; ++i) {
      num *= (ni - ki + i);
      den *= i;
    }
    res = (res * (num / den)) % p;
    n /= p;
    k /= p;
  }
  return res;
}

static int eval_binom(const vector<int> &c, int s, int p) {
  int v = 0;
  for (int k = 0; k < (int)c.size(); ++k)
    v += c[k] * binom_mod_prime(s, k, p);
  return modp(v, p);
}

static int first_zero_mod(const vector<int> &c, int p, int limit) {
  if (eval_binom(c, 0, p) != 0) return -1;
  for (int s = 1; s <= limit; ++s)
    if (eval_binom(c, s, p) == 0) return s;
  return limit + 1;
}

static int first_common(const vector<int> &c2, const vector<int> &c3, int limit) {
  if (eval_binom(c2, 0, 2) || eval_binom(c3, 0, 3)) return -1;
  for (int s = 1; s <= limit; ++s)
    if (eval_binom(c2, s, 2) == 0 && eval_binom(c3, s, 3) == 0) return s;
  return limit + 1;
}

struct CoverBest {
  double lam = 0;
  int d2 = 0, d3 = 0, W = 0, first = 0;
  vector<int> c2, c3;
};

static void consider(CoverBest &best, int d2, int d3, const vector<int> &c2,
                     const vector<int> &c3, int limit) {
  int z = first_common(c2, c3, limit);
  if (z <= 0) return;
  int W = z - 1;
  double lam = double(W + 1) / double((d2 + 1) * (d3 + 1));
  if (lam > best.lam + 1e-15) best = CoverBest{lam, d2, d3, W, z, c2, c3};
  if (lam > 2.0 + 1e-12)
    printf("LAMBDA_GT_2 d2=%d d3=%d W=%d first=%d lam=%.6f\n", d2, d3, W, z, lam);
}

static void exhaustive_small(CoverBest &best, int d2max, int d3max) {
  for (int d2 = 0; d2 <= d2max; ++d2) {
    int n2 = 1 << d2;
    for (int mask2 = 0; mask2 < n2; ++mask2) {
      vector<int> c2(d2 + 1, 0);
      for (int k = 1; k <= d2; ++k) c2[k] = (mask2 >> (k - 1)) & 1;
      for (int d3 = 0; d3 <= d3max; ++d3) {
        int n3 = 1;
        for (int i = 0; i < d3; ++i) n3 *= 3;
        for (int mask3 = 0; mask3 < n3; ++mask3) {
          if (timed_out()) return;
          vector<int> c3(d3 + 1, 0);
          int x = mask3;
          for (int k = 1; k <= d3; ++k) {
            c3[k] = x % 3;
            x /= 3;
          }
          consider(best, d2, d3, c2, c3, 3 * (d2 + 1) * (d3 + 1) + 6);
        }
      }
    }
  }
}

static vector<int> alt_seed(int d) {
  vector<int> c(d + 1, 0);
  for (int k = 1; k <= d; ++k) c[k] = (k % 2) ? 1 : 2;
  return c;
}

static void search_ternary_runs(int dmax) {
  for (int d = 1; d <= dmax; ++d) {
    int n = 1;
    for (int i = 0; i < d; ++i) n *= 3;
    int best_first = 1;
    vector<int> bestc;
    for (int mask = 1; mask < n; ++mask) {
      if ((mask & 1023) == 0 && timed_out()) break;
      vector<int> c(d + 1, 0);
      int x = mask;
      for (int k = 1; k <= d; ++k) {
        c[k] = x % 3;
        x /= 3;
      }
      int z = first_zero_mod(c, 3, 2 * d + 4);
      if (z > best_first) {
        best_first = z;
        bestc = c;
      }
    }
    int W = best_first - 1;
    double lam = double(W + 1) / double(d + 1);
    printf("TERNARY_RUN d=%d W=%d first=%d two_d_plus_1=%d lam=%.6f\n", d, W,
           best_first, 2 * d + 1, lam);
    if (best_first > 2 * d + 1)
      printf("TERNARY_BEATS_2D1 d=%d first=%d\n", d, best_first);
    if (lam > 2.0 + 1e-12) printf("LAMBDA_GT_2 pure_ternary d=%d\n", d);
  }
}

static void search_alternating(CoverBest &best) {
  for (int b = 2; b <= 6; ++b) {
    int d = 1;
    for (int i = 0; i < b; ++i) d *= 3;
    auto c3 = alt_seed(d);
    vector<int> c2 = {0};
    int z = first_zero_mod(c3, 3, 2 * d + 6);
    consider(best, 0, d, c2, c3, 2 * d + 6);
    printf("ALT_SEED d3=%d first_zero=%d W=%d lam=%.6f target_2d1=%d\n", d, z,
           z - 1, double(z) / double(d + 1), 2 * d + 1);
    for (int d2 = 1; d2 <= 6; ++d2) {
      int n2 = 1 << d2;
      CoverBest local;
      for (int mask = 0; mask < n2; ++mask) {
        vector<int> h(d2 + 1, 0);
        for (int k = 1; k <= d2; ++k) h[k] = (mask >> (k - 1)) & 1;
        consider(local, d2, d, h, c3, 4 * (d2 + 1) * (d + 1));
        consider(best, d2, d, h, c3, 4 * (d2 + 1) * (d + 1));
      }
      printf("JOINT d2=%d d3=%d best_lam=%.6f W=%d first=%d\n", d2, d, local.lam,
             local.W, local.first);
    }
  }
}

// Local search around the alternating seed, seeking a later first zero.
static void mutate_ternary(int d, int trials) {
  auto base = alt_seed(d);
  int base_first = first_zero_mod(base, 3, 2 * d + 8);
  int best_first = base_first;
  vector<int> best = base;
  mt19937 rng(36);
  for (int t = 0; t < trials && !timed_out(); ++t) {
    vector<int> c = base;
    int flips = 1 + (rng() % 4);
    for (int f = 0; f < flips; ++f) {
      int k = 1 + rng() % d;
      c[k] = rng() % 3;
    }
    bool nz = false;
    for (int k = 1; k <= d; ++k) nz |= c[k] != 0;
    if (!nz) continue;
    int z = first_zero_mod(c, 3, 2 * d + 8);
    if (z > best_first) {
      best_first = z;
      best = c;
    }
  }
  printf("MUTATE d=%d base_first=%d best_first=%d two_d_plus_1=%d\n", d,
         base_first, best_first, 2 * d + 1);
  if (best_first > 2 * d + 1) printf("TERNARY_BEATS_2D1 mutate d=%d\n", d);
}

// Diagnostic only: longest nonzero run of a Z/6 binomial polynomial.
// This ratio is not the CRT lambda and is not a c>1/2 certificate.
static int binom_mod6(int n, int k) {
  // CRT from mod 2 and mod 3.
  int a2 = binom_mod_prime(n, k, 2);
  int a3 = binom_mod_prime(n, k, 3);
  for (int x = 0; x < 6; ++x)
    if (x % 2 == a2 && x % 3 == a3) return x;
  return 0;
}

static void search_z6_poly(int dmax) {
  for (int d = 1; d <= dmax; ++d) {
    int bestW = 0;
    vector<int> c(d + 1, 0);
    function<void(int)> rec = [&](int k) {
      if (timed_out()) return;
      if (k > d) {
        bool nz = false;
        for (int i = 1; i <= d; ++i) nz |= c[i] != 0;
        if (!nz) return;
        int W = 0;
        for (int s = 1; s <= 4 * d + 8; ++s) {
          int v = 0;
          for (int i = 1; i <= d; ++i) v += c[i] * binom_mod6(s, i);
          if (modp(v, 6) == 0) break;
          W = s;
        }
        if (W > bestW) bestW = W;
        return;
      }
      for (int a = 0; a < 6; ++a) {
        c[k] = a;
        rec(k + 1);
      }
    };
    rec(1);
    printf("Z6_DIAG d=%d W=%d first=%d raw_ratio=%.6f\n", d, bestW, bestW + 1,
           double(bestW + 1) / double(d + 1));
  }
}

int main(int argc, char **argv) {
  int time_ms = argc > 1 ? atoi(argv[1]) : 150000;
  g_deadline = chrono::steady_clock::now() + chrono::milliseconds(time_ms);

  // Sanity: Lucas vs small exact values.
  bool lucas_ok = binom_mod_prime(10, 3, 3) == 0 && binom_mod_prime(9, 3, 3) == 0 &&
                  binom_mod_prime(81, 27, 3) == 0 && binom_mod_prime(5, 2, 2) == 0 &&
                  binom_mod_prime(9, 2, 3) == 0 && binom_mod_prime(6, 2, 2) == 1;
  printf("LUCAS_SANITY %s\n", lucas_ok ? "OK" : "FAIL");

  CoverBest best;
  exhaustive_small(best, 7, 7);
  printf("EXHAUSTIVE_BEST lam=%.6f d2=%d d3=%d W=%d first=%d\n", best.lam, best.d2,
         best.d3, best.W, best.first);

  search_ternary_runs(10);
  search_alternating(best);
  mutate_ternary(27, 200000);
  mutate_ternary(81, 80000);
  mutate_ternary(9, 20000);
  search_z6_poly(5);

  printf("COVER_BEST_LAMBDA %.6f d2=%d d3=%d W=%d first=%d\n", best.lam, best.d2,
         best.d3, best.W, best.first);
  printf(best.lam > 2.0 + 1e-12 ? "COVER_LAMBDA_GT_2\n" : "COVER_LAMBDA_LE_2\n");
  printf("CERT d2=%d d3=%d first=%d c2=", best.d2, best.d3, best.first);
  for (int x : best.c2) printf("%d", x);
  printf(" c3=");
  for (int x : best.c3) printf("%d", x);
  printf("\n");
  return best.lam > 2.0 ? 2 : 0;
}
