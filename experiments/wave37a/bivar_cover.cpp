// Wave 37A: bivariate F2 x F3 covering pairs on a two-block count grid.
// Compile: g++ -O3 -march=native -fopenmp -std=c++17 bivar_cover.cpp -o bivar_cover
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <random>
#include <vector>

#ifdef _OPENMP
#include <omp.h>
#endif

using namespace std;

static const int MAXS = 360;
static const int MAXD = 12;

static int C2[MAXS + 1][MAXD + 1];
static int C3[MAXS + 1][MAXD + 1];

static chrono::steady_clock::time_point g_deadline;
static bool timed_out() { return chrono::steady_clock::now() >= g_deadline; }

static void init_binom() {
  for (int s = 0; s <= MAXS; ++s) {
    C2[s][0] = 1;
    C3[s][0] = 1;
    for (int k = 1; k <= MAXD; ++k) {
      if (k > s) {
        C2[s][k] = 0;
        C3[s][k] = 0;
      } else {
        // Pascal, then reduce.
        int v2 = (C2[s - 1][k - 1] + C2[s - 1][k]) % 2;
        int v3 = (C3[s - 1][k - 1] + C3[s - 1][k]) % 3;
        C2[s][k] = v2;
        C3[s][k] = v3;
      }
    }
  }
}

struct Poly {
  int d = 0;          // total binomial degree
  int p = 2;          // modulus
  vector<int> c;      // c[k*(MAXD+1)+l] for k+l <= d
  int at(int k, int l) const { return c[k * (MAXD + 1) + l]; }
  int &at(int k, int l) { return c[k * (MAXD + 1) + l]; }
};

static Poly zero_poly(int d, int p) {
  Poly f;
  f.d = d;
  f.p = p;
  f.c.assign((MAXD + 1) * (MAXD + 1), 0);
  return f;
}

static int eval(const Poly &f, int s1, int s2) {
  int acc = 0;
  const int *Cs1 = (f.p == 2) ? C2[s1] : C3[s1];
  const int *Cs2 = (f.p == 2) ? C2[s2] : C3[s2];
  for (int k = 0; k <= f.d; ++k) {
    int a = Cs1[k];
    if (!a) continue;
    for (int l = 0; l <= f.d - k; ++l) {
      int b = Cs2[l];
      if (!b) continue;
      acc += f.at(k, l) * a * b;
    }
  }
  return acc % f.p;
}

static bool origin_zero(const Poly &g2, const Poly &g3) {
  return eval(g2, 0, 0) == 0 && eval(g3, 0, 0) == 0;
}

// Largest W such that every (s1,s2) in [0,W]^2 except the origin is covered.
static int max_square(const Poly &g2, const Poly &g3, int cap) {
  if (!origin_zero(g2, g3)) return -1;
  int W = 0;
  while (W < cap) {
    int nW = W + 1;
    for (int s1 = 0; s1 <= nW; ++s1) {
      if (eval(g2, s1, nW) == 0 && eval(g3, s1, nW) == 0) return W;
    }
    for (int s2 = 0; s2 < nW; ++s2) {
      if (eval(g2, nW, s2) == 0 && eval(g3, nW, s2) == 0) return W;
    }
    W = nW;
  }
  return W;
}

// Best rectangle product (W1+1)*(W2+1) with both sides at least 1, capped.
static long long max_rect_product(const Poly &g2, const Poly &g3, int cap,
                                  int &outW1, int &outW2) {
  outW1 = outW2 = 0;
  if (!origin_zero(g2, g3)) return 0;
  long long best = 1;
  // Precompute the cover grid.
  vector<char> cov((cap + 1) * (cap + 1), 0);
  for (int s1 = 0; s1 <= cap; ++s1)
    for (int s2 = 0; s2 <= cap; ++s2)
      cov[s1 * (cap + 1) + s2] =
          (eval(g2, s1, s2) != 0 || eval(g3, s1, s2) != 0) ? 1 : 0;
  cov[0] = 1; // origin is allowed to be zero; rectangle tests skip it
  for (int W1 = 0; W1 <= cap; ++W1) {
    for (int W2 = 0; W2 <= cap; ++W2) {
      bool ok = true;
      for (int s1 = 0; s1 <= W1 && ok; ++s1) {
        for (int s2 = 0; s2 <= W2; ++s2) {
          if (s1 == 0 && s2 == 0) continue;
          if (!cov[s1 * (cap + 1) + s2]) {
            ok = false;
            break;
          }
        }
      }
      if (ok) {
        long long prod = 1LL * (W1 + 1) * (W2 + 1);
        if (prod > best) {
          best = prod;
          outW1 = W1;
          outW2 = W2;
        }
      }
    }
  }
  return best;
}

static int ncoeff(int d) { return (d + 1) * (d + 2) / 2; }

static void random_poly(Poly &f, mt19937 &rng) {
  for (int k = 0; k <= f.d; ++k)
    for (int l = 0; l <= f.d - k; ++l)
      f.at(k, l) = (f.p == 2) ? (int)(rng() & 1) : (int)(rng() % 3);
  f.at(0, 0) = 0;
}

static void set_univariate_s1(Poly &f, const vector<int> &h) {
  for (int k = 0; k <= f.d; ++k)
    for (int l = 0; l <= f.d - k; ++l) f.at(k, l) = 0;
  for (int k = 0; k <= f.d && k < (int)h.size(); ++k) f.at(k, 0) = h[k] % f.p;
  f.at(0, 0) = 0;
}

static void set_sum_args(Poly &f, const vector<int> &h) {
  // f(s1,s2) = h(s1+s2) expanded in the bivariate binomial basis is NOT
  // coefficient-wise h. Build by interpolation on the fly via evaluation
  // matching is unnecessary: store h and special-case. Here we fill by
  // solving? Simpler: leave coefficients and evaluate specially.
  // We instead write f via finite differences on the diagonal grid.
  // Practical approach: coefficient of C(s1,k)C(s2,l) for h(s1+s2) equals
  // c_{k+l} because C(s1+s2, r) = sum_{k} C(s1,k)C(s2,r-k).
  for (int k = 0; k <= f.d; ++k)
    for (int l = 0; l <= f.d - k; ++l) f.at(k, l) = 0;
  for (int r = 0; r <= f.d && r < (int)h.size(); ++r) {
    for (int k = 0; k <= r; ++k) f.at(k, r - k) = h[r] % f.p;
  }
  f.at(0, 0) = 0;
}

struct Best {
  int W = -1;
  int d2 = 0, d3 = 0;
  long long rect = 0;
  int rW1 = 0, rW2 = 0;
  Poly g2, g3;
  const char *how = "";
};

static void consider(Best &best, const Poly &g2, const Poly &g3, int cap,
                     const char *how) {
  int W = max_square(g2, g3, cap);
  if (W < best.W) return;
  int W1 = 0, W2 = 0;
  long long rect = 0;
  if (W > best.W || best.rect == 0)
    rect = max_rect_product(g2, g3, min(cap, 36), W1, W2);
  bool better = false;
  if (W > best.W) better = true;
  else if (W == best.W && rect > best.rect) better = true;
  if (better) {
    best.W = W;
    best.d2 = g2.d;
    best.d3 = g3.d;
    if (rect > 0) {
      best.rect = rect;
      best.rW1 = W1;
      best.rW2 = W2;
    }
    best.g2 = g2;
    best.g3 = g3;
    best.how = how;
    double lam = (W >= 0) ? double(W + 1) * double(W + 1) /
                                double((g2.d + 1) * (g3.d + 1))
                          : 0.0;
    printf("NEW square W=%d d2=%d d3=%d naive_lam=%.6f rect=(%d,%d) prod=%lld how=%s\n",
           W, g2.d, g3.d, lam, best.rW1, best.rW2, best.rect, how);
    fflush(stdout);
  }
}

// Univariate helpers reused as building blocks.
static int uni_eval(const vector<int> &h, int s, int p) {
  int acc = 0;
  const int *C = (p == 2) ? C2[s] : C3[s];
  for (int k = 0; k < (int)h.size(); ++k) acc += h[k] * C[k];
  return acc % p;
}

static int uni_first_common(const vector<int> &h2, const vector<int> &h3, int cap) {
  if ((h2.empty() ? 0 : h2[0] % 2) || (h3.empty() ? 0 : h3[0] % 3)) return -1;
  for (int s = 1; s <= cap; ++s) {
    int a = h2.empty() ? 0 : uni_eval(h2, s, 2);
    int b = h3.empty() ? 0 : uni_eval(h3, s, 3);
    if (a == 0 && b == 0) return s;
  }
  return cap + 1;
}

static vector<int> alt_seed(int d) {
  vector<int> c(d + 1, 0);
  for (int k = 1; k <= d; ++k) c[k] = (k % 2) ? 1 : 2;
  return c;
}

int main(int argc, char **argv) {
  int budget_ms = 150000;
  if (argc > 1) budget_ms = atoi(argv[1]);
  if (budget_ms > 170000) budget_ms = 170000;
  g_deadline = chrono::steady_clock::now() + chrono::milliseconds(budget_ms);
  init_binom();

  printf("BIVAR_COVER start budget_ms=%d\n", budget_ms);

  // Univariate baseline: best (W+1)/((d2+1)(d3+1)) for small degrees and seeds.
  double uni_best = 0;
  int uni_W = 0, uni_d2 = 0, uni_d3 = 0;
  for (int d2 = 0; d2 <= 6; ++d2) {
    for (int d3 = 0; d3 <= 6; ++d3) {
      // exhaustive only tiny; otherwise skip
      if (d2 > 4 || d3 > 4) continue;
      int bestW = 0;
      vector<int> h2(d2 + 1, 0), h3(d3 + 1, 0);
      // iterate coefficients
      long long lim2 = 1;
      for (int i = 0; i < d2; ++i) lim2 *= 2;
      long long lim3 = 1;
      for (int i = 0; i < d3; ++i) lim3 *= 3;
      if (lim2 * lim3 > 2000000) continue;
      for (long long a = 0; a < lim2; ++a) {
        long long x = a;
        for (int i = 1; i <= d2; ++i) {
          h2[i] = x & 1;
          x >>= 1;
        }
        for (long long b = 0; b < lim3; ++b) {
          long long y = b;
          for (int i = 1; i <= d3; ++i) {
            h3[i] = y % 3;
            y /= 3;
          }
          int z = uni_first_common(h2, h3, 200);
          if (z > 0) bestW = max(bestW, z - 1);
        }
      }
      double lam = double(bestW + 1) / double((d2 + 1) * (d3 + 1));
      if (lam > uni_best) {
        uni_best = lam;
        uni_W = bestW;
        uni_d2 = d2;
        uni_d3 = d3;
      }
      printf("UNI_EXH d2=%d d3=%d W=%d lam=%.6f\n", d2, d3, bestW, lam);
    }
  }
  for (int b = 2; b <= 5; ++b) {
    int d = 1;
    for (int i = 0; i < b; ++i) d *= 3;
    if (d > MAXD) break;
    vector<int> h2(1, 0), h3 = alt_seed(d);
    int z = uni_first_common(h2, h3, 2 * d + 5);
    double lam = double(z) / double(d + 1);
    printf("UNI_ALT d3=%d first=%d W=%d lam=%.6f\n", d, z, z - 1, lam);
    if (lam > uni_best) {
      uni_best = lam;
      uni_W = z - 1;
      uni_d2 = 0;
      uni_d3 = d;
    }
  }
  printf("UNI_BEST W=%d d2=%d d3=%d lam=%.6f\n", uni_W, uni_d2, uni_d3, uni_best);

  Best best;
  best.g2 = zero_poly(0, 2);
  best.g3 = zero_poly(0, 3);
  mt19937 rng(37);

  // Structured lifts of univariate seeds and small exhaustive pairs.
  for (int d = 1; d <= 8 && !timed_out(); ++d) {
    // alternating ternary seed as a function of s1+s2, binary zero
    if (d <= MAXD) {
      Poly g2 = zero_poly(d, 2);
      Poly g3 = zero_poly(d, 3);
      vector<int> h3 = alt_seed(min(d, 9));
      // if d < seed degree, truncate
      if ((int)h3.size() > d + 1) h3.resize(d + 1);
      set_sum_args(g3, h3);
      consider(best, g2, g3, MAXS, "alt_sum");
      set_univariate_s1(g3, h3);
      consider(best, g2, g3, MAXS, "alt_s1");
    }
  }

  // Exhaustive bivariate total degree <= 2 (coeff counts 6 and 6: 2^5 * 3^5 = 7776).
  for (int d2 = 0; d2 <= 2 && !timed_out(); ++d2) {
    for (int d3 = 0; d3 <= 2 && !timed_out(); ++d3) {
      int n2 = ncoeff(d2) - 1; // free coeffs, constant fixed 0
      int n3 = ncoeff(d3) - 1;
      long long lim2 = 1LL << n2;
      long long lim3 = 1;
      for (int i = 0; i < n3; ++i) lim3 *= 3;
      if (lim2 * lim3 > 4000000) continue;
      Poly g2 = zero_poly(d2, 2), g3 = zero_poly(d3, 3);
      vector<pair<int, int>> pos2, pos3;
      for (int k = 0; k <= d2; ++k)
        for (int l = 0; l <= d2 - k; ++l)
          if (k + l) pos2.push_back({k, l});
      for (int k = 0; k <= d3; ++k)
        for (int l = 0; l <= d3 - k; ++l)
          if (k + l) pos3.push_back({k, l});
      for (long long a = 0; a < lim2 && !timed_out(); ++a) {
        long long x = a;
        for (auto [k, l] : pos2) {
          g2.at(k, l) = x & 1;
          x >>= 1;
        }
        for (long long b = 0; b < lim3; ++b) {
          long long y = b;
          for (auto [k, l] : pos3) {
            g3.at(k, l) = y % 3;
            y /= 3;
          }
          consider(best, g2, g3, 80, "exh_d2");
        }
      }
      printf("EXH_DONE d2=%d d3=%d bestW=%d\n", d2, d3, best.W);
      fflush(stdout);
    }
  }

  // Random search + hill climb for degrees up to 8.
  for (int d2 = 0; d2 <= 8 && !timed_out(); ++d2) {
    for (int d3 = 0; d3 <= 8 && !timed_out(); ++d3) {
      if (d2 + d3 < 3) continue;
      Poly g2 = zero_poly(d2, 2), g3 = zero_poly(d3, 3);
      int trials = 0;
      while (!timed_out() && trials < 400) {
        ++trials;
        random_poly(g2, rng);
        random_poly(g3, rng);
        consider(best, g2, g3, MAXS, "rand");
        // hill climb
        int cur = max_square(g2, g3, MAXS);
        for (int step = 0; step < 40 && !timed_out(); ++step) {
          Poly a = g2, b = g3;
          if (rng() & 1) {
            int k = rng() % (d2 + 1);
            int l = rng() % (d2 - k + 1);
            if (k + l == 0) continue;
            a.at(k, l) ^= 1;
          } else {
            int k = rng() % (d3 + 1);
            int l = rng() % (d3 - k + 1);
            if (k + l == 0) continue;
            b.at(k, l) = (b.at(k, l) + 1 + (rng() % 2)) % 3;
          }
          int nxt = max_square(a, b, MAXS);
          if (nxt >= cur) {
            cur = nxt;
            g2 = a;
            g3 = b;
            consider(best, g2, g3, MAXS, "climb");
          }
        }
      }
      printf("RAND_DONE d2=%d d3=%d bestW=%d\n", d2, d3, best.W);
      fflush(stdout);
    }
  }

  // Targeted: try to cover a square whose side matches a univariate cover.
  // Use the degree-9 alternating seed on each axis via h(s1)+h(s2) and h(s1+s2).
  if (!timed_out()) {
    for (int d : {3, 4, 5, 6, 8, 9}) {
      if (d > MAXD) continue;
      vector<int> h3 = alt_seed(d);
      Poly g2 = zero_poly(d, 2);
      Poly g3 = zero_poly(d, 3);
      set_sum_args(g3, h3);
      consider(best, g2, g3, MAXS, "seed_sum");
      // g3(s1,s2) = h(s1) + h(s2)
      for (int k = 0; k <= d; ++k)
        for (int l = 0; l <= d - k; ++l) g3.at(k, l) = 0;
      for (int k = 1; k <= d; ++k) {
        g3.at(k, 0) = h3[k];
        if (k <= d) g3.at(0, k) = h3[k];
      }
      consider(best, g2, g3, MAXS, "seed_axes");
      // binary parity on both coordinates, ternary seed on the sum
      g2 = zero_poly(d, 2);
      g2.at(1, 0) = 1;
      if (d >= 1) g2.at(0, 1) = 1;
      set_sum_args(g3, h3);
      consider(best, g2, g3, MAXS, "parity_plus_seed");
    }
  }

  double naive = 0;
  if (best.W >= 0)
    naive = double(best.W + 1) * double(best.W + 1) /
            double((best.d2 + 1) * (best.d3 + 1));
  double naive_rect = 0;
  if (best.rect > 0)
    naive_rect = double(best.rect) / double((best.d2 + 1) * (best.d3 + 1));

  printf("BEST_SQUARE W=%d d2=%d d3=%d naive_lam=%.6f how=%s\n", best.W, best.d2,
         best.d3, naive, best.how);
  printf("BEST_RECT W1=%d W2=%d prod=%lld naive_lam=%.6f\n", best.rW1, best.rW2,
         best.rect, naive_rect);
  printf("UNI_BEST_LAM %.6f\n", uni_best);
  printf("NAIVE_LAMBDA_GT_2 %s\n", (naive > 2.0 || naive_rect > 2.0) ? "YES" : "NO");

  // Dump best polynomials for the independent verifier.
  FILE *out = fopen("experiments/wave37a/best_cover.txt", "w");
  if (out) {
    fprintf(out, "d2 %d\nd3 %d\nW %d\n", best.d2, best.d3, best.W);
    fprintf(out, "g2");
    for (int k = 0; k <= best.d2; ++k)
      for (int l = 0; l <= best.d2 - k; ++l)
        fprintf(out, " %d", best.g2.at(k, l));
    fprintf(out, "\ng3");
    for (int k = 0; k <= best.d3; ++k)
      for (int l = 0; l <= best.d3 - k; ++l)
        fprintf(out, " %d", best.g3.at(k, l));
    fprintf(out, "\n");
    fclose(out);
  }
  printf("BIVAR_COVER done\n");
  return 0;
}
