// Exact / structured search of 1-block and 2-block weak-OR polynomials.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;

static int binom_mod(int n, int k, int p) {
  if (k < 0 || k > n) return 0;
  int r = 1;
  for (int i = 1; i <= k; ++i) {
    r = r * (n - k + i) / i; // exact for n small
  }
  return r % p;
}

struct Basis2 {
  vector<pair<int, int>> e;
};
static Basis2 make_basis(int d) {
  Basis2 b;
  for (int i = 0; i <= d; ++i)
    for (int j = 0; j <= d - i; ++j)
      if (i + j >= 1) b.e.push_back({i, j});
  return b;
}

static int eval(const vector<int> &c, const Basis2 &b, int w1, int w2, int p) {
  int s = 0;
  for (size_t t = 0; t < b.e.size(); ++t) {
    if (!c[t]) continue;
    int term = c[t];
    term = term * binom_mod(w1, b.e[t].first, p) % p;
    term = term * binom_mod(w2, b.e[t].second, p) % p;
    s += term;
  }
  return s % p;
}

static bool weakor(const vector<int> &q, const vector<int> &f, const Basis2 &b,
                   int s1, int s2) {
  for (int w1 = 0; w1 <= s1; ++w1)
    for (int w2 = 0; w2 <= s2; ++w2) {
      int qv = eval(q, b, w1, w2, 2);
      int fv = eval(f, b, w1, w2, 3);
      if (w1 == 0 && w2 == 0) {
        if (qv || fv) return false;
      } else if (qv == 0 && fv == 0) {
        return false;
      }
    }
  return true;
}

static int max_equal_s(const vector<int> &q, const vector<int> &f, const Basis2 &b,
                       int cap) {
  int best = 0;
  int fail_run = 0;
  for (int s = 1; s <= cap; ++s) {
    if (weakor(q, f, b, s, s)) {
      best = s;
      fail_run = 0;
    } else if (best > 0) {
      if (++fail_run >= 3) break;
    }
  }
  return best;
}

int main() {
  for (int d = 1; d <= 5; ++d) {
    Basis2 b = make_basis(d);
    int n = (int)b.e.size();
    int bestN = 0, bestS1 = 0, bestS2 = 0;
    vector<int> bestQ, bestF;
    // Enumerate all F2 polynomials when feasible; sample F3 otherwise.
    int qlim = 1 << n;
    bool exactQ = n <= 14;
    int qcount = exactQ ? qlim : 4000;
    // Precompute nothing; n<=14 => 16384 F2 polys. For each, scan F3 randomly
    // and also a structured subset.
    uint64_t rng = 1234567 + d;
    auto next = [&]() {
      rng = rng * 6364136223846793005ULL + 1;
      return rng;
    };
    int ftrials = (n <= 9) ? 0 : 80; // 0 means exact F3 if 3^n small
    long long fexact = 1;
    for (int i = 0; i < n; ++i) {
      if (fexact > 20000) {
        fexact = -1;
        break;
      }
      fexact *= 3;
    }
    for (int qi = 1; qi < qcount; ++qi) {
      vector<int> q(n);
      int mask = exactQ ? qi : (int)(next() & ((1 << n) - 1));
      if (!exactQ && mask == 0) continue;
      for (int i = 0; i < n; ++i) q[i] = (mask >> i) & 1;
      if (fexact > 0) {
        for (int fi = 1; fi < fexact; ++fi) {
          vector<int> f(n);
          int x = fi;
          for (int i = 0; i < n; ++i) {
            f[i] = x % 3;
            x /= 3;
          }
          int s = max_equal_s(q, f, b, 3 * d * d + 6);
          if (2 * s > bestN) {
            bestN = 2 * s;
            bestS1 = bestS2 = s;
            bestQ = q;
            bestF = f;
          }
        }
      } else {
        for (int t = 0; t < ftrials; ++t) {
          vector<int> f(n);
          for (int i = 0; i < n; ++i) f[i] = next() % 3;
          int s = max_equal_s(q, f, b, 3 * d * d + 6);
          if (2 * s > bestN) {
            bestN = 2 * s;
            bestS1 = bestS2 = s;
            bestQ = q;
            bestF = f;
          }
        }
      }
    }
    // Unbalanced refinement around the best pair.
    if (!bestQ.empty()) {
      int cap = 4 * d * d + 10;
      for (int s1 = 1; s1 <= cap; ++s1)
        for (int s2 = 1; s2 <= cap; ++s2)
          if (weakor(bestQ, bestF, b, s1, s2) && s1 + s2 > bestN) {
            bestN = s1 + s2;
            bestS1 = s1;
            bestS2 = s2;
          }
    }
    cout << "BLOCK d=" << d << " basis=" << n << " N=" << bestN
         << " sizes=" << bestS1 << "," << bestS2
         << " rho=" << (d ? (double)bestN / (d * d) : 0) << "\n";
    if (!bestQ.empty()) {
      cout << "  Q";
      for (int x : bestQ) cout << " " << x;
      cout << "\n  F";
      for (int x : bestF) cout << " " << x;
      cout << "\n  basis";
      for (auto [i, j] : b.e) cout << " (" << i << "," << j << ")";
      cout << "\n";
    }
  }
}
