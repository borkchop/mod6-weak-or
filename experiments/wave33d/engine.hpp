// Multilinear polynomials on the Boolean cube, weak-OR checks, degrees.
#pragma once
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <numeric>
#include <stdexcept>
#include <utility>
#include <vector>

inline int popcnt(uint32_t x) { return __builtin_popcount(x); }

inline int modp(int a, int p) {
  int r = a % p;
  return r < 0 ? r + p : r;
}

// Möbius / ANF coefficients of a function on {0,1}^N given by values[mask].
inline void mobius(std::vector<int>& a, int N, int p) {
  const uint32_t n = 1u << N;
  for (int i = 0; i < N; ++i) {
    const uint32_t bit = 1u << i;
    for (uint32_t m = 0; m < n; ++m) {
      if (m & bit) a[m] = modp(a[m] - a[m ^ bit], p);
    }
  }
}

inline int degree_of(std::vector<int> a, int N, int p) {
  mobius(a, N, p);
  int d = 0;
  for (uint32_t m = 0; m < (1u << N); ++m) {
    if (a[m] % p) d = std::max(d, popcnt(m));
  }
  return d;
}

inline int eval_anf(const std::vector<int>& coeff, uint32_t x, int p) {
  int s = 0;
  for (uint32_t m = 0; m < coeff.size(); ++m) {
    if (coeff[m] && (x & m) == m) s += coeff[m];
  }
  return modp(s, p);
}

struct PairTables {
  int N = 0;
  std::vector<int> q;  // values in {0,1}
  std::vector<int> F;  // values in {0,1,2}
};

inline bool weak_or(const PairTables& t, uint32_t* witness = nullptr) {
  const uint32_t n = 1u << t.N;
  if (t.q[0] % 2 || t.F[0] % 3) return false;
  for (uint32_t x = 1; x < n; ++x) {
    if ((t.q[x] % 2) == 0 && (t.F[x] % 3) == 0) {
      if (witness) *witness = x;
      return false;
    }
  }
  return true;
}

inline int binom_mod(int n, int k, int p) {
  if (k < 0 || k > n) return 0;
  // Lucas for p = 2 or 3, n small enough for direct; use Pascal mod p.
  std::vector<int> row(k + 1, 0);
  row[0] = 1;
  for (int i = 1; i <= n; ++i) {
    for (int j = std::min(i, k); j >= 1; --j) row[j] = modp(row[j] + row[j - 1], p);
  }
  return row[k];
}

// Symmetric elementary evaluation e_r(weight) mod p = C(w,r) mod p.
inline int elem_sym(int w, int r, int p) { return binom_mod(w, r, p); }

inline PairTables bbr_symmetric(int N, int a_pow, int b_pow) {
  // q = 0 iff 2^{a_pow} | wt; F = 0 iff 3^{b_pow} | wt. Values 0/1.
  PairTables t;
  t.N = N;
  t.q.assign(1u << N, 0);
  t.F.assign(1u << N, 0);
  const int A = 1 << a_pow;
  int B = 1;
  for (int i = 0; i < b_pow; ++i) B *= 3;
  for (uint32_t x = 0; x < (1u << N); ++x) {
    int w = popcnt(x);
    t.q[x] = (w % A == 0) ? 0 : 1;
    t.F[x] = (w % B == 0) ? 0 : 1;
  }
  return t;
}

inline PairTables deg3_n27() {
  // q = e1+e2+e3 over F2, F = 2 e2 + e3 over F3, N = 27.
  PairTables t;
  t.N = 27;
  t.q.assign(1u << 27, 0);
  t.F.assign(1u << 27, 0);
  for (uint32_t x = 0; x < (1u << 27); ++x) {
    int w = popcnt(x);
    int q = modp(elem_sym(w, 1, 2) + elem_sym(w, 2, 2) + elem_sym(w, 3, 2), 2);
    int F = modp(2 * elem_sym(w, 2, 3) + elem_sym(w, 3, 3), 3);
    t.q[x] = q;
    t.F[x] = F;
  }
  return t;
}

inline PairTables matching_d2(int pairs) {
  // N = 2*pairs. q = sum_i x_{2i} x_{2i+1} over F2? The Lean matching uses
  // a different encoding. Use the TB pairing of Wave 26A:
  // P = sum x_i + 5 sum x_i x_{N-1-i} over Z/6, N even.
  // CRT: mod 2, 5 ≡ 1, so q = sum x_i + sum x_i x_{N-1-i}.
  // mod 3, 5 ≡ 2, so F = sum x_i + 2 sum x_i x_{N-1-i}.
  PairTables t;
  t.N = 2 * pairs;
  t.q.assign(1u << t.N, 0);
  t.F.assign(1u << t.N, 0);
  for (uint32_t x = 0; x < (1u << t.N); ++x) {
    int s = 0, pr = 0;
    for (int i = 0; i < pairs; ++i) {
      int a = (x >> i) & 1;
      int b = (x >> (t.N - 1 - i)) & 1;
      s += a + b;
      pr += a * b;
    }
    t.q[x] = modp(s + pr, 2);
    t.F[x] = modp(s + 2 * pr, 3);
  }
  return t;
}

inline PairTables e1e4_n14() {
  PairTables t;
  t.N = 14;
  t.q.assign(1u << 14, 0);
  t.F.assign(1u << 14, 0);
  for (uint32_t x = 0; x < (1u << 14); ++x) {
    int w = popcnt(x);
    t.q[x] = modp(elem_sym(w, 1, 2) + elem_sym(w, 4, 2), 2);
    t.F[x] = modp(w, 3);  // e1
  }
  return t;
}

inline std::vector<int> square_F(const std::vector<int>& F) {
  std::vector<int> s(F.size());
  for (size_t i = 0; i < F.size(); ++i) s[i] = modp(F[i] * F[i], 3);
  return s;
}

// Interpret {0,1,2} values as integers 0/1 for a Boolean flag: F^2.
inline std::vector<int> as_f2(const std::vector<int>& v, int p) {
  std::vector<int> o(v.size());
  for (size_t i = 0; i < v.size(); ++i) o[i] = modp(v[i], 2);
  return o;
}
