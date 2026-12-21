// Correct conversion metric: multi-output (q, F^2) opposite-field degrees.
#include "engine.hpp"

#include <chrono>
#include <cstdio>
#include <random>
#include <vector>

static int g_min_multi = 1000;
static int g_found = 0;
static int g_super = 0;

static int multi_degree(const PairTables& t, int* out_dF2F2, int* out_dqF3, int* out_deg) {
  int dq = degree_of(t.q, t.N, 2);
  int dF = degree_of(t.F, t.N, 3);
  auto F2s = square_F(t.F);
  int dF2F2 = degree_of(F2s, t.N, 2);
  int dqF3 = degree_of(t.q, t.N, 3);
  int dF2F3 = degree_of(F2s, t.N, 3);
  // If F is already {0,1}-valued, F itself may be read over F2.
  bool F01 = true;
  for (int v : t.F)
    if (modp(v, 3) == 2) F01 = false;
  int dF_F2 = F01 ? degree_of(t.F, t.N, 2) : 99;
  int deg = std::max(dq, dF);
  int D = std::max({deg, dF2F2, dqF3, dF2F3});
  if (F01) D = std::min(D, std::max({deg, dF_F2, dqF3}));
  if (out_dF2F2) *out_dF2F2 = dF2F2;
  if (out_dqF3) *out_dqF3 = dqF3;
  if (out_deg) *out_deg = deg;
  return D;
}

static void consider(const PairTables& t, const char* tag) {
  if (!weak_or(t)) return;
  ++g_found;
  int dF2F2, dqF3, deg;
  int D = multi_degree(t, &dF2F2, &dqF3, &deg);
  if (D < g_min_multi) g_min_multi = D;
  bool super = t.N > D * D;
  if (super) {
    ++g_super;
    std::printf("SUPER %s N=%d deg=%d Dmulti=%d degF2(F^2)=%d degF3(q)=%d\n", tag, t.N, deg, D,
                dF2F2, dqF3);
  }
}

static void named() {
  consider(bbr_symmetric(5, 1, 1), "BBR5");
  consider(bbr_symmetric(2, 1, 1), "BBR2");
  consider(matching_d2(5), "match10");
  consider(e1e4_n14(), "e1e4");
  consider(deg3_n27(), "n27");  // degree_of on 2^27 is heavy but once
  // Wait deg3_n27 N=27 degree_of is OK in C++.
}

static void exhaustive_N5() {
  const int N = 5;
  std::vector<uint32_t> mons;
  for (uint32_t m = 1; m < (1u << N); ++m)
    if (popcnt(m) <= 2) mons.push_back(m);
  const int nmon = (int)mons.size();
  std::mt19937 rng(7);
  int local_min = 99, local_found = 0, local_super = 0;
  int hist[16] = {0};
  for (uint32_t qm = 1; qm < (1u << nmon); ++qm) {
    std::vector<int> qc(1u << N, 0);
    for (int i = 0; i < nmon; ++i)
      if (qm & (1u << i)) qc[mons[i]] = 1;
    PairTables t;
    t.N = N;
    t.q.assign(1u << N, 0);
    t.F.assign(1u << N, 0);
    for (uint32_t x = 0; x < (1u << N); ++x) t.q[x] = eval_anf(qc, x, 2);
    for (int s = 0; s < 80; ++s) {
      std::vector<int> Fc(1u << N, 0);
      for (int i = 0; i < nmon; ++i) Fc[mons[i]] = (int)(rng() % 3);
      for (uint32_t x = 0; x < (1u << N); ++x) t.F[x] = eval_anf(Fc, x, 3);
      if (!weak_or(t)) continue;
      ++local_found;
      int dF2F2, dqF3, deg;
      int D = multi_degree(t, &dF2F2, &dqF3, &deg);
      if (D < local_min) local_min = D;
      if (D < 16) hist[D]++;
      if (N > D * D) {
        ++local_super;
        std::printf("SUPER exhaustive N=5 D=%d deg=%d\n", D, deg);
      }
    }
  }
  std::printf("exhaustive N=5 found=%d min_Dmulti=%d super=%d hist:", local_found, local_min,
              local_super);
  for (int i = 0; i <= N; ++i) std::printf(" %d:%d", i, hist[i]);
  std::printf("\n");
  g_found += local_found;
  g_super += local_super;
  if (local_min < g_min_multi) g_min_multi = local_min;
}

// Given q, try to interpolate F=1 on Z(q)\{0} with degree <= d.
static bool interpolate_F(const std::vector<int>& q, int N, int d, std::vector<int>& F) {
  std::vector<uint32_t> Z;
  Z.push_back(0);
  for (uint32_t x = 1; x < (1u << N); ++x)
    if (q[x] % 2 == 0) Z.push_back(x);
  std::vector<uint32_t> mons;
  mons.push_back(0);
  for (uint32_t m = 1; m < (1u << N); ++m)
    if (popcnt(m) <= d) mons.push_back(m);
  const int R = (int)Z.size(), C = (int)mons.size();
  // Solve M c = t over F3, t(0)=0, t=1 elsewhere on Z. Constant term allowed in
  // interpolation then we require F(0)=0; include constant monomial.
  std::vector<std::vector<int>> A(R, std::vector<int>(C + 1, 0));
  for (int r = 0; r < R; ++r) {
    for (int c = 0; c < C; ++c) A[r][c] = ((Z[r] & mons[c]) == mons[c]) ? 1 : 0;
    A[r][C] = (Z[r] == 0) ? 0 : 1;
  }
  // Gaussian elimination mod 3
  int row = 0;
  std::vector<int> where(C, -1);
  for (int col = 0; col < C && row < R; ++col) {
    int sel = -1;
    for (int i = row; i < R; ++i)
      if (A[i][col] % 3) {
        sel = i;
        break;
      }
    if (sel < 0) continue;
    std::swap(A[sel], A[row]);
    int inv = A[row][col] % 3;  // 1 or 2; inv of 2 is 2
    if (inv == 2) {
      for (int j = col; j <= C; ++j) A[row][j] = modp(A[row][j] * 2, 3);
    }
    for (int i = 0; i < R; ++i) {
      if (i == row || !(A[i][col] % 3)) continue;
      int f = A[i][col];
      for (int j = col; j <= C; ++j) A[i][j] = modp(A[i][j] - f * A[row][j], 3);
    }
    where[col] = row;
    ++row;
  }
  for (int i = 0; i < R; ++i) {
    bool empty = true;
    for (int j = 0; j < C; ++j)
      if (A[i][j] % 3) empty = false;
    if (empty && (A[i][C] % 3)) return false;
  }
  std::vector<int> coeff(1u << N, 0);
  for (int c = 0; c < C; ++c)
    if (where[c] >= 0) coeff[mons[c]] = A[where[c]][C] % 3;
  F.assign(1u << N, 0);
  for (uint32_t x = 0; x < (1u << N); ++x) F[x] = eval_anf(coeff, x, 3);
  if (F[0] % 3) return false;
  for (uint32_t x : Z)
    if (x && F[x] % 3 == 0) return false;
  return true;
}

static void interpolation_scan() {
  std::printf("== interpolation scan ==\n");
  int hits = 0, super = 0, minD = 99;
  for (int N = 6; N <= 12; ++N) {
    for (int d = 2; d <= 4; ++d) {
      // symmetric q = e1+...+ed
      {
        PairTables t;
        t.N = N;
        t.q.assign(1u << N, 0);
        t.F.assign(1u << N, 0);
        for (uint32_t x = 0; x < (1u << N); ++x) {
          int w = popcnt(x), q = 0;
          for (int r = 1; r <= d; ++r) q += elem_sym(w, r, 2);
          t.q[x] = modp(q, 2);
        }
        if (interpolate_F(t.q, N, d, t.F) && weak_or(t)) {
          ++hits;
          int D = multi_degree(t, nullptr, nullptr, nullptr);
          if (D < minD) minD = D;
          std::printf("  interp sym N=%d d=%d Dmulti=%d N>d^2=%s N>D^2=%s\n", N, d, D,
                      N > d * d ? "YES" : "no", N > D * D ? "YES" : "no");
          if (N > D * D) ++super;
        }
      }
      // random quadratics / cubics
      std::mt19937 rng(50 + 10 * N + d);
      int trials = (N <= 10) ? 80 : 30;
      for (int trial = 0; trial < trials; ++trial) {
        std::vector<int> qc(1u << N, 0);
        int qdeg = std::min(d, 3);
        for (uint32_t m = 1; m < (1u << N); ++m)
          if (popcnt(m) <= qdeg) qc[m] = rng() & 1;
        PairTables t;
        t.N = N;
        t.q.assign(1u << N, 0);
        for (uint32_t x = 0; x < (1u << N); ++x) t.q[x] = eval_anf(qc, x, 2);
        if (!interpolate_F(t.q, N, d, t.F)) continue;
        if (!weak_or(t)) continue;
        ++hits;
        int dF2F2, dqF3, deg;
        int D = multi_degree(t, &dF2F2, &dqF3, &deg);
        if (D < minD) minD = D;
        if (N > D * D) {
          ++super;
          std::printf("  SUPER interp N=%d d=%d D=%d deg=%d F2(F2)=%d F3(q)=%d\n", N, d, D, deg,
                      dF2F2, dqF3);
        }
      }
    }
  }
  std::printf("interpolation hits=%d minD=%d super=%d\n", hits, minD, super);
  g_super += super;
}

int main() {
  auto t0 = std::chrono::steady_clock::now();
  named();
  exhaustive_N5();
  interpolation_scan();
  // N=27 named() already considered; print its multi degree separately with symmetric profiles
  {
    PairTables t = deg3_n27();
    // recompute using full tables: degree_of 2^27
    int dF2F2, dqF3, deg;
    int D = multi_degree(t, &dF2F2, &dqF3, &deg);
    std::printf("n27 multi: deg=%d Dmulti=%d degF2(F^2)=%d degF3(q)=%d N>D^2=%s\n", deg, D, dF2F2,
                dqF3, 27 > D * D ? "YES" : "no");
  }
  double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
  std::printf("SUMMARY found=%d min_Dmulti=%d super=%d TIME %.3fs\n", g_found, g_min_multi, g_super,
              sec);
  return 0;
}
