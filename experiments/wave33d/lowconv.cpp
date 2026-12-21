// Hunt gadgets whose multi-output conversion degree D satisfies N > D^2.
#include "engine.hpp"

#include <chrono>
#include <cstdio>
#include <random>
#include <vector>

static void dump_pair(const PairTables& t) {
  std::printf("    q:");
  for (uint32_t x = 0; x < (1u << t.N); ++x) std::printf("%d", t.q[x] % 2);
  std::printf(" F:");
  for (uint32_t x = 0; x < (1u << t.N); ++x) std::printf("%d", t.F[x] % 3);
  std::printf("\n");
}

static int Dmulti(const PairTables& t, int* dq, int* dF, int* dF2F2, int* dqF3) {
  int a = degree_of(t.q, t.N, 2);
  int b = degree_of(t.F, t.N, 3);
  auto F2s = square_F(t.F);
  int c = degree_of(F2s, t.N, 2);
  int d = degree_of(t.q, t.N, 3);
  bool F01 = true;
  for (int v : t.F)
    if (modp(v, 3) == 2) F01 = false;
  int e = F01 ? degree_of(t.F, t.N, 2) : 99;
  int deg = std::max(a, b);
  int D = std::max({deg, c, d});
  if (F01) D = std::min(D, std::max({deg, e, d}));
  if (dq) *dq = a;
  if (dF) *dF = b;
  if (dF2F2) *dF2F2 = F01 ? e : c;
  if (dqF3) *dqF3 = d;
  return D;
}

static void dump_n5_low() {
  const int N = 5;
  std::vector<uint32_t> mons;
  for (uint32_t m = 1; m < (1u << N); ++m)
    if (popcnt(m) <= 2) mons.push_back(m);
  const int nmon = (int)mons.size();
  std::mt19937 rng(7);
  int shown = 0;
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
      int dq, dF, dFF2, dqF3;
      int D = Dmulti(t, &dq, &dF, &dFF2, &dqF3);
      if (D <= 3 && shown < 12) {
        std::printf("N5 D=%d deg=(%d,%d) opp=(%d,%d) F01=%s\n", D, dq, dF, dFF2, dqF3,
                    [&] {
                      for (int v : t.F)
                        if (modp(v, 3) == 2) return "no";
                      return "yes";
                    }());
        dump_pair(t);
        ++shown;
      }
    }
  }
}

static bool interpolate_F(const std::vector<int>& q, int N, int d, std::vector<int>& F,
                          int target_mode) {
  std::vector<uint32_t> Z{0};
  for (uint32_t x = 1; x < (1u << N); ++x)
    if (q[x] % 2 == 0) Z.push_back(x);
  std::vector<uint32_t> mons{0};
  for (uint32_t m = 1; m < (1u << N); ++m)
    if (popcnt(m) <= d) mons.push_back(m);
  const int R = (int)Z.size(), C = (int)mons.size();
  std::vector<std::vector<int>> A(R, std::vector<int>(C + 1, 0));
  for (int r = 0; r < R; ++r) {
    for (int c = 0; c < C; ++c) A[r][c] = ((Z[r] & mons[c]) == mons[c]) ? 1 : 0;
    if (Z[r] == 0)
      A[r][C] = 0;
    else if (target_mode == 0)
      A[r][C] = 1;
    else if (target_mode == 1)
      A[r][C] = 2;
    else
      A[r][C] = 1 + (popcnt(Z[r]) & 1);  // 1 or 2
  }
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
    if (A[row][col] % 3 == 2)
      for (int j = col; j <= C; ++j) A[row][j] = modp(A[row][j] * 2, 3);
    for (int i = 0; i < R; ++i) {
      if (i == row || !(A[i][col] % 3)) continue;
      int f = A[i][col];
      for (int j = col; j <= C; ++j) A[i][j] = modp(A[i][j] - f * A[row][j], 3);
    }
    where[col] = row++;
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
    if (x && !(F[x] % 3)) return false;
  return true;
}

static void search_range(int Nmin, int Nmax, int trials) {
  int super = 0, found = 0, best_gap = -1000;
  int bestN = 0, bestD = 0, bestDeg = 0;
  for (int N = Nmin; N <= Nmax; ++N) {
    int local_found = 0, local_minD = 99, local_super = 0;
    std::mt19937 rng(9000 + N);
    for (int d = 2; d <= 4; ++d) {
      for (int trial = 0; trial < trials; ++trial) {
        std::vector<int> qc(1u << N, 0);
        int qdeg = (trial % 3 == 0) ? std::min(d, 2) : std::min(d, 3);
        // Bias toward sparse / structured coefficients.
        for (uint32_t m = 1; m < (1u << N); ++m) {
          if (popcnt(m) > qdeg) continue;
          if (trial % 4 == 0)
            qc[m] = (popcnt(m) == 1) ? 1 : (rng() % 7 == 0);
          else if (trial % 4 == 1)
            qc[m] = rng() & 1;
          else
            qc[m] = (rng() % 3 == 0);
        }
        PairTables t;
        t.N = N;
        t.q.assign(1u << N, 0);
        for (uint32_t x = 0; x < (1u << N); ++x) t.q[x] = eval_anf(qc, x, 2);
        int mode = trial % 3;
        if (!interpolate_F(t.q, N, d, t.F, mode)) continue;
        if (!weak_or(t)) continue;
        ++found;
        ++local_found;
        int dq, dF, oppF, dqF3;
        int D = Dmulti(t, &dq, &dF, &oppF, &dqF3);
        int deg = std::max(dq, dF);
        if (D < local_minD) local_minD = D;
        int gap = N - D * D;
        if (gap > best_gap) {
          best_gap = gap;
          bestN = N;
          bestD = D;
          bestDeg = deg;
        }
        if (N > D * D) {
          ++super;
          ++local_super;
          std::printf("SUPER N=%d deg=%d D=%d oppF=%d dqF3=%d\n", N, deg, D, oppF, dqF3);
          dump_pair(t);
        }
      }
    }
    std::printf("N=%d found=%d minD=%d super=%d\n", N, local_found, local_minD, local_super);
    std::fflush(stdout);
  }
  std::printf("search found=%d super=%d best gap N-D^2=%d at N=%d D=%d deg=%d\n", found, super,
              best_gap, bestN, bestD, bestDeg);
}

// Try to lift a {0,1}-valued F pattern: F = q itself interpreted in F3, etc.
static void boolean_lift_scan() {
  std::printf("== Boolean-lift scan ==\n");
  int hits = 0, super = 0;
  for (int N = 4; N <= 12; ++N) {
    // F := q as 0/1 in F3, same ANF coefficients truncated? Use symmetric and parity-like.
    for (int kind = 0; kind < 5; ++kind) {
      PairTables t;
      t.N = N;
      t.q.assign(1u << N, 0);
      t.F.assign(1u << N, 0);
      for (uint32_t x = 0; x < (1u << N); ++x) {
        int w = popcnt(x);
        int q = 0, F = 0;
        if (kind == 0) {
          q = w & 1;
          F = (w % 3 == 0) ? 0 : 1;
        } else if (kind == 1) {
          q = (w % 4 == 0) ? 0 : 1;
          F = (w % 3 == 0) ? 0 : 1;
        } else if (kind == 2) {
          q = modp(elem_sym(w, 1, 2) + elem_sym(w, 2, 2), 2);
          F = modp(w, 3) == 0 ? 0 : 1;
        } else if (kind == 3) {
          q = (w == 0) ? 0 : 1;  // OR, high degree
          F = 1;
          if (w == 0) F = 0;
        } else {
          q = modp(elem_sym(w, 2, 2), 2);
          F = (w % 3 == 0) ? 0 : (w & 1 ? 1 : 2);
        }
        t.q[x] = q;
        t.F[x] = F;
      }
      if (!weak_or(t)) continue;
      ++hits;
      int dq, dF, oppF, dqF3;
      int D = Dmulti(t, &dq, &dF, &oppF, &dqF3);
      int deg = std::max(dq, dF);
      std::printf("  lift N=%d kind=%d deg=%d D=%d N>D^2=%s\n", N, kind, deg, D,
                  N > D * D ? "YES" : "no");
      if (N > D * D) ++super;
    }
  }
  std::printf("boolean-lift hits=%d super=%d\n", hits, super);
}

int main() {
  auto t0 = std::chrono::steady_clock::now();
  std::printf("Wave 33D low-conversion hunt\n");
  std::fflush(stdout);
  dump_n5_low();
  boolean_lift_scan();
  search_range(6, 12, 60);
  double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
  std::printf("TIME %.3fs\n", sec);
  return 0;
}
