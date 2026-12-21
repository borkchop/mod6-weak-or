// Search {0,1}-valued F partners and local-search conversion degree.
#include "engine.hpp"

#include <chrono>
#include <cstdio>
#include <random>
#include <vector>

static int Dmulti(const PairTables& t) {
  int dq = degree_of(t.q, t.N, 2);
  int dF = degree_of(t.F, t.N, 3);
  auto F2s = square_F(t.F);
  int dF2F2 = degree_of(F2s, t.N, 2);
  int dqF3 = degree_of(t.q, t.N, 3);
  bool F01 = true;
  for (int v : t.F)
    if (modp(v, 3) == 2) F01 = false;
  int dFF2 = F01 ? degree_of(t.F, t.N, 2) : dF2F2;
  int deg = std::max(dq, dF);
  int D = std::max({deg, dF2F2, dqF3});
  if (F01) D = std::min(D, std::max({deg, dFF2, dqF3}));
  return D;
}

static bool F_is_01(const PairTables& t) {
  for (int v : t.F)
    if (modp(v, 3) == 2) return false;
  return true;
}

static bool interpolate_01(const std::vector<int>& q, int N, int d, std::vector<int>& F) {
  // Interpolate F=1 on Z(q)\{0}, F(0)=0, degree <= d. Accept only if F in {0,1} everywhere.
  std::vector<uint32_t> Z{0};
  for (uint32_t x = 1; x < (1u << N); ++x)
    if ((q[x] % 2) == 0) Z.push_back(x);
  std::vector<uint32_t> mons{0};
  for (uint32_t m = 1; m < (1u << N); ++m)
    if (popcnt(m) <= d) mons.push_back(m);
  const int R = (int)Z.size(), C = (int)mons.size();
  std::vector<std::vector<int>> A(R, std::vector<int>(C + 1, 0));
  for (int r = 0; r < R; ++r) {
    for (int c = 0; c < C; ++c) A[r][c] = ((Z[r] & mons[c]) == mons[c]) ? 1 : 0;
    A[r][C] = Z[r] ? 1 : 0;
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
  for (uint32_t x = 0; x < (1u << N); ++x) {
    F[x] = eval_anf(coeff, x, 3);
    if (F[x] == 2) return false;
  }
  return F[0] == 0;
}

static void scan_01(int Nmin, int Nmax, int trials) {
  int hits = 0, super = 0, minD = 99, bestN = 0;
  for (int N = Nmin; N <= Nmax; ++N) {
    std::mt19937 rng(4242 + N);
    int local = 0, lmin = 99;
    for (int d = 2; d <= 4; ++d) {
      for (int trial = 0; trial < trials; ++trial) {
        std::vector<int> qc(1u << N, 0);
        int qdeg = std::min(d, 3);
        for (uint32_t m = 1; m < (1u << N); ++m)
          if (popcnt(m) <= qdeg && (rng() % 3 == 0)) qc[m] = 1;
        // ensure some linear terms
        qc[1] = 1;
        PairTables t;
        t.N = N;
        t.q.assign(1u << N, 0);
        for (uint32_t x = 0; x < (1u << N); ++x) t.q[x] = eval_anf(qc, x, 2);
        if (!interpolate_01(t.q, N, d, t.F)) continue;
        if (!weak_or(t)) continue;
        ++hits;
        ++local;
        int D = Dmulti(t);
        if (D < lmin) lmin = D;
        if (D < minD) {
          minD = D;
          bestN = N;
        }
        int deg = std::max(degree_of(t.q, N, 2), degree_of(t.F, N, 3));
        std::printf("  {0,1}-F N=%d dcap=%d deg=%d D=%d N>D^2=%s\n", N, d, deg, D,
                    N > D * D ? "YES" : "no");
        if (N > D * D) ++super;
      }
    }
    std::printf("N=%d {0,1}-F hits=%d minD=%d\n", N, local, lmin);
    std::fflush(stdout);
  }
  std::printf("{0,1}-F total hits=%d minD=%d at N=%d super=%d\n", hits, minD, bestN, super);
}

static void local_from_matching() {
  std::printf("== local search from matching-10 ==\n");
  PairTables t = matching_d2(5);
  if (!weak_or(t)) {
    std::printf("matching-10 not weak-OR\n");
    return;
  }
  int D0 = Dmulti(t);
  std::printf("start D=%d F01=%s\n", D0, F_is_01(t) ? "yes" : "no");
  std::mt19937 rng(1);
  int best = D0;
  PairTables bestt = t;
  // Precompute ANF
  std::vector<int> qc = t.q, Fc = t.F;
  mobius(qc, t.N, 2);
  mobius(Fc, t.N, 3);
  for (int step = 0; step < 4000; ++step) {
    PairTables u = bestt;
    std::vector<int> q2 = qc, F2 = Fc;
    // mutate a few degree<=2 coefficients
    for (int k = 0; k < 3; ++k) {
      uint32_t m = 1 + (rng() % ((1u << t.N) - 1));
      if (popcnt(m) > 2) {
        --k;
        continue;
      }
      if (rng() & 1)
        q2[m] ^= 1;
      else
        F2[m] = (F2[m] + 1 + (rng() % 2)) % 3;
    }
    for (uint32_t x = 0; x < (1u << t.N); ++x) {
      u.q[x] = eval_anf(q2, x, 2);
      u.F[x] = eval_anf(F2, x, 3);
    }
    if (!weak_or(u)) continue;
    int D = Dmulti(u);
    if (D < best) {
      best = D;
      bestt = u;
      qc = q2;
      Fc = F2;
      std::printf("  improved D=%d step=%d\n", best, step);
    }
  }
  std::printf("matching local best D=%d N>D^2=%s\n", best, t.N > best * best ? "YES" : "no");
}

static void local_from_bbr11() {
  PairTables t = bbr_symmetric(11, 2, 1);
  std::printf("== local from BBR11 start D=%d weak=%s ==\n", Dmulti(t), weak_or(t) ? "yes" : "no");
  std::mt19937 rng(2);
  std::vector<int> qc = t.q, Fc = t.F;
  mobius(qc, 11, 2);
  mobius(Fc, 11, 3);
  int best = Dmulti(t);
  for (int step = 0; step < 2000; ++step) {
    auto q2 = qc, F2 = Fc;
    uint32_t m = 1 + (rng() % ((1u << 11) - 1));
    if (popcnt(m) > 3) continue;
    if (rng() & 1)
      q2[m] ^= 1;
    else
      F2[m] = rng() % 3;
    PairTables u;
    u.N = 11;
    u.q.assign(1u << 11, 0);
    u.F.assign(1u << 11, 0);
    for (uint32_t x = 0; x < (1u << 11); ++x) {
      u.q[x] = eval_anf(q2, x, 2);
      u.F[x] = eval_anf(F2, x, 3);
    }
    if (!weak_or(u)) continue;
    int D = Dmulti(u);
    if (D < best) {
      best = D;
      qc = q2;
      Fc = F2;
      std::printf("  BBR11 improved D=%d\n", best);
    }
  }
  std::printf("BBR11 local best D=%d N>D^2=%s\n", best, 11 > best * best ? "YES" : "no");
}

int main() {
  auto t0 = std::chrono::steady_clock::now();
  scan_01(6, 11, 40);
  local_from_matching();
  local_from_bbr11();
  double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
  std::printf("TIME %.3fs\n", sec);
  return 0;
}
