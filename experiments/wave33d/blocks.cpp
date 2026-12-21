// Multi-block products: does N / d^2 grow with the number of blocks?
#include "engine.hpp"

#include <cstdio>
#include <vector>

static int deg_sym_profile_q(const std::vector<int>& q, int N) {
  return degree_of(q, N, 2);
}

int main() {
  std::printf("Wave 33D block-family scan\n");
  int growing = 0;
  double prev = 0;
  // k blocks of width m=5 (BBR5). Global q/F from block weights.
  for (int k = 1; k <= 3; ++k) {
    int m = 5, N = k * m;
    if (N > 15) break;
    PairTables t;
    t.N = N;
    t.q.assign(1u << N, 0);
    t.F.assign(1u << N, 0);
    for (uint32_t x = 0; x < (1u << N); ++x) {
      int wq = 0, wF = 0, live = 0;
      for (int b = 0; b < k; ++b) {
        int w = 0;
        for (int i = 0; i < m; ++i)
          if ((x >> (b * m + i)) & 1) ++w;
        int qb = (w % 2 == 0) ? 0 : 1;
        int Fb = (w % 3 == 0) ? 0 : 1;
        wq ^= qb;
        wF += Fb;
        if (w) ++live;
      }
      t.q[x] = wq;           // parity of detecting blocks: fails for even live
      t.F[x] = modp(wF, 3);  // sum of block flags
    }
    bool w = weak_or(t);
    int dq = degree_of(t.q, N, 2);
    int dF = degree_of(t.F, N, 3);
    int d = std::max(dq, dF);
    std::printf("parity-blocks k=%d N=%d weak=%s deg=(%d,%d) N/d^2=%.3f\n", k, N, w ? "yes" : "no",
                dq, dF, d ? (double)N / (d * d) : 0);
  }

  // Combining: q = 0 iff every block weight even; that's AND of block zeros — wrong polarity.
  // Use q = 1 iff some block has odd weight, i.e. OR of block parities. Degree grows.
  prev = 0;
  for (int k = 1; k <= 3; ++k) {
    int m = 5, N = k * m;
    if (N > 15) break;
    std::vector<int> q(1u << N), F(1u << N);
    for (uint32_t x = 0; x < (1u << N); ++x) {
      int orq = 0, orF = 0;
      for (int b = 0; b < k; ++b) {
        int w = 0;
        for (int i = 0; i < m; ++i)
          if ((x >> (b * m + i)) & 1) ++w;
        if (w % 2) orq = 1;
        if (w % 3) orF = 1;
      }
      q[x] = orq;
      F[x] = orF;
    }
    // This is a strong OR of blocks, not a split pair: both q and F detect.
    // Weak-OR holds if every nonzero x has some block nonzero, hence some... 
    // a block of weight 3 has q-parity 1? weight 3 odd, q=1. weight 2 even, F=1.
    // weight 6=2+4? within block max 5. OK maybe.
    PairTables t;
    t.N = N;
    t.q = q;
    t.F = F;
    bool w = weak_or(t);
    int dq = degree_of(q, N, 2);
    int dF = degree_of(F, N, 3);
    int d = std::max(dq, dF);
    double ratio = d ? (double)N / (d * d) : 0;
    std::printf("OR-blocks k=%d N=%d weak=%s deg=(%d,%d) N/d^2=%.3f\n", k, N, w ? "yes" : "no", dq,
                dF, ratio);
    if (k > 1 && ratio > prev + 0.2) ++growing;
    prev = ratio;
  }

  // Dickson-style: D_n(x) on field bits, n growing, N fixed per field then copies.
  std::printf("growing-ratio flags=%d\n", growing);
  (void)deg_sym_profile_q;
  return 0;
}
