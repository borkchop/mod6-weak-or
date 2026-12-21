// Exhaustive symmetric covering pairs: binary q(w) = sum_{i=1..d2} a_i C(w,i) mod 2,
// ternary F(w) = sum_{j=1..d3} b_j C(w,j) mod 3 (q(0) = F(0) = 0).  W(q,F) is the
// largest W with no common zero in [1, W].  lambda = (W+1) / ((d2+1)(d3+1)).
// Prints, for every (d2, d3) with d2 <= D2, d3 <= D3, the exact maximum W over all
// pairs of degree <= (d2, d3) and the corresponding lambda, plus one witness.
// usage: sym_cover D2 D3 threads
#include <bits/stdc++.h>
using namespace std;
typedef unsigned long long u64;
const int WMAX = 512, WW = WMAX / 64;  // W < P2(d2) * P3(d3) <= 16 * 27 = 432
static int binom2[WMAX][32], binom3[WMAX][32];

int main(int argc, char** argv) {
  int D2 = atoi(argv[1]), D3 = atoi(argv[2]), T = atoi(argv[3]);
  for (int w = 0; w < WMAX; w++)
    for (int i = 0; i < 32; i++) {
      // C(w,i) mod 2 by Lucas: (i & ~w) == 0 ; mod 3 by Lucas digits
      binom2[w][i] = ((i & ~w) == 0);
      int a = w, b = i, r = 1;
      static const int c3[3][3] = {{1, 0, 0}, {1, 1, 0}, {1, 2, 1}};
      while (b) { r = r * c3[a % 3][b % 3] % 3; a /= 3; b /= 3; }
      binom3[w][i] = r;
    }
  int nq = 1 << D2;
  vector<array<u64, WW>> qz(nq);
  vector<int> qdeg(nq);
  for (int c = 0; c < nq; c++) {
    qz[c].fill(0);
    qdeg[c] = c ? 32 - __builtin_clz(c) : 0;
    for (int w = 1; w < WMAX; w++) {
      int v = 0;
      for (int i = 1; i <= D2; i++) if (c >> (i - 1) & 1) v ^= binom2[w][i];
      if (!v) qz[c][w / 64] |= 1ULL << (w % 64);
    }
  }
  long long nf = 1;
  for (int j = 0; j < D3; j++) nf *= 3;
  // best[e2][e3] exact-degree maxima
  vector<vector<int>> best(D2 + 1, vector<int>(D3 + 1, 0));
  vector<vector<pair<int, long long>>> wit(D2 + 1, vector<pair<int, long long>>(D3 + 1, {-1, -1}));
  mutex mu;
  atomic<long long> next(1);
  vector<thread> th;
  for (int t = 0; t < T; t++)
    th.emplace_back([&] {
      vector<vector<int>> lb(D2 + 1, vector<int>(D3 + 1, 0));
      vector<vector<pair<int, long long>>> lw(D2 + 1, vector<pair<int, long long>>(D3 + 1, {-1, -1}));
      array<u64, WW> fz;
      while (true) {
        long long f = next.fetch_add(1);
        if (f >= nf) break;
        int coef[32] = {}, e3 = 0;
        long long x = f;
        for (int j = 1; j <= D3; j++) { coef[j] = x % 3; x /= 3; if (coef[j]) e3 = j; }
        fz.fill(0);
        for (int w = 1; w < WMAX; w++) {
          int v = 0;
          for (int j = 1; j <= e3; j++) v += coef[j] * binom3[w][j];
          if (v % 3 == 0) fz[w / 64] |= 1ULL << (w % 64);
        }
        for (int c = 0; c < nq; c++) {
          int first = WMAX;
          for (int k = 0; k < WW; k++) { u64 z = qz[c][k] & fz[k]; if (z) { first = k * 64 + __builtin_ctzll(z); break; } }
          int W = first - 1;
          if (first == WMAX) { fprintf(stderr, "WMAX too small\n"); exit(2); }
          if (W > lb[qdeg[c]][e3]) { lb[qdeg[c]][e3] = W; lw[qdeg[c]][e3] = {c, f}; }
        }
      }
      lock_guard<mutex> g(mu);
      for (int a = 0; a <= D2; a++) for (int b = 0; b <= D3; b++) if (lb[a][b] > best[a][b]) { best[a][b] = lb[a][b]; wit[a][b] = lw[a][b]; }
    });
  for (auto& x : th) x.join();
  double top = 0;
  printf("d2\td3\tWmax\tlambda\twitness_q_coeffs(bitmask over C(w,i))\twitness_F_index(base3 over C(w,j))\n");
  for (int a = 0; a <= D2; a++)
    for (int b = 0; b <= D3; b++) {
      int W = 0; pair<int, long long> w{-1, -1};
      for (int a2 = 0; a2 <= a; a2++) for (int b2 = 0; b2 <= b; b2++) if (best[a2][b2] > W) { W = best[a2][b2]; w = wit[a2][b2]; }
      double lam = (W + 1.0) / ((a + 1.0) * (b + 1.0));
      if (a >= 1 && b >= 1) top = max(top, lam);
      printf("%d\t%d\t%d\t%.4f\t%d\t%lld\n", a, b, W, lam, w.first, w.second);
    }
  printf("MAX_LAMBDA(d2>=1,d3>=1)=%.4f\n", top);
}
