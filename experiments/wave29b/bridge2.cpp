// Wave 29B follow-up: remaining finite ceilings and extra MV maps.
// Self-limits to 170 seconds.

#include <algorithm>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <random>
#include <vector>

using namespace std;

static const auto T0 = chrono::steady_clock::now();
static double elapsed() {
  return chrono::duration<double>(chrono::steady_clock::now() - T0).count();
}
static bool timeout(double cap = 170.0) { return elapsed() >= cap; }

static int C2[90][90], C3[90][90];
static void init_binom() {
  for (int n = 0; n < 90; ++n) {
    C2[n][0] = C3[n][0] = 1;
    for (int k = 1; k <= n; ++k) {
      int v2 = 0, v3 = 0;
      if (k < n) {
        v2 = C2[n - 1][k - 1] + C2[n - 1][k];
        v3 = C3[n - 1][k - 1] + C3[n - 1][k];
      } else {
        v2 = C2[n - 1][k - 1];
        v3 = C3[n - 1][k - 1];
      }
      C2[n][k] = v2 & 1;
      C3[n][k] = v3 % 3;
    }
  }
}
static int bm(int n, int k, int p) {
  if (k < 0 || n < 0 || k > n) return 0;
  return p == 2 ? C2[n][k] : C3[n][k];
}

static int eval_sym(const vector<int>& c, int w, int p) {
  int s = 0;
  for (int k = 1; k <= (int)c.size(); ++k)
    if (k <= w) s += c[k - 1] * bm(w, k, p);
  return s % p;
}
static bool check_sym(const vector<int>& c2, const vector<int>& c3, int N) {
  for (int w = 1; w <= N; ++w)
    if (eval_sym(c2, w, 2) == 0 && eval_sym(c3, w, 3) == 0) return false;
  return eval_sym(c2, 0, 2) == 0 && eval_sym(c3, 0, 3) == 0;
}

static int scan_sym(int d, int N) {
  int tot2 = 1, tot3 = 1;
  for (int i = 0; i < d; ++i) {
    tot2 *= 2;
    tot3 *= 3;
  }
  int hits = 0;
  for (int a = 0; a < tot2; ++a) {
    vector<int> c2(d);
    int x = a;
    for (int i = 0; i < d; ++i) {
      c2[i] = x & 1;
      x >>= 1;
    }
    for (int b = 0; b < tot3; ++b) {
      if (timeout(40)) return hits;
      vector<int> c3(d);
      int y = b;
      for (int i = 0; i < d; ++i) {
        c3[i] = y % 3;
        y /= 3;
      }
      if (check_sym(c2, c3, N)) ++hits;
    }
  }
  return hits;
}

struct Mono {
  int i, j;
};
static vector<Mono> monomials_two(int a, int b, int d) {
  vector<Mono> ms;
  for (int i = 0; i <= min(a, d); ++i)
    for (int j = 0; j <= min(b, d - i); ++j)
      if (i + j >= 1) ms.push_back({i, j});
  return ms;
}
static bool f2_span_all_ones(const vector<uint32_t>& rows, int M) {
  int R = (int)rows.size();
  if (R == 0) return false; // F3-only weak OR of degree d is impossible at these N
  vector<uint32_t> A(R);
  for (int r = 0; r < R; ++r) A[r] = rows[r] | (1u << M);
  int rank = 0;
  for (int col = 0; col < M; ++col) {
    int sel = -1;
    for (int r = rank; r < R; ++r)
      if ((A[r] >> col) & 1u) {
        sel = r;
        break;
      }
    if (sel < 0) continue;
    swap(A[sel], A[rank]);
    for (int r = 0; r < R; ++r)
      if (r != rank && ((A[r] >> col) & 1u)) A[r] ^= A[rank];
    ++rank;
  }
  for (int r = 0; r < R; ++r) {
    uint32_t row = A[r];
    if ((row & ((1u << M) - 1u)) == 0 && ((row >> M) & 1u)) return false;
  }
  return true;
}

static int exact_two(int a, int b, int d, double cap) {
  auto mons = monomials_two(a, b, d);
  int M = (int)mons.size();
  if (M <= 0 || M > 14) return -1;
  int P = (a + 1) * (b + 1);
  vector<uint32_t> qmask(P, 0);
  vector<vector<int>> feval(P, vector<int>(M, 0));
  for (int wa = 0, idx = 0; wa <= a; ++wa)
    for (int wb = 0; wb <= b; ++wb, ++idx)
      for (int t = 0; t < M; ++t) {
        int v2 = bm(wa, mons[t].i, 2) * bm(wb, mons[t].j, 2);
        if (v2 & 1) qmask[idx] |= 1u << t;
        feval[idx][t] = (bm(wa, mons[t].i, 3) * bm(wb, mons[t].j, 3)) % 3;
      }
  int total = 1;
  for (int i = 0; i < M; ++i) total *= 3;
  vector<int> coeff(M, 0), evalF(P, 0);
  int hits = 0;
  for (int it = 0; it < total; ++it) {
    if ((it & 4095) == 0 && timeout(cap)) return hits;
    if (it > 0) {
      int t = 0;
      while (t < M && coeff[t] == 2) {
        coeff[t] = 0;
        for (int idx = 0; idx < P; ++idx) {
          evalF[idx] += feval[idx][t];
          if (evalF[idx] >= 3) evalF[idx] -= 3;
        }
        ++t;
      }
      if (t < M) {
        coeff[t] += 1;
        for (int idx = 0; idx < P; ++idx) {
          evalF[idx] += feval[idx][t];
          if (evalF[idx] >= 3) evalF[idx] -= 3;
        }
      }
    }
    if (evalF[0] != 0) continue;
    vector<uint32_t> rows;
    bool skip = false;
    for (int idx = 1; idx < P; ++idx)
      if (evalF[idx] == 0) {
        if (qmask[idx] == 0) {
          skip = true;
          break;
        }
        rows.push_back(qmask[idx]);
      }
    if (skip) continue;
    if (f2_span_all_ones(rows, M)) ++hits;
  }
  return hits;
}

static int random_two(int a, int b, int d, int trials, mt19937& rng, double cap) {
  auto mons = monomials_two(a, b, d);
  int M = (int)mons.size();
  uniform_int_distribution<int> fq(0, 1), ff(0, 2);
  int hits = 0;
  for (int tr = 0; tr < trials; ++tr) {
    if (timeout(cap)) return hits;
    vector<int> qc(M), fc(M);
    for (int t = 0; t < M; ++t) {
      qc[t] = fq(rng);
      fc[t] = ff(rng);
    }
    bool ok = true;
    for (int wa = 0; wa <= a && ok; ++wa)
      for (int wb = 0; wb <= b; ++wb) {
        if (!wa && !wb) continue;
        int q = 0, f = 0;
        for (int t = 0; t < M; ++t) {
          q ^= qc[t] & bm(wa, mons[t].i, 2) * bm(wb, mons[t].j, 2);
          f += fc[t] * bm(wa, mons[t].i, 3) * bm(wb, mons[t].j, 3);
        }
        if (q == 0 && f % 3 == 0) ok = false;
      }
    if (ok) ++hits;
  }
  return hits;
}

// Extra MV map: product of two CRT linear forms from two family vectors.
static void product_map(const string& path, int d) {
  FILE* f = fopen(path.c_str(), "r");
  if (!f) return;
  int m, M;
  if (fscanf(f, "%d %d", &m, &M) != 2) {
    fclose(f);
    return;
  }
  vector<vector<int>> U(M, vector<int>(m)), V(M, vector<int>(m));
  for (int i = 0; i < M; ++i)
    for (int k = 0; k < m; ++k) fscanf(f, "%d", &U[i][k]);
  for (int i = 0; i < M; ++i)
    for (int k = 0; k < m; ++k) fscanf(f, "%d", &V[i][k]);
  fclose(f);
  if (m > 12) return; // full cube 2^12=4096
  int Uu = 1 << m;
  int fails = 0, tried = 0;
  for (int s = 0; s < min(M, 8); ++s) {
    ++tried;
    bool ok = true;
    for (int x = 1; x < Uu && ok; ++x) {
      int q1 = 0, q2 = 0, f1 = 0, f2 = 0;
      for (int k = 0; k < m; ++k)
        if ((x >> k) & 1) {
          q1 ^= U[s][k] & 1;
          q2 ^= U[(s + 1) % M][k] & 1;
          f1 += V[s][k] % 3;
          f2 += V[(s + 1) % M][k] % 3;
        }
      int q = (q1 & q2) & 1;          // degree 2
      int ff = ((f1 * f2) % 3 + 3) % 3; // degree 2
      if (q == 0 && ff == 0) ok = false;
    }
    if (!ok) ++fails;
    (void)d;
  }
  cout << "MAP product-linear m=" << m << " tried=" << tried << " fails=" << fails << "\n";
}

int main() {
  init_binom();
  mt19937 rng(29);
  cout << "WAVE29B_FOLLOWUP\n";
  cout << "SYM_SCAN d=6 N=67 hits=" << scan_sym(6, 67) << "\n";
  cout << "SYM_SCAN d=7 N=78 hits=" << scan_sym(7, 78) << "\n";

  // One-variable two-block extensions of the standing records, exact.
  struct T {
    int d, a, b, need;
  };
  vector<T> exacts = {
      {4, 1, 36, 37}, {5, 1, 53, 54}, {5, 2, 52, 54}, {6, 1, 66, 67}, {7, 1, 77, 78},
      {6, 1, 65, 67}, {7, 1, 76, 78}, {4, 1, 35, 37}, {5, 1, 52, 54},
  };
  int captures = 0;
  for (auto t : exacts) {
    if (timeout(120)) break;
    int hits = exact_two(t.a, t.b, t.d, 120);
    cout << "EXACT two d=" << t.d << " blocks=(" << t.a << "," << t.b << ") N=" << (t.a + t.b)
         << " hits=" << hits << " t=" << elapsed() << "\n";
    if (hits > 0 && (t.a + t.b) >= t.need) ++captures;
  }

  // Broader random two-block at the targets.
  for (int d = 5; d <= 7; ++d) {
    int N = (d == 5 ? 54 : d == 6 ? 67 : 78);
    for (int a = 1; a <= 8; ++a) {
      if (timeout(150)) break;
      int b = N - a;
      int hits = random_two(a, b, d, 4000, rng, 150);
      cout << "RAND two d=" << d << " blocks=(" << a << "," << b << ") hits=" << hits << "\n";
      if (hits) ++captures;
    }
  }

  product_map("experiments/wave29b/mv_m6.txt", 4);

  // Growing-N diagnostic: BBR degree stays Theta(sqrt N). Record d/sqrt(N)
  // for the symmetric seeds already calibrated.
  for (int N : {27, 36, 53, 62, 66, 71, 77}) {
    double s = sqrt((double)N);
    cout << "ASYMP sample N=" << N << " sqrtN=" << s << "\n";
  }

  cout << "CAPTURES " << captures << "\n";
  cout << "ELAPSED " << elapsed() << "\n";
  cout << (captures ? "CAPTURE_PENDING_INDEPENDENT_CHECK" : "NO_CAPTURE") << "\n";
  return 0;
}
