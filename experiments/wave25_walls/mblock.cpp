// Multi-block symmetric weak-OR search (F3-first, exact F2 partner solve).
//
// Block sizes n_1..n_r (N = sum).  A block-symmetric polynomial of degree <= D is
//   P(w) = sum_{1 <= |i| <= D} c_i prod_b C(w_b, i_b),   w_b = weight on block b,
// (prod_b e_{i_b}(block b) as a multilinear polynomial of degree |i|).  A weak-OR pair
// is (q over F2, F over F3) with no common zero on the box prod [0, n_b] except w = 0.
// For fixed F the binary partner is an F2-linear system (q(w) = 1 on F-zeros): rows
// are streamed in total-weight order into an echelon basis; v(F) = number of rows that
// arrive as 0 = 1 and are skipped.  v(F) = 0 iff a partner q exists (exact).
// Simulated annealing on the coefficients of F minimises v, starting from the lifted
// symmetric seed F(w) = g(sum w_b) (Vandermonde).  On v = 0 the pair is written out.
//
// usage: mblock D N r seconds threads seed outprefix [seedF base-3 index over C(s,j)]
#include <bits/stdc++.h>
using namespace std;
typedef uint64_t u64;

static int bin2(int n, int k) { return (k & ~n) == 0; }
static int bin3(int n, int k) {
  static const int c3[3][3] = {{1, 0, 0}, {1, 1, 0}, {1, 2, 1}};
  int r = 1;
  while (k) { r = r * c3[n % 3][k % 3] % 3; n /= 3; k /= 3; if (!r) return 0; }
  return r;
}

struct Inst {
  int D, r;
  vector<int> n;
  vector<vector<int>> mon;     // exponent vectors
  vector<vector<int>> pts;     // box points (w != 0), sorted by total weight
  vector<vector<uint8_t>> v3;  // v3[p][j] = prod C(w_b, i_b) mod 3
  vector<vector<u64>> row2;    // F2 rows
  int M, Wd;
};

static Inst build(int D, const vector<int>& n) {
  Inst I; I.D = D; I.r = n.size(); I.n = n;
  vector<int> e(I.r, 0);
  function<void(int, int)> rec = [&](int b, int left) {
    if (b == I.r) { int s = 0; for (int x : e) s += x; if (s >= 1) I.mon.push_back(e); return; }
    for (int x = 0; x <= min(left, n[b]); x++) { e[b] = x; rec(b + 1, left - x); }
  };
  rec(0, D);
  I.M = I.mon.size(); I.Wd = (I.M + 63) / 64;
  vector<int> w(I.r, 0);
  function<void(int)> rp = [&](int b) {
    if (b == I.r) { int s = 0; for (int x : w) s += x; if (s) I.pts.push_back(w); return; }
    for (int x = 0; x <= n[b]; x++) { w[b] = x; rp(b + 1); }
  };
  rp(0);
  stable_sort(I.pts.begin(), I.pts.end(), [](const vector<int>& a, const vector<int>& b) { return accumulate(a.begin(), a.end(), 0) < accumulate(b.begin(), b.end(), 0); });
  for (auto& p : I.pts) {
    vector<uint8_t> v(I.M);
    vector<u64> rw(I.Wd, 0);
    for (int j = 0; j < I.M; j++) {
      int a3 = 1, a2 = 1;
      for (int b = 0; b < I.r; b++) { a3 = a3 * bin3(p[b], I.mon[j][b]) % 3; a2 &= bin2(p[b], I.mon[j][b]); }
      v[j] = a3;
      if (a2) rw[j >> 6] |= 1ULL << (j & 63);
    }
    I.v3.push_back(v); I.row2.push_back(rw);
  }
  return I;
}

// v(F) and, if 0, a partner q
static int violations(const Inst& I, const vector<int>& Fval, vector<uint8_t>* qout) {
  int Wd = I.Wd;
  vector<vector<u64>> basis;  // stored rows, last word bit reserved? keep rhs separately
  vector<int> rhs, pivRow(I.M, -1);
  int bad = 0;
  vector<u64> r(Wd);
  for (size_t p = 0; p < I.pts.size(); p++) {
    if (Fval[p]) continue;
    r = I.row2[p];
    int b = 1;
    while (true) {
      int c = -1;
      for (int w = 0; w < Wd; w++) if (r[w]) { c = w * 64 + __builtin_ctzll(r[w]); break; }
      if (c < 0) break;
      if (pivRow[c] < 0) { pivRow[c] = basis.size(); basis.push_back(r); rhs.push_back(b); b = -1; break; }
      const auto& P = basis[pivRow[c]];
      for (int w = 0; w < Wd; w++) r[w] ^= P[w];
      b ^= rhs[pivRow[c]];
    }
    if (b == 1) bad++;
  }
  if (!bad && qout) {
    vector<uint8_t> q(I.M, 0);
    for (int c = I.M - 1; c >= 0; c--) {
      if (pivRow[c] < 0) continue;
      const auto& P = basis[pivRow[c]];
      int v = rhs[pivRow[c]];
      for (int j = c + 1; j < I.M; j++) if (P[j >> 6] >> (j & 63) & 1) v ^= q[j];
      q[c] = v;
    }
    *qout = q;
  }
  return bad;
}

int main(int argc, char** argv) {
  int D = atoi(argv[1]), N = atoi(argv[2]), R = atoi(argv[3]);
  double secs = atof(argv[4]);
  int T = atoi(argv[5]);
  unsigned seed = atoi(argv[6]);
  string outp = argv[7];
  long long seedF = argc > 8 ? atoll(argv[8]) : -1;
  auto t0 = chrono::steady_clock::now();
  auto el = [&] { return chrono::duration<double>(chrono::steady_clock::now() - t0).count(); };
  mutex mu;
  atomic<bool> found(false);
  int bestV = INT_MAX;
  string bestDesc;
  vector<thread> th;
  for (int t = 0; t < T; t++)
    th.emplace_back([&, t] {
      mt19937_64 rng(seed * 7777 + t);
      while (el() < secs && !found) {
        // random partition with R-1 small blocks (1..6) and one large block
        vector<int> n(R);
        int rest = N;
        for (int b = 0; b < R - 1; b++) { n[b] = 1 + rng() % 6; rest -= n[b]; }
        n[R - 1] = rest;
        if (rest < 1) continue;
        Inst I = build(D, n);
        int M = I.M;
        // seed F: g(s) = sum_j g_j C(s, j) lifted by Vandermonde C(s,j) = sum_{|i|=j} prod C(w_b,i_b)
        vector<int> c(M, 0);
        if (seedF >= 0) {
          long long x = seedF;
          vector<int> g(D + 1, 0);
          for (int j = 1; j <= D; j++) { g[j] = x % 3; x /= 3; }
          for (int j = 0; j < M; j++) { int s = 0; for (int e : I.mon[j]) s += e; c[j] = g[s]; }
        } else for (int j = 0; j < M; j++) c[j] = rng() % 3;
        size_t P = I.pts.size();
        vector<int> Fv(P, 0);
        for (size_t p = 0; p < P; p++) { int s = 0; for (int j = 0; j < M; j++) s += c[j] * I.v3[p][j]; Fv[p] = s % 3; }
        int cur = violations(I, Fv, nullptr);
        double temp = 2.0;
        double tEnd = min(secs, el() + 25.0);
        while (el() < tEnd && !found) {
          int j = rng() % M, d = 1 + rng() % 2;
          vector<int> nf = Fv;
          for (size_t p = 0; p < P; p++) if (I.v3[p][j]) nf[p] = (nf[p] + d * I.v3[p][j]) % 3;
          int v = violations(I, nf, nullptr);
          if (v <= cur || exp((cur - v) / temp) > (rng() % 10000) / 10000.0) { Fv.swap(nf); c[j] = (c[j] + d) % 3; cur = v; }
          temp = max(0.05, temp * 0.999);
          if (cur == 0) {
            vector<uint8_t> q;
            violations(I, Fv, &q);
            lock_guard<mutex> g(mu);
            if (found) break;
            found = true;
            string path = outp + "_D" + to_string(D) + "_N" + to_string(N) + "_r" + to_string(R) + ".json";
            FILE* f = fopen(path.c_str(), "w");
            fprintf(f, "{\"degree\":%d,\"N\":%d,\"blocks\":[", D, N);
            for (int b = 0; b < R; b++) fprintf(f, "%s%d", b ? "," : "", n[b]);
            fprintf(f, "],\"monomials\":[");
            for (int k = 0; k < M; k++) { fprintf(f, "%s[", k ? "," : ""); for (int b = 0; b < R; b++) fprintf(f, "%s%d", b ? "," : "", I.mon[k][b]); fprintf(f, "]"); }
            fprintf(f, "],\"q\":[");
            for (int k = 0; k < M; k++) fprintf(f, "%s%d", k ? "," : "", q[k]);
            fprintf(f, "],\"F\":[");
            for (int k = 0; k < M; k++) fprintf(f, "%s%d", k ? "," : "", c[k]);
            fprintf(f, "]}\n");
            fclose(f);
            printf("CAPTURE_CANDIDATE D=%d N=%d blocks=", D, N);
            for (int b = 0; b < R; b++) printf("%d%s", n[b], b + 1 < R ? "+" : "");
            printf(" -> %s (run the verifier)\n", path.c_str());
            break;
          }
        }
        lock_guard<mutex> g(mu);
        if (cur < bestV) {
          bestV = cur;
          bestDesc.clear();
          for (int b = 0; b < R; b++) bestDesc += to_string(n[b]) + (b + 1 < R ? "+" : "");
        }
      }
    });
  for (auto& x : th) x.join();
  printf("D=%d N=%d r=%d best_violations=%d (blocks %s) %s\n", D, N, R, bestV, bestDesc.c_str(), found ? "SAT" : "no pair found (UNKNOWN, heuristic)");
}
