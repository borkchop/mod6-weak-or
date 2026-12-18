// Flat-product bottleneck experiments over F3 on the boolean cube.
//
// P : {0,1}^M -> F3, multilinear. A linear subspace V is good when P never
// vanishes on V. The product certificate
//   R(x) = prod_{v in V} P(x+v)
// has naive degree |V| * deg(P) = 2^{dim V} * d. This program measures, on
// small witnesses:
//   * kappa(P), the largest good linear dimension;
//   * the boolean-reduced degree of the product over a good V;
//   * the minimum degree of any certificate vanishing off the good cosets
//     of V and nonzero at the origin;
//   * whether a linear or square combination of translates is already a
//     certificate.
//
// Build: g++ -O3 -std=c++17 experiments/flat_product_attack.cpp -o /tmp/flat_attack

#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <random>
#include <string>
#include <vector>

using namespace std;

static int popc(uint32_t x) { return __builtin_popcount(x); }

static int mod3(int x) {
  x %= 3;
  if (x < 0) x += 3;
  return x;
}

// Evaluate a multilinear polynomial given by coefficients c[mask].
static int eval_poly(const vector<int>& c, uint32_t x) {
  int s = 0;
  // sum over submasks of x
  for (uint32_t t = x;; t = (t - 1) & x) {
    s += c[t];
    if (t == 0) break;
  }
  return mod3(s);
}

static vector<int> mobius(vector<int> f) {
  int M = 0;
  while ((1u << M) < f.size()) ++M;
  for (int i = 0; i < M; ++i) {
    for (uint32_t mask = 0; mask < f.size(); ++mask) {
      if ((mask >> i) & 1u) {
        f[mask] = mod3(f[mask] + 2 * f[mask ^ (1u << i)]);
      }
    }
  }
  return f;
}

static int poly_degree(const vector<int>& c) {
  int deg = -1;
  for (uint32_t s = 0; s < c.size(); ++s)
    if (c[s] % 3) deg = max(deg, popc(s));
  return deg;
}

// Degree-1 polynomial P(x) = 1 + sum a_i x_i, a_i in {0,1,2}.
static int eval_deg1(const vector<int>& a, uint32_t x) {
  int s = 1;
  for (int i = 0; i < (int)a.size(); ++i)
    if ((x >> i) & 1u) s += a[i];
  return mod3(s);
}

struct Subspace {
  vector<uint32_t> basis;
  vector<uint32_t> elems;  // size 2^r, elems[0] = 0
};

// Largest dimension of a linear subspace contained in good (good[0] must be 1).
// Also returns one such maximum subspace. Canonical DFS, exact.
static Subspace max_good_subspace(const vector<char>& good, int M, int stop_at = 100) {
  Subspace best;
  vector<uint32_t> elems;
  elems.reserve(1u << max(0, M - 1));
  for (uint32_t x = 1; x < (1u << M); ++x)
    if (good[x]) elems.push_back(x);
  vector<uint32_t> span = {0};
  vector<uint32_t> basis;
  vector<char> inspan(1u << M, 0);
  inspan[0] = 1;
  bool done = false;
  auto dfs = [&](auto&& self, int start) -> void {
    if (done) return;
    if ((int)basis.size() > (int)best.basis.size()) {
      best.basis = basis;
      best.elems = span;
      if ((int)basis.size() >= stop_at) {
        done = true;
        return;
      }
    }
    int r = (int)basis.size();
    // crude size prune: remaining independent directions
    if (r == M) return;
    for (int i = start; i < (int)elems.size(); ++i) {
      uint32_t w = elems[i];
      if (inspan[w]) continue;
      bool ok = true;
      for (uint32_t s : span) {
        uint32_t y = w ^ s;
        if (!good[y] || (s && y < w)) {
          ok = false;
          break;
        }
      }
      if (!ok) continue;
      if (!basis.empty() && w <= basis.back()) continue;
      int old = (int)span.size();
      for (int j = 0; j < old; ++j) {
        uint32_t y = span[j] ^ w;
        span.push_back(y);
        inspan[y] = 1;
      }
      basis.push_back(w);
      self(self, i + 1);
      basis.pop_back();
      for (int j = old; j < (int)span.size(); ++j) inspan[span[j]] = 0;
      span.resize(old);
      if (done) return;
    }
  };
  dfs(dfs, 0);
  if (best.elems.empty()) best.elems = {0};
  return best;
}

// Existence only, a bit faster: stop at the first subspace of dimension >= k.
static bool has_good_dim(const vector<char>& good, int M, int k) {
  if (k <= 0) return good[0];
  auto sub = max_good_subspace(good, M, k);
  return (int)sub.basis.size() >= k;
}

static vector<char> good_of_deg1(const vector<int>& a) {
  int M = (int)a.size();
  vector<char> g(1u << M);
  for (uint32_t x = 0; x < g.size(); ++x) g[x] = eval_deg1(a, x) != 0;
  return g;
}

// Reduced degree of prod_{v in V} P(x+v), P given by its truth table.
static int product_degree(const vector<int>& table, const vector<uint32_t>& V) {
  vector<int> f(table.size(), 1);
  for (uint32_t x = 0; x < table.size(); ++x) {
    int p = 1;
    for (uint32_t v : V) p = mod3(p * table[x ^ v]);
    f[x] = p;
  }
  return poly_degree(mobius(f));
}

// Minimum degree of R with R(0)=1 and R|bad = 0.
// bad[x] = 1 when x is not a good coset of V.
static int min_certificate_degree(const vector<char>& bad) {
  int N = (int)bad.size();
  int M = 0;
  while ((1 << M) < N) ++M;
  vector<int> rows;
  rows.reserve(N);
  for (int x = 0; x < N; ++x)
    if (bad[x]) rows.push_back(x);
  // Try increasing degree. Variables are masks of popcount <= D.
  // Solve sum_{s subset x, |s|<=D} c_s = 0 for x in bad, c_empty = 1.
  for (int D = 0; D <= M; ++D) {
    vector<int> cols;
    for (int s = 0; s < N; ++s)
      if (popc(s) <= D) cols.push_back(s);
    int C = (int)cols.size();
    int R = (int)rows.size();
    // Augmented matrix (R+? ) we include the constant constraint as a row
    // on the origin only if origin is not bad. Origin equation is c_0 = 1,
    // added explicitly.
    int augR = R + 1;
    vector<vector<int>> A(augR, vector<int>(C + 1, 0));
    for (int i = 0; i < R; ++i) {
      int x = rows[i];
      for (int j = 0; j < C; ++j)
        if ((cols[j] & x) == cols[j]) A[i][j] = 1;
    }
    // c_empty = 1. empty mask is cols[0] if we enumerated in order.
    int j0 = 0;
    while (j0 < C && cols[j0] != 0) ++j0;
    A[R][j0] = 1;
    A[R][C] = 1;
    // Gaussian elimination over F3.
    int rank = 0;
    vector<int> piv(C, -1);
    for (int col = 0, row = 0; col < C && row < augR; ++col) {
      int sel = -1;
      for (int i = row; i < augR; ++i)
        if (A[i][col]) {
          sel = i;
          break;
        }
      if (sel < 0) continue;
      swap(A[sel], A[row]);
      int inv = A[row][col];  // 1 or 2; inv of 1 is 1, inv of 2 is 2 (2*2=4=1)
      if (inv == 2) {
        for (int j = col; j <= C; ++j) A[row][j] = mod3(A[row][j] * 2);
      }
      for (int i = 0; i < augR; ++i)
        if (i != row && A[i][col]) {
          int f = A[i][col];
          for (int j = col; j <= C; ++j) A[i][j] = mod3(A[i][j] + 2 * f * A[row][j]);
          // since pivot is 1, subtract f * row: f*1 = f, and -f = 2*f
          // Wait I used 2*f*pivot_row but pivot is 1, so 2*f is correct for -f.
        }
      piv[col] = row;
      ++row;
      ++rank;
    }
    bool ok = true;
    for (int i = 0; i < augR; ++i) {
      bool all0 = true;
      for (int j = 0; j < C; ++j)
        if (A[i][j]) all0 = false;
      if (all0 && A[i][C]) ok = false;
    }
    if (ok) return D;
  }
  return -1;
}

static vector<char> bad_cosets(const vector<int>& table, const vector<uint32_t>& V) {
  vector<char> bad(table.size(), 0);
  for (uint32_t x = 0; x < table.size(); ++x) {
    for (uint32_t v : V) {
      if (table[x ^ v] == 0) {
        bad[x] = 1;
        break;
      }
    }
  }
  return bad;
}

static bool linear_combo_certifies(const vector<int>& table, const vector<uint32_t>& V) {
  // Exists c_v not all making the sum identically failing:
  // sum_v c_v P(x+v) = 0 for every bad x, and != 0 at 0.
  int n = (int)V.size();
  auto bad = bad_cosets(table, V);
  // rows: bad points, columns: V, entry P(x+v)
  vector<vector<int>> A;
  for (uint32_t x = 0; x < table.size(); ++x)
    if (bad[x]) {
      vector<int> row(n);
      for (int i = 0; i < n; ++i) row[i] = table[x ^ V[i]];
      A.push_back(row);
    }
  // Require <c, val(0)> = 1, and A c = 0.
  vector<int> v0(n);
  for (int i = 0; i < n; ++i) v0[i] = table[V[i]];
  int R = (int)A.size();
  vector<vector<int>> M(R + 1, vector<int>(n + 1, 0));
  for (int i = 0; i < R; ++i)
    for (int j = 0; j < n; ++j) M[i][j] = A[i][j];
  for (int j = 0; j < n; ++j) M[R][j] = v0[j];
  M[R][n] = 1;
  int augR = R + 1;
  for (int col = 0, row = 0; col < n && row < augR; ++col) {
    int sel = -1;
    for (int i = row; i < augR; ++i)
      if (M[i][col]) {
        sel = i;
        break;
      }
    if (sel < 0) continue;
    swap(M[sel], M[row]);
    if (M[row][col] == 2)
      for (int j = col; j <= n; ++j) M[row][j] = mod3(M[row][j] * 2);
    for (int i = 0; i < augR; ++i)
      if (i != row && M[i][col]) {
        int f = M[i][col];
        for (int j = col; j <= n; ++j) M[i][j] = mod3(M[i][j] + 2 * f * M[row][j]);
      }
    ++row;
  }
  for (int i = 0; i < augR; ++i) {
    bool all0 = true;
    for (int j = 0; j < n; ++j)
      if (M[i][j]) all0 = false;
    if (all0 && M[i][n]) return false;
  }
  return true;
}

static bool square_combo_certifies(const vector<int>& table, const vector<uint32_t>& V) {
  // sum c_v P(x+v)^2. P^2 is 0 or 1.
  int n = (int)V.size();
  auto bad = bad_cosets(table, V);
  vector<vector<int>> A;
  for (uint32_t x = 0; x < table.size(); ++x)
    if (bad[x]) {
      vector<int> row(n);
      for (int i = 0; i < n; ++i) {
        int p = table[x ^ V[i]];
        row[i] = mod3(p * p);
      }
      A.push_back(row);
    }
  vector<int> v0(n);
  for (int i = 0; i < n; ++i) {
    int p = table[V[i]];
    v0[i] = mod3(p * p);
  }
  int R = (int)A.size();
  vector<vector<int>> M(R + 1, vector<int>(n + 1, 0));
  for (int i = 0; i < R; ++i)
    for (int j = 0; j < n; ++j) M[i][j] = A[i][j];
  for (int j = 0; j < n; ++j) M[R][j] = v0[j];
  M[R][n] = 1;
  int augR = R + 1;
  for (int col = 0, row = 0; col < n && row < augR; ++col) {
    int sel = -1;
    for (int i = row; i < augR; ++i)
      if (M[i][col]) {
        sel = i;
        break;
      }
    if (sel < 0) continue;
    swap(M[sel], M[row]);
    if (M[row][col] == 2)
      for (int j = col; j <= n; ++j) M[row][j] = mod3(M[row][j] * 2);
    for (int i = 0; i < augR; ++i)
      if (i != row && M[i][col]) {
        int f = M[i][col];
        for (int j = col; j <= n; ++j) M[i][j] = mod3(M[i][j] + 2 * f * M[row][j]);
      }
    ++row;
  }
  for (int i = 0; i < augR; ++i) {
    bool all0 = true;
    for (int j = 0; j < n; ++j)
      if (M[i][j]) all0 = false;
    if (all0 && M[i][n]) return false;
  }
  return true;
}

static void census_degree1(int Mmax) {
  cout << "\n== degree-1 census: min/max kappa over P(x)=1+sum a_i x_i ==\n";
  cout << "M\tcount\tminK\tmaxK\tallOnesK\tminWitness\n";
  for (int M = 1; M <= Mmax; ++M) {
    int total = 1;
    for (int i = 0; i < M; ++i) total *= 3;
    int minK = 100, maxK = 0, allOnesK = -1;
    vector<int> witness(M, 0);
    vector<int> a(M);
    for (int code = 0; code < total; ++code) {
      int t = code;
      for (int i = 0; i < M; ++i) {
        a[i] = t % 3;
        t /= 3;
      }
      auto g = good_of_deg1(a);
      // degree of this function (could drop)
      vector<int> table(1u << M);
      for (uint32_t x = 0; x < table.size(); ++x) table[x] = eval_deg1(a, x);
      int deg = poly_degree(mobius(table));
      if (deg > 1) {
        cerr << "deg1 encoding not degree <= 1\n";
        return;
      }
      if (table[0] == 0) continue;
      int k = (int)max_good_subspace(g, M).basis.size();
      if (k < minK) {
        minK = k;
        witness = a;
      }
      maxK = max(maxK, k);
      bool ones = true;
      for (int v : a)
        if (v != 1) ones = false;
      if (ones) allOnesK = k;
    }
    cout << M << "\t" << total << "\t" << minK << "\t" << maxK << "\t" << allOnesK << "\t";
    for (int v : witness) cout << v;
    cout << "\n";
  }
}

// For each M, for the minimum-kappa degree-1 witness and for all-ones,
// report product degree and certificate degree on a maximum good subspace,
// and on one codimension-1 good subspace inside it (an extendable flat).
static void certificates_on(const string& name, const vector<int>& table, int M) {
  vector<char> g(table.size());
  for (uint32_t x = 0; x < table.size(); ++x) g[x] = table[x] != 0;
  auto V = max_good_subspace(g, M);
  int r = (int)V.basis.size();
  int pdeg = product_degree(table, V.elems);
  auto bad = bad_cosets(table, V.elems);
  int outside = 0;
  for (uint32_t x = 0; x < bad.size(); ++x)
    if (!bad[x]) ++outside;
  int cdeg = -2;
  bool lin = false, sq = false;
  if (r <= 3 && M <= 7) {
    cdeg = min_certificate_degree(bad);
    lin = linear_combo_certifies(table, V.elems);
    sq = square_combo_certifies(table, V.elems);
  }
  cout << name << "\tM=" << M << "\tkappa=" << r << "\tgoodCosets=" << outside
       << "\t|V|=" << V.elems.size() << "\tprodDeg=" << pdeg
       << "\tcertDeg=" << cdeg << "\tlinearCert=" << lin << "\tsquareCert=" << sq << "\n";
  // Extendable flat: drop the last basis vector.
  if (r >= 1) {
    vector<uint32_t> basis = V.basis;
    basis.pop_back();
    vector<uint32_t> elems = {0};
    for (uint32_t b : basis) {
      int old = (int)elems.size();
      for (int i = 0; i < old; ++i) elems.push_back(elems[i] ^ b);
    }
    int p2 = product_degree(table, elems);
    auto bad2 = bad_cosets(table, elems);
    int out2 = 0;
    for (char b : bad2)
      if (!b) ++out2;
    int c2 = -2;
    bool lin2 = false, sq2 = false;
    if ((int)elems.size() <= 8 && M <= 8) {
      c2 = min_certificate_degree(bad2);
      lin2 = linear_combo_certifies(table, elems);
      sq2 = square_combo_certifies(table, elems);
    }
    cout << "  extend-from dim " << basis.size() << "\tgoodCosets=" << out2
         << "\tprodDeg=" << p2 << "\tnaive=" << (int)elems.size() << "*deg"
         << "\tcertDeg=" << c2 << "\tlinearCert=" << lin2 << "\tsquareCert=" << sq2
         << "\n";
  }
}

static vector<int> table_from_coeffs(int M, const vector<pair<uint32_t, int>>& terms) {
  vector<int> c(1u << M, 0);
  for (auto [m, v] : terms) c[m] = mod3(c[m] + v);
  vector<int> table(1u << M);
  for (uint32_t x = 0; x < table.size(); ++x) {
    int s = 0;
    for (uint32_t t = x;; t = (t - 1) & x) {
      s += c[t];
      if (t == 0) break;
    }
    table[x] = mod3(s);
  }
  return table;
}

// 0-1 valued check: among degree <= d random and structured polynomials,
// record kappa. Also every 1-F^2 for deg F <= 1.
static void valued01(int M) {
  cout << "\n== 0-1 valued separators, M=" << M << " ==\n";
  // All degree <= 1 with P(0)=1, report those with image in {0,1}.
  int total = 1;
  for (int i = 0; i < M; ++i) total *= 3;
  int seen = 0, minK = 100, maxK = 0;
  vector<int> a(M);
  for (int code = 0; code < total; ++code) {
    int t = code;
    for (int i = 0; i < M; ++i) {
      a[i] = t % 3;
      t /= 3;
    }
    bool ok = true;
    vector<char> g(1u << M);
    for (uint32_t x = 0; x < g.size(); ++x) {
      int v = eval_deg1(a, x);
      if (v == 2) ok = false;
      g[x] = v != 0;
    }
    if (!ok || eval_deg1(a, 0) == 0) continue;
    ++seen;
    int k = (int)max_good_subspace(g, M).basis.size();
    minK = min(minK, k);
    maxK = max(maxK, k);
  }
  cout << "deg<=1 and 0-1 valued: count=" << seen << " minK=" << minK << " maxK=" << maxK << "\n";
}

// Higher-degree explicit witnesses: product of linear forms on disjoint blocks,
// and a single repeated-linear power reduced through (1+sum)^{} .
static void higher_degree_witnesses() {
  cout << "\n== explicit higher-degree witnesses ==\n";
  // P = prod_{t=1}^d (1 + sum_{i in block t} x_i) on equal blocks.
  for (int d = 1; d <= 3; ++d) {
    for (int block = 1; block <= 6; ++block) {
      int M = d * block;
      if (M > 12) continue;
      vector<pair<uint32_t, int>> terms;
      // Expand the product by DFS over blocks.
      vector<int> c(1u << M, 0);
      vector<vector<int>> factors(d);
      for (int t = 0; t < d; ++t) {
        // factor = 1 + sum of block variables. Coeffs: empty -> 1, singletons -> 1.
        factors[t].assign(1u << block, 0);
        factors[t][0] = 1;
        for (int i = 0; i < block; ++i) factors[t][1u << i] = 1;
      }
      // Convolution of disjoint-variable polynomials is the product of coeffs
      // on disjoint bit ranges.
      vector<int> acc(1, 1);
      int accM = 0;
      for (int t = 0; t < d; ++t) {
        vector<int> nxt(1u << (accM + block), 0);
        for (int a = 0; a < (int)acc.size(); ++a)
          if (acc[a])
            for (int b = 0; b < (1 << block); ++b)
              if (factors[t][b])
                nxt[a | (b << accM)] = mod3(nxt[a | (b << accM)] + acc[a] * factors[t][b]);
        acc.swap(nxt);
        accM += block;
      }
      vector<int> table(1u << M);
      for (uint32_t x = 0; x < table.size(); ++x) {
        int s = 0;
        for (uint32_t t = x;; t = (t - 1) & x) {
          s += acc[t];
          if (t == 0) break;
        }
        table[x] = mod3(s);
      }
      int deg = poly_degree(acc);
      vector<char> g(table.size());
      int nnz = 0;
      for (uint32_t x = 0; x < table.size(); ++x) {
        g[x] = table[x] != 0;
        nnz += g[x];
      }
      int k = (int)max_good_subspace(g, M, 6).basis.size();
      // product-method guarantee: largest k with 2^{k-1} * deg + k <= M
      int guar = 0;
      for (int kk = 1; kk <= M; ++kk) {
        long need = (1L << (kk - 1)) * max(deg, 0) + kk;
        if (need <= M) guar = kk;
      }
      cout << "product-linear dBlocks=" << d << " block=" << block << " M=" << M
           << " deg=" << deg << " nnz=" << nnz << " kappa=" << k << " guarantee=" << guar
           << "\n";
    }
  }
}

// Along one fixed good line or plane of the all-ones polynomial, compare
// product degree with the certificate degree for every M <= 8.
static void all_ones_family(int Mmax) {
  cout << "\n== all-ones P=1+sum x_i, product vs certificate ==\n";
  for (int M = 1; M <= Mmax; ++M) {
    vector<int> a(M, 1);
    vector<int> table(1u << M);
    for (uint32_t x = 0; x < table.size(); ++x) table[x] = eval_deg1(a, x);
    certificates_on("all-ones", table, M);
  }
}

// Minimum kappa witness from the census, replayed for certificates.
static void replay_witness(int M, const vector<int>& a) {
  vector<int> table(1u << M);
  for (uint32_t x = 0; x < table.size(); ++x) table[x] = eval_deg1(a, x);
  cout << "witness coeffs ";
  for (int v : a) cout << v;
  cout << "\n";
  certificates_on("witness", table, M);
}

// Slice-rank / Cayley rank of (x,y) |-> P(x+y) over a subspace of message space.
// Rank of the matrix P(x+y) for x,y in F2^M, compared with #monomials.
static int cayley_rank(const vector<int>& table) {
  int N = (int)table.size();
  // Rank of matrix A_{x,y} = P(x^y). Because it depends on x^y, rank equals
  // the number of nonzero Fourier coefficients. Compute rank directly for N<=256.
  vector<vector<int>> A(N, vector<int>(N));
  for (int x = 0; x < N; ++x)
    for (int y = 0; y < N; ++y) A[x][y] = table[x ^ y];
  int rank = 0;
  for (int col = 0, row = 0; col < N && row < N; ++col) {
    int sel = -1;
    for (int i = row; i < N; ++i)
      if (A[i][col]) {
        sel = i;
        break;
      }
    if (sel < 0) continue;
    swap(A[sel], A[row]);
    if (A[row][col] == 2)
      for (int j = col; j < N; ++j) A[row][j] = mod3(2 * A[row][j]);
    for (int i = 0; i < N; ++i)
      if (i != row && A[i][col]) {
        int f = A[i][col];
        for (int j = col; j < N; ++j) A[i][j] = mod3(A[i][j] + 2 * f * A[row][j]);
      }
    ++row;
    ++rank;
  }
  return rank;
}

static void ranks() {
  cout << "\n== Cayley rank of P(x+y) ==\n";
  for (int M = 2; M <= 6; ++M) {
    vector<int> a(M, 1);
    vector<int> table(1u << M);
    for (uint32_t x = 0; x < table.size(); ++x) table[x] = eval_deg1(a, x);
    int deg = poly_degree(mobius(table));
    int mon = 0;
    for (int j = 0; j <= deg; ++j) {
      // C(M,j)
      int c = 1;
      for (int t = 0; t < j; ++t) c = c * (M - t) / (t + 1);
      mon += c;
    }
    cout << "all-ones M=" << M << " deg=" << deg << " monomials<=" << mon
         << " cayleyRank=" << cayley_rank(table) << "\n";
  }
}

int main() {
  ios::sync_with_stdio(false);
  cin.tie(nullptr);
  census_degree1(7);
  all_ones_family(8);
  // Replay minimum witnesses printed by the census once known: we recompute
  // them here by a second pass stored during census. The census already
  // prints coeffs; certificates_on is invoked for all-ones. For the printed
  // witness of each M, recompute kappa only (certificates below for M<=6
  // all-ones cover the flat-extension degree).
  valued01(6);
  valued01(7);
  higher_degree_witnesses();
  ranks();

  // One canonical good flat per degree-1 polynomial. The first exponential
// step is dim 2 -> naive degree 4. Compare with the boolean product degree
// and the exact minimum certificate degree.
  cout << "\n== degree-1, one maximum flat and its codim-1 subflat ==\n";
  for (int M = 3; M <= 6; ++M) {
    int total = 1;
    for (int i = 0; i < M; ++i) total *= 3;
    int minProd = 100, maxProd = -1, minCert = 100, maxCert = -1;
    int with = 0, linearHits = 0, squareHits = 0, combExt = 0;
    int minK = 100;
    vector<int> a(M);
    for (int code = 0; code < total; ++code) {
      int t = code;
      for (int i = 0; i < M; ++i) {
        a[i] = t % 3;
        t /= 3;
      }
      vector<int> table(1u << M);
      for (uint32_t x = 0; x < table.size(); ++x) table[x] = eval_deg1(a, x);
      if (table[0] == 0) continue;
      vector<char> g(table.size());
      for (uint32_t x = 0; x < table.size(); ++x) g[x] = table[x] != 0;
      auto sub = max_good_subspace(g, M);
      int r = (int)sub.basis.size();
      minK = min(minK, r);
      if (r < 2) continue;
      vector<uint32_t> basis = {sub.basis[0], sub.basis[1]};
      vector<uint32_t> V = {0, basis[0], basis[1], basis[0] ^ basis[1]};
      ++with;
      int pd = product_degree(table, V);
      minProd = min(minProd, pd);
      maxProd = max(maxProd, pd);
      auto bad = bad_cosets(table, V);
      int out = 0;
      for (char b : bad)
        if (!b) ++out;
      if (out > 4) ++combExt;
      int cd = min_certificate_degree(bad);
      minCert = min(minCert, cd);
      maxCert = max(maxCert, cd);
      if (linear_combo_certifies(table, V)) ++linearHits;
      if (square_combo_certifies(table, V)) ++squareHits;
    }
    cout << "M=" << M << " minKappa=" << minK << " polysWith2Flat=" << with
         << " prodDeg[" << minProd << "," << maxProd << "]"
         << " certDeg[" << minCert << "," << maxCert << "]"
         << " linear=" << linearHits << " square=" << squareHits
         << " combinatorialExt=" << combExt << "\n";
  }
  return 0;
}
