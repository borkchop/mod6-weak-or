// Second pass: how fast does the certificate degree grow, and do 0-1
// valued polynomials avoid the degree-1 extremal examples?
// g++ -O3 -std=c++17 experiments/flat_cert_scan.cpp -o /tmp/flat_cert

#include <algorithm>
#include <cstdint>
#include <iostream>
#include <random>
#include <vector>

using namespace std;

static int mod3(int x) {
  x %= 3;
  if (x < 0) x += 3;
  return x;
}
static int popc(uint32_t x) { return __builtin_popcount(x); }

static vector<int> mobius(vector<int> f) {
  int M = 0;
  while ((1u << M) < f.size()) ++M;
  for (int i = 0; i < M; ++i)
    for (uint32_t mask = 0; mask < f.size(); ++mask)
      if ((mask >> i) & 1u) f[mask] = mod3(f[mask] + 2 * f[mask ^ (1u << i)]);
  return f;
}

static int poly_degree(const vector<int>& c) {
  int deg = -1;
  for (uint32_t s = 0; s < c.size(); ++s)
    if (c[s]) deg = max(deg, popc(s));
  return deg;
}

static int eval_c(const vector<int>& c, uint32_t x) {
  int s = 0;
  for (uint32_t t = x;; t = (t - 1) & x) {
    s += c[t];
    if (!t) break;
  }
  return mod3(s);
}

// Canonical search. If stop_at > 0, return the first good subspace of that
// dimension (its basis) or empty if none. If stop_at == 0, return a maximum one.
static vector<uint32_t> find_subspace(const vector<char>& good, int M, int stop_at) {
  vector<uint32_t> elems;
  for (uint32_t x = 1; x < (1u << M); ++x)
    if (good[x]) elems.push_back(x);
  vector<uint32_t> span = {0};
  vector<uint32_t> basis, best;
  vector<char> inspan(1u << M, 0);
  inspan[0] = 1;
  bool done = false;
  auto dfs = [&](auto&& self, int start) -> void {
    if (done) return;
    if ((int)basis.size() > (int)best.size()) best = basis;
    if (stop_at && (int)basis.size() >= stop_at) {
      done = true;
      return;
    }
    for (int i = start; i < (int)elems.size(); ++i) {
      uint32_t w = elems[i];
      if (inspan[w]) continue;
      if (!basis.empty() && w <= basis.back()) continue;
      bool ok = true;
      for (uint32_t s : span) {
        uint32_t y = w ^ s;
        if (!good[y] || (s && y < w)) {
          ok = false;
          break;
        }
      }
      if (!ok) continue;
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
  return best;
}

static int kappa_of(const vector<char>& good, int M, int cap) {
  return (int)find_subspace(good, M, cap).size();
}

static int product_degree(const vector<int>& table, const vector<uint32_t>& basis) {
  vector<uint32_t> V = {0};
  for (uint32_t b : basis) {
    int old = (int)V.size();
    for (int i = 0; i < old; ++i) V.push_back(V[i] ^ b);
  }
  vector<int> f(table.size(), 1);
  for (uint32_t x = 0; x < table.size(); ++x) {
    int p = 1;
    for (uint32_t v : V) p = mod3(p * table[x ^ v]);
    f[x] = p;
  }
  return poly_degree(mobius(std::move(f)));
}

static int guarantee(int M, int deg) {
  int g = 0;
  if (deg < 0) return M;
  for (int k = 1; k <= M; ++k) {
    long long need = (1LL << (k - 1)) * deg + k;
    if (need <= M) g = k;
  }
  return g;
}

static vector<int> random_poly_table(int M, int deg, mt19937& rng, bool zero_const) {
  vector<int> c(1u << M, 0);
  uniform_int_distribution<int> bit(0, 2);
  for (uint32_t s = 0; s < c.size(); ++s) {
    int pc = popc(s);
    if (pc == 0) {
      c[s] = zero_const ? 0 : 1;
      continue;
    }
    if (pc <= deg) c[s] = bit(rng);
  }
  vector<int> table(1u << M);
  for (uint32_t x = 0; x < table.size(); ++x) table[x] = eval_c(c, x);
  return table;
}

static void scan_degree1_product(int M, int r) {
  int total = 1;
  for (int i = 0; i < M; ++i) total *= 3;
  int maxProd = -1, seen = 0, atNaive = 0;
  vector<int> a(M);
  for (int code = 0; code < total; ++code) {
    int t = code;
    for (int i = 0; i < M; ++i) {
      a[i] = t % 3;
      t /= 3;
    }
    vector<int> table(1u << M);
    vector<char> g(1u << M);
    for (uint32_t x = 0; x < table.size(); ++x) {
      int s = 1;
      for (int i = 0; i < M; ++i)
        if ((x >> i) & 1u) s += a[i];
      table[x] = mod3(s);
      g[x] = table[x] != 0;
    }
    // Collect every good r-flat? Too many when P is easy. Track only the
    // maximum product degree, and stop walking a poly once naive degree is hit.
    vector<uint32_t> elems;
    for (uint32_t x = 1; x < (1u << M); ++x)
      if (g[x]) elems.push_back(x);
    int local = -1;
    vector<uint32_t> span, basis;
    vector<char> inspan(1u << M, 0);
    inspan[0] = 1;
    span = {0};
    bool done = false;
    auto dfs = [&](auto&& self, int start) -> void {
      if (done) return;
      if ((int)basis.size() == r) {
        int pd = product_degree(table, basis);
        local = max(local, pd);
        ++seen;
        if (pd >= (1 << r)) atNaive++;
        // Lex-first good flat only. The maximum is taken across polynomials.
        done = true;
        return;
      }
      if ((int)basis.size() > r) return;
      for (int i = start; i < (int)elems.size(); ++i) {
        uint32_t w = elems[i];
        if (inspan[w]) continue;
        if (!basis.empty() && w <= basis.back()) continue;
        bool ok = true;
        for (uint32_t s : span) {
          uint32_t y = w ^ s;
          if (!g[y] || (s && y < w)) {
            ok = false;
            break;
          }
        }
        if (!ok) continue;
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
    maxProd = max(maxProd, local);
  }
  cout << "deg1 M=" << M << " r=" << r << " maxProdDeg=" << maxProd
       << " naive=" << (1 << r) << " flatsSeen=" << seen << " hitNaive=" << atNaive << "\n";
}

static void random_general(int M, int deg, int samples, int capK) {
  mt19937 rng(17122603 + M * 20 + deg);
  int maxGap = -100, minK = 100, maxProd3 = -1;
  cout << "random deg<=" << deg << " M=" << M << " samples=" << samples << "\n";
  for (int s = 0; s < samples; ++s) {
    auto table = random_poly_table(M, deg, rng, false);
    if (table[0] == 0) continue;
    int d = poly_degree(mobius(table));
    vector<char> g(table.size());
    for (uint32_t x = 0; x < table.size(); ++x) g[x] = table[x] != 0;
    int k = kappa_of(g, M, capK);
    minK = min(minK, k);
    int gtee = guarantee(M, d);
    maxGap = max(maxGap, k - gtee);
    if (k >= 3) {
      auto basis = find_subspace(g, M, 3);
      if ((int)basis.size() >= 3) {
        basis.resize(3);
        maxProd3 = max(maxProd3, product_degree(table, basis));
      }
    }
  }
  cout << "  minKappaSeen=" << minK << " max(kappa-guarantee)=" << maxGap
       << " maxProdDegOnSome3Flat=" << maxProd3 << " naive3=" << 8 * deg << "\n";
}

static void random_square(int M, int b, int samples, int capK) {
  mt19937 rng(4242 + M * 17 + b);
  cout << "P=1-F^2 degF<=" << b << " M=" << M << " samples=" << samples << "\n";
  int minK = 100, maxDeg = -1, minRatioNum = 100, minRatioDen = 1;
  int worse = 0, better = 0, equal = 0;
  int maxProd = -1;
  for (int s = 0; s < samples; ++s) {
    auto F = random_poly_table(M, b, rng, true);
    vector<int> table(F.size());
    bool image01 = true;
    for (uint32_t x = 0; x < F.size(); ++x) {
      int v = F[x];
      table[x] = mod3(1 - v * v);
      if (table[x] == 2) image01 = false;
    }
    if (!image01 || table[0] == 0) {
      cout << "  unexpected image\n";
      return;
    }
    int d = poly_degree(mobius(table));
    maxDeg = max(maxDeg, d);
    vector<char> g(table.size());
    for (uint32_t x = 0; x < table.size(); ++x) g[x] = table[x] != 0;
    int k = kappa_of(g, M, capK);
    minK = min(minK, k);
    int gtee = guarantee(M, max(d, 0));
    if (k > gtee) ++better;
    else if (k == gtee) ++equal;
    else ++worse;
    if (k >= 2) {
      auto basis = find_subspace(g, M, min(k, 3));
      if ((int)basis.size() >= 2) {
        // product degree on a 2-flat inside
        vector<uint32_t> b2 = {basis[0], basis[1]};
        maxProd = max(maxProd, product_degree(table, b2));
      }
    }
    (void)minRatioNum;
    (void)minRatioDen;
  }
  cout << "  minKappa=" << minK << " maxDegP=" << maxDeg
       << " kappa>guar " << better << " = " << equal << " < " << worse
       << " maxProdOn2Flat=" << maxProd << "\n";
}

// Exhaustive 0-1 image among degree <= d, constant term 1, small M.
static void exhaustive_01(int M, int d) {
  vector<uint32_t> mons;
  for (uint32_t s = 1; s < (1u << M); ++s)
    if (popc(s) <= d) mons.push_back(s);
  int n = (int)mons.size();
  long long total = 1;
  for (int i = 0; i < n; ++i) total *= 3;
  cout << "exhaustive 0-1, M=" << M << " deg<=" << d << " freeCoeffs=" << n
       << " space=" << total << "\n";
  if (total > 20000000) {
    cout << "  skip, too big\n";
    return;
  }
  int count = 0, minK = 100, maxK = 0;
  vector<int> assign(n);
  for (long long code = 0; code < total; ++code) {
    long long t = code;
    for (int i = 0; i < n; ++i) {
      assign[i] = (int)(t % 3);
      t /= 3;
    }
    vector<int> c(1u << M, 0);
    c[0] = 1;
    for (int i = 0; i < n; ++i) c[mons[i]] = assign[i];
    bool ok = true;
    vector<char> g(1u << M);
    for (uint32_t x = 0; x < (1u << M); ++x) {
      int v = eval_c(c, x);
      if (v == 2) {
        ok = false;
        break;
      }
      g[x] = v != 0;
    }
    if (!ok) continue;
    ++count;
    int k = kappa_of(g, M, M);
    minK = min(minK, k);
    maxK = max(maxK, k);
  }
  cout << "  count=" << count << " minK=" << minK << " maxK=" << maxK << "\n";
}

int main() {
  cout << "== max reduced product degree, every degree-1 P ==\n";
  scan_degree1_product(5, 2);
  scan_degree1_product(6, 2);
  scan_degree1_product(6, 3);
  scan_degree1_product(7, 3);

  cout << "\n== random unrestricted polynomials ==\n";
  random_general(7, 2, 40, 5);
  random_general(8, 2, 30, 5);
  random_general(8, 3, 20, 5);

  cout << "\n== random 0-1 separators 1-F^2 ==\n";
  random_square(8, 1, 40, 6);
  random_square(8, 2, 30, 6);
  random_square(10, 2, 15, 6);
  random_square(9, 3, 10, 5);

  cout << "\n== exhaustive 0-1 low degree ==\n";
  exhaustive_01(4, 2);
  exhaustive_01(4, 3);
  exhaustive_01(5, 2);
  return 0;
}
