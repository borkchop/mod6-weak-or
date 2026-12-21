// Build Z/6Z matching-vector families from the residue-class orbit core
// together with one explicit off-orbit shell.
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <set>
#include <string>
#include <vector>
using namespace std;

static inline int mod6(int x) {
  x %= 6;
  return x < 0 ? x + 6 : x;
}

struct Pattern {
  int a, b;
  vector<pair<int, int>> marks;
};

static vector<Pattern> patterns_for(int m) {
  switch (m % 6) {
    case 0:
      return {{0, 5, {{1, 1}, {1, 1}, {1, 1}, {1, 1}, {1, 1}}},
              {2, 5, {{1, 1}, {1, 1}, {1, 1}}},
              {3, 2, {{1, 1}, {4, 4}}},
              {1, 5, {{1, 2}, {1, 2}}},
              {1, 1, {}}};
    case 1:
      return {{0, 5, {{1, 1}, {1, 1}, {1, 1}, {1, 1}, {1, 1}}},
              {1, 4, {{1, 1}, {1, 1}, {5, 5}}},
              {2, 1, {{1, 3}}}};
    case 2:
      return {{2, 5, {{1, 1}, {1, 1}, {1, 1}, {1, 1}, {1, 1}}},
              {3, 0, {{1, 1}, {1, 1}, {5, 5}}},
              {3, 1, {{1, 2}, {1, 2}}}};
    case 3:
      return {{0, 5, {{1, 1}, {1, 1}, {1, 1}, {1, 1}, {1, 1}}},
              {5, 4, {{1, 1}, {1, 1}, {5, 5}}},
              {1, 1, {{3, 3}}}};
    case 4:
      return {{0, 5, {{1, 1}, {1, 1}, {1, 1}, {1, 1}, {1, 1}}},
              {5, 5, {{1, 1}, {1, 1}, {1, 1}, {1, 1}}}};
    default:
      return {{1, 2, {{1, 1}, {1, 1}, {1, 1}, {1, 1}, {1, 1}}},
              {2, 5, {{1, 1}, {1, 1}, {5, 5}}}};
  }
}

static void rec_comb(int m, int k, int start, vector<int> &pos, const Pattern &p,
                     const vector<vector<pair<int, int>>> &orders,
                     vector<vector<int>> &U, vector<vector<int>> &V) {
  if ((int)pos.size() == k) {
    for (const auto &ord : orders) {
      vector<int> u(m, p.a), v(m, p.b);
      for (size_t i = 0; i < pos.size(); ++i) {
        u[pos[i]] = mod6(p.a + ord[i].first);
        v[pos[i]] = mod6(p.b + ord[i].second);
      }
      U.push_back(move(u));
      V.push_back(move(v));
    }
    return;
  }
  for (int x = start; x < m; ++x) {
    pos.push_back(x);
    rec_comb(m, k, x + 1, pos, p, orders, U, V);
    pos.pop_back();
  }
}

static void build_orbit(int m, vector<vector<int>> &U, vector<vector<int>> &V) {
  U.clear();
  V.clear();
  set<pair<vector<int>, vector<int>>> seen;
  for (const auto &p : patterns_for(m)) {
    vector<pair<int, int>> marks = p.marks;
    sort(marks.begin(), marks.end());
    vector<vector<pair<int, int>>> orders;
    do {
      orders.push_back(marks);
    } while (next_permutation(marks.begin(), marks.end()));
    vector<vector<int>> TU, TV;
    vector<int> pos;
    rec_comb(m, (int)p.marks.size(), 0, pos, p, orders, TU, TV);
    for (size_t i = 0; i < TU.size(); ++i) {
      auto key = make_pair(TU[i], TV[i]);
      if (seen.insert(key).second) {
        U.push_back(TU[i]);
        V.push_back(TV[i]);
      }
    }
  }
}

static bool solve_f2(int m, const vector<uint32_t> &L, const vector<int> &rhs,
                     uint32_t &sol) {
  int n = (int)L.size();
  vector<uint32_t> A = L;
  vector<int> b = rhs;
  vector<int> where(m, -1);
  int row = 0;
  for (int col = 0; col < m && row < n; ++col) {
    int sel = -1;
    for (int i = row; i < n; ++i)
      if ((A[i] >> col) & 1u) {
        sel = i;
        break;
      }
    if (sel < 0) continue;
    swap(A[sel], A[row]);
    swap(b[sel], b[row]);
    where[col] = row;
    for (int i = 0; i < n; ++i)
      if (i != row && ((A[i] >> col) & 1u)) {
        A[i] ^= A[row];
        b[i] ^= b[row];
      }
    ++row;
  }
  for (int i = 0; i < n; ++i)
    if (A[i] == 0 && b[i]) return false;
  sol = 0;
  for (int col = 0; col < m; ++col)
    if (where[col] != -1 && b[where[col]]) sol |= (1u << col);
  return true;
}

// For m ≡ 5 (mod 6), add m pairs with left coordinates in {0,1} and right
// coordinates in {2,5}. The zero set of each left vector is a 2-set: the star
// of pairs through coordinate 0, plus the pair {1,2}.
static bool add_shell_mod5(int m, vector<vector<int>> &U, vector<vector<int>> &V) {
  if (m < 5 || m > 31) return false;
  uint32_t full = (1u << m) - 1;
  vector<uint32_t> zeros;
  for (int k = 1; k < m; ++k) zeros.push_back(1u | (1u << k));
  zeros.push_back((1u << 1) | (1u << 2));
  int s = (int)zeros.size();
  vector<uint32_t> L(s);
  for (int i = 0; i < s; ++i) L[i] = full ^ zeros[i];
  vector<uint32_t> rights(s);
  vector<char> used(1u << m, 0);
  vector<int> free_cols, where(m, -1);
  {
    vector<uint32_t> A = L;
    int row = 0;
    for (int col = 0; col < m && row < s; ++col) {
      int sel = -1;
      for (int i = row; i < s; ++i)
        if ((A[i] >> col) & 1u) {
          sel = i;
          break;
        }
      if (sel < 0) {
        free_cols.push_back(col);
        continue;
      }
      swap(A[sel], A[row]);
      where[col] = row;
      for (int i = 0; i < s; ++i)
        if (i != row && ((A[i] >> col) & 1u)) A[i] ^= A[row];
      ++row;
    }
    for (int col = 0; col < m; ++col)
      if (where[col] < 0 &&
          find(free_cols.begin(), free_cols.end(), col) == free_cols.end())
        free_cols.push_back(col);
  }
  if ((int)free_cols.size() > 12) return false;
  for (int j = 0; j < s; ++j) {
    vector<int> rhs(s);
    for (int i = 0; i < s; ++i) rhs[i] = (i == j) ? 0 : 1;
    uint32_t base;
    if (!solve_f2(m, L, rhs, base)) return false;
    bool found = false;
    uint32_t limit = 1u << free_cols.size();
    for (uint32_t mask = 0; mask < limit && !found; ++mask) {
      uint32_t cand = base;
      for (size_t t = 0; t < free_cols.size(); ++t)
        if (mask & (1u << t)) cand ^= (1u << free_cols[t]);
      bool ok = true;
      for (int i = 0; i < s; ++i) {
        int parity = __builtin_parity(L[i] & cand);
        int want = (i == j) ? 0 : 1;
        if (parity != want) {
          ok = false;
          break;
        }
      }
      if (ok && !used[cand]) {
        rights[j] = cand;
        used[cand] = 1;
        found = true;
      }
    }
    if (!found) return false;
  }
  for (int j = 0; j < s; ++j) {
    vector<int> u(m), v(m);
    for (int k = 0; k < m; ++k) {
      u[k] = ((L[j] >> k) & 1u) ? 1 : 0;
      v[k] = ((rights[j] >> k) & 1u) ? 5 : 2;
    }
    U.push_back(u);
    V.push_back(v);
  }
  return true;
}

// For m ≡ 0 (mod 6) and m >= 12, add m pairs. Fix anchor m-1.
// For each p != anchor: left is 1 everywhere except 2 at p; right is 3
// everywhere except 2 at p and at the anchor.
// One further pair: left is 3 everywhere except 1 at the anchor; right is 3
// everywhere except 1 at anchor-1.
static void add_shell_mod0(int m, vector<vector<int>> &U, vector<vector<int>> &V) {
  int anchor = m - 1;
  for (int p = 0; p < m; ++p) {
    if (p == anchor) continue;
    vector<int> u(m, 1), v(m, 3);
    u[p] = 2;
    v[p] = 2;
    v[anchor] = 2;
    U.push_back(u);
    V.push_back(v);
  }
  vector<int> u(m, 3), v(m, 3);
  u[anchor] = 1;
  v[anchor - 1] = 1;
  U.push_back(u);
  V.push_back(v);
}

static void write_family(const string &path, int m, const vector<vector<int>> &U,
                         const vector<vector<int>> &V) {
  FILE *f = fopen(path.c_str(), "w");
  if (!f) {
    perror(path.c_str());
    exit(1);
  }
  fprintf(f, "%d %d\n", m, (int)U.size());
  for (const auto &row : U) {
    for (int x : row) fprintf(f, "%d ", x);
    fprintf(f, "\n");
  }
  for (const auto &row : V) {
    for (int x : row) fprintf(f, "%d ", x);
    fprintf(f, "\n");
  }
  fclose(f);
}

static long long orbit_size_formula(int m) {
  auto binom = [](int n, int k) -> long long {
    if (k < 0 || k > n) return 0;
    if (k > n - k) k = n - k;
    long long r = 1;
    for (int i = 1; i <= k; ++i) r = r * (n - k + i) / i;
    return r;
  };
  switch (m % 6) {
    case 0:
      return binom(m, 5) + binom(m, 3) + 3 * binom(m, 2) + 1;
    case 1:
      return binom(m, 5) + 3 * binom(m, 3) + m;
    case 2:
      return binom(m, 5) + 3 * binom(m, 3) + binom(m, 2);
    case 3:
      return binom(m, 5) + 3 * binom(m, 3) + m;
    case 4:
      return binom(m, 5) + binom(m, 4);
    default:
      return binom(m, 5) + 3 * binom(m, 3);
  }
}

int main(int argc, char **argv) {
  string outdir = argc > 1 ? argv[1] : "experiments/wave43c";
  vector<int> dims = {12, 16, 17, 18, 20, 24, 30, 36};
  printf("m orbit shell M log2M_over_sqrtm\n");
  for (int m : dims) {
    vector<vector<int>> U, V;
    build_orbit(m, U, V);
    long long orbit = (long long)U.size();
    if (orbit != orbit_size_formula(m)) {
      fprintf(stderr, "orbit size mismatch m=%d got=%lld formula=%lld\n", m, orbit,
              orbit_size_formula(m));
      return 1;
    }
    int shell = 0;
    if (m % 6 == 0 && m >= 12) {
      add_shell_mod0(m, U, V);
      shell = m;
    } else if (m % 6 == 5) {
      size_t before = U.size();
      if (!add_shell_mod5(m, U, V)) {
        fprintf(stderr, "mod5 shell failed m=%d\n", m);
        return 1;
      }
      shell = (int)(U.size() - before);
    }
    double ratio = log2((double)U.size()) / sqrt((double)m);
    printf("%d %lld %d %zu %.6f\n", m, orbit, shell, U.size(), ratio);
    if (m <= 24) {
      string path = outdir + "/family_m" + to_string(m) + ".txt";
      write_family(path, m, U, V);
    }
  }

  printf("ASYMPTOTIC\n");
  for (int m : {1000, 10000, 100000, 1000000}) {
    // |F(m)| = Theta(m^5), and each attached shell has size O(m).
    double log2M = 5.0 * log2((double)m) - log2(120.0);
    double ratio = log2M / sqrt((double)m);
    printf("m=%d log2M_over_sqrtm=%.6e\n", m, ratio);
  }
  printf("LIMIT 0\n");
  return 0;
}
