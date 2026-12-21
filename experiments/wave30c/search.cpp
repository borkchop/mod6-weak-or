// Wave 30C search: non-symmetric Z/6Z matching-vector families.
// Diagonal inner products 0 mod 6; off-diagonal nonzero mod 6.
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <functional>
#include <iostream>
#include <map>
#include <numeric>
#include <random>
#include <set>
#include <sstream>
#include <string>
#include <unordered_set>
#include <utility>
#include <vector>

#ifdef _OPENMP
#include <omp.h>
#endif

using namespace std;

static chrono::steady_clock::time_point g_deadline;
static bool timed_out() {
  return chrono::steady_clock::now() >= g_deadline;
}

static int mod6(int x) {
  x %= 6;
  if (x < 0) x += 6;
  return x;
}

static uint64_t binom(int n, int k) {
  if (k < 0 || k > n) return 0;
  if (k > n - k) k = n - k;
  uint64_t r = 1;
  for (int i = 1; i <= k; ++i) r = r * (n - k + i) / i;
  return r;
}

struct Type {
  int w, ui, uo, vi, vo;
};

static int ip_same(int m, const Type &t, int k) {
  int w = t.w;
  int val = k * t.ui * t.vi + (w - k) * t.ui * t.vo + (w - k) * t.uo * t.vi +
            (m - 2 * w + k) * t.uo * t.vo;
  return mod6(val);
}

static int ip_cross_uv(int m, const Type &A, const Type &B, int k) {
  // <u of A-set of weight A.w, v of B-set of weight B.w>, k = |S cap T|
  int w = A.w, z = B.w;
  int val = k * A.ui * B.vi + (w - k) * A.ui * B.vo + (z - k) * A.uo * B.vi +
            (m - w - z + k) * A.uo * B.vo;
  return mod6(val);
}

static bool self_ok(int m, const Type &t) {
  if (t.w < 0 || t.w > m) return false;
  if (ip_same(m, t, t.w) != 0) return false;
  int lo = max(0, 2 * t.w - m);
  for (int k = lo; k < t.w; ++k)
    if (ip_same(m, t, k) == 0) return false;
  return true;
}

static bool cross_ok(int m, const Type &A, const Type &B) {
  int lo = max(0, A.w + B.w - m);
  int hi = min(A.w, B.w);
  for (int k = lo; k <= hi; ++k) {
    if (ip_cross_uv(m, A, B, k) == 0) return false;
    if (ip_cross_uv(m, B, A, k) == 0) return false;
  }
  return true;
}

static void emit_type_vectors(int m, const Type &t, vector<vector<int>> &U,
                              vector<vector<int>> &V) {
  vector<int> idx(t.w);
  function<void(int, int)> rec = [&](int start, int filled) {
    if (filled == t.w) {
      vector<int> u(m, t.uo), v(m, t.vo);
      for (int i = 0; i < t.w; ++i) {
        u[idx[i]] = t.ui;
        v[idx[i]] = t.vi;
      }
      U.push_back(move(u));
      V.push_back(move(v));
      return;
    }
    for (int i = start; i <= m - (t.w - filled); ++i) {
      idx[filled] = i;
      rec(i + 1, filled + 1);
    }
  };
  rec(0, 0);
}

static bool family_ok_sample_or_full(const vector<vector<int>> &U,
                                     const vector<vector<int>> &V, bool full) {
  int M = (int)U.size();
  if (M == 0 || V.size() != U.size()) return false;
  int m = (int)U[0].size();
  auto ip = [&](int i, int j) {
    int s = 0;
    for (int k = 0; k < m; ++k) s += U[i][k] * V[j][k];
    return mod6(s);
  };
  if (!full && M > 400) {
    for (int i = 0; i < M; ++i)
      if (ip(i, i) != 0) return false;
    mt19937 rng(123);
    for (int t = 0; t < 2000; ++t) {
      int i = rng() % M, j = rng() % M;
      if (i != j && ip(i, j) == 0) return false;
    }
    return true;
  }
  for (int i = 0; i < M; ++i) {
    if (ip(i, i) != 0) return false;
    for (int j = 0; j < M; ++j)
      if (i != j && ip(i, j) == 0) return false;
  }
  return true;
}

static void unique_pairs(vector<vector<int>> &U, vector<vector<int>> &V) {
  set<pair<vector<int>, vector<int>>> seen;
  vector<vector<int>> U2, V2;
  for (size_t i = 0; i < U.size(); ++i) {
    auto key = make_pair(U[i], V[i]);
    if (seen.insert(key).second) {
      U2.push_back(U[i]);
      V2.push_back(V[i]);
    }
  }
  U.swap(U2);
  V.swap(V2);
}

struct Family {
  int m = 0;
  int M = 0;
  string name;
  string recipe;
  vector<vector<int>> U, V;
};

static Family materialize_types(int m, const vector<Type> &ts, const string &name) {
  Family f;
  f.m = m;
  f.name = name;
  ostringstream rec;
  rec << "cw";
  for (auto t : ts) {
    rec << " [" << t.w << "," << t.ui << "," << t.uo << "," << t.vi << "," << t.vo
        << "]";
    emit_type_vectors(m, t, f.U, f.V);
  }
  unique_pairs(f.U, f.V);
  f.M = (int)f.U.size();
  f.recipe = rec.str();
  return f;
}

// Rank of matrix rows x cols over prime p. mat is rows * cols, row-major.
static int rank_mod(vector<int> mat, int rows, int cols, int p) {
  int r = 0;
  vector<int> a = move(mat);
  auto at = [&](int i, int j) -> int & { return a[i * cols + j]; };
  for (int c = 0; c < cols && r < rows; ++c) {
    int piv = -1;
    for (int i = r; i < rows; ++i)
      if (mod6(at(i, c)) % p != 0) { // values already 0..p-1 expected
        piv = i;
        break;
      }
    if (piv < 0) continue;
    for (int j = 0; j < cols; ++j) swap(at(r, j), at(piv, j));
    int inv = 1;
    int pv = at(r, c) % p;
    if (p == 2) inv = 1;
    else { // p==3
      inv = (pv == 1 ? 1 : 2);
    }
    for (int j = 0; j < cols; ++j) at(r, j) = (at(r, j) * inv) % p;
    for (int i = 0; i < rows; ++i) {
      if (i == r) continue;
      int f = at(i, c) % p;
      if (!f) continue;
      for (int j = 0; j < cols; ++j) at(i, j) = (at(i, j) - f * at(r, j) % p + p) % p;
    }
    ++r;
  }
  return r;
}

static int gram_rank(const Family &f, int p) {
  int M = f.M, m = f.m;
  // Compute rank of G = U V^T by ranking the concatenated... use:
  // rank(G) <= min(rank U, rank V). Exact rank(G):
  // Factor via V rowspace.
  // Build V matrix M x m over p, compute rowspace basis, then rank of U projected.
  vector<int> V(M * m);
  for (int i = 0; i < M; ++i)
    for (int k = 0; k < m; ++k) V[i * m + k] = f.V[i][k] % p;
  // Gaussian on V to get rank and independent rows
  vector<int> a = V;
  int r = 0;
  vector<int> row_id;
  auto at = [&](int i, int j) -> int & { return a[i * m + j]; };
  vector<int> where(m, -1);
  for (int c = 0; c < m && r < M; ++c) {
    int piv = -1;
    for (int i = r; i < M; ++i)
      if (at(i, c) % p) {
        piv = i;
        break;
      }
    if (piv < 0) continue;
    for (int j = 0; j < m; ++j) swap(at(r, j), at(piv, j));
    int pv = at(r, c) % p;
    int inv = (p == 2) ? 1 : (pv == 1 ? 1 : 2);
    for (int j = 0; j < m; ++j) at(r, j) = at(r, j) * inv % p;
    for (int i = 0; i < M; ++i) {
      if (i == r) continue;
      int fct = at(i, c);
      if (!fct) continue;
      for (int j = 0; j < m; ++j) at(i, j) = (at(i, j) - fct * at(r, j) % p + p) % p;
    }
    where[c] = r;
    ++r;
  }
  // G rank equals rank of U * (projection). Compute U V^T on a sample? Exact:
  // Build matrix M x r of coordinates of V in the row basis, then G = Ucoords * Vcoords^T
  // Simpler exact method for small m: compute Gram M x M is heavy.
  // Use: rank(UV^T) = rank of (U B^T) where B is basis of rowspan(V), then times coords.
  // Get basis rows of original V corresponding to pivot rows after elimination is messy.
  // Direct: compute all inner products of U with basis of V, form M x r matrix P, rank(P).
  // Reconstruct basis by reducing original V copy.
  vector<int> orig = V;
  // Recompute RREF and track original row indices
  a = orig;
  r = 0;
  vector<int> pivrow;
  for (int c = 0; c < m && r < M; ++c) {
    int piv = -1;
    for (int i = r; i < M; ++i)
      if (at(i, c) % p) {
        piv = i;
        break;
      }
    if (piv < 0) continue;
    if (piv != r) {
      for (int j = 0; j < m; ++j) swap(at(r, j), at(piv, j));
      // also swap orig rows to keep basis originals aligned? We'll extract basis from RREF rows.
    }
    int pv = at(r, c) % p;
    int inv = (p == 2) ? 1 : (pv == 1 ? 1 : 2);
    for (int j = 0; j < m; ++j) at(r, j) = at(r, j) * inv % p;
    for (int i = 0; i < M; ++i) {
      if (i == r) continue;
      int fct = at(i, c);
      if (!fct) continue;
      for (int j = 0; j < m; ++j) at(i, j) = (at(i, j) - fct * at(r, j) % p + p) % p;
    }
    ++r;
  }
  int rv = r;
  // basis = first rv RREF rows
  vector<int> basis(rv * m);
  for (int i = 0; i < rv; ++i)
    for (int j = 0; j < m; ++j) basis[i * m + j] = at(i, j);
  // P[i, b] = <U_i, basis_b>
  vector<int> P(M * rv);
  for (int i = 0; i < M; ++i)
    for (int b = 0; b < rv; ++b) {
      int s = 0;
      for (int k = 0; k < m; ++k) s += (f.U[i][k] % p) * basis[b * m + k];
      P[i * rv + b] = s % p;
    }
  return rank_mod(P, M, rv, p);
}

static int crt_dim(const Family &f) {
  int r2 = gram_rank(f, 2);
  int r3 = gram_rank(f, 3);
  return max(r2, r3);
}

// Factor Gram over p into U' V'^T with width = rank, preserving inner products mod p.
static bool factor_mod(const Family &f, int p, vector<vector<int>> &Up,
                       vector<vector<int>> &Vp) {
  int M = f.M, m = f.m;
  // Basis of rowspan(V)
  vector<int> a(M * m);
  for (int i = 0; i < M; ++i)
    for (int k = 0; k < m; ++k) a[i * m + k] = f.V[i][k] % p;
  auto at = [&](int i, int j) -> int & { return a[i * m + j]; };
  int r = 0;
  vector<int> pivot_col;
  for (int c = 0; c < m && r < M; ++c) {
    int piv = -1;
    for (int i = r; i < M; ++i)
      if (at(i, c) % p) {
        piv = i;
        break;
      }
    if (piv < 0) continue;
    if (piv != r)
      for (int j = 0; j < m; ++j) swap(at(r, j), at(piv, j));
    int pv = at(r, c) % p;
    int inv = (p == 2) ? 1 : (pv == 1 ? 1 : 2);
    for (int j = 0; j < m; ++j) at(r, j) = at(r, j) * inv % p;
    for (int i = 0; i < M; ++i) {
      if (i == r) continue;
      int fct = at(i, c);
      if (!fct) continue;
      for (int j = 0; j < m; ++j) at(i, j) = (at(i, j) - fct * at(r, j) % p + p) % p;
    }
    pivot_col.push_back(c);
    ++r;
  }
  if (r == 0) return false;
  vector<vector<int>> basis(r, vector<int>(m));
  for (int i = 0; i < r; ++i)
    for (int j = 0; j < m; ++j) basis[i][j] = at(i, j);
  // Express each V_i in coordinates relative to basis by solving using original V and RREF
  // Since RREF basis spans rowspan, coordinates: use pivot columns of RREF.
  Up.assign(M, vector<int>(r));
  Vp.assign(M, vector<int>(r));
  for (int i = 0; i < M; ++i) {
    for (int b = 0; b < r; ++b) {
      int s = 0;
      for (int k = 0; k < m; ++k) s += (f.U[i][k] % p) * basis[b][k];
      Up[i][b] = s % p;
    }
    // coords of V_i: V_i = sum coord[b] * basis[b]
    // Read coordinates from original V using inverse of basis pivot minor.
    // Because basis is RREF, coord[b] = V_i[pivot_col[b]] after reducing V_i against basis?
    // Safer: Gaussian solve basis^T x = V_i, but basis is r x m.
    // Use: reduce a copy of V_i with the same RREF operations... easiest:
    // For RREF basis, the pivot columns form identity, so coord[b] = Vred[pivot_col[b]]
    // after applying the same elimination to V_i. Apply elimination:
    vector<int> row(m);
    for (int k = 0; k < m; ++k) row[k] = f.V[i][k] % p;
    // Forward eliminate using basis rows in order, matching how RREF was built is hard.
    // Brute: solve min-norm via Gaussian on [basis; ] 
    // r is small (<=m<=24). Solve basis^T * x = V_i overdetermined but consistent.
    // Use pivot columns: extract r x r matrix B[:, pivots], invert, multiply.
  }
  // Build pivot minor of basis
  vector<int> minor(r * r);
  for (int i = 0; i < r; ++i)
    for (int j = 0; j < r; ++j) minor[i * r + j] = basis[i][pivot_col[j]];
  // Invert minor
  vector<int> invm(r * r, 0);
  for (int i = 0; i < r; ++i) invm[i * r + i] = 1;
  vector<int> A = minor;
  auto Aat = [&](int i, int j) -> int & { return A[i * r + j]; };
  auto Iat = [&](int i, int j) -> int & { return invm[i * r + j]; };
  for (int c = 0; c < r; ++c) {
    int piv = -1;
    for (int i = c; i < r; ++i)
      if (Aat(i, c) % p) {
        piv = i;
        break;
      }
    if (piv < 0) return false;
    if (piv != c)
      for (int j = 0; j < r; ++j) {
        swap(Aat(c, j), Aat(piv, j));
        swap(Iat(c, j), Iat(piv, j));
      }
    int pv = Aat(c, c) % p;
    int inv = (p == 2) ? 1 : (pv == 1 ? 1 : 2);
    for (int j = 0; j < r; ++j) {
      Aat(c, j) = Aat(c, j) * inv % p;
      Iat(c, j) = Iat(c, j) * inv % p;
    }
    for (int i = 0; i < r; ++i) {
      if (i == c) continue;
      int fct = Aat(i, c);
      if (!fct) continue;
      for (int j = 0; j < r; ++j) {
        Aat(i, j) = (Aat(i, j) - fct * Aat(c, j) % p + p) % p;
        Iat(i, j) = (Iat(i, j) - fct * Iat(c, j) % p + p) % p;
      }
    }
  }
  for (int i = 0; i < M; ++i) {
    vector<int> rhs(r);
    for (int j = 0; j < r; ++j) rhs[j] = f.V[i][pivot_col[j]] % p;
    // V coords: basis is r x m, V = coords * basis, so coords * minor = V[pivots]
    // coords = V[pivots] * minor^{-1}
    for (int b = 0; b < r; ++b) {
      int s = 0;
      for (int j = 0; j < r; ++j) s += rhs[j] * Iat(j, b); // if Iat is minor^{-1} row-major?
      // We inverted so invm is minor^{-1}. rhs * inv? 
      // minor[i,j] = basis[i][pivot j], rows = basis index.
      // V[pivots] = coords * minor, because V = coords * basis, take pivot columns.
      // coords = V[pivots] * minor^{-1}
      Vp[i][b] = 0;
    }
    for (int b = 0; b < r; ++b) {
      int s = 0;
      for (int j = 0; j < r; ++j) s += rhs[j] * invm[j * r + b];
      Vp[i][b] = s % p;
    }
  }
  // Verify a few inner products
  auto ipp = [&](const vector<int> &u, const vector<int> &v) {
    int s = 0;
    for (size_t k = 0; k < u.size(); ++k) s += u[k] * v[k];
    return s % p;
  };
  int checks = min(M, 30);
  for (int i = 0; i < checks; ++i)
    for (int j = 0; j < checks; ++j) {
      int g0 = 0;
      for (int k = 0; k < m; ++k) g0 += (f.U[i][k] % p) * (f.V[j][k] % p);
      if ((g0 % p) != ipp(Up[i], Vp[j])) return false;
    }
  return true;
}

static int crt6(int a2, int a3) {
  // unique x mod 6 with x=a2 mod 2, x=a3 mod 3
  for (int x = 0; x < 6; ++x)
    if (x % 2 == a2 && x % 3 == a3) return x;
  return 0;
}

static bool compress_family(const Family &in, Family &out) {
  vector<vector<int>> U2, V2, U3, V3;
  if (!factor_mod(in, 2, U2, V2)) return false;
  if (!factor_mod(in, 3, U3, V3)) return false;
  int r2 = (int)U2[0].size(), r3 = (int)U3[0].size();
  int m = max(r2, r3);
  out = in;
  out.m = m;
  out.U.assign(in.M, vector<int>(m, 0));
  out.V.assign(in.M, vector<int>(m, 0));
  for (int i = 0; i < in.M; ++i)
    for (int k = 0; k < m; ++k) {
      int a2 = k < r2 ? U2[i][k] : 0;
      int a3 = k < r3 ? U3[i][k] : 0;
      int b2 = k < r2 ? V2[i][k] : 0;
      int b3 = k < r3 ? V3[i][k] : 0;
      out.U[i][k] = crt6(a2, a3);
      out.V[i][k] = crt6(b2, b3);
    }
  out.recipe = in.recipe + " | crt-compress";
  out.name = in.name + "-compress";
  return true;
}

static vector<Type> all_types(int m) {
  vector<Type> ts;
  for (int w = 0; w <= m; ++w)
    for (int ui = 0; ui < 6; ++ui)
      for (int uo = 0; uo < 6; ++uo)
        for (int vi = 0; vi < 6; ++vi)
          for (int vo = 0; vo < 6; ++vo) {
            Type t{w, ui, uo, vi, vo};
            if (self_ok(m, t)) ts.push_back(t);
          }
  return ts;
}

static Family search_cw_unions(int m, int max_clique) {
  auto ts = all_types(m);
  int n = (int)ts.size();
  vector<uint64_t> wt(n);
  for (int i = 0; i < n; ++i) wt[i] = binom(m, ts[i].w);
  // compatibility bitsets
  int words = (n + 63) / 64;
  vector<vector<uint64_t>> adj(n, vector<uint64_t>(words, 0));
  for (int i = 0; i < n; ++i) {
    for (int j = i + 1; j < n; ++j) {
      if (cross_ok(m, ts[i], ts[j])) {
        adj[i][j >> 6] |= 1ULL << (j & 63);
        adj[j][i >> 6] |= 1ULL << (i & 63);
      }
    }
  }
  auto compat = [&](int i, int j) {
    return (adj[i][j >> 6] >> (j & 63)) & 1ULL;
  };

  Family best;
  best.m = m;
  best.M = 0;

  auto consider = [&](const vector<int> &ids) {
    vector<Type> chosen;
    uint64_t raw = 0;
    for (int id : ids) {
      chosen.push_back(ts[id]);
      raw += wt[id];
    }
    if ((int)raw <= best.M) return;
    Family f = materialize_types(m, chosen, "cw-union");
    if (f.M > best.M && family_ok_sample_or_full(f.U, f.V, f.M <= 2500)) best = move(f);
  };

  // singles and greedy
  vector<int> order(n);
  iota(order.begin(), order.end(), 0);
  sort(order.begin(), order.end(), [&](int a, int b) { return wt[a] > wt[b]; });
  for (int i : order) consider({i});

  // greedy from each of top seeds
  int seeds = min(n, 80);
  for (int s = 0; s < seeds && !timed_out(); ++s) {
    vector<int> clique = {order[s]};
    for (int t : order) {
      bool ok = true;
      for (int c : clique)
        if (c == t || !compat(c, t)) {
          ok = false;
          break;
        }
      if (ok) clique.push_back(t);
      if ((int)clique.size() >= max_clique) break;
    }
    consider(clique);
  }

  // pair + third exhaustive on top types
  int top = min(n, 180);
  for (int a = 0; a < top && !timed_out(); ++a) {
    int ia = order[a];
    for (int b = a + 1; b < top && !timed_out(); ++b) {
      int ib = order[b];
      if (!compat(ia, ib)) continue;
      consider({ia, ib});
      uint64_t pair_raw = wt[ia] + wt[ib];
      for (int c = b + 1; c < top; ++c) {
        int ic = order[c];
        if (pair_raw + wt[ic] <= (uint64_t)best.M) continue;
        if (compat(ia, ic) && compat(ib, ic)) consider({ia, ib, ic});
      }
    }
  }

  // randomized greedy
  mt19937 rng(30 + m);
  for (int rep = 0; rep < 200 && !timed_out(); ++rep) {
    vector<int> perm = order;
    shuffle(perm.begin() + min(10, n), perm.end(), rng);
    vector<int> clique;
    for (int t : perm) {
      bool ok = true;
      for (int c : clique)
        if (!compat(c, t)) {
          ok = false;
          break;
        }
      if (ok) clique.push_back(t);
      if ((int)clique.size() >= max_clique) break;
    }
    consider(clique);
  }
  return best;
}

// Orbit patterns under coordinate permutations.
struct Pattern {
  int a, b;
  vector<pair<int, int>> marks; // values on marked coords
};

static vector<vector<int>> permute_marks_unique(const vector<pair<int, int>> &marks) {
  vector<int> ord(marks.size());
  iota(ord.begin(), ord.end(), 0);
  set<vector<pair<int, int>>> uniq;
  sort(ord.begin(), ord.end());
  do {
    vector<pair<int, int>> cur;
    for (int i : ord) cur.push_back(marks[i]);
    uniq.insert(cur);
  } while (next_permutation(ord.begin(), ord.end()));
  vector<vector<int>> out; // unused
  (void)out;
  // return as encoded later
  return {};
}

static void emit_pattern(int m, const Pattern &p, vector<vector<int>> &U,
                         vector<vector<int>> &V) {
  int k = (int)p.marks.size();
  vector<int> idx(k);
  // unique mark orders
  vector<int> ord(k);
  iota(ord.begin(), ord.end(), 0);
  set<vector<int>> orders;
  do {
    vector<int> key;
    for (int i : ord) {
      key.push_back(p.marks[i].first);
      key.push_back(p.marks[i].second);
    }
    orders.insert(key);
  } while (next_permutation(ord.begin(), ord.end()));

  function<void(int, int, const vector<pair<int, int>> &)> rec =
      [&](int start, int filled, const vector<pair<int, int>> &mk) {
        if (filled == k) {
          vector<int> u(m, p.a), v(m, p.b);
          for (int i = 0; i < k; ++i) {
            u[idx[i]] = mk[i].first;
            v[idx[i]] = mk[i].second;
          }
          U.push_back(move(u));
          V.push_back(move(v));
          return;
        }
        for (int i = start; i <= m - (k - filled); ++i) {
          idx[filled] = i;
          rec(i + 1, filled + 1, mk);
        }
      };
  for (auto &key : orders) {
    vector<pair<int, int>> mk;
    for (int i = 0; i < k; ++i) mk.push_back({key[2 * i], key[2 * i + 1]});
    rec(0, 0, mk);
  }
}

static bool orbit_self_ok(int m, const Pattern &p) {
  vector<vector<int>> U, V;
  emit_pattern(m, p, U, V);
  unique_pairs(U, V);
  if (U.empty()) return false;
  // full check if small, else structured sample + some pairs
  int M = (int)U.size();
  if (M <= 800) return family_ok_sample_or_full(U, V, true);
  return family_ok_sample_or_full(U, V, false);
}

static Family search_orbits(int m, int max_marks) {
  Family best;
  best.m = m;
  vector<Pattern> good;
  // backgrounds and marks
  vector<pair<int, int>> deltas;
  for (int x = 0; x < 6; ++x)
    for (int y = 0; y < 6; ++y) deltas.push_back({x, y});

  for (int a = 0; a < 6 && !timed_out(); ++a)
    for (int b = 0; b < 6; ++b) {
      Pattern p0{a, b, {}};
      if (mod6(m * a * b) == 0) {
        // constant family size 1
      }
      for (int k = 1; k <= max_marks; ++k) {
        // limit mark alphabet for larger k
        int alph = (k == 1 ? 36 : (k == 2 ? 12 : 6));
        vector<pair<int, int>> alphv;
        for (int t = 0; t < (int)deltas.size() && (int)alphv.size() < alph; ++t) {
          auto d = deltas[t];
          if (d.first == a && d.second == b) continue;
          alphv.push_back(d);
        }
        // enumerate multisets of marks of size k from alphv, small
        function<void(int, vector<pair<int, int>> &)> rec = [&](int start,
                                                                vector<pair<int, int>> &cur) {
          if (timed_out()) return;
          if ((int)cur.size() == k) {
            Pattern p{a, b, cur};
            vector<vector<int>> U, V;
            emit_pattern(m, p, U, V);
            unique_pairs(U, V);
            if (!U.empty() && family_ok_sample_or_full(U, V, U.size() <= 1200)) {
              good.push_back(p);
              if ((int)U.size() > best.M) {
                best.U = U;
                best.V = V;
                best.M = (int)U.size();
                best.name = "orbit";
                ostringstream r;
                r << "orbit bg=(" << a << "," << b << ")";
                best.recipe = r.str();
              }
            }
            return;
          }
          for (int i = start; i < (int)alphv.size(); ++i) {
            cur.push_back(alphv[i]);
            rec(i, cur); // combinations with replacement, order handled later
            cur.pop_back();
          }
        };
        vector<pair<int, int>> cur;
        rec(0, cur);
      }
    }

  // try unions of two good orbits
  int G = (int)good.size();
  int lim = min(G, 120);
  for (int i = 0; i < lim && !timed_out(); ++i)
    for (int j = i + 1; j < lim; ++j) {
      Family f;
      f.m = m;
      emit_pattern(m, good[i], f.U, f.V);
      emit_pattern(m, good[j], f.U, f.V);
      unique_pairs(f.U, f.V);
      if ((int)f.U.size() > best.M &&
          family_ok_sample_or_full(f.U, f.V, f.U.size() <= 1500)) {
        best = f;
        best.M = (int)f.U.size();
        best.name = "orbit-union";
        best.recipe = "orbit-union";
      }
    }
  return best;
}

// Dihedral action: rotations and reflections of coordinates.
static void emit_dihedral_orbit(int m, const vector<int> &u0, const vector<int> &v0,
                                vector<vector<int>> &U, vector<vector<int>> &V) {
  set<pair<vector<int>, vector<int>>> seen;
  for (int ref = 0; ref < 2; ++ref)
    for (int rot = 0; rot < m; ++rot) {
      vector<int> u(m), v(m);
      for (int i = 0; i < m; ++i) {
        int src = ref ? (rot - i + m) % m : (i + rot) % m;
        u[i] = u0[src];
        v[i] = v0[src];
      }
      auto key = make_pair(u, v);
      if (seen.insert(key).second) {
        U.push_back(move(u));
        V.push_back(move(v));
      }
    }
}

static Family search_dihedral(int m) {
  Family best;
  best.m = m;
  mt19937 rng(99 + m);
  // seeds from low weight vectors
  for (int trial = 0; trial < 400 && !timed_out(); ++trial) {
    vector<int> u(m), v(m);
    for (int i = 0; i < m; ++i) {
      u[i] = rng() % 6;
      v[i] = rng() % 6;
    }
    int s = 0;
    for (int i = 0; i < m; ++i) s += u[i] * v[i];
    if (mod6(s) != 0) continue;
    Family f;
    f.m = m;
    emit_dihedral_orbit(m, u, v, f.U, f.V);
    if (family_ok_sample_or_full(f.U, f.V, true) && (int)f.U.size() > best.M) {
      best = f;
      best.M = (int)f.U.size();
      best.name = "dihedral";
      best.recipe = "dihedral-orbit";
    }
  }
  return best;
}

// CRT bilinear codes: split m coordinates into two blocks, bilinear over F2/F3.
static Family search_crt_bilinear(int m) {
  Family best;
  best.m = m;
  if (m < 4) return best;
  int m2 = m / 2, m3 = m - m2;
  // Enumerate small subspaces via random bases
  mt19937 rng(7 + m);
  for (int trial = 0; trial < 80 && !timed_out(); ++trial) {
    int r = 1 + (trial % max(1, min(m2, 4)));
    // random binary vectors as left/right
    int count = min(1 << min(r + 2, 10), 256);
    Family f;
    f.m = m;
    set<pair<vector<int>, vector<int>>> seen;
    for (int i = 0; i < count; ++i) {
      vector<int> u(m, 0), v(m, 0);
      // left block encodes bits of i over F2 lifted 0/3? use 0/1 and 0/3 mix
      for (int k = 0; k < m2; ++k) {
        int bit = (i >> (k % 8)) & 1;
        u[k] = bit;          // F2 part
        v[k] = bit ? 0 : 1;  // complementary, diagonal 0 mod 2
      }
      for (int k = 0; k < m3; ++k) {
        int trit = (i + 3 * k + trial) % 3;
        u[m2 + k] = trit;                 // 0,1,2
        v[m2 + k] = (3 - trit) % 3;       // attempt diagonal 0 mod 3
      }
      int ip = 0;
      for (int k = 0; k < m; ++k) ip += u[k] * v[k];
      if (mod6(ip) != 0) {
        // fix last coordinate greedily
        bool fixed = false;
        for (int a = 0; a < 6 && !fixed; ++a)
          for (int b = 0; b < 6 && !fixed; ++b) {
            int ip2 = ip - u[m - 1] * v[m - 1] + a * b;
            if (mod6(ip2) == 0) {
              u[m - 1] = a;
              v[m - 1] = b;
              fixed = true;
            }
          }
        if (!fixed) continue;
      }
      auto key = make_pair(u, v);
      if (seen.insert(key).second) {
        f.U.push_back(u);
        f.V.push_back(v);
      }
    }
    // greedily keep an MV subfamily
    vector<vector<int>> U, V;
    for (size_t i = 0; i < f.U.size(); ++i) {
      bool ok = true;
      int s = 0;
      for (int k = 0; k < m; ++k) s += f.U[i][k] * f.V[i][k];
      if (mod6(s) != 0) continue;
      for (size_t j = 0; j < U.size(); ++j) {
        int s1 = 0, s2 = 0;
        for (int k = 0; k < m; ++k) {
          s1 += f.U[i][k] * V[j][k];
          s2 += U[j][k] * f.V[i][k];
        }
        if (mod6(s1) == 0 || mod6(s2) == 0) {
          ok = false;
          break;
        }
      }
      if (ok) {
        U.push_back(f.U[i]);
        V.push_back(f.V[i]);
      }
    }
    if ((int)U.size() > best.M) {
      best.U = move(U);
      best.V = move(V);
      best.M = (int)best.U.size();
      best.name = "crt-bilinear";
      best.recipe = "crt-bilinear";
    }
  }
  return best;
}

static int ip_vec(const vector<int> &u, const vector<int> &v) {
  int s = 0;
  for (size_t i = 0; i < u.size(); ++i) s += u[i] * v[i];
  return mod6(s);
}

static bool can_add(const vector<vector<int>> &U, const vector<vector<int>> &V,
                    const vector<int> &u, const vector<int> &v) {
  if (ip_vec(u, v) != 0) return false;
  for (size_t i = 0; i < U.size(); ++i) {
    if (U[i] == u && V[i] == v) return false;
    if (ip_vec(u, V[i]) == 0) return false;
    if (ip_vec(U[i], v) == 0) return false;
  }
  return true;
}

static Family load_seed(const string &path) {
  Family f;
  ifstream in(path);
  if (!in) return f;
  in >> f.m >> f.M;
  f.U.assign(f.M, vector<int>(f.m));
  f.V.assign(f.M, vector<int>(f.m));
  for (int i = 0; i < f.M; ++i)
    for (int k = 0; k < f.m; ++k) in >> f.U[i][k];
  for (int i = 0; i < f.M; ++i)
    for (int k = 0; k < f.m; ++k) in >> f.V[i][k];
  f.name = "seed";
  f.recipe = "seed";
  return f;
}

static int encode_vec(const vector<int> &u) {
  int x = 0;
  for (int i = (int)u.size() - 1; i >= 0; --i) x = x * 6 + u[i];
  return x;
}
static vector<int> decode_vec(int x, int m) {
  vector<int> u(m);
  for (int i = 0; i < m; ++i) {
    u[i] = x % 6;
    x /= 6;
  }
  return u;
}

static Family greedy_small(int m, int restarts) {
  Family best;
  best.m = m;
  int N = 1;
  for (int i = 0; i < m; ++i) N *= 6;
  mt19937 rng(1234 + m);
  vector<int> order(N);
  iota(order.begin(), order.end(), 0);
  for (int r = 0; r < restarts && !timed_out(); ++r) {
    shuffle(order.begin(), order.end(), rng);
    vector<vector<int>> U, V;
    // random start pair
    for (int ui : order) {
      auto u = decode_vec(ui, m);
      // find a partner v
      for (int step = 0; step < N; ++step) {
        int vi = (ui + 1 + step * (1 + r)) % N;
        auto v = decode_vec(vi, m);
        if (can_add(U, V, u, v)) {
          U.push_back(u);
          V.push_back(v);
          break;
        }
      }
      if ((int)U.size() > 400) break;
    }
    if ((int)U.size() > best.M) {
      best.U = U;
      best.V = V;
      best.M = (int)U.size();
      best.name = "greedy";
      best.recipe = "greedy";
    }
  }
  return best;
}

static Family insert_from_seed(const Family &seed, int budget_tries) {
  Family best = seed;
  if (seed.M == 0) return best;
  int m = seed.m;
  int N = 1;
  for (int i = 0; i < m; ++i) N *= 6;
  if (N > 300000) return best; // only small m
  mt19937 rng(2026);
  vector<vector<int>> U = seed.U, V = seed.V;
  // try random u
  for (int t = 0; t < budget_tries && !timed_out(); ++t) {
    int ui = rng() % N;
    auto u = decode_vec(ui, m);
    bool uok = true;
    for (int j = 0; j < (int)V.size(); ++j)
      if (ip_vec(u, V[j]) == 0) {
        uok = false;
        break;
      }
    if (!uok) continue;
    for (int s = 0; s < 200; ++s) {
      auto v = decode_vec(rng() % N, m);
      if (can_add(U, V, u, v)) {
        U.push_back(u);
        V.push_back(v);
        break;
      }
    }
  }
  if ((int)U.size() > best.M) {
    best.U = U;
    best.V = V;
    best.M = (int)U.size();
    best.name = "insert";
    best.recipe = "insert";
  }
  return best;
}

// Ruin-and-recreate: delete a few pairs from seed and refill.
static Family ruin_recreate(const Family &seed, int rounds) {
  Family best = seed;
  if (seed.M == 0) return best;
  int m = seed.m;
  int N = 1;
  for (int i = 0; i < m; ++i) N *= 6;
  if (N > 300000) return best;
  mt19937 rng(7);
  for (int r = 0; r < rounds && !timed_out(); ++r) {
    vector<vector<int>> U = seed.U, V = seed.V;
    int kill = 1 + rng() % 6;
    for (int k = 0; k < kill && !U.empty(); ++k) {
      int i = rng() % U.size();
      U.erase(U.begin() + i);
      V.erase(V.begin() + i);
    }
    for (int t = 0; t < 3000 && !timed_out(); ++t) {
      auto u = decode_vec(rng() % N, m);
      auto v = decode_vec(rng() % N, m);
      if (can_add(U, V, u, v)) {
        U.push_back(u);
        V.push_back(v);
      }
    }
    if ((int)U.size() > best.M && family_ok_sample_or_full(U, V, true)) {
      best.U = U;
      best.V = V;
      best.M = (int)U.size();
      best.name = "ruin";
      best.recipe = "ruin-recreate";
    }
  }
  return best;
}

// Wreath: m = blocks * blen. Pattern constant on blocks with local marks.
static Family search_wreath(int m) {
  Family best;
  best.m = m;
  for (int blen = 2; blen <= 4; ++blen) {
    if (m % blen) continue;
    int blocks = m / blen;
    // choose a subset of blocks, fill each chosen block with a local word
    for (int a = 0; a < 6 && !timed_out(); ++a)
      for (int b = 0; b < 6; ++b)
        for (int x = 0; x < 6; ++x)
          for (int y = 0; y < 6; ++y) {
            if (x == a && y == b) continue;
            for (int k = 1; k <= blocks; ++k) {
              Family f;
              f.m = m;
              vector<int> idx(k);
              function<void(int, int)> rec = [&](int start, int filled) {
                if (filled == k) {
                  vector<int> u(m, a), v(m, b);
                  for (int t = 0; t < k; ++t) {
                    int base = idx[t] * blen;
                    for (int z = 0; z < blen; ++z) {
                      u[base + z] = x;
                      v[base + z] = y;
                    }
                  }
                  f.U.push_back(move(u));
                  f.V.push_back(move(v));
                  return;
                }
                for (int i = start; i <= blocks - (k - filled); ++i) {
                  idx[filled] = i;
                  rec(i + 1, filled + 1);
                }
              };
              rec(0, 0);
              unique_pairs(f.U, f.V);
              if ((int)f.U.size() > best.M &&
                  family_ok_sample_or_full(f.U, f.V, true)) {
                best = f;
                best.M = (int)f.U.size();
                best.name = "wreath";
                best.recipe = "wreath-block";
              }
            }
          }
  }
  return best;
}

// Asymmetric tensor attempt: (u,v) tensor (u',v') fails in general; try
// u = u1 concat u2, v = v1 concat v2 (direct sum), which multiplies sizes
// only if inner products add and zero-sum is controlled. Direct sum of MV
// families is MV iff off-diagonal sums never hit 0. Rare; test small products.
static Family try_direct_sum(const Family &A, const Family &B) {
  Family f;
  if (A.M == 0 || B.M == 0) return f;
  f.m = A.m + B.m;
  // Use all pairs (i,j): size MA*MB, only if small
  if ((long long)A.M * B.M > 20000) return f;
  for (int i = 0; i < A.M; ++i)
    for (int j = 0; j < B.M; ++j) {
      vector<int> u = A.U[i], v = A.V[i];
      u.insert(u.end(), B.U[j].begin(), B.U[j].end());
      v.insert(v.end(), B.V[j].begin(), B.V[j].end());
      f.U.push_back(move(u));
      f.V.push_back(move(v));
    }
  unique_pairs(f.U, f.V);
  f.M = (int)f.U.size();
  f.name = "direct-sum";
  f.recipe = "direct-sum";
  if (!family_ok_sample_or_full(f.U, f.V, f.M <= 2000)) {
    f.M = 0;
    f.U.clear();
    f.V.clear();
  }
  return f;
}

// Kutin-style canonical family over Z/t then reduce mod 6 by a linear polynomial.
// Canonical: for vectors x in {0,1}^h of weight w, u_x = (1, x), v_x = (w, -x)? 
// Standard S-matching over Z_m: u_i · v_i = 0, u_i · v_j in S.
static Family kutin_canonical(int h, int w) {
  Family f;
  f.m = h + 1;
  vector<int> idx(w);
  function<void(int, int)> rec = [&](int start, int filled) {
    if (filled == w) {
      vector<int> u(h + 1, 0), v(h + 1, 0);
      u[0] = 1;
      v[0] = w % 6;
      for (int i = 0; i < w; ++i) {
        u[1 + idx[i]] = 1;
        v[1 + idx[i]] = 5; // -1 mod 6
      }
      f.U.push_back(move(u));
      f.V.push_back(move(v));
      return;
    }
    for (int i = start; i <= h - (w - filled); ++i) {
      idx[filled] = i;
      rec(i + 1, filled + 1);
    }
  };
  rec(0, 0);
  f.M = (int)f.U.size();
  f.name = "kutin-canonical";
  f.recipe = "kutin-canonical";
  if (!family_ok_sample_or_full(f.U, f.V, f.M <= 3000)) {
    // still return for inspection
  }
  return f;
}

static void write_family_txt(const Family &f, const string &path) {
  ofstream out(path);
  out << f.m << " " << f.M << "\n";
  for (auto &u : f.U) {
    for (int k = 0; k < f.m; ++k) out << u[k] << (k + 1 == f.m ? '\n' : ' ');
  }
  for (auto &v : f.V) {
    for (int k = 0; k < f.m; ++k) out << v[k] << (k + 1 == f.m ? '\n' : ' ');
  }
}

static void write_recipe(const Family &f, const string &path) {
  ofstream out(path);
  out << "name " << f.name << "\n";
  out << "m " << f.m << "\n";
  out << "M " << f.M << "\n";
  out << "recipe " << f.recipe << "\n";
}

int main(int argc, char **argv) {
  int seconds = 170;
  string outdir = "experiments/wave30c/out";
  string seed6 = "/tmp/wave30c/seed_m6.txt";
  string seed16 = "/tmp/wave30c/seed_m16.txt";
  for (int i = 1; i < argc; ++i) {
    string a = argv[i];
    if (a == "--seconds" && i + 1 < argc) seconds = atoi(argv[++i]);
    else if (a == "--out" && i + 1 < argc) outdir = argv[++i];
    else if (a == "--seed6" && i + 1 < argc) seed6 = argv[++i];
    else if (a == "--seed16" && i + 1 < argc) seed16 = argv[++i];
  }
  ios::sync_with_stdio(false);
  cin.tie(nullptr);
  cout.setf(std::ios::unitbuf);
  g_deadline = chrono::steady_clock::now() + chrono::seconds(seconds);
#ifdef _OPENMP
  omp_set_num_threads(min(4, omp_get_max_threads()));
#endif
  string cmd = "mkdir -p " + outdir;
  if (system(cmd.c_str()) != 0) {
    cerr << "mkdir failed\n";
    return 1;
  }

  vector<int> dims = {6, 7, 8, 12, 16, 17, 18, 20, 24};
  map<int, Family> best;
  ofstream log(outdir + "/search_log.txt");

  auto consider_best = [&](Family f) {
    if (f.M <= 0) return;
    if (!family_ok_sample_or_full(f.U, f.V, f.M <= 1800)) return;
    int m = f.m;
    if (f.M > best[m].M) {
      best[m] = f;
      cout << "BEST m=" << m << " M=" << f.M << " via " << f.name << " recipe "
           << f.recipe << "\n";
      log << "BEST m=" << m << " M=" << f.M << " via " << f.name << " recipe "
          << f.recipe << "\n";
    }
    // try compression
    if (f.M <= 20000 && f.M >= 8) {
      Family c;
      if (compress_family(f, c) && c.m < f.m && c.m > 0) {
        if (family_ok_sample_or_full(c.U, c.V, c.M <= 1800) && c.M > best[c.m].M) {
          best[c.m] = c;
          cout << "BEST m=" << c.m << " M=" << c.M << " via compress from " << f.m
               << "\n";
          log << "BEST m=" << c.m << " M=" << c.M << " via compress from " << f.m
              << "\n";
        }
      }
    }
  };

  cout << "phase cw-unions\n";
  for (int m : dims) {
    if (timed_out()) break;
    Family f = search_cw_unions(m, 6);
    cout << "cw m=" << m << " M=" << f.M << " recipe " << f.recipe << "\n";
    consider_best(f);
    // also compress the raw cw family even if sample check skipped full
    if (f.M > 0) {
      Family c;
      if (compress_family(f, c) && c.M > 0) consider_best(c);
    }
  }

  cout << "phase wreath\n";
  for (int m : dims) {
    if (timed_out()) break;
    consider_best(search_wreath(m));
  }

  cout << "phase orbits\n";
  for (int m : {6, 7, 8, 12, 16, 17}) {
    if (timed_out()) break;
    int marks = (m <= 8 ? 3 : 2);
    consider_best(search_orbits(m, marks));
  }

  cout << "phase dihedral\n";
  for (int m : {6, 7, 8, 12, 16}) {
    if (timed_out()) break;
    consider_best(search_dihedral(m));
  }

  cout << "phase crt-bilinear\n";
  for (int m : {6, 7, 8, 12, 16, 17, 18}) {
    if (timed_out()) break;
    consider_best(search_crt_bilinear(m));
  }

  cout << "phase small greedy/insert\n";
  Family s6 = load_seed(seed6);
  if (s6.M) consider_best(s6);
  if (!timed_out()) consider_best(insert_from_seed(s6, 20000));
  if (!timed_out()) consider_best(ruin_recreate(s6, 40));
  if (!timed_out()) consider_best(greedy_small(6, 8));
  if (!timed_out()) consider_best(greedy_small(7, 4));
  if (!timed_out()) consider_best(greedy_small(8, 2));

  Family s16 = load_seed(seed16);
  if (s16.M) consider_best(s16);

  cout << "phase kutin-canonical\n";
  for (int h = 6; h <= 16 && !timed_out(); ++h) {
    for (int w = 1; w <= min(5, h); ++w) {
      Family k = kutin_canonical(h, w);
      if (family_ok_sample_or_full(k.U, k.V, k.M <= 2000)) consider_best(k);
      Family c;
      if (k.M && compress_family(k, c)) consider_best(c);
    }
  }

  cout << "phase direct-sum\n";
  if (best[6].M && best[6].M < 80) {
    consider_best(try_direct_sum(best[6], best[6]));
  }

  // write outputs
  ofstream summary(outdir + "/summary.tsv");
  summary << "m\tM\tname\trecipe\n";
  int captures_hint = 0;
  map<int, int> standing = {{6, 116}, {8, 266}, {12, 1211}, {16, 6188}};
  for (auto &kv : best) {
    int m = kv.first;
    Family &f = kv.second;
    if (f.M <= 0) continue;
    summary << m << "\t" << f.M << "\t" << f.name << "\t" << f.recipe << "\n";
    write_family_txt(f, outdir + "/family_m" + to_string(m) + ".txt");
    write_recipe(f, outdir + "/recipe_m" + to_string(m) + ".txt");
    int bar = 0;
    if (standing.count(m)) bar = standing[m];
    else if (m > 16) bar = 6188; // padded m=16
    else if (m == 7) bar = 196;
    if (bar && f.M > bar) ++captures_hint;
    if (m >= 17 && f.M > 6188) {
      // already counted if bar=6188
    }
  }
  cout << "SEARCH_DONE captures_hint=" << captures_hint << "\n";
  log << "SEARCH_DONE captures_hint=" << captures_hint << "\n";
  return 0;
}
