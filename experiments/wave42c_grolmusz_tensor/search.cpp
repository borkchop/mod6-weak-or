// Wave 42C: asymmetric (2^a, 3^b) Grolmusz linearizations, tensor lifts,
// and direct lifts of finite Z/6Z matching-vector seeds.
//
// Compile:
//   g++ -O3 -march=native -fopenmp -std=c++17 -o search search.cpp
//
// A family is matching when <u_i, v_i> = 0 and <u_i, v_j> != 0 (mod 6)
// for i != j. Standing comparisons used by this wave:
//   m=6 -> 124, m=17 -> 8228, m=18 -> 9844, m=20 -> 19114, m=24 -> 44853.

#include <algorithm>
#include <array>
#include <atomic>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <functional>
#include <map>
#include <numeric>
#include <random>
#include <set>
#include <string>
#include <tuple>
#include <unordered_set>
#include <utility>
#include <vector>

#ifdef _OPENMP
#include <omp.h>
#endif

using namespace std;

static const int STANDING[][2] = {{6, 124}, {17, 8228}, {18, 9844}, {20, 19114}, {24, 44853}};

static int standing_of(int m) {
  for (auto &r : STANDING)
    if (r[0] == m) return r[1];
  return -1;
}

static int mod6(int x) {
  x %= 6;
  return x < 0 ? x + 6 : x;
}

static int modp(long long x, int p) {
  int r = int(x % p);
  return r < 0 ? r + p : r;
}

static long long binom_ll(int n, int k) {
  if (k < 0 || n < 0 || k > n) return 0;
  if (k > n - k) k = n - k;
  long long r = 1;
  for (int i = 1; i <= k; ++i) r = r * (n - k + i) / i;
  return r;
}

static int binom_mod_prime(int n, int k, int p) {
  if (k < 0 || k > n || n < 0) return 0;
  int res = 1;
  while (n > 0 || k > 0) {
    int ni = n % p, ki = k % p;
    if (ki > ni) return 0;
    int num = 1, den = 1;
    for (int i = 1; i <= ki; ++i) {
      num *= (ni - ki + i);
      den *= i;
    }
    res = int((1LL * res * (num / den)) % p);
    n /= p;
    k /= p;
  }
  return res;
}

// ---------- families ----------

struct Family {
  int m = 0;
  vector<vector<uint8_t>> U, V;
  string tag;
};

static int ip_of(const vector<uint8_t> &u, const vector<uint8_t> &v) {
  int s = 0;
  for (size_t k = 0; k < u.size(); ++k) s += int(u[k]) * int(v[k]);
  return mod6(s);
}

static bool check_mv(const Family &f, int *bi = nullptr, int *bj = nullptr) {
  int M = (int)f.U.size();
  if (M == 0 || (int)f.V.size() != M) return false;
  for (int i = 0; i < M; ++i) {
    if ((int)f.U[i].size() != f.m || (int)f.V[i].size() != f.m) return false;
    if (ip_of(f.U[i], f.V[i]) != 0) {
      if (bi) *bi = i;
      if (bj) *bj = i;
      return false;
    }
  }
  atomic<int> bad{0};
  atomic<int> bi_a{-1}, bj_a{-1};
#pragma omp parallel for schedule(dynamic, 16)
  for (int i = 0; i < M; ++i) {
    if (bad.load()) continue;
    for (int j = 0; j < M; ++j) {
      if (i == j) continue;
      if (ip_of(f.U[i], f.V[j]) == 0) {
        int expected = 0;
        if (bad.compare_exchange_strong(expected, 1)) {
          bi_a.store(i);
          bj_a.store(j);
        }
        break;
      }
    }
  }
  if (bad.load()) {
    if (bi) *bi = bi_a.load();
    if (bj) *bj = bj_a.load();
    return false;
  }
  return true;
}

static bool load_family(const string &path, Family &f) {
  ifstream in(path);
  if (!in) return false;
  int M;
  string tag;
  if (!(in >> f.m >> M >> tag)) return false;
  f.tag = tag;
  f.U.assign(M, vector<uint8_t>(f.m));
  f.V.assign(M, vector<uint8_t>(f.m));
  for (int i = 0; i < M; ++i)
    for (int k = 0; k < f.m; ++k) {
      int x;
      if (!(in >> x)) return false;
      f.U[i][k] = (uint8_t)x;
    }
  for (int i = 0; i < M; ++i)
    for (int k = 0; k < f.m; ++k) {
      int x;
      if (!(in >> x)) return false;
      f.V[i][k] = (uint8_t)x;
    }
  return true;
}

static void write_family(const string &path, const Family &f) {
  ofstream out(path);
  out << f.m << " " << f.U.size() << " " << (f.tag.empty() ? "fam" : f.tag) << "\n";
  for (auto &u : f.U) {
    for (int k = 0; k < f.m; ++k) out << int(u[k]) << (k + 1 == f.m ? '\n' : ' ');
  }
  for (auto &v : f.V) {
    for (int k = 0; k < f.m; ++k) out << int(v[k]) << (k + 1 == f.m ? '\n' : ' ');
  }
}

static int residue_mask(const Family &f) {
  int mask = 0;
  int M = (int)f.U.size();
  for (int i = 0; i < M; ++i)
    for (int j = 0; j < M; ++j)
      if (i != j) mask |= 1 << ip_of(f.U[i], f.V[j]);
  return mask;
}

// ---------- translated orbits ----------

struct Pattern {
  int a = 0, b = 0;
  vector<pair<int, int>> marks;  // deltas added to the background
  bool operator==(const Pattern &o) const {
    return a == o.a && b == o.b && marks == o.marks;
  }
};

static int orbit_weight(int m, vector<pair<int, int>> marks) {
  sort(marks.begin(), marks.end());
  long long w = 1;
  int run = 0;
  for (int i = 0; i < (int)marks.size(); ++i) {
    run = (i && marks[i] == marks[i - 1]) ? run + 1 : 1;
    w = w * (m - i) / run;
  }
  return (int)w;
}

static int disjoint_dot(const Pattern &p, const Pattern &q, int m) {
  int v = m * p.a * q.b;
  for (auto mk : p.marks) v += mk.first * q.b;
  for (auto mk : q.marks) v += mk.second * p.a;
  return v;
}

static bool overlaps_ok(const Pattern &p, const Pattern &q, int i, int used, int v, bool same) {
  const auto &pm = p.marks;
  const auto &qm = q.marks;
  if (i == (int)pm.size()) {
    if (same) return true;
    return mod6(v) != 0;
  }
  if (!overlaps_ok(p, q, i + 1, used, v, false)) return false;
  for (int j = 0; j < (int)qm.size(); ++j) {
    if (used & (1 << j)) continue;
    int delta = pm[i].first * qm[j].second;
    bool nsame = same && pm[i] == qm[j];
    if (!overlaps_ok(p, q, i + 1, used | (1 << j), v + delta, nsame)) return false;
  }
  return true;
}

static bool pair_safe(const Pattern &p, const Pattern &q, int m) {
  bool same = (p == q);
  return overlaps_ok(p, q, 0, 0, disjoint_dot(p, q, m), same);
}

static bool self_ok(const Pattern &p, int m) {
  int diag = disjoint_dot(p, p, m);
  for (auto mk : p.marks) diag += mk.first * mk.second;
  if (mod6(diag) != 0) return false;
  return pair_safe(p, p, m);
}

static void materialize_pattern(int m, const Pattern &p, Family &f) {
  vector<pair<int, int>> marks = p.marks;
  sort(marks.begin(), marks.end());
  set<vector<pair<int, int>>> orders;
  do {
    orders.insert(marks);
  } while (next_permutation(marks.begin(), marks.end()));

  int k = (int)p.marks.size();
  vector<int> pos(k);
  function<void(int, int)> rec = [&](int idx, int start) {
    if (idx == k) {
      for (auto &ord : orders) {
        vector<uint8_t> u(m, (uint8_t)p.a), v(m, (uint8_t)p.b);
        for (int t = 0; t < k; ++t) {
          u[pos[t]] = (uint8_t)mod6(p.a + ord[t].first);
          v[pos[t]] = (uint8_t)mod6(p.b + ord[t].second);
        }
        f.U.push_back(move(u));
        f.V.push_back(move(v));
      }
      return;
    }
    for (int x = start; x <= m - (k - idx); ++x) {
      pos[idx] = x;
      rec(idx + 1, x + 1);
    }
  };
  rec(0, 0);
}

static Family materialize_union(int m, const vector<Pattern> &pats, const string &tag) {
  Family f;
  f.m = m;
  f.tag = tag;
  set<pair<vector<uint8_t>, vector<uint8_t>>> seen;
  for (auto &p : pats) {
    Family tmp;
    tmp.m = m;
    materialize_pattern(m, p, tmp);
    for (size_t i = 0; i < tmp.U.size(); ++i) {
      auto key = make_pair(tmp.U[i], tmp.V[i]);
      if (seen.insert(key).second) {
        f.U.push_back(tmp.U[i]);
        f.V.push_back(tmp.V[i]);
      }
    }
  }
  return f;
}

static vector<Pattern> scaling_patterns(int m) {
  int r = m % 6;
  if (r == 0)
    return {{0, 5, {{1, 1}, {1, 1}, {1, 1}, {1, 1}, {1, 1}}},
            {2, 5, {{1, 1}, {1, 1}, {1, 1}}},
            {3, 2, {{1, 1}, {4, 4}}},
            {1, 5, {{1, 2}, {1, 2}}},
            {1, 1, {}}};
  if (r == 1)
    return {{0, 5, {{1, 1}, {1, 1}, {1, 1}, {1, 1}, {1, 1}}},
            {1, 4, {{1, 1}, {1, 1}, {5, 5}}},
            {2, 1, {{1, 3}}}};
  if (r == 2)
    return {{2, 5, {{1, 1}, {1, 1}, {1, 1}, {1, 1}, {1, 1}}},
            {3, 0, {{1, 1}, {1, 1}, {5, 5}}},
            {3, 1, {{1, 2}, {1, 2}}}};
  if (r == 3)
    return {{0, 5, {{1, 1}, {1, 1}, {1, 1}, {1, 1}, {1, 1}}},
            {5, 4, {{1, 1}, {1, 1}, {5, 5}}},
            {1, 1, {{3, 3}}}};
  if (r == 4)
    return {{0, 5, {{1, 1}, {1, 1}, {1, 1}, {1, 1}, {1, 1}}},
            {5, 5, {{1, 1}, {1, 1}, {1, 1}, {1, 1}}}};
  return {{1, 2, {{1, 1}, {1, 1}, {1, 1}, {1, 1}, {1, 1}}},
          {2, 5, {{1, 1}, {1, 1}, {5, 5}}}};
}

static bool union_ok(int m, const vector<Pattern> &pats) {
  for (auto &p : pats)
    if (!self_ok(p, m)) return false;
  for (size_t i = 0; i < pats.size(); ++i)
    for (size_t j = i + 1; j < pats.size(); ++j)
      if (!pair_safe(pats[i], pats[j], m) || !pair_safe(pats[j], pats[i], m)) return false;
  return true;
}

static int union_size_est(int m, const vector<Pattern> &pats) {
  int s = 0;
  for (auto &p : pats) s += orbit_weight(m, p.marks);
  return s;
}

// Enumerate candidate patterns of support <= kmax with nonzero deltas.
static vector<Pattern> enumerate_patterns(int kmax) {
  vector<pair<int, int>> deltas;
  for (int du = 0; du < 6; ++du)
    for (int dv = 0; dv < 6; ++dv)
      if (du || dv) deltas.push_back({du, dv});
  vector<Pattern> out;
  for (int a = 0; a < 6; ++a) {
    for (int b = 0; b < 6; ++b) {
      out.push_back({a, b, {}});
      // nondecreasing mark multisets
      function<void(int, int, vector<pair<int, int>> &)> rec =
          [&](int left, int start, vector<pair<int, int>> &cur) {
            if (left == 0) {
              out.push_back({a, b, cur});
              return;
            }
            for (int i = start; i < (int)deltas.size(); ++i) {
              cur.push_back(deltas[i]);
              rec(left - 1, i, cur);
              cur.pop_back();
            }
          };
      for (int k = 1; k <= kmax; ++k) {
        vector<pair<int, int>> cur;
        rec(k, 0, cur);
      }
    }
  }
  return out;
}

static void orbit_extend(int m, const vector<Pattern> &base, int kmax, const string &outdir) {
  printf("ORBIT_BASE m=%d size_est=%d ok=%d\n", m, union_size_est(m, base), union_ok(m, base) ? 1 : 0);
  auto cands = enumerate_patterns(kmax);
  printf("ORBIT_CANDS m=%d kmax=%d n=%zu\n", m, kmax, cands.size());

  vector<Pattern> selfs;
  selfs.reserve(cands.size());
  for (auto &p : cands)
    if (self_ok(p, m)) selfs.push_back(p);
  printf("ORBIT_SELF m=%d n=%zu\n", m, selfs.size());

  // Greedy: repeatedly add the compatible self-orbit of largest weight
  // that increases the materialized size.
  vector<Pattern> cur = base;
  Family best = materialize_union(m, cur, "orbit");
  printf("ORBIT_START m=%d M=%zu\n", m, best.U.size());

  bool improved = true;
  int rounds = 0;
  while (improved && rounds < 8) {
    improved = false;
    ++rounds;
    int best_gain = 0;
    Pattern best_p{};
    Family best_f;
#pragma omp parallel
    {
      int local_gain = 0;
      Pattern local_p{};
      Family local_f;
#pragma omp for schedule(dynamic, 32)
      for (int i = 0; i < (int)selfs.size(); ++i) {
        const Pattern &p = selfs[i];
        bool already = false;
        for (auto &q : cur)
          if (q == p) already = true;
        if (already) continue;
        bool ok = true;
        for (auto &q : cur) {
          if (!pair_safe(p, q, m) || !pair_safe(q, p, m)) {
            ok = false;
            break;
          }
        }
        if (!ok) continue;
        vector<Pattern> trial = cur;
        trial.push_back(p);
        Family f = materialize_union(m, trial, "orbit");
        int gain = (int)f.U.size() - (int)best.U.size();
        if (gain > local_gain) {
          local_gain = gain;
          local_p = p;
          local_f = move(f);
        }
      }
#pragma omp critical
      {
        if (local_gain > best_gain) {
          best_gain = local_gain;
          best_p = local_p;
          best_f = move(local_f);
        }
      }
    }
    if (best_gain > 0) {
      cur.push_back(best_p);
      best = move(best_f);
      improved = true;
      printf("ORBIT_ADD m=%d gain=%d M=%zu pat=%d,%d,k=%zu\n", m, best_gain, best.U.size(),
             best_p.a, best_p.b, best_p.marks.size());
    }
  }

  int bi, bj;
  bool ok = check_mv(best, &bi, &bj);
  int stand = standing_of(m);
  printf("ORBIT_RESULT m=%d M=%zu standing=%d mv=%d\n", m, best.U.size(), stand, ok ? 1 : 0);
  if (ok && stand > 0 && (int)best.U.size() > stand) {
    write_family(outdir + "/capture_m" + to_string(m) + ".txt", best);
    printf("CAPTURE m=%d M=%zu\n", m, best.U.size());
  } else if (ok) {
    write_family(outdir + "/orbit_m" + to_string(m) + ".txt", best);
  }
}

// ---------- covering / asymmetric moduli ----------

static long long Gq(int s, int q) {
  long long acc = 0;
  int sign = 1;
  for (int j = 1; j < q; ++j) {
    acc += sign * binom_ll(s, j);
    sign = -sign;
  }
  return acc;
}

static int bbr6(int s, int e2, int e3) {
  return mod6(3 * (int)Gq(s, 1 << e2) + 4 * (int)Gq(s, [&] {
                int q = 1;
                for (int i = 0; i < e3; ++i) q *= 3;
                return q;
              }()));
}

static int crt_mod(int a, int ma, int b, int mb) {
  int M = ma * mb;
  for (int x = 0; x < M; ++x)
    if (x % ma == modp(a, ma) && x % mb == modp(b, mb)) return x;
  return 0;
}

// Higher-modulus BBR: residues modulo 2^a and 3^b, combined by CRT, then reduced mod 6.
static int bbr_high(int s, int a, int b) {
  int m2 = 1 << a;
  int m3 = 1;
  for (int i = 0; i < b; ++i) m3 *= 3;
  int g2 = modp(Gq(s, m2), m2);
  int g3 = modp(Gq(s, m3), m3);
  int M = m2 * m3;
  int raw = crt_mod(g2, m2, g3, m3);
  (void)M;
  return raw;
}

static int weight_degree_mod(const vector<int> &values, int p) {
  vector<int> row(values.size());
  for (size_t i = 0; i < values.size(); ++i) row[i] = modp(values[i], p);
  int deg = -1;
  for (size_t k = 0; k < values.size(); ++k) {
    if (row[0] % p) deg = (int)k;
    vector<int> nxt(row.size() - 1);
    for (size_t i = 0; i + 1 < row.size(); ++i) nxt[i] = modp(row[i + 1] - row[i], p);
    row.swap(nxt);
    if (row.empty()) break;
  }
  return deg;
}

static int first_zero_mod(const vector<int> &values, int modulus) {
  if (modp(values[0], modulus) != 0) return 0;
  for (int s = 1; s < (int)values.size(); ++s)
    if (modp(values[s], modulus) == 0) return s;
  return (int)values.size();
}

static double lambda_of(int W, int d2, int d3) {
  if (d2 < 0 || d3 < 0) return 0;
  return double(W + 1) / double((d2 + 1) * (d3 + 1));
}

static void cover_search(const string &outdir) {
  ofstream csv(outdir + "/cover.csv");
  csv << "kind,a,b,W,d2,d3,lambda,first_zero\n";
  double best_lam = 0;
  string best_desc = "none";
  int beats = 0;

  // Native asymmetric BBR on independent exponents.
  for (int e2 = 1; e2 <= 8; ++e2) {
    for (int e3 = 1; e3 <= 5; ++e3) {
      int period = (1 << e2);
      int q3 = 1;
      for (int i = 0; i < e3; ++i) q3 *= 3;
      period *= q3;
      int limit = min(period + 2, 4000);
      vector<int> vals(limit + 1);
      for (int s = 0; s <= limit; ++s) vals[s] = bbr6(s, e2, e3);
      int fz = first_zero_mod(vals, 6);
      int W = fz - 1;
      int d2 = (1 << e2) - 1;
      int d3 = q3 - 1;
      // Measured degrees of the reduced weight function can be smaller.
      int md2 = weight_degree_mod(vals, 2);
      int md3 = weight_degree_mod(vals, 3);
      double lam = lambda_of(W, d2, d3);
      double lam_m = lambda_of(W, md2, md3);
      csv << "native6," << e2 << "," << e3 << "," << W << "," << d2 << "," << d3 << "," << lam
          << "," << fz << "\n";
      if (lam > best_lam) {
        best_lam = lam;
        best_desc = "native6 e2=" + to_string(e2) + " e3=" + to_string(e3);
      }
      if (lam > 2.0 + 1e-12 || lam_m > 2.0 + 1e-12) {
        ++beats;
        printf("LAMBDA_GT_2 native e2=%d e3=%d W=%d lam=%.6f lam_meas=%.6f\n", e2, e3, W, lam,
               lam_m);
      }
    }
  }

  // Higher moduli 2^a * 3^b, reduced mod 6. Compare with native exponents min-style.
  for (int a = 1; a <= 6; ++a) {
    for (int b = 1; b <= 4; ++b) {
      int m2 = 1 << a;
      int m3 = 1;
      for (int i = 0; i < b; ++i) m3 *= 3;
      int period = m2 * m3;
      int limit = min(period - 1, 4000);
      vector<int> raw(limit + 1), red(limit + 1);
      for (int s = 0; s <= limit; ++s) {
        raw[s] = bbr_high(s, a, b);
        red[s] = raw[s] % 6;
      }
      int Wraw = first_zero_mod(raw, period) - 1;
      int Wred = first_zero_mod(red, 6) - 1;
      int d2 = weight_degree_mod(red, 2);
      int d3 = weight_degree_mod(red, 3);
      double lam = lambda_of(Wred, max(d2, 0), max(d3, 0));
      csv << "high," << a << "," << b << "," << Wred << "," << d2 << "," << d3 << "," << lam << ","
          << (Wred + 1) << "\n";
      // Native comparison uses the same exponents clipped to the F2/F3 BBR form
      // only when a,b play the role of e2,e3. Record reductions that lengthen W
      // against the native polynomial with e2=a, e3=b when those are in range.
      if (a <= 8 && b <= 5) {
        int nlimit = min(((1 << a) * m3) + 2, 4000);
        vector<int> nat(nlimit + 1);
        for (int s = 0; s <= nlimit; ++s) nat[s] = bbr6(s, a, b);
        int Wn = first_zero_mod(nat, 6) - 1;
        if (Wred > Wn) {
          printf("REDUCED_BEATS_NATIVE a=%d b=%d Wred=%d Wnat=%d\n", a, b, Wred, Wn);
        }
      }
      if (lam > best_lam) {
        best_lam = lam;
        best_desc = "high a=" + to_string(a) + " b=" + to_string(b);
      }
      if (lam > 2.0 + 1e-12) {
        ++beats;
        printf("LAMBDA_GT_2 high a=%d b=%d W=%d d2=%d d3=%d lam=%.6f Wraw=%d\n", a, b, Wred, d2,
               d3, lam, Wraw);
      }
    }
  }

  // Alternating ternary seeds: first zero 2*3^b + 1, lambda -> 2 from below.
  for (int b = 1; b <= 6; ++b) {
    int d = 1;
    for (int i = 0; i < b; ++i) d *= 3;
    // With binary degree 0 (constant nonzero? constant 0 fails). Use d2=0 helper absent:
    // lambda = (W+1)/(d3+1) when the binary side is unused and the ternary seed
    // itself is nonzero mod 6 on the range. The alternating seed lives mod 3.
    int W = 2 * d;  // covers 1..2*3^b ? first zero at 2*d+1, so W=2*d
    // first zero of alternating seed is 2*3^b + 1, W = 2*3^b.
    W = 2 * d;
    double lam = double(W + 1) / double(d + 1);
    csv << "alt,0," << b << "," << W << ",0," << d << "," << lam << "," << (W + 1) << "\n";
    if (lam > best_lam) {
      best_lam = lam;
      best_desc = "alt b=" + to_string(b);
    }
    if (lam > 2.0 + 1e-12) ++beats;
    printf("ALT b=%d d=%d W=%d lam=%.6f\n", b, d, W, lam);
  }

  // Exhaustive low-degree binomial coefficient pairs over F2 x F3.
  // f(s) = sum c_k C(s,k), fail when both sides vanish.
  int exh_best_W = 0;
  double exh_best_lam = 0;
  int exh_d2 = 0, exh_d3 = 0;
  for (int d2 = 0; d2 <= 6; ++d2) {
    for (int d3 = 0; d3 <= 5; ++d3) {
      int n2 = 1;
      for (int i = 0; i < d2; ++i) n2 *= 2;
      int n3 = 1;
      for (int i = 0; i < d3; ++i) n3 *= 3;
      // c0 fixed to 0 so value at 0 is 0.
      int local_W = 0;
      for (int mask2 = 0; mask2 < n2; ++mask2) {
        vector<int> c2(d2 + 1, 0);
        for (int k = 1; k <= d2; ++k) c2[k] = (mask2 >> (k - 1)) & 1;
        for (int mask3 = 0; mask3 < n3; ++mask3) {
          vector<int> c3(d3 + 1, 0);
          int t = mask3;
          for (int k = 1; k <= d3; ++k) {
            c3[k] = t % 3;
            t /= 3;
          }
          int W = 0;
          for (int s = 1; s <= 240; ++s) {
            int v2 = 0, v3 = 0;
            for (int k = 0; k <= d2; ++k) v2 = modp(v2 + c2[k] * binom_mod_prime(s, k, 2), 2);
            for (int k = 0; k <= d3; ++k) v3 = modp(v3 + c3[k] * binom_mod_prime(s, k, 3), 3);
            if (v2 == 0 && v3 == 0) break;
            W = s;
          }
          if (W > local_W) local_W = W;
        }
      }
      double lam = lambda_of(local_W, d2, d3);
      if (lam > exh_best_lam) {
        exh_best_lam = lam;
        exh_best_W = local_W;
        exh_d2 = d2;
        exh_d3 = d3;
      }
      if (lam > 2.0 + 1e-12) {
        ++beats;
        printf("LAMBDA_GT_2 exhaustive d2=%d d3=%d W=%d lam=%.6f\n", d2, d3, local_W, lam);
      }
    }
  }
  printf("EXHAUSTIVE_BEST W=%d d2=%d d3=%d lam=%.6f\n", exh_best_W, exh_d2, exh_d3, exh_best_lam);
  if (exh_best_lam > best_lam) {
    best_lam = exh_best_lam;
    best_desc = "exhaustive";
  }

  printf("COVER_BEST_LAMBDA %.6f source=%s\n", best_lam, best_desc.c_str());
  printf("COVER_LAMBDA_GT_2 %d\n", beats);
  ofstream js(outdir + "/cover_summary.txt");
  js << "best_lambda " << best_lam << "\n";
  js << "lambda_gt_2 " << beats << "\n";
  js << "exhaustive_lambda " << exh_best_lam << "\n";
}

// ---------- Grolmusz linearization ----------

static vector<int> monomials(int h, int d) {
  vector<int> out;
  int N = 1 << h;
  for (int mask = 0; mask < N; ++mask)
    if (__builtin_popcount(mask) <= d) out.push_back(mask);
  return out;
}

static Family grolmusz_family(int h, const vector<int> &Pweight, int modulus, int degree) {
  vector<int> mons = monomials(h, degree);
  int dim = (int)mons.size();
  int N = 1 << h;
  Family f;
  f.m = dim;
  f.tag = "grolmusz";
  f.U.assign(N, vector<uint8_t>(dim));
  f.V.assign(N, vector<uint8_t>(dim));
  auto P = [&](int w) { return modp(Pweight[w], modulus); };
  for (int b = 0; b < N; ++b) {
    for (int ti = 0; ti < dim; ++ti) {
      int mask = mons[ti];
      long long coef = 0;
      int sub = mask;
      while (true) {
        int w = __builtin_popcount(b ^ sub);
        int sign = ((__builtin_popcount(mask) - __builtin_popcount(sub)) & 1) ? -1 : 1;
        coef += sign * P(w);
        if (sub == 0) break;
        sub = (sub - 1) & mask;
      }
      f.V[b][ti] = (uint8_t)modp(coef, modulus);
    }
    for (int ti = 0; ti < dim; ++ti) {
      int mask = mons[ti];
      f.U[b][ti] = ((b & mask) == mask) ? 1 : 0;
    }
  }
  return f;
}

static Family reduce6(const Family &src) {
  Family f = src;
  for (auto &row : f.U)
    for (auto &x : row) x = (uint8_t)(x % 6);
  for (auto &row : f.V)
    for (auto &x : row) x = (uint8_t)(x % 6);
  return f;
}

// Asymmetric linearization: binary side on modulus 2^a, ternary side on 3^b,
// CRT-combined coordinatewise when the monomial dimensions agree, else concatenated
// after embedding residues into Z/6Z by the standard 3/4 weights.
static Family asym_linearize(int h, int a, int b, const string &mode) {
  int m2 = 1 << a;
  int m3 = 1;
  for (int i = 0; i < b; ++i) m3 *= 3;
  int deg2 = m2 - 1;
  int deg3 = m3 - 1;
  int degree = max(deg2, deg3);
  vector<int> P2(h + 1), P3(h + 1), P6(h + 1);
  for (int s = 0; s <= h; ++s) {
    P2[s] = modp(Gq(s, m2), m2);
    P3[s] = modp(Gq(s, m3), m3);
    P6[s] = mod6(3 * (P2[s] & 1) + 4 * (P3[s] % 3));
  }
  if (mode == "native") {
    Family f = grolmusz_family(h, P6, 6, degree);
    return f;
  }
  Family F2 = grolmusz_family(h, P2, m2, deg2);
  Family F3 = grolmusz_family(h, P3, m3, deg3);
  Family out;
  out.tag = mode;
  int N = 1 << h;
  if (mode == "crt" && F2.m == F3.m) {
    out.m = F2.m;
    out.U.assign(N, vector<uint8_t>(out.m));
    out.V.assign(N, vector<uint8_t>(out.m));
    int M = m2 * m3;
    for (int i = 0; i < N; ++i)
      for (int k = 0; k < out.m; ++k) {
        out.U[i][k] = (uint8_t)(crt_mod(F2.U[i][k], m2, F3.U[i][k], m3) % 6);
        out.V[i][k] = (uint8_t)(crt_mod(F2.V[i][k], m2, F3.V[i][k], m3) % 6);
        (void)M;
      }
    return out;
  }
  // concatenate: binary coordinates contribute *3, ternary *2, both reduced mod 6.
  out.m = F2.m + F3.m;
  out.U.assign(N, vector<uint8_t>(out.m));
  out.V.assign(N, vector<uint8_t>(out.m));
  for (int i = 0; i < N; ++i) {
    for (int k = 0; k < F2.m; ++k) {
      out.U[i][k] = (uint8_t)mod6(3 * (F2.U[i][k] & 1));
      out.V[i][k] = (uint8_t)mod6(F2.V[i][k] & 1);
    }
    for (int k = 0; k < F3.m; ++k) {
      out.U[i][F2.m + k] = (uint8_t)mod6(4 * (F3.U[i][k] % 3));
      out.V[i][F2.m + k] = (uint8_t)mod6(F3.V[i][k] % 3);
    }
  }
  return out;
}

static void grolmusz_scan(const string &outdir) {
  int valid = 0, captures = 0;
  double best_c = 0;
  for (int h = 3; h <= 10; ++h) {
    for (int a = 1; a <= 4; ++a) {
      for (int b = 1; b <= 3; ++b) {
        int m2 = 1 << a;
        int m3 = 1;
        for (int i = 0; i < b; ++i) m3 *= 3;
        // Need the covering range to include every positive weight up to h,
        // otherwise the full cube is not matching.
        vector<int> P6(h + 1);
        for (int s = 0; s <= h; ++s) {
          int g2 = modp(Gq(s, m2), 2);
          int g3 = modp(Gq(s, m3), 3);
          P6[s] = mod6(3 * g2 + 4 * g3);
        }
        int W = first_zero_mod(P6, 6) - 1;
        if (W < h) continue;
        for (string mode : {string("native"), string("concat"), string("crt")}) {
          Family f = asym_linearize(h, a, b, mode);
          Family r = reduce6(f);
          int bi, bj;
          bool ok = check_mv(r, &bi, &bj);
          double c_eff = 0;
          if (r.m >= 3 && r.U.size() >= 2) {
            double lm = log((double)r.m);
            c_eff = log((double)r.U.size()) / ((lm * lm) / log(lm));
          }
          printf("GROL mode=%s h=%d a=%d b=%d dim=%d size=%zu W=%d mv=%d c_eff=%.4f\n",
                 mode.c_str(), h, a, b, r.m, r.U.size(), W, ok ? 1 : 0, c_eff);
          if (!ok) continue;
          ++valid;
          if (c_eff > best_c) best_c = c_eff;
          int stand = standing_of(r.m);
          if (stand > 0 && (int)r.U.size() > stand) {
            ++captures;
            write_family(outdir + "/capture_grol_m" + to_string(r.m) + ".txt", r);
            printf("CAPTURE grol m=%d M=%zu\n", r.m, r.U.size());
          }
        }
      }
    }
  }
  printf("GROL_VALID %d CAPTURES %d BEST_FINITE_CEFF %.4f\n", valid, captures, best_c);
}

// Theoretical Grolmusz exponent scan. Size C(h, w) or 2^h, dimension
// sum_{k<=d} C(h,k). Reports the maximum finite effective ratio; the
// asymptotic claim still requires lambda > 2.
static void exponent_scan() {
  double best = 0;
  int bh = 0, bd = 0, bw = 0;
  long long bM = 0, bm = 0;
  for (int h = 16; h <= 80; h += 2) {
    for (int d = 2; d <= 12; ++d) {
      long long dim = 0;
      for (int k = 0; k <= d && k <= h; ++k) dim += binom_ll(h, k);
      if (dim < 3) continue;
      for (int w = d; w <= min(h, 2 * d + 2); ++w) {
        long long M = binom_ll(h, w);
        if (M < 2) continue;
        double lm = log((double)dim);
        double c = log((double)M) / ((lm * lm) / log(lm));
        if (c > best) {
          best = c;
          bh = h;
          bd = d;
          bw = w;
          bM = M;
          bm = dim;
        }
      }
    }
  }
  printf("EXPONENT_SCAN best_finite_c=%.4f h=%d d=%d w=%d dim=%lld M=%lld\n", best, bh, bd, bw, bm,
         bM);
  printf("EXPONENT_NOTE finite c_eff is not the asymptotic constant\n");
}

// ---------- tensor and direct lifts ----------

static Family bilinear_lift(const Family &A, const Family &B, int c) {
  Family f;
  f.m = A.m + B.m + A.m * B.m;
  f.tag = "bilinear";
  for (size_t i = 0; i < A.U.size(); ++i) {
    for (size_t p = 0; p < B.U.size(); ++p) {
      vector<uint8_t> u, v;
      u.insert(u.end(), A.U[i].begin(), A.U[i].end());
      v.insert(v.end(), A.V[i].begin(), A.V[i].end());
      u.insert(u.end(), B.U[p].begin(), B.U[p].end());
      v.insert(v.end(), B.V[p].begin(), B.V[p].end());
      for (int x = 0; x < A.m; ++x)
        for (int y = 0; y < B.m; ++y) {
          u.push_back((uint8_t)mod6(A.U[i][x] * B.U[p][y]));
          v.push_back((uint8_t)mod6(c * A.V[i][x] * B.V[p][y]));
        }
      f.U.push_back(move(u));
      f.V.push_back(move(v));
    }
  }
  return f;
}

static Family square_lift(const Family &A, const Family &B) {
  // Coordinates realizing a^2 and b^2, with a=<U,V>. Valid only when the
  // off-diagonal residues never form the pair (3,3).
  Family f;
  f.m = A.m * A.m + B.m * B.m;
  f.tag = "square";
  for (size_t i = 0; i < A.U.size(); ++i) {
    for (size_t p = 0; p < B.U.size(); ++p) {
      vector<uint8_t> u, v;
      for (int x = 0; x < A.m; ++x)
        for (int y = 0; y < A.m; ++y) {
          u.push_back((uint8_t)mod6(A.U[i][x] * A.U[i][y]));
          v.push_back((uint8_t)mod6(A.V[i][x] * A.V[i][y]));
        }
      for (int x = 0; x < B.m; ++x)
        for (int y = 0; y < B.m; ++y) {
          u.push_back((uint8_t)mod6(B.U[p][x] * B.U[p][y]));
          v.push_back((uint8_t)mod6(B.V[p][x] * B.V[p][y]));
        }
      f.U.push_back(move(u));
      f.V.push_back(move(v));
    }
  }
  return f;
}

static Family residue_subset(const Family &f, int mask, int cap) {
  // Greedy subset whose off-diagonal residues, both orders, lie in mask.
  int M = (int)f.U.size();
  vector<int> order(M);
  iota(order.begin(), order.end(), 0);
  vector<int> best;
  auto try_order = [&](const vector<int> &ord) {
    vector<int> take;
    for (int idx : ord) {
      bool ok = true;
      for (int j : take) {
        int r1 = ip_of(f.U[idx], f.V[j]);
        int r2 = ip_of(f.U[j], f.V[idx]);
        if (r1 == 0 || r2 == 0 || ((mask >> r1) & 1) == 0 || ((mask >> r2) & 1) == 0) {
          ok = false;
          break;
        }
      }
      if (ok) take.push_back(idx);
      if ((int)take.size() >= cap) break;
    }
    if (take.size() > best.size()) best.swap(take);
  };
  try_order(order);
  mt19937 rng(42);
  for (int t = 0; t < 30; ++t) {
    shuffle(order.begin(), order.end(), rng);
    try_order(order);
  }
  Family s;
  s.m = f.m;
  s.tag = "subset";
  for (int i : best) {
    s.U.push_back(f.U[i]);
    s.V.push_back(f.V[i]);
  }
  return s;
}

static void report_lift(const string &name, const Family &f, const string &outdir, int &captures) {
  int bi, bj;
  bool ok = check_mv(f, &bi, &bj);
  int stand = standing_of(f.m);
  printf("LIFT %s m=%d M=%zu mv=%d standing=%d\n", name.c_str(), f.m, f.U.size(), ok ? 1 : 0,
         stand);
  if (ok) write_family(outdir + "/lift_" + name + ".txt", f);
  if (ok && stand > 0 && (int)f.U.size() > stand) {
    ++captures;
    write_family(outdir + "/capture_m" + to_string(f.m) + ".txt", f);
    printf("CAPTURE lift %s m=%d M=%zu\n", name.c_str(), f.m, f.U.size());
  }
}

// Small-dimension seed search, used as tensor inputs.
static Family greedy_small(int m, int restarts, uint32_t seed) {
  int N = 1;
  for (int i = 0; i < m; ++i) N *= 6;
  vector<vector<uint8_t>> vecs(N, vector<uint8_t>(m));
  for (int x = 0; x < N; ++x) {
    int t = x;
    for (int k = 0; k < m; ++k) {
      vecs[x][k] = (uint8_t)(t % 6);
      t /= 6;
    }
  }
  vector<vector<int>> iso(N);
  for (int i = 0; i < N; ++i)
    for (int j = 0; j < N; ++j)
      if (ip_of(vecs[i], vecs[j]) == 0) iso[i].push_back(j);

  Family best;
  best.m = m;
  best.tag = "small";
  // OpenMP restarts
  vector<Family> locals(
#ifdef _OPENMP
      omp_get_max_threads()
#else
      1
#endif
  );
#pragma omp parallel
  {
    int tid =
#ifdef _OPENMP
        omp_get_thread_num();
#else
        0;
#endif
    mt19937 rng(seed + 17 * tid);
    Family local;
    local.m = m;
#pragma omp for schedule(dynamic)
    for (int r = 0; r < restarts; ++r) {
      vector<int> U, V;
      vector<int> order(N);
      iota(order.begin(), order.end(), 0);
      shuffle(order.begin(), order.end(), rng);
      for (int u : order) {
        auto cands = iso[u];
        shuffle(cands.begin(), cands.end(), rng);
        for (int v : cands) {
          bool ok = true;
          for (size_t k = 0; k < U.size(); ++k) {
            if (ip_of(vecs[u], vecs[V[k]]) == 0 || ip_of(vecs[U[k]], vecs[v]) == 0) {
              ok = false;
              break;
            }
          }
          if (ok) {
            U.push_back(u);
            V.push_back(v);
            break;
          }
        }
      }
      // short ruin
      for (int step = 0; step < 12 && U.size() >= 4; ++step) {
        int drop = min((int)U.size() - 1, 2 + (int)(rng() % 4));
        vector<int> idx(U.size());
        iota(idx.begin(), idx.end(), 0);
        shuffle(idx.begin(), idx.end(), rng);
        vector<char> rem(U.size(), 0);
        for (int t = 0; t < drop; ++t) rem[idx[t]] = 1;
        vector<int> U2, V2;
        for (size_t k = 0; k < U.size(); ++k)
          if (!rem[k]) {
            U2.push_back(U[k]);
            V2.push_back(V[k]);
          }
        U.swap(U2);
        V.swap(V2);
        shuffle(order.begin(), order.end(), rng);
        set<int> usedU(U.begin(), U.end()), usedV(V.begin(), V.end());
        for (int u : order) {
          if (usedU.count(u)) continue;
          auto cands = iso[u];
          shuffle(cands.begin(), cands.end(), rng);
          for (int v : cands) {
            if (usedV.count(v)) continue;
            bool ok = true;
            for (size_t k = 0; k < U.size(); ++k) {
              if (ip_of(vecs[u], vecs[V[k]]) == 0 || ip_of(vecs[U[k]], vecs[v]) == 0) {
                ok = false;
                break;
              }
            }
            if (ok) {
              U.push_back(u);
              V.push_back(v);
              usedU.insert(u);
              usedV.insert(v);
              break;
            }
          }
        }
      }
      if (U.size() > local.U.size()) {
        local.U.clear();
        local.V.clear();
        for (size_t k = 0; k < U.size(); ++k) {
          local.U.push_back(vecs[U[k]]);
          local.V.push_back(vecs[V[k]]);
        }
      }
    }
    locals[tid] = move(local);
  }
  for (auto &f : locals)
    if (f.U.size() > best.U.size()) best = move(f);
  return best;
}

static void tensor_and_lift(const string &seeddir, const string &outdir) {
  int captures = 0;
  // Gadget census
  int bilinear_full = 0;
  for (int c = 0; c < 6; ++c) {
    int fails = 0;
    for (int a = 0; a < 6; ++a)
      for (int b = 0; b < 6; ++b) {
        int g = mod6(a + b + c * a * b);
        if (a == 0 && b == 0) {
          if (g) ++fails;
        } else if (!g)
          ++fails;
      }
    printf("GADGET bilinear c=%d fails=%d\n", c, fails);
    if (!fails) ++bilinear_full;
  }
  int square_fail = 0;
  for (int a = 0; a < 6; ++a)
    for (int b = 0; b < 6; ++b) {
      int g = mod6(a * a + b * b);
      if (a == 0 && b == 0) {
        if (g) ++square_fail;
      } else if (!g)
        ++square_fail;
    }
  printf("GADGET square_a2b2 fails=%d bilinear_full=%d\n", square_fail, bilinear_full);

  Family seeds[7];
  int dims[6] = {1, 2, 3, 4, 5, 6};
  int restarts[6] = {40, 40, 30, 24, 8, 4};
  for (int i = 0; i < 6; ++i) {
    seeds[i] = greedy_small(dims[i], restarts[i], 1000 + dims[i]);
    int bi, bj;
    bool ok = !seeds[i].U.empty() && check_mv(seeds[i], &bi, &bj);
    printf("SMALL m=%d M=%zu mv=%d mask=%d\n", dims[i], seeds[i].U.size(), ok ? 1 : 0,
           ok ? residue_mask(seeds[i]) : 0);
    if (ok) write_family(outdir + "/small_m" + to_string(dims[i]) + ".txt", seeds[i]);
    int stand = standing_of(dims[i]);
    if (ok && stand > 0 && (int)seeds[i].U.size() > stand) {
      ++captures;
      write_family(outdir + "/capture_m" + to_string(dims[i]) + ".txt", seeds[i]);
      printf("CAPTURE small m=%d M=%zu\n", dims[i], seeds[i].U.size());
    }
  }

  // Load finite seeds m=6,17,18,20 when present.
  map<int, Family> loaded;
  for (auto &r : STANDING) {
    string path = seeddir + "/m" + to_string(r[0]) + "_M" + to_string(r[1]) + ".txt";
    Family f;
    if (load_family(path, f)) {
      int bi, bj;
      bool ok = check_mv(f, &bi, &bj);
      printf("SEED_LOAD m=%d M=%zu mv=%d mask=%d\n", f.m, f.U.size(), ok ? 1 : 0,
             ok ? residue_mask(f) : 0);
      if (ok) loaded[f.m] = move(f);
    }
  }

  // Bilinear lifts of small seeds. c=1 fails only on residue 4; restrict if needed.
  auto restrict_no4 = [&](const Family &f) {
    int mask = 0;
    for (int r = 1; r < 6; ++r)
      if (r != 4) mask |= 1 << r;
    return residue_subset(f, mask, 100000);
  };
  for (int i = 0; i < 6; ++i) {
    for (int j = i; j < 6; ++j) {
      if (seeds[i].U.size() < 2 || seeds[j].U.size() < 2) continue;
      int dim = seeds[i].m + seeds[j].m + seeds[i].m * seeds[j].m;
      if (dim > 48) continue;
      Family A = seeds[i], B = seeds[j];
      // If both residue sets contain 4, the unrestricted c=1 lift can fail.
      Family L = bilinear_lift(A, B, 1);
      int bi, bj;
      if (!check_mv(L, &bi, &bj)) {
        A = restrict_no4(seeds[i]);
        B = restrict_no4(seeds[j]);
        if (A.U.size() >= 2 && B.U.size() >= 2) L = bilinear_lift(A, B, 1);
      }
      report_lift("bil_m" + to_string(seeds[i].m) + "_m" + to_string(seeds[j].m), L, outdir,
                  captures);
    }
  }

  // Square lifts of small seeds after dropping residue 3.
  auto restrict_no3 = [&](const Family &f) {
    int mask = 0;
    for (int r = 1; r < 6; ++r)
      if (r != 3) mask |= 1 << r;
    return residue_subset(f, mask, 100000);
  };
  for (int i = 0; i < 5; ++i) {
    for (int j = i; j < 5; ++j) {
      Family A = restrict_no3(seeds[i]);
      Family B = restrict_no3(seeds[j]);
      if (A.U.size() < 2 || B.U.size() < 2) continue;
      int dim = A.m * A.m + B.m * B.m;
      if (dim > 40) continue;
      Family L = square_lift(A, B);
      report_lift("sq_m" + to_string(A.m) + "_m" + to_string(B.m), L, outdir, captures);
    }
  }

  // Direct lifts of standing seeds: pad by one zero coordinate and by a repeated
  // unit block, then record sizes. These preserve matching only for unit repeats.
  for (auto &kv : loaded) {
    const Family &S = kv.second;
    // zero pad
    Family pad = S;
    pad.m = S.m + 1;
    pad.tag = "pad";
    for (auto &u : pad.U) u.push_back(0);
    for (auto &v : pad.V) v.push_back(0);
    report_lift("pad_m" + to_string(S.m), pad, outdir, captures);

    // unit repeat of every coordinate: inner product unchanged mod 6? repeat r=1.
    // Repeat twice multiplies inner products by 2, which can hit 0.
    Family rep = S;
    rep.m = S.m * 2;
    rep.tag = "repeat2";
    for (size_t i = 0; i < S.U.size(); ++i) {
      auto u = S.U[i], v = S.V[i];
      u.insert(u.end(), S.U[i].begin(), S.U[i].end());
      v.insert(v.end(), S.V[i].begin(), S.V[i].end());
      rep.U.push_back(move(u));
      rep.V.push_back(move(v));
    }
    report_lift("repeat2_m" + to_string(S.m), rep, outdir, captures);

    // Direct sum with a small seed, when residues cannot cancel. Try and record.
    for (int i = 0; i < 4; ++i) {
      if (seeds[i].U.empty()) continue;
      Family ds;
      ds.m = S.m + seeds[i].m;
      ds.tag = "direct";
      size_t n = min(S.U.size(), seeds[i].U.size());
      // Use the product only if both families are tiny; otherwise pair each
      // standing vector with the first small vector (a lift, not a product).
      if (S.U.size() * seeds[i].U.size() <= 20000) {
        for (size_t a = 0; a < S.U.size(); ++a)
          for (size_t b = 0; b < seeds[i].U.size(); ++b) {
            auto u = S.U[a], v = S.V[a];
            u.insert(u.end(), seeds[i].U[b].begin(), seeds[i].U[b].end());
            v.insert(v.end(), seeds[i].V[b].begin(), seeds[i].V[b].end());
            ds.U.push_back(move(u));
            ds.V.push_back(move(v));
          }
      } else {
        for (size_t a = 0; a < S.U.size(); ++a) {
          auto u = S.U[a], v = S.V[a];
          u.insert(u.end(), seeds[i].U[0].begin(), seeds[i].U[0].end());
          v.insert(v.end(), seeds[i].V[0].begin(), seeds[i].V[0].end());
          ds.U.push_back(move(u));
          ds.V.push_back(move(v));
        }
        (void)n;
      }
      report_lift("direct_m" + to_string(S.m) + "_m" + to_string(seeds[i].m), ds, outdir,
                  captures);
    }
  }
  printf("TENSOR_CAPTURES %d\n", captures);
}

// ---------- m=6 local search ----------

static void m6_search(const string &seedpath, const string &outdir) {
  Family seed;
  if (!load_family(seedpath, seed)) {
    printf("M6_SEED_MISSING\n");
    return;
  }
  const int m = 6;
  const int N = 46656;
  vector<array<uint8_t, 6>> vecs(N);
  for (int x = 0; x < N; ++x) {
    int t = x;
    for (int k = 0; k < 6; ++k) {
      vecs[x][k] = (uint8_t)(t % 6);
      t /= 6;
    }
  }
  auto ipa = [&](const array<uint8_t, 6> &u, const array<uint8_t, 6> &v) {
    int s = 0;
    for (int k = 0; k < 6; ++k) s += u[k] * v[k];
    return mod6(s);
  };
  auto pack = [&](const vector<uint8_t> &u) {
    array<uint8_t, 6> a{};
    for (int k = 0; k < 6; ++k) a[k] = u[k];
    return a;
  };

  vector<array<uint8_t, 6>> U, V;
  for (size_t i = 0; i < seed.U.size(); ++i) {
    U.push_back(pack(seed.U[i]));
    V.push_back(pack(seed.V[i]));
  }
  printf("M6_START M=%zu\n", U.size());

  auto compatible_u = [&](const array<uint8_t, 6> &u, const vector<array<uint8_t, 6>> &VV) {
    for (auto &v : VV)
      if (ipa(u, v) == 0) return false;
    return true;
  };

  auto try_insert = [&](vector<array<uint8_t, 6>> &UU, vector<array<uint8_t, 6>> &VV) {
    int added = 0;
    for (int ui = 0; ui < N; ++ui) {
      if (!compatible_u(vecs[ui], VV)) continue;
      for (int vi = 0; vi < N; ++vi) {
        if (ipa(vecs[ui], vecs[vi]) != 0) continue;
        bool ok = true;
        for (auto &u : UU)
          if (ipa(u, vecs[vi]) == 0) {
            ok = false;
            break;
          }
        if (!ok) continue;
        UU.push_back(vecs[ui]);
        VV.push_back(vecs[vi]);
        ++added;
        break;
      }
    }
    return added;
  };

  int added = try_insert(U, V);
  printf("M6_INSERT added=%d M=%zu\n", added, U.size());

  // Ruin-and-recreate restarts from the seed, OpenMP over threads.
  Family best;
  best.m = 6;
  best.tag = "m6";
  for (size_t i = 0; i < U.size(); ++i) {
    best.U.push_back(vector<uint8_t>(U[i].begin(), U[i].end()));
    best.V.push_back(vector<uint8_t>(V[i].begin(), V[i].end()));
  }

  int threads =
#ifdef _OPENMP
      omp_get_max_threads();
#else
      1;
#endif
  vector<Family> locals(threads);
#pragma omp parallel
  {
    int tid =
#ifdef _OPENMP
        omp_get_thread_num();
#else
        0;
#endif
    mt19937 rng(20261221u + 19 * tid);
    Family local = best;
#pragma omp for schedule(dynamic)
    for (int r = 0; r < 64; ++r) {
      vector<array<uint8_t, 6>> UU, VV;
      for (size_t i = 0; i < seed.U.size(); ++i) {
        UU.push_back(pack(seed.U[i]));
        VV.push_back(pack(seed.V[i]));
      }
      int drop = 4 + (r % 10);
      for (int d = 0; d < drop && UU.size() > 8; ++d) {
        int idx = (int)(rng() % UU.size());
        UU.erase(UU.begin() + idx);
        VV.erase(VV.begin() + idx);
      }
      // Refill from a random sample of left vectors, then a random sample of
      // isotropic right partners. Full 6^6 x 6^6 scans are unnecessary here.
      vector<int> cand(N);
      iota(cand.begin(), cand.end(), 0);
      shuffle(cand.begin(), cand.end(), rng);
      int examined = 0;
      for (int ui : cand) {
        if (examined++ > 20000) break;
        bool clash = false;
        for (auto &v : VV)
          if (ipa(vecs[ui], v) == 0) {
            clash = true;
            break;
          }
        if (clash) continue;
        int vstart = (int)(rng() % N);
        for (int s = 0; s < N; ++s) {
          int vi = (vstart + s) % N;
          if (ipa(vecs[ui], vecs[vi]) != 0) continue;
          bool ok = true;
          for (auto &u : UU)
            if (ipa(u, vecs[vi]) == 0) {
              ok = false;
              break;
            }
          if (!ok) continue;
          UU.push_back(vecs[ui]);
          VV.push_back(vecs[vi]);
          break;
        }
      }
      if (UU.size() > local.U.size()) {
        local.U.clear();
        local.V.clear();
        for (size_t i = 0; i < UU.size(); ++i) {
          local.U.push_back(vector<uint8_t>(UU[i].begin(), UU[i].end()));
          local.V.push_back(vector<uint8_t>(VV[i].begin(), VV[i].end()));
        }
      }
    }
    locals[tid] = move(local);
  }
  for (auto &f : locals)
    if (f.U.size() > best.U.size()) best = move(f);

  int bi, bj;
  bool ok = check_mv(best, &bi, &bj);
  printf("M6_RESULT M=%zu mv=%d standing=124\n", best.U.size(), ok ? 1 : 0);
  write_family(outdir + "/m6_best.txt", best);
  if (ok && (int)best.U.size() > 124) {
    write_family(outdir + "/capture_m6.txt", best);
    printf("CAPTURE m=6 M=%zu\n", best.U.size());
  }
}

static void verify_scaling_m24(const string &outdir) {
  auto pats = scaling_patterns(24);
  printf("M24_PATTERN_OK %d size_est=%d\n", union_ok(24, pats) ? 1 : 0, union_size_est(24, pats));
  Family f = materialize_union(24, pats, "scale24");
  int bi = -1, bj = -1;
  bool ok = check_mv(f, &bi, &bj);
  printf("M24_MATERIALIZED M=%zu mv=%d", f.U.size(), ok ? 1 : 0);
  if (!ok) printf(" fail_at %d %d", bi, bj);
  printf("\n");
  write_family(outdir + "/family_m24_scale.txt", f);
  if (ok && (int)f.U.size() > 44853) {
    write_family(outdir + "/capture_m24.txt", f);
    printf("CAPTURE m=24 M=%zu\n", f.U.size());
  }
}

int main(int argc, char **argv) {
  string mode = argc > 1 ? argv[1] : "all";
  string outdir = argc > 2 ? argv[2] : "out";
  string seeddir = argc > 3 ? argv[3] : "seeds";
  string cmd = "mkdir -p " + outdir;
  if (system(cmd.c_str()) != 0) return 1;

#ifdef _OPENMP
  printf("THREADS %d\n", omp_get_max_threads());
#endif

  if (mode == "m24" || mode == "all") verify_scaling_m24(outdir);
  if (mode == "orbit" || mode == "all") {
    // Support <= 3 keeps the candidate list searchable; support 4 at m=24 is large
    // but still feasible for self-ok filtering. Use 3 for the union extension.
    for (int m : {17, 18, 20, 24}) {
      auto base = scaling_patterns(m);
      // Standing m=17/18/20 families match these scaling unions. m=24 standing
      // stored size is 44853; the scaling union is the comparison base here.
      int kmax = 4;
      if (const char *env = getenv("WAVE42C_KMAX")) kmax = atoi(env);
      orbit_extend(m, base, kmax, outdir);
    }
  }
  if (mode == "cover" || mode == "all") {
    cover_search(outdir);
    exponent_scan();
  }
  if (mode == "grolmusz" || mode == "all") grolmusz_scan(outdir);
  if (mode == "tensor" || mode == "all") tensor_and_lift(seeddir, outdir);
  if (mode == "m6" || mode == "all") m6_search(seeddir + "/m6_M124.txt", outdir);
  printf("SEARCH_DONE\n");
  return 0;
}
