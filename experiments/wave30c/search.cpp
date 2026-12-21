// Wave 30C search: translated orbits, dihedral/wreath unions, CRT bilinear
// codes, tensor lifts, and local insertion. Compile:
//   g++ -O3 -march=native -fopenmp -std=c++17 search.cpp -o search
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <functional>
#include <iostream>
#include <numeric>
#include <random>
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
static void set_deadline_ms(int ms) {
  g_deadline = chrono::steady_clock::now() + chrono::milliseconds(ms);
}

static inline int mod6(int x) {
  x %= 6;
  return x < 0 ? x + 6 : x;
}

struct Orbit {
  int a = 0, b = 0;
  vector<pair<int, int>> marks; // increments, sorted
  int64_t weight = 0;
};

static int64_t orbit_weight(int m, const vector<pair<int, int>> &marks) {
  int64_t w = 1;
  int run = 0;
  for (int i = 0; i < (int)marks.size(); ++i) {
    run = (i && marks[i] == marks[i - 1]) ? run + 1 : 1;
    w = w * (m - i) / run;
  }
  return w;
}

// Dot product when the two mark lists occupy positions with a given overlap
// assignment. We enumerate injective placements of q marks onto p's support
// plus unused coordinates, but only need residues.
static int disjoint_dot(const Orbit &p, const Orbit &q, int m) {
  int v = m * p.a * q.b;
  for (auto [x, y] : p.marks) v += x * q.b;
  for (auto [x, y] : q.marks) v += y * p.a;
  return v;
}

static bool overlaps_ok(const Orbit &p, const Orbit &q, int i, int used, int v,
                        bool same, int allowed) {
  if (i == (int)p.marks.size()) {
    if (same) return true;
    int r = mod6(v);
    return (allowed >> r) & 1;
  }
  if (!overlaps_ok(p, q, i + 1, used, v, false, allowed)) return false;
  for (int j = 0; j < (int)q.marks.size(); ++j) {
    if (used & (1 << j)) continue;
    int delta = p.marks[i].first * q.marks[j].second;
    bool nsame = same && p.marks[i] == q.marks[j];
    if (!overlaps_ok(p, q, i + 1, used | (1 << j), v + delta, nsame, allowed))
      return false;
  }
  return true;
}

static bool pair_safe(const Orbit &p, const Orbit &q, int m, int allowed) {
  return overlaps_ok(p, q, 0, 0, disjoint_dot(p, q, m), &p == &q, allowed);
}

static bool self_ok(const Orbit &p, int m, int allowed) {
  int diag = disjoint_dot(p, p, m);
  for (auto [x, y] : p.marks) diag += x * y;
  if (mod6(diag) != 0) return false;
  return pair_safe(p, p, m, allowed);
}

// Zero-sum sublist of diagonal products, or a swap that preserves one side,
// produces a forbidden collision. Same pruning as the earlier orbit search.
static void generate_orbits(int m, int max_support, int allowed,
                            vector<Orbit> &out) {
  Orbit cur;
  function<void(int, int)> rec = [&](int first, int sums) {
    for (cur.a = 0; cur.a < 6; ++cur.a)
      for (cur.b = 0; cur.b < 6; ++cur.b)
        if (self_ok(cur, m, allowed)) {
          Orbit o = cur;
          o.weight = orbit_weight(m, o.marks);
          if (o.weight > 0) out.push_back(o);
        }
    if ((int)cur.marks.size() == max_support) return;
    for (int id = first; id < 36; ++id) {
      int x = id / 6, y = id % 6;
      if (!x || !y) continue;
      bool swap = false;
      for (auto [u, v] : cur.marks)
        if ((u == x) != (v == y)) swap = true;
      if (swap) continue;
      int r = (x * y) % 6;
      int extra = ((sums << r) | (sums >> (6 - r))) & 63;
      if (extra & 1) continue;
      cur.marks.emplace_back(x, y);
      rec(id, sums | extra);
      cur.marks.pop_back();
    }
  };
  rec(1, 1);
}

struct SearchBest {
  int64_t score = 0;
  vector<int> idx;
};

static void clique_bnb(const vector<Orbit> &pool, const vector<vector<char>> &edge,
                       const vector<int> &order, SearchBest &best, int time_ms) {
  auto t0 = chrono::steady_clock::now();
  vector<int> chosen;
  function<void(const vector<int> &, int64_t)> rec = [&](const vector<int> &opts,
                                                         int64_t score) {
    if (timed_out()) return;
    auto now = chrono::steady_clock::now();
    if (chrono::duration_cast<chrono::milliseconds>(now - t0).count() > time_ms)
      return;
    if (score > best.score) {
      best.score = score;
      best.idx = chosen;
    }
    int64_t upper = score;
    for (int v : opts) upper += pool[v].weight;
    for (size_t j = 0; j < opts.size(); ++j) {
      if (upper <= best.score) break;
      int v = opts[j];
      vector<int> nxt;
      nxt.reserve(opts.size() - j);
      for (size_t k = j + 1; k < opts.size(); ++k)
        if (edge[v][opts[k]]) nxt.push_back(opts[k]);
      chosen.push_back(v);
      rec(nxt, score + pool[v].weight);
      chosen.pop_back();
      upper -= pool[v].weight;
      if (timed_out()) return;
    }
  };
  rec(order, 0);
}

static void materialize_orbit(int m, const Orbit &o, vector<vector<int>> &U,
                              vector<vector<int>> &V) {
  int k = (int)o.marks.size();
  if (k == 0) {
    U.push_back(vector<int>(m, o.a));
    V.push_back(vector<int>(m, o.b));
    return;
  }
  vector<pair<int, int>> seq = o.marks;
  sort(seq.begin(), seq.end());
  vector<int> pos(k);
  function<void(int, int)> place = [&](int i, int start) {
    if (i == k) {
      vector<pair<int, int>> perm = seq;
      do {
        vector<int> u(m, o.a), v(m, o.b);
        for (int t = 0; t < k; ++t) {
          u[pos[t]] = mod6(o.a + perm[t].first);
          v[pos[t]] = mod6(o.b + perm[t].second);
        }
        U.push_back(move(u));
        V.push_back(move(v));
      } while (next_permutation(perm.begin(), perm.end()));
      return;
    }
    for (int p = start; p <= m - (k - i); ++p) {
      pos[i] = p;
      place(i + 1, p + 1);
    }
  };
  place(0, 0);
}

static bool family_mv(const vector<vector<int>> &U, const vector<vector<int>> &V) {
  int M = (int)U.size();
  if (!M || (int)V.size() != M) return false;
  int m = (int)U[0].size();
  for (int i = 0; i < M; ++i) {
    int d = 0;
    for (int k = 0; k < m; ++k) d += U[i][k] * V[i][k];
    if (mod6(d) != 0) return false;
    for (int j = 0; j < M; ++j) {
      if (i == j) continue;
      int s = 0;
      for (int k = 0; k < m; ++k) s += U[i][k] * V[j][k];
      if (mod6(s) == 0) return false;
    }
  }
  return true;
}

static void unique_pairs(vector<vector<int>> &U, vector<vector<int>> &V) {
  struct Key {
    vector<int> u, v;
    bool operator==(const Key &o) const { return u == o.u && v == o.v; }
  };
  struct Hash {
    size_t operator()(const Key &k) const {
      size_t h = 1469598103934665603ull;
      for (int x : k.u) h = (h ^ (size_t)x) * 1099511628211ull;
      for (int x : k.v) h = (h ^ (size_t)x) * 1099511628211ull;
      return h;
    }
  };
  unordered_set<Key, Hash> seen;
  vector<vector<int>> U2, V2;
  unordered_set<string> seenU, seenV;
  auto enc = [](const vector<int> &a) {
    string s;
    s.resize(a.size());
    for (size_t i = 0; i < a.size(); ++i) s[i] = char('0' + a[i]);
    return s;
  };
  for (size_t i = 0; i < U.size(); ++i) {
    Key key{U[i], V[i]};
    if (!seen.insert(key).second) continue;
    string eu = enc(U[i]), ev = enc(V[i]);
    if (seenU.count(eu) || seenV.count(ev)) continue;
    seenU.insert(eu);
    seenV.insert(ev);
    U2.push_back(U[i]);
    V2.push_back(V[i]);
  }
  U.swap(U2);
  V.swap(V2);
}

static void write_family(const string &path, int m, const vector<vector<int>> &U,
                         const vector<vector<int>> &V, const string &tag) {
  FILE *f = fopen(path.c_str(), "w");
  if (!f) return;
  fprintf(f, "%d %d %s\n", m, (int)U.size(), tag.c_str());
  for (auto &u : U) {
    for (int i = 0; i < m; ++i) fprintf(f, "%d%c", u[i], i + 1 == m ? '\n' : ' ');
  }
  for (auto &v : V) {
    for (int i = 0; i < m; ++i) fprintf(f, "%d%c", v[i], i + 1 == m ? '\n' : ' ');
  }
  fclose(f);
}

static int64_t standing_record(int m) {
  switch (m) {
  case 6: return 116;
  case 7: return 196;
  case 8: return 266;
  case 12: return 1211;
  case 16: return 6188;
  case 17: return 8228;
  case 18: return 9844;
  case 20: return 19114;
  case 24: return 45357;
  default: return 0;
  }
}

static void run_orbit_search(int m, int max_support, int allowed, int time_ms,
                             const string &outdir) {
  set_deadline_ms(time_ms);
  vector<Orbit> pool;
  generate_orbits(m, max_support, allowed, pool);
  // Keep the heaviest unique patterns.
  sort(pool.begin(), pool.end(), [](const Orbit &x, const Orbit &y) {
    if (x.weight != y.weight) return x.weight > y.weight;
    if (x.a != y.a) return x.a < y.a;
    if (x.b != y.b) return x.b < y.b;
    return x.marks < y.marks;
  });
  const int CAP = (m <= 12 ? 2500 : 1800);
  if ((int)pool.size() > CAP) pool.resize(CAP);

  int n = (int)pool.size();
  vector<vector<char>> edge(n, vector<char>(n, 0));
#ifdef _OPENMP
#pragma omp parallel for schedule(dynamic)
#endif
  for (int i = 0; i < n; ++i) {
    for (int j = i; j < n; ++j) {
      bool ok = pair_safe(pool[i], pool[j], m, allowed) &&
                pair_safe(pool[j], pool[i], m, allowed);
      edge[i][j] = edge[j][i] = ok ? 1 : 0;
    }
  }
  vector<int> order(n);
  iota(order.begin(), order.end(), 0);
  SearchBest best;
  clique_bnb(pool, edge, order, best, time_ms);

  vector<vector<int>> U, V;
  for (int id : best.idx) materialize_orbit(m, pool[id], U, V);
  unique_pairs(U, V);
  int64_t rec = standing_record(m);
  bool mv = family_mv(U, V);
  printf("ORBIT m=%d support<=%d pool=%d union_weight=%lld unique=%zu mv=%d record=%lld\n",
         m, max_support, n, (long long)best.score, U.size(), mv ? 1 : 0,
         (long long)rec);
  printf("PATTERNS");
  for (int id : best.idx) {
    const auto &o = pool[id];
    printf(" [%d,%d", o.a, o.b);
    for (auto [x, y] : o.marks) printf(",[%d,%d]", x, y);
    printf("]");
  }
  printf("\n");
  if (mv && (int64_t)U.size() > rec) {
    string path = outdir + "/orbit_m" + to_string(m) + ".txt";
    write_family(path, m, U, V, "orbit");
    printf("CAPTURE orbit m=%d M=%zu\n", m, U.size());
  }
}

// Dihedral action on coordinates: rotations and reflections.
static void apply_dihedral(const vector<int> &u, int rot, int refl,
                           vector<int> &out) {
  int m = (int)u.size();
  out.resize(m);
  for (int i = 0; i < m; ++i) {
    int src = refl ? (rot - i) : (i - rot);
    src %= m;
    if (src < 0) src += m;
    out[i] = u[src];
  }
}

static void run_dihedral(int m, int time_ms, const string &outdir) {
  set_deadline_ms(time_ms);
  mt19937 rng(30 + m);
  int64_t rec = standing_record(m);
  int64_t bestM = 0;
  vector<vector<int>> bestU, bestV;
  // Seed from constant-weight vectors with a complementary partner, then take
  // the dihedral orbit and greedily add compatible seeds.
  vector<vector<vector<int>>> orbitU, orbitV;
  auto orbit_of = [&](const vector<int> &u, const vector<int> &v,
                      vector<vector<int>> &OU, vector<vector<int>> &OV) {
    OU.clear();
    OV.clear();
    unordered_set<string> seen;
    for (int refl = 0; refl < 2; ++refl)
      for (int rot = 0; rot < m; ++rot) {
        vector<int> uu, vv;
        apply_dihedral(u, rot, refl, uu);
        apply_dihedral(v, rot, refl, vv);
        string key;
        for (int x : uu) key.push_back(char('0' + x));
        key.push_back('|');
        for (int x : vv) key.push_back(char('0' + x));
        if (seen.insert(key).second) {
          OU.push_back(uu);
          OV.push_back(vv);
        }
      }
  };

  auto compatible_add = [&](vector<vector<int>> &U, vector<vector<int>> &V,
                            const vector<vector<int>> &OU,
                            const vector<vector<int>> &OV) {
    int mloc = m;
    for (size_t t = 0; t < OU.size(); ++t) {
      int d = 0;
      for (int k = 0; k < mloc; ++k) d += OU[t][k] * OV[t][k];
      if (mod6(d) != 0) return false;
    }
    for (size_t t = 0; t < OU.size(); ++t) {
      for (size_t i = 0; i < U.size(); ++i) {
        int s1 = 0, s2 = 0;
        for (int k = 0; k < mloc; ++k) {
          s1 += OU[t][k] * V[i][k];
          s2 += U[i][k] * OV[t][k];
        }
        if (mod6(s1) == 0 || mod6(s2) == 0) return false;
      }
      for (size_t s = 0; s < OU.size(); ++s) {
        if (s == t) continue;
        int ip = 0;
        for (int k = 0; k < mloc; ++k) ip += OU[t][k] * OV[s][k];
        if (mod6(ip) == 0) return false;
      }
    }
    for (size_t t = 0; t < OU.size(); ++t) {
      U.push_back(OU[t]);
      V.push_back(OV[t]);
    }
    unique_pairs(U, V);
    return true;
  };

  int trials = (m <= 8 ? 4000 : 800);
  for (int t = 0; t < trials && !timed_out(); ++t) {
    vector<int> u(m), v(m);
    int wt = 1 + (rng() % max(1, m / 2));
    vector<int> pos(m);
    iota(pos.begin(), pos.end(), 0);
    shuffle(pos.begin(), pos.end(), rng);
    int a = rng() % 6, b = rng() % 6;
    fill(u.begin(), u.end(), a);
    fill(v.begin(), v.end(), b);
    for (int i = 0; i < wt; ++i) {
      u[pos[i]] = rng() % 6;
      v[pos[i]] = rng() % 6;
    }
    int d = 0;
    for (int k = 0; k < m; ++k) d += u[k] * v[k];
    if (mod6(d) != 0) {
      // force isotropy by adjusting last free coordinate if possible
      bool fixed = false;
      for (int x = 0; x < 6 && !fixed; ++x) {
        v[pos[0]] = x;
        d = 0;
        for (int k = 0; k < m; ++k) d += u[k] * v[k];
        if (mod6(d) == 0) fixed = true;
      }
      if (!fixed) continue;
    }
    vector<vector<int>> OU, OV;
    orbit_of(u, v, OU, OV);
    vector<vector<int>> U, V;
    if (!compatible_add(U, V, OU, OV)) continue;
    // try to add more random dihedral orbits
    for (int extra = 0; extra < 40 && !timed_out(); ++extra) {
      vector<int> u2(m), v2(m);
      for (int k = 0; k < m; ++k) {
        u2[k] = rng() % 6;
        v2[k] = rng() % 6;
      }
      int dd = 0;
      for (int k = 0; k < m; ++k) dd += u2[k] * v2[k];
      if (mod6(dd) != 0) continue;
      vector<vector<int>> OU2, OV2;
      orbit_of(u2, v2, OU2, OV2);
      vector<vector<int>> Utry = U, Vtry = V;
      if (compatible_add(Utry, Vtry, OU2, OV2) && family_mv(Utry, Vtry)) {
        U.swap(Utry);
        V.swap(Vtry);
      }
    }
    if ((int64_t)U.size() > bestM && family_mv(U, V)) {
      bestM = U.size();
      bestU = U;
      bestV = V;
    }
  }
  printf("DIHEDRAL m=%d best=%lld record=%lld\n", m, (long long)bestM,
         (long long)rec);
  if (bestM > rec) {
    write_family(outdir + "/dihedral_m" + to_string(m) + ".txt", m, bestU, bestV,
                 "dihedral");
    printf("CAPTURE dihedral m=%d M=%lld\n", m, (long long)bestM);
  }
}

// Wreath: split coordinates into blocks of length blk, permute blocks.
static void run_wreath(int m, int time_ms, const string &outdir) {
  set_deadline_ms(time_ms);
  int64_t rec = standing_record(m);
  int64_t bestM = 0;
  vector<vector<int>> bestU, bestV;
  for (int blk = 2; blk <= 4; ++blk) {
    if (m % blk) continue;
    int nb = m / blk;
    if (nb > 8) continue;
    // Constant on blocks, marks choose a subset of blocks.
    for (int a = 0; a < 6; ++a)
      for (int b = 0; b < 6; ++b)
        for (int x = 1; x < 6; ++x)
          for (int y = 1; y < 6; ++y)
            for (int w = 1; w < nb; ++w) {
              if (timed_out()) break;
              vector<vector<int>> U, V;
              vector<int> id(nb);
              iota(id.begin(), id.end(), 0);
              vector<int> choose(nb, 0);
              fill(choose.end() - w, choose.end(), 1);
              do {
                vector<int> u(m, a), v(m, b);
                for (int i = 0; i < nb; ++i)
                  if (choose[i])
                    for (int t = 0; t < blk; ++t) {
                      u[i * blk + t] = mod6(a + x);
                      v[i * blk + t] = mod6(b + y);
                    }
                U.push_back(u);
                V.push_back(v);
              } while (next_permutation(choose.begin(), choose.end()));
              unique_pairs(U, V);
              if (family_mv(U, V) && (int64_t)U.size() > bestM) {
                bestM = U.size();
                bestU = U;
                bestV = V;
              }
            }
  }
  printf("WREATH m=%d best=%lld record=%lld\n", m, (long long)bestM,
         (long long)rec);
  if (bestM > rec) {
    write_family(outdir + "/wreath_m" + to_string(m) + ".txt", m, bestU, bestV,
                 "wreath");
    printf("CAPTURE wreath m=%d M=%lld\n", m, (long long)bestM);
  }
}

// CRT-coupled codes: residues mod 2 and mod 3 need not each be matching, but
// the pair of inner products may not both vanish off the diagonal.
static void run_crt(int m, int time_ms, const string &outdir) {
  set_deadline_ms(time_ms);
  mt19937 rng(90 + m);
  int64_t rec = standing_record(m);
  int64_t bestM = 0;
  vector<vector<int>> bestU, bestV;
  int trials = (m <= 8 ? 200 : 40);
  for (int t = 0; t < trials && !timed_out(); ++t) {
    vector<vector<int>> U, V;
    int target = (m <= 8 ? 400 : 80);
    int attempts = 0;
    while ((int)U.size() < target && attempts < 20000 && !timed_out()) {
      ++attempts;
      vector<int> u(m), v(m);
      for (int k = 0; k < m; ++k) {
        // Mix binary and ternary coordinates, then CRT-combine.
        int u2 = rng() & 1, u3 = rng() % 3;
        int v2 = rng() & 1, v3 = rng() % 3;
        // CRT: x ≡ u2 (mod 2), x ≡ u3 (mod 3)
        int uu = 0, vv = 0;
        for (int x = 0; x < 6; ++x) {
          if (x % 2 == u2 && x % 3 == u3) uu = x;
          if (x % 2 == v2 && x % 3 == v3) vv = x;
        }
        u[k] = uu;
        v[k] = vv;
      }
      int d = 0;
      for (int k = 0; k < m; ++k) d += u[k] * v[k];
      if (mod6(d) != 0) continue;
      bool ok = true;
      for (size_t i = 0; i < U.size() && ok; ++i) {
        int s1 = 0, s2 = 0, s3 = 0, s4 = 0;
        for (int k = 0; k < m; ++k) {
          s1 += u[k] * V[i][k];
          s2 += U[i][k] * v[k];
        }
        if (mod6(s1) == 0 || mod6(s2) == 0) ok = false;
        (void)s3;
        (void)s4;
      }
      if (!ok) continue;
      U.push_back(u);
      V.push_back(v);
    }
    unique_pairs(U, V);
    if (family_mv(U, V) && (int64_t)U.size() > bestM) {
      bestM = U.size();
      bestU = U;
      bestV = V;
    }
  }
  printf("CRT m=%d best=%lld record=%lld\n", m, (long long)bestM, (long long)rec);
  if (bestM > rec) {
    write_family(outdir + "/crt_m" + to_string(m) + ".txt", m, bestU, bestV, "crt");
    printf("CAPTURE crt m=%d M=%lld\n", m, (long long)bestM);
  }
}

// Non-diagonal bilinear form: <u,v>_B = sum u_i B_{ij} v_j. If B is invertible
// this is a coordinate change; we also try rank-deficient and block forms,
// then map back to standard coordinates when possible.
static void run_bilinear(int m, int time_ms, const string &outdir) {
  set_deadline_ms(time_ms);
  mt19937 rng(120 + m);
  int64_t rec = standing_record(m);
  int64_t bestM = 0;
  vector<vector<int>> bestU, bestV;
  // Try circulant bilinear forms and search isotropic matchings.
  for (int form = 0; form < 6 && !timed_out(); ++form) {
    vector<vector<int>> B(m, vector<int>(m, 0));
    for (int i = 0; i < m; ++i)
      for (int j = 0; j < m; ++j) {
        if (form == 0) B[i][j] = (i == j);
        else if (form == 1) B[i][j] = (i == j) ? 1 : 1; // all-ones
        else if (form == 2) B[i][j] = (j == (i + 1) % m);
        else if (form == 3) B[i][j] = (i <= j);
        else if (form == 4) B[i][j] = ((i + j) % 2 == 0);
        else B[i][j] = (i == j) ? 2 : 1;
      }
    auto ipB = [&](const vector<int> &u, const vector<int> &v) {
      int s = 0;
      for (int i = 0; i < m; ++i)
        for (int j = 0; j < m; ++j) s += u[i] * B[i][j] * v[j];
      return mod6(s);
    };
    vector<vector<int>> U, V;
    for (int att = 0; att < 8000 && !timed_out(); ++att) {
      vector<int> u(m), v(m);
      for (int k = 0; k < m; ++k) {
        u[k] = rng() % 6;
        v[k] = rng() % 6;
      }
      if (ipB(u, v) != 0) continue;
      bool ok = true;
      for (size_t i = 0; i < U.size(); ++i) {
        if (ipB(u, V[i]) == 0 || ipB(U[i], v) == 0) {
          ok = false;
          break;
        }
      }
      if (!ok) continue;
      U.push_back(u);
      V.push_back(v);
    }
    // Convert bilinear family to standard inner product by replacing v with Bv
    // when we want the standard form. Store the standard-form image.
    vector<vector<int>> Us = U, Vs(V.size(), vector<int>(m));
    for (size_t t = 0; t < V.size(); ++t)
      for (int i = 0; i < m; ++i) {
        int s = 0;
        for (int j = 0; j < m; ++j) s += B[i][j] * V[t][j];
        Vs[t][i] = mod6(s);
      }
    unique_pairs(Us, Vs);
    if (family_mv(Us, Vs) && (int64_t)Us.size() > bestM) {
      bestM = Us.size();
      bestU = Us;
      bestV = Vs;
    }
  }
  printf("BILINEAR m=%d best=%lld record=%lld\n", m, (long long)bestM,
         (long long)rec);
  if (bestM > rec) {
    write_family(outdir + "/bilinear_m" + to_string(m) + ".txt", m, bestU, bestV,
                 "bilinear");
    printf("CAPTURE bilinear m=%d M=%lld\n", m, (long long)bestM);
  }
}

// Asymmetric tensor: left factors from one orbit type, right from another.
static void run_tensor(int m, int time_ms, const string &outdir) {
  set_deadline_ms(time_ms);
  int64_t rec = standing_record(m);
  int64_t bestM = 0;
  vector<vector<int>> bestU, bestV;
  if (m % 2 == 0) {
    int h = m / 2;
    // Build a small family on h coordinates by weight-1 marks, then tensor
    // with a possibly different family. Direct Kronecker of matching vectors
    // fails because a matched zero factor kills the product; use the additive
    // layout (u,u') instead, already covered by concatenation of orbits.
    for (int a = 0; a < 6 && !timed_out(); ++a)
      for (int b = 0; b < 6; ++b) {
        vector<vector<int>> U, V;
        for (int i = 0; i < h; ++i)
          for (int j = 0; j < h; ++j) {
            vector<int> u(m, a), v(m, b);
            u[i] = mod6(a + 1);
            v[j] = mod6(b + 1);
            // second block uses a different mark
            u[h + ((i + 1) % h)] = mod6(a + 2);
            v[h + ((j + 1) % h)] = mod6(b + 3);
            int d = 0;
            for (int k = 0; k < m; ++k) d += u[k] * v[k];
            if (mod6(d) != 0) continue;
            U.push_back(u);
            V.push_back(v);
          }
        unique_pairs(U, V);
        // greedy filter to an MV subfamily
        vector<vector<int>> U2, V2;
        for (size_t t = 0; t < U.size(); ++t) {
          bool ok = true;
          int d = 0;
          for (int k = 0; k < m; ++k) d += U[t][k] * V[t][k];
          if (mod6(d) != 0) continue;
          for (size_t i = 0; i < U2.size(); ++i) {
            int s1 = 0, s2 = 0;
            for (int k = 0; k < m; ++k) {
              s1 += U[t][k] * V2[i][k];
              s2 += U2[i][k] * V[t][k];
            }
            if (mod6(s1) == 0 || mod6(s2) == 0) {
              ok = false;
              break;
            }
          }
          if (ok) {
            U2.push_back(U[t]);
            V2.push_back(V[t]);
          }
        }
        if (family_mv(U2, V2) && (int64_t)U2.size() > bestM) {
          bestM = U2.size();
          bestU = U2;
          bestV = V2;
        }
      }
  }
  printf("TENSOR m=%d best=%lld record=%lld\n", m, (long long)bestM,
         (long long)rec);
  if (bestM > rec) {
    write_family(outdir + "/tensor_m" + to_string(m) + ".txt", m, bestU, bestV,
                 "tensor");
    printf("CAPTURE tensor m=%d M=%lld\n", m, (long long)bestM);
  }
}

static bool load_family(const string &path, int &m, vector<vector<int>> &U,
                        vector<vector<int>> &V) {
  FILE *f = fopen(path.c_str(), "r");
  if (!f) return false;
  int M;
  char tag[64];
  if (fscanf(f, "%d %d %63s", &m, &M, tag) != 3) {
    fclose(f);
    return false;
  }
  U.assign(M, vector<int>(m));
  V.assign(M, vector<int>(m));
  for (int i = 0; i < M; ++i)
    for (int k = 0; k < m; ++k)
      if (fscanf(f, "%d", &U[i][k]) != 1) {
        fclose(f);
        return false;
      }
  for (int i = 0; i < M; ++i)
    for (int k = 0; k < m; ++k)
      if (fscanf(f, "%d", &V[i][k]) != 1) {
        fclose(f);
        return false;
      }
  fclose(f);
  return true;
}

static void run_local(int m, int time_ms, const string &seed_path,
                      const string &outdir) {
  set_deadline_ms(time_ms);
  mt19937 rng(7 + m);
  vector<vector<int>> U, V;
  int mm = m;
  if (!seed_path.empty()) load_family(seed_path, mm, U, V);
  if (U.empty()) {
    // start from a translated weight-1 orbit if possible
    Orbit o;
    o.a = 0;
    o.b = 5;
    o.marks = {{1, 1}};
    if (self_ok(o, m, 62)) materialize_orbit(m, o, U, V);
  }
  auto try_insert = [&](const vector<int> &u, const vector<int> &v) {
    int d = 0;
    for (int k = 0; k < m; ++k) d += u[k] * v[k];
    if (mod6(d) != 0) return false;
    for (size_t i = 0; i < U.size(); ++i) {
      int s1 = 0, s2 = 0;
      for (int k = 0; k < m; ++k) {
        s1 += u[k] * V[i][k];
        s2 += U[i][k] * v[k];
      }
      if (mod6(s1) == 0 || mod6(s2) == 0) return false;
      if (U[i] == u || V[i] == v) return false;
    }
    U.push_back(u);
    V.push_back(v);
    return true;
  };

  int64_t rec = standing_record(m);
  int64_t bestM = U.size();
  vector<vector<int>> bestU = U, bestV = V;
  int N = 1;
  for (int i = 0; i < m; ++i) N *= 6;
  // Random isotropic proposals. For m>=12 the ambient space is huge, so sample.
  int proposals = (m <= 8 ? 200000 : 40000);
  for (int t = 0; t < proposals && !timed_out(); ++t) {
    vector<int> u(m), v(m);
    for (int k = 0; k < m; ++k) {
      u[k] = rng() % 6;
      v[k] = rng() % 6;
    }
    int d = 0;
    for (int k = 0; k < m; ++k) d += u[k] * v[k];
    if (mod6(d) != 0) {
      v[0] = 0;
      d = 0;
      for (int k = 0; k < m; ++k) d += u[k] * v[k];
      bool fixed = false;
      for (int x = 0; x < 6; ++x) {
        v[0] = x;
        d = 0;
        for (int k = 0; k < m; ++k) d += u[k] * v[k];
        if (mod6(d) == 0) {
          fixed = true;
          break;
        }
      }
      if (!fixed) continue;
    }
    try_insert(u, v);
    if ((int64_t)U.size() > bestM) {
      bestM = U.size();
      bestU = U;
      bestV = V;
    }
    // occasional ruin: drop a random element
    if (!U.empty() && (rng() % 400 == 0)) {
      int i = rng() % U.size();
      U.erase(U.begin() + i);
      V.erase(V.begin() + i);
    }
  }
  (void)N;
  bool mv = family_mv(bestU, bestV);
  printf("LOCAL m=%d best=%lld mv=%d record=%lld\n", m, (long long)bestM,
         mv ? 1 : 0, (long long)rec);
  if (mv && bestM > rec) {
    write_family(outdir + "/local_m" + to_string(m) + ".txt", m, bestU, bestV,
                 "local");
    printf("CAPTURE local m=%d M=%lld\n", m, (long long)bestM);
  }
}

int main(int argc, char **argv) {
  string mode = argc > 1 ? argv[1] : "all";
  string outdir = argc > 2 ? argv[2] : ".";
  int time_ms = argc > 3 ? atoi(argv[3]) : 20000;
  vector<int> ms = {6, 7, 8, 12, 16, 17, 18, 20, 24};
  if (mode == "orbit" || mode == "all") {
    for (int m : ms) {
      int support = (m <= 8 ? 6 : 6);
      run_orbit_search(m, support, 62, time_ms, outdir);
    }
  }
  if (mode == "dihedral" || mode == "all") {
    for (int m : ms) run_dihedral(m, time_ms, outdir);
  }
  if (mode == "wreath" || mode == "all") {
    for (int m : ms) run_wreath(m, time_ms, outdir);
  }
  if (mode == "crt" || mode == "all") {
    for (int m : ms) run_crt(m, time_ms, outdir);
  }
  if (mode == "bilinear" || mode == "all") {
    for (int m : ms) run_bilinear(m, time_ms, outdir);
  }
  if (mode == "tensor" || mode == "all") {
    for (int m : ms) run_tensor(m, time_ms, outdir);
  }
  if (mode == "local") {
    int m = argc > 4 ? atoi(argv[4]) : 6;
    string seed = argc > 5 ? argv[5] : "";
    run_local(m, time_ms, seed, outdir);
  }
  return 0;
}
