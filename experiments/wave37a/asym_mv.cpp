// Wave 37A: asymmetric Z/6Z matching-vector search.
// Weight profiles, two-block layouts, code lifts, insertion and ruin-recreate.
// Compile: g++ -O3 -march=native -fopenmp -std=c++17 asym_mv.cpp -o asym_mv
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <functional>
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
static bool timed_out() { return chrono::steady_clock::now() >= g_deadline; }
static void set_deadline_ms(int ms) {
  g_deadline = chrono::steady_clock::now() + chrono::milliseconds(ms);
}

static inline int mod6(int x) {
  x %= 6;
  return x < 0 ? x + 6 : x;
}

struct Family {
  int m = 0;
  vector<vector<int>> U, V;
};

static int ip(const vector<int> &a, const vector<int> &b) {
  int s = 0;
  for (size_t i = 0; i < a.size(); ++i) s += a[i] * b[i];
  return mod6(s);
}

static bool is_mv(const Family &F) {
  int M = (int)F.U.size();
  if (M == 0 || (int)F.V.size() != M) return false;
  for (int i = 0; i < M; ++i) {
    if (ip(F.U[i], F.V[i]) != 0) return false;
    for (int j = 0; j < M; ++j) {
      if (i != j && ip(F.U[i], F.V[j]) == 0) return false;
    }
  }
  return true;
}

static uint64_t pack6(const vector<int> &x) {
  uint64_t z = 0;
  for (int v : x) z = z * 6 + (uint64_t)v;
  return z;
}

static bool insert_pair(Family &F, const vector<int> &u, const vector<int> &v) {
  if (ip(u, v) != 0) return false;
  for (size_t i = 0; i < F.U.size(); ++i) {
    if (ip(F.U[i], v) == 0) return false;
    if (ip(u, F.V[i]) == 0) return false;
    if (F.U[i] == u || F.V[i] == v) return false;
  }
  F.U.push_back(u);
  F.V.push_back(v);
  return true;
}

static void decode(uint64_t code, int m, vector<int> &x) {
  x.assign(m, 0);
  for (int i = m - 1; i >= 0; --i) {
    x[i] = (int)(code % 6);
    code /= 6;
  }
}

static uint64_t pow6(int m) {
  uint64_t z = 1;
  for (int i = 0; i < m; ++i) z *= 6;
  return z;
}

// Exhaustive insertion for small m: scan every left vector, seek a partner.
static int exhaustive_insert(Family &F, int alphabet_u, int alphabet_v) {
  // alphabet_* : 0 = full Z/6, 1 = {0,1}, 2 = {0,1,2}, 3 = {0,2,4}
  int m = F.m;
  uint64_t N = pow6(m);
  if (N > 300000) return 0;
  int added = 0;
  vector<int> u(m), v(m);
  auto in_alpha = [](int a, int x) {
    if (a == 0) return true;
    if (a == 1) return x == 0 || x == 1;
    if (a == 2) return x >= 0 && x <= 2;
    if (a == 3) return x % 2 == 0;
    return true;
  };
  for (uint64_t cu = 0; cu < N && !timed_out(); ++cu) {
    decode(cu, m, u);
    bool ok_u = true;
    for (int i = 0; i < m; ++i)
      if (!in_alpha(alphabet_u, u[i])) ok_u = false;
    if (!ok_u) continue;
    bool clash = false;
    for (auto &uu : F.U)
      if (uu == u) clash = true;
    if (clash) continue;
    // u must be nonorthogonal to every existing right vector? No: the new
    // left vector must pair with a right vector that misses every old left,
    // and the new left must miss every old right.
    bool hits_old_right = false;
    for (auto &vv : F.V)
      if (ip(u, vv) == 0) hits_old_right = true;
    if (hits_old_right) continue;
    for (uint64_t cv = 0; cv < N; ++cv) {
      decode(cv, m, v);
      bool ok_v = true;
      for (int i = 0; i < m; ++i)
        if (!in_alpha(alphabet_v, v[i])) ok_v = false;
      if (!ok_v) continue;
      if (insert_pair(F, u, v)) {
        ++added;
        break;
      }
    }
  }
  return added;
}

static bool load_json_family_m6_116(Family &F) {
  // Loaded by the Python driver into a plain text seed instead.
  return false;
}

static bool load_txt(const string &path, Family &F) {
  FILE *f = fopen(path.c_str(), "r");
  if (!f) return false;
  int M;
  if (fscanf(f, "%d %d", &F.m, &M) != 2) {
    fclose(f);
    return false;
  }
  F.U.assign(M, vector<int>(F.m));
  F.V.assign(M, vector<int>(F.m));
  for (int i = 0; i < M; ++i)
    for (int k = 0; k < F.m; ++k)
      if (fscanf(f, "%d", &F.U[i][k]) != 1) {
        fclose(f);
        return false;
      }
  for (int i = 0; i < M; ++i)
    for (int k = 0; k < F.m; ++k)
      if (fscanf(f, "%d", &F.V[i][k]) != 1) {
        fclose(f);
        return false;
      }
  fclose(f);
  return true;
}

static void save_txt(const string &path, const Family &F) {
  FILE *f = fopen(path.c_str(), "w");
  if (!f) return;
  fprintf(f, "%d %d\n", F.m, (int)F.U.size());
  for (auto &u : F.U) {
    for (int x : u) fprintf(f, "%d ", x);
    fprintf(f, "\n");
  }
  for (auto &v : F.V) {
    for (int x : v) fprintf(f, "%d ", x);
    fprintf(f, "\n");
  }
  fclose(f);
}

static void ruin_recreate(Family &F, int rounds, mt19937 &rng, int alphabet_u,
                          int alphabet_v) {
  Family best = F;
  uint64_t N = pow6(F.m);
  bool small = N <= 300000;
  for (int r = 0; r < rounds && !timed_out(); ++r) {
    Family G = best;
    int drop = 1 + (int)(rng() % 4);
    if ((int)G.U.size() <= drop + 1) continue;
    for (int t = 0; t < drop; ++t) {
      int i = (int)(rng() % G.U.size());
      G.U.erase(G.U.begin() + i);
      G.V.erase(G.V.begin() + i);
    }
    // Full rescans are expensive, so ruin-recreate uses samples and only
    // occasionally falls back to an exhaustive pass.
    if (small && (r % 6 == 5)) exhaustive_insert(G, alphabet_u, alphabet_v);
    vector<int> u(G.m), v(G.m);
    for (int s = 0; s < 30000 && !timed_out(); ++s) {
      for (int k = 0; k < G.m; ++k) {
        u[k] = (int)(rng() % 6);
        v[k] = (int)(rng() % 6);
      }
      insert_pair(G, u, v);
    }
    if (G.U.size() > best.U.size() && is_mv(G)) {
      best = G;
      printf("RUIN m=%d M=%d\n", best.m, (int)best.U.size());
      fflush(stdout);
    }
  }
  F = best;
}

// Reed-Muller RM(1,r) evaluation vectors over F2, lifted to Z/6, paired with
// a complementary right vector. Also the dual/even subcode.
static Family rm_family(int r, int lift) {
  int m = 1 << r;
  Family F;
  F.m = m;
  // affine functions: a0 + a·x, 2^{r+1} of them. Too small usually, so also
  // take all weight-w RM(r-2,r) words when m is small.
  int words = 1 << (r + 1);
  for (int mask = 0; mask < words; ++mask) {
    vector<int> u(m), v(m);
    for (int x = 0; x < m; ++x) {
      int bit = (mask & 1);
      for (int i = 0; i < r; ++i)
        if ((x >> i) & 1) bit ^= (mask >> (i + 1)) & 1;
      if (lift == 0) {
        u[x] = bit;          // F2
        v[x] = bit ? 1 : 0;
      } else if (lift == 1) {
        u[x] = bit;          // F2 left
        v[x] = bit ? 0 : 5;  // complementary right, asymmetric
      } else {
        u[x] = bit ? 2 : 0;  // even / F3-lift
        v[x] = bit ? 3 : 1;
      }
    }
    insert_pair(F, u, v);
  }
  return F;
}

// Inner product of binary slice indicators depends only on block intersections.
static bool two_block_full_ok(int n1, int n2, int w1, int w2, int a1, int b1,
                              int a2, int b2) {
  auto ip_of = [&](int t1, int t2) {
    int s1 = (a1 - b1) * t1 + b1 * w1;
    int s2 = (a2 - b2) * t2 + b2 * w2;
    return mod6(s1 + s2);
  };
  if (ip_of(w1, w2) != 0) return false;
  int t1lo = max(0, 2 * w1 - n1), t2lo = max(0, 2 * w2 - n2);
  for (int t1 = t1lo; t1 <= w1; ++t1)
    for (int t2 = t2lo; t2 <= w2; ++t2) {
      if (t1 == w1 && t2 == w2) continue;
      if (ip_of(t1, t2) == 0) return false;
    }
  return true;
}

static Family materialize_two_block(int n1, int n2, int w1, int w2, int a1,
                                    int b1, int a2, int b2) {
  Family F;
  F.m = n1 + n2;
  vector<int> pos1(w1), pos2(w2);
  function<void(int, int)> rec1 = [&](int i, int start) {
    if (i == w1) {
      function<void(int, int)> rec2 = [&](int j, int start2) {
        if (j == w2) {
          vector<int> u(n1 + n2, 0), v(n1 + n2, 0);
          for (int t = 0; t < n1; ++t) v[t] = b1;
          for (int t = 0; t < n2; ++t) v[n1 + t] = b2;
          for (int p : pos1) {
            u[p] = 1;
            v[p] = a1;
          }
          for (int p : pos2) {
            u[n1 + p] = 1;
            v[n1 + p] = a2;
          }
          F.U.push_back(u);
          F.V.push_back(v);
          return;
        }
        for (int p = start2; p <= n2 - (w2 - j); ++p) {
          pos2[j] = p;
          rec2(j + 1, p + 1);
        }
      };
      rec2(0, 0);
      return;
    }
    for (int p = start; p <= n1 - (w1 - i); ++p) {
      pos1[i] = p;
      rec1(i + 1, p + 1);
    }
  };
  rec1(0, 0);
  return F;
}

// Two-block family: left binary indicators of (A,B) with |A|=w1, |B|=w2,
// right vector constant alpha on the set and beta off the set, independently
// on each block. Keep the subset that satisfies the MV Gram.
static Family two_block_slice(int n1, int n2, int w1, int w2, int a1, int b1,
                              int a2, int b2) {
  Family F;
  F.m = n1 + n2;
  vector<vector<int>> candU, candV;
  vector<int> pos1(w1), pos2(w2);
  // generate combinations iteratively
  function<void(int, int, vector<int> &)> gen = [&](int i, int start,
                                                    vector<int> &pos) {
    // placeholder to keep compiler happy; real generation below
    (void)i;
    (void)start;
    (void)pos;
  };
  (void)gen;
  auto combinations = [](int n, int w) {
    vector<vector<int>> out;
    vector<int> pos(w);
    function<void(int, int)> rec = [&](int i, int start) {
      if (i == w) {
        out.push_back(pos);
        return;
      }
      for (int p = start; p <= n - (w - i); ++p) {
        pos[i] = p;
        rec(i + 1, p + 1);
      }
    };
    if (w >= 0 && w <= n) rec(0, 0);
    return out;
  };
  auto C1 = combinations(n1, w1);
  auto C2 = combinations(n2, w2);
  for (auto &A : C1) {
    for (auto &B : C2) {
      vector<int> u(n1 + n2, 0), v(n1 + n2, 0);
      for (int i = 0; i < n1; ++i) v[i] = b1;
      for (int i = 0; i < n2; ++i) v[n1 + i] = b2;
      for (int p : A) {
        u[p] = 1;
        v[p] = a1;
      }
      for (int p : B) {
        u[n1 + p] = 1;
        v[n1 + p] = a2;
      }
      candU.push_back(u);
      candV.push_back(v);
    }
  }
  // Greedy MV subset, deterministic order.
  for (size_t i = 0; i < candU.size(); ++i) insert_pair(F, candU[i], candV[i]);
  return F;
}

// Wreath-style: blocks of length b, each block carries a local pattern, and
// the block tuple is constant on a subset of blocks.
static Family wreath_blocks(int blocks, int blen, int active, int ua, int ub,
                            int va, int vb) {
  Family F;
  F.m = blocks * blen;
  vector<int> choose(active);
  function<void(int, int)> rec = [&](int i, int start) {
    if (timed_out()) return;
    if (i == active) {
      vector<int> u(F.m, ub), v(F.m, vb);
      for (int t = 0; t < active; ++t) {
        for (int k = 0; k < blen; ++k) {
          u[choose[t] * blen + k] = ua;
          v[choose[t] * blen + k] = va;
        }
      }
      insert_pair(F, u, v);
      return;
    }
    for (int p = start; p <= blocks - (active - i); ++p) {
      choose[i] = p;
      rec(i + 1, p + 1);
    }
  };
  rec(0, 0);
  return F;
}

static void report(const char *tag, const Family &F, int target) {
  bool ok = is_mv(F);
  int asym = 0;
  for (size_t i = 0; i < F.U.size(); ++i)
    if (F.U[i] != F.V[i]) ++asym;
  printf("%s m=%d M=%d mv=%d asym=%d target=%d beat=%d\n", tag, F.m,
         (int)F.U.size(), ok ? 1 : 0, asym, target,
         (ok && (int)F.U.size() > target) ? 1 : 0);
  fflush(stdout);
}

int main(int argc, char **argv) {
  int budget_ms = 160000;
  if (argc > 1) budget_ms = atoi(argv[1]);
  if (budget_ms > 175000) budget_ms = 175000;
  set_deadline_ms(budget_ms);
  mt19937 rng(3701);

  printf("ASYM_MV start budget_ms=%d\n", budget_ms);

  // Standing targets from the mission / verified orbit unions.
  // Search tries to beat these, not merely match them.
  const int target6 = 124;

  Family seed;
  if (load_txt("experiments/wave37a/seed_m6.txt", seed)) {
    printf("SEED m=%d M=%d mv=%d\n", seed.m, (int)seed.U.size(), is_mv(seed));
    Family F = seed;
    int add = exhaustive_insert(F, 0, 0);
    printf("INSERT_FULL m=6 added=%d M=%d\n", add, (int)F.U.size());
    // weight-profile insertions
    // A few asymmetric weight profiles: binary left / free right, ternary
    // left / even right, and even left / free right.
    vector<pair<int, int>> profiles = {{1, 0}, {1, 2}, {2, 3}, {3, 0}, {0, 1}};
    for (auto [au, av] : profiles) {
      if (timed_out()) break;
      Family G = seed;
      int a = exhaustive_insert(G, au, av);
      printf("PROFILE au=%d av=%d added=%d M=%d\n", au, av, a, (int)G.U.size());
      if (G.U.size() > F.U.size()) F = G;
    }
    ruin_recreate(F, 12, rng, 0, 0);
    report("M6_SEARCH", F, target6);
    if (is_mv(F)) save_txt("experiments/wave37a/best_m6.txt", F);
  } else {
    printf("NO_SEED_M6\n");
  }

  // Structured asymmetric families, compared with C(m,5) and standing sizes.
  struct Target {
    int m, standing;
  };
  // standing sizes used only as comparison thresholds
  vector<pair<int, int>> stands = {{6, 124},  {7, 196},  {8, 266},
                                   {9, 387},  {10, 605}, {11, 957},
                                   {12, 1211}, {13, 2158}, {14, 3185},
                                   {15, 4383}, {16, 6188}, {17, 8228},
                                   {18, 9844}, {20, 19114}};

  for (int r = 3; r <= 4 && !timed_out(); ++r) {
    for (int lift = 0; lift <= 2; ++lift) {
      Family F = rm_family(r, lift);
      char tag[64];
      snprintf(tag, sizeof(tag), "RM r=%d lift=%d", r, lift);
      int standing = 0;
      for (auto [m, s] : stands)
        if (m == F.m) standing = s;
      report(tag, F, standing);
    }
  }

  // Two-block slices on small splits.
  vector<tuple<int, int, int, int>> splits = {
      {4, 4, 2, 2}, {5, 5, 2, 2}, {6, 6, 2, 3}, {8, 8, 3, 3},
      {8, 9, 3, 3}, {9, 9, 3, 3}, {6, 11, 2, 4}, {8, 10, 3, 4}};
  for (auto [n1, n2, w1, w2] : splits) {
    if (timed_out()) break;
    int bestM = 0;
    Family bestF;
    int m = n1 + n2;
    int standing = 0;
    for (auto [mm, s] : stands)
      if (mm == m) standing = s;
    // Full product slices, checked from intersection counts.
    const int alph2[] = {0, 1, 2, 3, 4, 5};
    for (int ww1 = 1; ww1 <= min(n1, 5); ++ww1)
      for (int ww2 = 1; ww2 <= min(n2, 5); ++ww2) {
        long long sz = 1;
        for (int i = 0; i < ww1; ++i) sz = sz * (n1 - i) / (i + 1);
        for (int i = 0; i < ww2; ++i) sz = sz * (n2 - i) / (i + 1);
        if (sz > 25000) continue;
        for (int a1 : alph2)
          for (int b1 : alph2)
            for (int a2 : alph2)
              for (int b2 : alph2) {
                if (!two_block_full_ok(n1, n2, ww1, ww2, a1, b1, a2, b2))
                  continue;
                if ((int)sz > bestM) {
                  bestM = (int)sz;
                  bestF = materialize_two_block(n1, n2, ww1, ww2, a1, b1, a2, b2);
                }
              }
      }
    char tag[80];
    snprintf(tag, sizeof(tag), "TWOBLOCK %d+%d w=%d,%d", n1, n2, w1, w2);
    report(tag, bestF, standing);
    if (standing && bestM > standing && is_mv(bestF)) {
      char path[128];
      snprintf(path, sizeof(path), "experiments/wave37a/best_m%d.txt", m);
      save_txt(path, bestF);
    }
  }

  // Wreath block families.
  vector<tuple<int, int, int>> wreaths = {{4, 2, 2}, {4, 3, 2}, {5, 3, 2},
                                         {6, 3, 2}, {4, 4, 2}, {5, 4, 2},
                                         {6, 3, 3}, {4, 5, 2}};
  for (auto [blocks, blen, active] : wreaths) {
    if (timed_out()) break;
    int bestM = 0;
    Family bestF;
    const int alph[] = {0, 1, 2, 3, 5};
    for (int ua : alph)
      for (int va : alph)
        for (int ub : alph)
          for (int vb : alph) {
            if (ua == ub && va == vb) continue;
            Family F = wreath_blocks(blocks, blen, active, ua, ub, va, vb);
            if ((int)F.U.size() > bestM && is_mv(F)) {
              bestM = (int)F.U.size();
              bestF = F;
            }
          }
    int m = blocks * blen;
    int standing = 0;
    for (auto [mm, s] : stands)
      if (mm == m) standing = s;
    char tag[80];
    snprintf(tag, sizeof(tag), "WREATH %dx%d act=%d", blocks, blen, active);
    report(tag, bestF, standing);
  }

  // Larger-m sampled insertion from padded seeds if present.
  for (int m : {8, 12, 16, 17, 18, 20}) {
    if (timed_out()) break;
    char path[128];
    snprintf(path, sizeof(path), "experiments/wave37a/seed_m%d.txt", m);
    Family F;
    if (!load_txt(path, F)) continue;
    printf("SEED m=%d M=%d mv=%d\n", F.m, (int)F.U.size(), is_mv(F));
    int standing = (int)F.U.size();
    // sampled asymmetric insertions
    vector<int> u(F.m), v(F.m);
    int added = 0;
    for (int s = 0; s < 300000 && !timed_out(); ++s) {
      int mode = s % 4;
      for (int k = 0; k < F.m; ++k) {
        if (mode == 0) {
          u[k] = rng() & 1;
          v[k] = rng() % 6;
        } else if (mode == 1) {
          u[k] = rng() % 3;
          v[k] = (rng() % 3) * 2;
        } else if (mode == 2) {
          u[k] = rng() % 6;
          v[k] = rng() % 6;
        } else {
          u[k] = (rng() & 1) ? 1 : 0;
          v[k] = (rng() & 1) ? 2 : 5;
        }
      }
      if (insert_pair(F, u, v)) ++added;
    }
    printf("SAMPLE_INSERT m=%d added=%d M=%d\n", m, added, (int)F.U.size());
    report("SAMPLE", F, standing);
    if ((int)F.U.size() > standing && is_mv(F)) save_txt(path + string(".out"), F);
  }

  printf("ASYM_MV done\n");
  return 0;
}
