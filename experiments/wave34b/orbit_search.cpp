// Wave 34B: exact S_m orbit-union search for Z/6Z matching vectors.
// Marks may use any delta in {0,1,2,3,4,5}^2 except (0,0).
// Compile: g++ -O3 -march=native -fopenmp -std=c++17 orbit_search.cpp -o orbit_search
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <functional>
#include <numeric>
#include <string>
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

struct Orbit {
  int a = 0, b = 0;
  vector<pair<int, int>> marks;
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
  return overlaps_ok(p, q, 0, 0, disjoint_dot(p, q, m),
                     p.a == q.a && p.b == q.b && p.marks == q.marks, allowed);
}

static bool self_ok(const Orbit &p, int m, int allowed) {
  int diag = disjoint_dot(p, p, m);
  for (auto [x, y] : p.marks) diag += x * y;
  if (mod6(diag) != 0) return false;
  return pair_safe(p, p, m, allowed);
}

static void print_orbit(const Orbit &o) {
  printf("[%d,%d", o.a, o.b);
  for (auto [x, y] : o.marks) printf(",[%d,%d]", x, y);
  printf("]");
}

// Generate nondecreasing mark multisets. Optional zero-delta marks are allowed
// when allow_zero is true. Identical-mark runs are unrestricted.
static void generate_orbits(int m, int max_support, int allowed, bool allow_zero,
                            int64_t min_weight, vector<Orbit> &out) {
  vector<pair<int, int>> alphabet;
  for (int x = 0; x < 6; ++x)
    for (int y = 0; y < 6; ++y) {
      if (x == 0 && y == 0) continue;
      if (!allow_zero && (x == 0 || y == 0)) continue;
      alphabet.emplace_back(x, y);
    }
  Orbit cur;
  function<void(int)> rec = [&](int first) {
    if (timed_out()) return;
    for (cur.a = 0; cur.a < 6; ++cur.a)
      for (cur.b = 0; cur.b < 6; ++cur.b) {
        int diag = disjoint_dot(cur, cur, m);
        for (auto [x, y] : cur.marks) diag += x * y;
        if (mod6(diag) != 0) continue;
        if (!self_ok(cur, m, allowed)) continue;
        Orbit o = cur;
        o.weight = orbit_weight(m, o.marks);
        if (o.weight >= min_weight) out.push_back(o);
      }
    if ((int)cur.marks.size() == max_support) return;
    for (int id = first; id < (int)alphabet.size(); ++id) {
      cur.marks.push_back(alphabet[id]);
      rec(id);
      cur.marks.pop_back();
      if (timed_out()) return;
    }
  };
  rec(0);
}

struct Best {
  int64_t score = 0;
  vector<int> idx;
};

static void clique_bnb(const vector<Orbit> &pool, const vector<vector<char>> &edge,
                       Best &best, int time_ms) {
  auto t0 = chrono::steady_clock::now();
  int n = (int)pool.size();
  vector<int> order(n);
  iota(order.begin(), order.end(), 0);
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

static int64_t binom(int n, int k) {
  if (k < 0 || k > n) return 0;
  int64_t r = 1;
  for (int i = 1; i <= k; ++i) r = r * (n - k + i) / i;
  return r;
}

int main(int argc, char **argv) {
  int m = argc > 1 ? atoi(argv[1]) : 17;
  int max_support = argc > 2 ? atoi(argv[2]) : 5;
  int allowed = argc > 3 ? atoi(argv[3]) : 62;
  int time_ms = argc > 4 ? atoi(argv[4]) : 150000;
  int allow_zero = argc > 5 ? atoi(argv[5]) : 1;
  int cap = argc > 6 ? atoi(argv[6]) : 4000;
  set_deadline_ms(time_ms);

  vector<Orbit> pool;
  generate_orbits(m, max_support, allowed, allow_zero != 0, 1, pool);
  bool complete = !timed_out();
  sort(pool.begin(), pool.end(), [](const Orbit &x, const Orbit &y) {
    if (x.weight != y.weight) return x.weight > y.weight;
    if (x.a != y.a) return x.a < y.a;
    if (x.b != y.b) return x.b < y.b;
    return x.marks < y.marks;
  });
  int raw = (int)pool.size();
  int64_t max_single = raw ? pool[0].weight : 0;
  printf("GEN m=%d support<=%d allowed=%d zero=%d raw_orbits=%d complete=%d max_single=%lld C5=%lld C6=%lld C7=%lld C8=%lld\n",
         m, max_support, allowed, allow_zero, raw, complete ? 1 : 0,
         (long long)max_single, (long long)binom(m, 5), (long long)binom(m, 6),
         (long long)binom(m, 7), (long long)binom(m, 8));
  if (raw) {
    printf("HEAVIEST ");
    print_orbit(pool[0]);
    printf(" weight=%lld\n", (long long)pool[0].weight);
  }

  // Report the heaviest orbit of each support.
  for (int k = 0; k <= max_support; ++k) {
    int64_t bestw = 0;
    const Orbit *besto = nullptr;
    int count = 0;
    for (const auto &o : pool)
      if ((int)o.marks.size() == k) {
        ++count;
        if (o.weight > bestw) {
          bestw = o.weight;
          besto = &o;
        }
      }
    printf("SUPPORT k=%d count=%d best=%lld", k, count, (long long)bestw);
    if (besto) {
      printf(" ");
      print_orbit(*besto);
    }
    printf("\n");
  }

  if ((int)pool.size() > cap) pool.resize(cap);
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
  Best best;
  int remain = (int)chrono::duration_cast<chrono::milliseconds>(
                   g_deadline - chrono::steady_clock::now())
                   .count();
  if (remain < 1000) remain = 1000;
  clique_bnb(pool, edge, best, remain);
  printf("UNION m=%d pool=%d score=%lld n_orbits=%zu timeout=%d\n", m, n,
         (long long)best.score, best.idx.size(), timed_out() ? 1 : 0);
  printf("PATTERNS");
  for (int id : best.idx) {
    printf(" ");
    print_orbit(pool[id]);
  }
  printf("\n");
  return 0;
}
