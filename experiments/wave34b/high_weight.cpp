// Search self-compatible translated orbits of support 6,7,8.
// Cheap canonical collisions reject most candidates before the full overlap walk.
// Compile: g++ -O3 -march=native -fopenmp -std=c++17 high_weight.cpp -o high_weight
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <functional>
#include <utility>
#include <vector>

#ifdef _OPENMP
#include <omp.h>
#endif

using namespace std;

static chrono::steady_clock::time_point g_deadline;
static bool timed_out() { return chrono::steady_clock::now() >= g_deadline; }

static inline int mod6(int x) {
  x %= 6;
  return x < 0 ? x + 6 : x;
}

struct Orbit {
  int a = 0, b = 0;
  vector<pair<int, int>> marks;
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
    return (allowed >> mod6(v)) & 1;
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

static void realize(int m, const Orbit &o, const vector<int> &pos,
                    const vector<pair<int, int>> &marks, vector<int> &u,
                    vector<int> &v) {
  u.assign(m, o.a);
  v.assign(m, o.b);
  for (int i = 0; i < (int)pos.size(); ++i) {
    u[pos[i]] = mod6(o.a + marks[i].first);
    v[pos[i]] = mod6(o.b + marks[i].second);
  }
}

static int ip(const vector<int> &u, const vector<int> &v) {
  int s = 0;
  for (size_t i = 0; i < u.size(); ++i) s += u[i] * v[i];
  return mod6(s);
}

static bool allowed_ip(int r, int allowed) { return (allowed >> r) & 1; }

// Fast necessary checks on a few explicit placements.
static bool cheap_ok(const Orbit &p, int m, int allowed) {
  int k = (int)p.marks.size();
  vector<int> pos0(k), pos1(k);
  for (int i = 0; i < k; ++i) pos0[i] = i;
  vector<int> u0, v0, u1, v1;
  realize(m, p, pos0, p.marks, u0, v0);
  if (ip(u0, v0) != 0) return false;

  auto collide = [&](const vector<int> &pos, const vector<pair<int, int>> &mk) {
    realize(m, p, pos, mk, u1, v1);
    if (u0 == u1 && v0 == v1) return false;
    return !allowed_ip(ip(u0, v1), allowed);
  };

  if (m > k) {
    for (int i = 0; i < k; ++i) {
      pos1 = pos0;
      pos1[i] = k;  // slide one mark off the support
      if (collide(pos1, p.marks)) return false;
    }
  }
  if (m >= 2 * k) {
    for (int i = 0; i < k; ++i) pos1[i] = k + i;  // disjoint
    if (collide(pos1, p.marks)) return false;
  }
  if (k >= 2) {
    for (int i = 0; i + 1 < k; ++i) {
      auto mk = p.marks;
      swap(mk[i], mk[i + 1]);
      if (mk != p.marks && collide(pos0, mk)) return false;
    }
  }
  if (k < m) {
    for (int s = 1; s <= k && s + k - 1 < m; ++s) {
      for (int i = 0; i < k; ++i) pos1[i] = i + s;
      if (collide(pos1, p.marks)) return false;
    }
  }
  return true;
}

static bool self_ok(const Orbit &p, int m, int allowed) {
  int diag = disjoint_dot(p, p, m);
  for (auto [x, y] : p.marks) diag += x * y;
  if (mod6(diag) != 0) return false;
  if (!cheap_ok(p, m, allowed)) return false;
  return overlaps_ok(p, p, 0, 0, disjoint_dot(p, p, m), true, allowed);
}

static void print_orbit(const Orbit &o) {
  printf("[%d,%d", o.a, o.b);
  for (auto [x, y] : o.marks) printf(",[%d,%d]", x, y);
  printf("]");
}

int main(int argc, char **argv) {
  int m = argc > 1 ? atoi(argv[1]) : 17;
  int kmin = argc > 2 ? atoi(argv[2]) : 6;
  int kmax = argc > 3 ? atoi(argv[3]) : 8;
  int allowed = argc > 4 ? atoi(argv[4]) : 62;
  int time_ms = argc > 5 ? atoi(argv[5]) : 150000;
  int allow_zero = argc > 6 ? atoi(argv[6]) : 0;
  g_deadline = chrono::steady_clock::now() + chrono::milliseconds(time_ms);

  vector<pair<int, int>> alphabet;
  for (int x = 0; x < 6; ++x)
    for (int y = 0; y < 6; ++y) {
      if (x == 0 && y == 0) continue;
      if (!allow_zero && (x == 0 || y == 0)) continue;
      alphabet.emplace_back(x, y);
    }

  int found_total = 0;
  int64_t best_w = 0;
  Orbit best;

  for (int k = kmin; k <= kmax && !timed_out(); ++k) {
    int A = (int)alphabet.size();
    int64_t found = 0, checked = 0, diag_ok = 0, cheap_pass = 0;
#ifdef _OPENMP
#pragma omp parallel
#endif
    {
      Orbit local_best;
      int64_t local_w = 0;
      int64_t local_found = 0, local_checked = 0, local_diag = 0, local_cheap = 0;
      vector<int> idx(k, 0);
#ifdef _OPENMP
#pragma omp for schedule(dynamic)
#endif
      for (int first = 0; first < A; ++first) {
        if (timed_out()) continue;
        function<void(int, int)> rec = [&](int pos, int start) {
          if (timed_out()) return;
          if (pos == k) {
            Orbit cur;
            for (int t = 0; t < k; ++t) cur.marks.push_back(alphabet[idx[t]]);
            for (cur.a = 0; cur.a < 6; ++cur.a)
              for (cur.b = 0; cur.b < 6; ++cur.b) {
                ++local_checked;
                int diag = disjoint_dot(cur, cur, m);
                for (auto [x, y] : cur.marks) diag += x * y;
                if (mod6(diag) != 0) continue;
                ++local_diag;
                if (!cheap_ok(cur, m, allowed)) continue;
                ++local_cheap;
                if (!overlaps_ok(cur, cur, 0, 0, disjoint_dot(cur, cur, m), true,
                                 allowed))
                  continue;
                int64_t w = orbit_weight(m, cur.marks);
                ++local_found;
                if (w > local_w) {
                  local_w = w;
                  local_best = cur;
                }
              }
            return;
          }
          for (int id = start; id < A; ++id) {
            idx[pos] = id;
            rec(pos + 1, id);
          }
        };
        idx[0] = first;
        rec(1, first);
      }
#ifdef _OPENMP
#pragma omp critical
#endif
      {
        found += local_found;
        checked += local_checked;
        diag_ok += local_diag;
        cheap_pass += local_cheap;
        if (local_w > best_w) {
          best_w = local_w;
          best = local_best;
        }
      }
    }
    found_total += found;
    printf("HIGH m=%d k=%d checked=%lld diag_ok=%lld cheap=%lld found=%lld best=%lld timeout=%d\n",
           m, k, (long long)checked, (long long)diag_ok, (long long)cheap_pass,
           (long long)found, (long long)best_w, timed_out() ? 1 : 0);
    if (best_w) {
      printf("BEST ");
      print_orbit(best);
      printf(" weight=%lld\n", (long long)best_w);
    }
    fflush(stdout);
  }
  printf("DONE m=%d found=%d best=%lld timeout=%d\n", m, found_total,
         (long long)best_w, timed_out() ? 1 : 0);
  return 0;
}
