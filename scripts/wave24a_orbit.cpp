// Wave 24A orbit search with support up to 5 and exact small-m checks.
#include <algorithm>
#include <cstdint>
#include <functional>
#include <iostream>
#include <numeric>
#include <string>
#include <utility>
#include <vector>
using namespace std;

static int mod6(int x) {
  x %= 6;
  return x < 0 ? x + 6 : x;
}

using Mark = pair<int, int>;
struct Orbit {
  int a = 0, b = 0;
  vector<Mark> marks;
  int64_t count(int m) const {
    int64_t w = 1;
    int run = 0;
    for (int i = 0; i < (int)marks.size(); ++i) {
      run = i && marks[i] == marks[i - 1] ? run + 1 : 1;
      w = w * (m - i) / run;
    }
    return w;
  }
  int offset(const Orbit &q, int m) const {
    int v = m * a * q.b;
    for (auto p : marks) v += p.first * q.b;
    for (auto p : q.marks) v += p.second * a;
    return v;
  }
  bool diagonal(int m) const {
    int v = offset(*this, m);
    for (auto [x, y] : marks) v += x * y;
    return mod6(v) == 0;
  }
};

static bool overlaps_injective(const Orbit &p, const Orbit &q, int i, int used,
                               int v, bool same) {
  if (i == (int)p.marks.size()) return same || mod6(v) != 0;
  if (!overlaps_injective(p, q, i + 1, used, v, false)) return false;
  for (int j = 0; j < (int)q.marks.size(); ++j) {
    if (used & (1 << j)) continue;
    int delta = p.marks[i].first * q.marks[j].second;
    if (!overlaps_injective(p, q, i + 1, used | (1 << j), v + delta,
                            same && p.marks[i] == q.marks[j]))
      return false;
  }
  return true;
}

static vector<pair<vector<int>, vector<int>>> materialize(const Orbit &o, int m) {
  vector<pair<vector<int>, vector<int>>> rows;
  vector<int> comb(o.marks.size());
  function<void(int)> rec = [&](int k) {
    if (k == (int)o.marks.size()) {
      vector<Mark> ms = o.marks;
      sort(ms.begin(), ms.end());
      do {
        vector<int> u(m, o.a), v(m, o.b);
        for (int t = 0; t < (int)ms.size(); ++t) {
          u[comb[t]] = mod6(o.a + ms[t].first);
          v[comb[t]] = mod6(o.b + ms[t].second);
        }
        rows.push_back({u, v});
      } while (next_permutation(ms.begin(), ms.end()));
      return;
    }
    int start = k ? comb[k - 1] + 1 : 0;
    for (int i = start; i < m; ++i) {
      comb[k] = i;
      rec(k + 1);
    }
  };
  rec(0);
  sort(rows.begin(), rows.end());
  rows.erase(unique(rows.begin(), rows.end()), rows.end());
  return rows;
}

static int dot(const vector<int> &a, const vector<int> &b) {
  int s = 0;
  for (size_t i = 0; i < a.size(); ++i) s += a[i] * b[i];
  return mod6(s);
}

static bool safe_exact(const Orbit &p, const Orbit &q, int m) {
  auto A = materialize(p, m), B = materialize(q, m);
  for (auto &x : A) {
    if (dot(x.first, x.second) != 0) return false;
    for (auto &y : B) {
      bool same = x == y;
      if (!same && dot(x.first, y.second) == 0) return false;
      if (!same && dot(y.first, x.second) == 0) return false;
    }
  }
  return true;
}

static bool safe(const Orbit &p, const Orbit &q, int m) {
  int sp = (int)p.marks.size(), sq = (int)q.marks.size();
  if (m >= sp + sq) {
    return overlaps_injective(p, q, 0, 0, p.offset(q, m), &p == &q);
  }
  return safe_exact(p, q, m);
}

static int MAX_SUPPORT = 5;

static void generate(vector<Orbit> &pool, Orbit &p, int first, int sums, int m) {
  for (p.a = 0; p.a < 6; ++p.a)
    for (p.b = 0; p.b < 6; ++p.b)
      if (p.diagonal(m) && safe(p, p, m)) pool.push_back(p);
  if ((int)p.marks.size() == MAX_SUPPORT) return;
  for (int i = first; i < 36; ++i) {
    int x = i / 6, y = i % 6;
    if (!x || !y) continue;
    bool swap = false;
    for (auto [u, v] : p.marks)
      if ((u == x) != (v == y)) swap = true;
    if (swap) continue;
    int r = (x * y) % 6, extra = ((sums << r) | (sums >> (6 - r))) & 63;
    if (extra & 1) continue;
    p.marks.emplace_back(x, y);
    generate(pool, p, i, sums | extra, m);
    p.marks.pop_back();
  }
}

struct Search {
  int m;
  vector<Orbit> pool;
  vector<vector<char>> edge;
  vector<int64_t> weight;
  vector<int> best, chosen;
  int64_t record = 0;

  void build() {
    Orbit p;
    generate(pool, p, 1, 1, m);
    int n = (int)pool.size();
    edge.assign(n, vector<char>(n, 0));
    weight.resize(n);
    vector<int> live;
    for (int i = 0; i < n; ++i) {
      weight[i] = pool[i].count(m);
      edge[i][i] = 1;
    }
    for (int i = 0; i < n; ++i) {
      for (int j : live) {
        char ok = safe(pool[i], pool[j], m) && safe(pool[j], pool[i], m);
        edge[i][j] = edge[j][i] = ok;
      }
      live.push_back(i);
    }
  }

  void extend(const vector<int> &options, int64_t score) {
    if (score > record) {
      record = score;
      best = chosen;
    }
    int64_t upper = score;
    for (int i : options) upper += weight[i];
    for (size_t j = 0; j < options.size() && upper > record; ++j) {
      int v = options[j];
      vector<int> next;
      for (size_t k = j + 1; k < options.size(); ++k)
        if (edge[v][options[k]]) next.push_back(options[k]);
      chosen.push_back(v);
      extend(next, score + weight[v]);
      chosen.pop_back();
      upper -= weight[v];
    }
  }

  void solve() {
    vector<int> options(pool.size());
    iota(options.begin(), options.end(), 0);
    stable_sort(options.begin(), options.end(),
                [&](int i, int j) { return weight[i] > weight[j]; });
    extend(options, 0);
  }

  void print() const {
    cout << "[" << m << "," << record << ",[";
    for (size_t t = 0; t < best.size(); ++t) {
      const auto &p = pool[best[t]];
      if (t) cout << ",";
      cout << "[" << p.a << "," << p.b;
      for (auto [x, y] : p.marks) cout << ",[" << x << "," << y << "]";
      cout << "]";
    }
    cout << "]] pool=" << pool.size() << "\n";
  }
};

int main(int argc, char **argv) {
  int m0 = 5, m1 = 16;
  if (argc > 1) m0 = atoi(argv[1]);
  if (argc > 2) m1 = atoi(argv[2]);
  if (argc > 3) MAX_SUPPORT = atoi(argv[3]);
  for (int m = m0; m <= m1; ++m) {
    Search s;
    s.m = m;
    s.build();
    s.solve();
    s.print();
  }
}
