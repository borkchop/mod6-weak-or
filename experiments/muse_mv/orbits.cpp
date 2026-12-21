// Search unions of simultaneous coordinate orbits. Build with C++17.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <string>

#include <stdexcept>
#include <vector>

using namespace std;
using Size = int64_t;
using Mark = pair<int, int>; // increments to the two background symbols
struct Orbit {
  int a = 0, b = 0;
  vector<Mark> marks;

  Size count(int m) const {
    Size w = 1;
    int run = 0;
    for (int i = 0; i < int(marks.size()); ++i) {
      run = i && marks[i] == marks[i - 1] ? run + 1 : 1;
      w = w * (m - i) / run;
    }
    return w;
  }

  // Dot when the two lists of marked positions are disjoint.
  int offset(const Orbit &q, int m) const {
    int v = m * a * q.b;
    for (auto p : marks)
      v += p.first * q.b;
    for (auto p : q.marks)
      v += p.second * a;
    return v;
  }
  bool diagonal(int m) const {
    int v = offset(*this, m);
    for (auto [x, y] : marks)
      v += x * y;
    return v % 6 == 0;
  }
};

// Every partial injection is realizable since m >= 2 * max support.
// Bits of the residue mask indicate allowed off-diagonal entries.
int allowed = 62;
int max_support = 4;
bool overlaps(const Orbit &p, const Orbit &q, int i, int used, int v,
              bool same) {
  if (i == int(p.marks.size()))
    return same || (allowed & (1 << (v % 6)));
  if (!overlaps(p, q, i + 1, used, v, false))
    return false;
  for (int j = 0; j < int(q.marks.size()); ++j) {
    if (used & (1 << j))
      continue;
    const int delta = p.marks[i].first * q.marks[j].second;
    if (!overlaps(p, q, i + 1, used | (1 << j), v + delta,
                  same && p.marks[i] == q.marks[j]))
      return false;
  }
  return true;
}
bool safe(const Orbit &p, const Orbit &q, int m) {
  return overlaps(p, q, 0, 0, p.offset(q, m), &p == &q);
}

// A nonempty zero-sum sublist of x_i*y_i permits moving just those marks
// to unused positions and gives a forbidden off-diagonal zero. Two distinct
// marks sharing x or y likewise permit a forbidden swap.
void generate(vector<Orbit> &pool, Orbit &p, int first, int sums, int m) {
  for (p.a = 0; p.a < 6; ++p.a)
    for (p.b = 0; p.b < 6; ++p.b)
      if (p.diagonal(m) && safe(p, p, m))
        pool.push_back(p);
  if (int(p.marks.size()) == max_support)
    return;
  for (int i = first; i < 36; ++i) {
    int x = i / 6, y = i % 6;
    if (!x || !y)
      continue;
    bool swap = false;
    for (auto [u, v] : p.marks)
      if ((u == x) != (v == y))
        swap = true;
    if (swap)
      continue;
    int r = x * y % 6, extra = ((sums << r) | (sums >> (6 - r))) & 63;
    if (extra & 1)
      continue;
    p.marks.emplace_back(x, y);
    generate(pool, p, i, sums | extra, m);
    p.marks.pop_back();
  }
}

struct Graph {
  vector<Orbit> pool;
  vector<vector<bool>> edge;
  vector<int> seeds;

  explicit Graph(int m) {
    Orbit p;
    generate(pool, p, 1, 1, m);
    // Require one translated weight-five family, with independent sign
    // choices absorbed by scaling all U and all V by units.
    if (max_support == 3) {
      // Dummy root for an unconstrained union of orbits.
      seeds.push_back(int(pool.size()));
      pool.push_back(Orbit{});
    } else {
      p.marks.assign(5, {1, 1});
      for (p.a = 0; p.a < 6; ++p.a)
        for (p.b = 0; p.b < 6; ++p.b) {
          if (p.diagonal(m) && safe(p, p, m)) {
            seeds.push_back(int(pool.size()));
            pool.push_back(p);
          }
        }
    }
    edge.assign(pool.size(), vector<bool>(pool.size()));
    vector<int> live;
    for (int i = 0; i < seeds.front(); ++i) {
      bool keep = false;
      for (int s : seeds) {
        if (max_support == 3 ||
            (safe(pool[s], pool[i], m) && safe(pool[i], pool[s], m))) {
          edge[s][i] = true;
          keep = true;
        }
      }
      if (!keep)
        continue;
      for (int j : live)
        edge[i][j] = edge[j][i] =
            safe(pool[i], pool[j], m) && safe(pool[j], pool[i], m);
      live.push_back(i);
    }
  }
};

struct Solver {
  const Graph &g;
  vector<Size> weight;
  vector<int> chosen, best;
  Size record = 0;
  explicit Solver(const Graph &graph, int m) : g(graph) {
    for (const auto &p : g.pool)
      weight.push_back(p.count(m));
    for (int s : g.seeds) {
      vector<int> options;
      for (int j = 0; j < g.seeds.front(); ++j)
        if (g.edge[s][j])
          options.push_back(j);
      stable_sort(options.begin(), options.end(),
                  [&](int i, int j) { return weight[i] > weight[j]; });
      chosen.clear();
      if (max_support == 4)
        chosen.push_back(s);
      extend(options, chosen.empty() ? 0 : weight[s]);
    }
  }
  void extend(const vector<int> &options, Size score) {
    if (score > record) {
      record = score;
      best = chosen;
    }
    Size upper = score;
    for (int i : options)
      upper += weight[i];
    for (size_t j = 0; j < options.size() && upper > record; ++j) {
      int v = options[j];
      vector<int> next;
      for (size_t k = j + 1; k < options.size(); ++k)
        if (g.edge[v][options[k]])
          next.push_back(options[k]);
      chosen.push_back(v);
      extend(next, score + weight[v]);
      chosen.pop_back();
      upper -= weight[v];
    }
  }
  void print(int m) const {
    cout << "[" << m << "," << record << ",[";
    bool comma = false;
    for (int i : best) {
      const auto &p = g.pool[i];
      if (comma)
        cout << ",";
      comma = true;
      cout << "[" << p.a << "," << p.b;
      for (auto [x, y] : p.marks)
        cout << ",[" << x << "," << y << "]";
      cout << "]";
    }
    cout << "]]\n";
  }
};

int main(int argc, char **argv) {
  if (argc > 1) {
    string mode = argv[1];
    if (argc != 2 || (mode != "134" && mode != "1345"))
      throw invalid_argument("expected 134, 1345 or no argument");
    allowed = 0;
    for (char r : mode)
      allowed |= 1 << (r - '0');
    max_support = 3;
    for (int m = 6; m <= 12; ++m) {
      Graph graph(m);
      Solver(graph, m).print(m);
    }
    return 0;
  }
  // Compatibility depends only on m mod 6. Counts still change at every m.
  vector<Graph> graphs;
  for (int r = 0; r < 6; ++r)
    graphs.emplace_back(12 + r);
  for (int m = 16; m <= 128; ++m)
    Solver(graphs[m % 6], m).print(m);
}
