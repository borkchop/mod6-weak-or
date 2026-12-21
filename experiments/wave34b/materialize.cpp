// Materialize a translated-orbit union from a pattern line.
// Usage: materialize m out.txt  [patterns on stdin as a,b,x,y,... groups]
// Pattern format: a b k  then k pairs x y, repeated, terminated by a=-1
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <functional>
#include <string>
#include <utility>
#include <vector>

using namespace std;

static inline int mod6(int x) {
  x %= 6;
  return x < 0 ? x + 6 : x;
}

int main(int argc, char **argv) {
  int m = argc > 1 ? atoi(argv[1]) : 17;
  const char *out = argc > 2 ? argv[2] : "family.txt";
  vector<vector<int>> U, V;
  while (true) {
    int a, b, k;
    if (scanf("%d", &a) != 1) break;
    if (a < 0) break;
    if (scanf("%d %d", &b, &k) != 2) break;
    vector<pair<int, int>> marks(k);
    for (int i = 0; i < k; ++i) scanf("%d %d", &marks[i].first, &marks[i].second);
    sort(marks.begin(), marks.end());
    vector<int> pos(k);
    function<void(int, int)> place = [&](int i, int start) {
      if (i == k) {
        auto perm = marks;
        do {
          vector<int> u(m, a), v(m, b);
          for (int t = 0; t < k; ++t) {
            u[pos[t]] = mod6(a + perm[t].first);
            v[pos[t]] = mod6(b + perm[t].second);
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
    if (k == 0) {
      U.push_back(vector<int>(m, a));
      V.push_back(vector<int>(m, b));
    } else {
      place(0, 0);
    }
  }
  FILE *f = fopen(out, "w");
  fprintf(f, "%d %d orbit\n", m, (int)U.size());
  for (auto &u : U) {
    for (int i = 0; i < m; ++i) fprintf(f, "%d%c", u[i], i + 1 == m ? '\n' : ' ');
  }
  for (auto &v : V) {
    for (int i = 0; i < m; ++i) fprintf(f, "%d%c", v[i], i + 1 == m ? '\n' : ' ');
  }
  fclose(f);
  printf("MATERIALIZED m=%d M=%zu\n", m, U.size());
  return 0;
}
