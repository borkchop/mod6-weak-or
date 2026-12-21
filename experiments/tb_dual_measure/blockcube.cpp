// m(q): largest m such that Z(q) contains a block cube {sum_j y_j 1_{B_j}} for
// disjoint nonempty blocks B_1..B_m.  The tensor product of block duals
// (delta_0 - delta_{1_B}) is a {0,+-1} dual measure with moments of degree
// < m vanishing, so K*(Z(q)) >= m(q).   usage: blockcube N < lines of q
#include <bits/stdc++.h>
using namespace std; typedef uint64_t u64;
int N, best; vector<char> inZ;
void dfs(u64 used, vector<u64>& cube, int m) {
  best = max(best, m);
  // remaining coordinates
  u64 freec = ((1ull << N) - 1) & ~used;
  if (!freec) return;
  if (m + __builtin_popcountll(freec) <= best) return;
  int i = __builtin_ctzll(freec);
  // option: i is a leftover coordinate
  dfs(used | (1ull << i), cube, m);
  // option: i is the least element of a new block v
  u64 rest = freec & ~(1ull << i);
  for (u64 sub = rest;; sub = (sub - 1) & rest) {
    u64 v = sub | (1ull << i);
    bool ok = true;
    for (u64 c : cube) if (!inZ[c | v]) { ok = false; break; }
    if (ok) {
      size_t n = cube.size();
      for (size_t k = 0; k < n; k++) cube.push_back(cube[k] | v);
      dfs(used | v, cube, m + 1);
      cube.resize(n);
    }
    if (!sub) break;
  }
}
int main(int argc, char** argv) {
  N = atoi(argv[1]); string line;
  while (getline(cin, line)) {
    vector<u64> mon; { stringstream ss(line); u64 t; while (ss >> t) mon.push_back(t); }
    inZ.assign(1ull << N, 0);
    for (u64 z = 0; z < (1ull << N); z++) { int p = 0; for (u64 T : mon) if ((T & z) == T) p ^= 1; inZ[z] = !p; }
    best = 0; vector<u64> cube = {0}; dfs(0, cube, 0);
    printf("m=%d\n", best); fflush(stdout);
  }
}
