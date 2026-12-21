// Exact max W such that a symmetric ternary F(w) = sum_{j=1..d} b_j C(w,j) mod 3 is
// nonzero on [1, W]  (pure-ternary covering, lambda = (W+1)/(d+1)).  F(w) only uses
// b_j with j <= w, so b_1, b_2, ... are fixed by depth-first search with pruning.
// For a target degree d the DFS fixes b_1..b_d (b_j = 0 for j > d) and extends W.
// usage: tern_cover Dmax threads
#include <bits/stdc++.h>
using namespace std;
static int C3[2048][40];
int D;
long long bestW[40];
void dfs(int j, int* b, int* val, int d, long long& best) {
  // val[w] = partial F(w) using b_1..b_{j-1}; F(w) final for w < j
  if (j > d) {
    int w = j;  // extend with remaining b = 0
    while (w < 2048 && val[w] % 3) w++;
    best = max(best, (long long)w - 1);
    return;
  }
  for (int c = 0; c < 3; c++) {
    // set b_j = c; F(j) becomes final
    int ok = 1;
    int nv[2048];
    for (int w = j; w < 2048; w++) nv[w] = (val[w] + c * C3[w][j]) % 3;
    if (nv[j] == 0) ok = 0;
    if (!ok) continue;
    int save[2048];
    memcpy(save + j, val + j, sizeof(int) * (2048 - j));
    memcpy(val + j, nv + j, sizeof(int) * (2048 - j));
    dfs(j + 1, b, val, d, best);
    memcpy(val + j, save + j, sizeof(int) * (2048 - j));
  }
}
int main(int argc, char** argv) {
  D = atoi(argv[1]);
  for (int w = 0; w < 2048; w++) for (int i = 0; i < 40; i++) {
    int a = w, bb = i, r = 1; static const int c3[3][3] = {{1,0,0},{1,1,0},{1,2,1}};
    while (bb) { r = r * c3[a % 3][bb % 3] % 3; a /= 3; bb /= 3; }
    C3[w][i] = r;
  }
  for (int d = 1; d <= D; d++) {
    long long best = 0; int b[64] = {}; static int val[2048];
    memset(val, 0, sizeof val);
    auto t0 = chrono::steady_clock::now();
    dfs(1, b, val, d, best);
    double el = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    printf("d3=%d Wmax=%lld lambda=%.4f time=%.1fs\n", d, best, (best + 1.0) / (d + 1), el);
    fflush(stdout);
  }
}
