// Independent exhaustive maximality check for symmetric covering pairs.
#include <algorithm>
#include <cstdio>
#include <cstdint>
#include <vector>
using namespace std;

static int C2[256][12], C3[256][12];

int main() {
  for (int n = 0; n < 256; n++) {
    C2[n][0] = C3[n][0] = 1;
    for (int k = 1; k <= 10; k++) {
      long long c = 1;
      for (int t = 1; t <= k; t++) c = c * (n - k + t) / t;
      C2[n][k] = (int)(c & 1LL);
      C3[n][k] = (int)(c % 3);
    }
  }
  const int expect[] = {0, 5, 8, 27, 36, 53, 62, 71, 80, 151, 184};
  int failures = 0;
  for (int d = 1; d <= 10; d++) {
    int best = 0;
    int ftot = 1;
    for (int i = 0; i < d; i++) ftot *= 3;
    for (int qm = 0; qm < (1 << d); qm++) {
      int q[12] = {0};
      for (int k = 1; k <= d; k++) q[k] = (qm >> (k - 1)) & 1;
      for (int fc = 0; fc < ftot; fc++) {
        int f[12] = {0};
        int x = fc;
        for (int k = 1; k <= d; k++) {
          f[k] = x % 3;
          x /= 3;
        }
        int W = 0;
        for (int s = 1; s < 240; s++) {
          int qv = 0, fv = 0;
          for (int k = 1; k <= d; k++) {
            qv ^= q[k] & C2[s][k];
            fv += f[k] * C3[s][k];
          }
          if (qv == 0 && fv % 3 == 0) break;
          W = s;
        }
        if (W > best) best = W;
      }
    }
    printf("SYMMAX d=%d W=%d expect=%d\n", d, best, expect[d]);
    if (best != expect[d]) failures++;
  }
  if (failures) {
    printf("SYMMAX_FAIL %d\n", failures);
    return 1;
  }
  printf("SYMMAX_OK\n");
  return 0;
}
