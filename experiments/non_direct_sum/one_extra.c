/* Exhaustive check: identity I_N plus one extra column, for N<=24. */
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
int main(int argc, char **argv) {
  int M = atoi(argv[1]), N = atoi(argv[2]);
  uint32_t X = 1u << N;
  uint8_t *wt = malloc(X);
  for (uint32_t x = 0; x < X; x++) wt[x] = (uint8_t)__builtin_popcount(x);
  long found = 0;
  uint32_t example = 0;
  for (uint32_t c = 1; c < X; c++) {
    int bad = 0;
    for (uint32_t x = 1; x < X; x++) {
      int w = wt[x] + __builtin_parity(c & x);
      if (w % M == 0) { bad = 1; break; }
    }
    if (!bad) { found++; if (!example) example = c; }
  }
  printf("M=%d N=%d one-extra found=%ld example=%x\n", M, N, found, example);
  free(wt);
  return found ? 0 : 2;
}
