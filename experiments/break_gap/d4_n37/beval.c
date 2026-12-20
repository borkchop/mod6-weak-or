/* Evaluate a degree<=4 F3 polynomial on 37 variables at given points.
 * coef[] is indexed by subset rank: sizes 1..4 in order, combinadic within a size.
 * Built as a shared library for qfixed.py (ctypes).  */
#include <stdint.h>
static long C[64][5];
static long off[6];
static int inited = 0;
static void init(void){
  for(int n=0;n<64;n++) for(int k=0;k<5;k++) C[n][k]= k==0?1:(n==0?0:C[n-1][k-1]+C[n-1][k]);
  off[1]=0; for(int k=1;k<=4;k++) off[k+1]=off[k]+C[37][k];
  inited=1;
}
long nsubsets(void){ if(!inited) init(); return off[5]; }
/* out[p] = b(x_p) mod 3 */
void eval_points(int npts, const uint64_t *pts, const int8_t *coef, int8_t *out){
  if(!inited) init();
  for(int p=0;p<npts;p++){
    int s[40], w=0; uint64_t x=pts[p];
    while(x){ s[w++]=__builtin_ctzll(x); x&=x-1; }
    long acc=0;
    for(int a=0;a<w;a++){
      long ia=C[s[a]][1];
      acc+=coef[off[1]+ia];
      for(int b=a+1;b<w;b++){
        long ib=ia+C[s[b]][2];
        acc+=coef[off[2]+ib];
        for(int c=b+1;c<w;c++){
          long ic=ib+C[s[c]][3];
          acc+=coef[off[3]+ic];
          for(int d=c+1;d<w;d++) acc+=coef[off[4]+ic+C[s[d]][4]];
        }
      }
    }
    out[p]=(int8_t)(acc%3);
  }
}
/* counts[o] += 1 for every subset T of x (1<=|T|<=4), o = orb[rank(T)]; counts mod 3 left to caller */
void orbit_counts(uint64_t x, const int32_t *orb, int32_t *counts){
  if(!inited) init();
  int s[40], w=0;
  while(x){ s[w++]=__builtin_ctzll(x); x&=x-1; }
  for(int a=0;a<w;a++){ long ia=C[s[a]][1]; counts[orb[off[1]+ia]]++;
    for(int b=a+1;b<w;b++){ long ib=ia+C[s[b]][2]; counts[orb[off[2]+ib]]++;
      for(int c=b+1;c<w;c++){ long ic=ib+C[s[c]][3]; counts[orb[off[3]+ic]]++;
        for(int d=c+1;d<w;d++) counts[orb[off[4]+ic+C[s[d]][4]]]++; } } }
}
