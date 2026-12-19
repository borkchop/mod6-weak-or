/* Codes [I_N | A], A[i][j] = r[(j - i) mod t]  (rows = cyclic shifts of a seed r of length t).
   Exhaustive over seeds r (t <= 30) or random sampling.  Early abort on random codewords.
   Usage: qc_modM M N t [samples(0=exhaustive)] [seed] */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
static uint64_t rs=88172645463325252ULL;
static inline uint64_t rnd(void){ rs^=rs<<13; rs^=rs>>7; rs^=rs<<17; return rs; }
int M,N,t; uint64_t rows[64]; uint64_t tm;
static inline uint64_t shiftr(uint64_t r,int i){ i%=t; return ((r<<i)|(r>>(t-i)))&tm; }
static int wt(uint64_t x){ uint64_t c=0; for(int i=0;i<N;i++) if(x>>i&1) c^=rows[i];
  return __builtin_popcountll(x)+__builtin_popcountll(c); }
static int full_ok(void){ uint64_t c=0; uint64_t X=1ULL<<N;
  for(uint64_t g=1; g<X; g++){ int b=__builtin_ctzll(g); c^=rows[b];
    uint64_t x=g^(g>>1); int w=__builtin_popcountll(x)+__builtin_popcountll(c); if(w%M==0) return 0; } return 1; }
int main(int argc,char**argv){ M=atoi(argv[1]);N=atoi(argv[2]);t=atoi(argv[3]);
  long samples=argc>4?atol(argv[4]):0; if(argc>5) rs^=atol(argv[5])*0x9E3779B97F4A7C15ULL;
  tm=(t==64)?~0ULL:((1ULL<<t)-1); long good=0, tested=0;
  uint64_t lim = samples? (uint64_t)samples : (1ULL<<t);
  uint64_t test[256]; for(int i=0;i<256;i++){ do test[i]=rnd()&((1ULL<<N)-1); while(!test[i]); }
  for(uint64_t k=1;k<lim;k++){ uint64_t r = samples? (rnd()&tm) : k; if(!r) continue;
    if(!samples && (r&1)==0) continue; /* WLOG seed has bit 0 (rotation) */
    for(int i=0;i<N;i++) rows[i]=shiftr(r,i);
    tested++; int bad=0; for(int i=0;i<256;i++) if(wt(test[i])%M==0){bad=1;break;}
    if(bad) continue;
    if(full_ok()){ good++; if(good<=3) printf("GOOD M=%d N=%d t=%d len=%d seed=%llx\n",M,N,t,N+t,(unsigned long long)r); }
  }
  printf("M=%d N=%d t=%d len=%d tested=%ld good=%ld\n",M,N,t,N+t,tested,good); return 0; }
