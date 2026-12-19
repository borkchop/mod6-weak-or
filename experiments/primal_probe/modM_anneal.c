/* Simulated annealing for binary [N+t, N] codes G = [I_N | T] with no nonzero
   codeword weight divisible by M.  cost = #{x != 0 : M | wt(xG)}.
   Usage: modM_anneal M N t iters seed  -> prints columns of T when cost hits 0. */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <stdint.h>
static uint64_t rs;
static inline uint64_t rnd(void){ rs^=rs<<13; rs^=rs>>7; rs^=rs<<17; return rs; }
int main(int argc,char**argv){
  int M=atoi(argv[1]),N=atoi(argv[2]),t=atoi(argv[3]); long iters=atol(argv[4]);
  rs=0x9E3779B97F4A7C15ULL*(uint64_t)(atoi(argv[5])+1);
  uint32_t X=1u<<N; uint32_t full=X-1;
  unsigned char *base=malloc(X); int *cnt=calloc(X,sizeof(int));
  uint32_t *T=malloc(t*sizeof(uint32_t));
  for(uint32_t x=0;x<X;x++) base[x]=__builtin_popcount(x);
  for(int i=0;i<t;i++){ T[i]=(rnd()&full)|1; if(!T[i])T[i]=1;
    for(uint32_t x=0;x<X;x++) cnt[x]+=__builtin_parity(T[i]&x); }
  long cost=0; for(uint32_t x=1;x<X;x++) if((base[x]+cnt[x])%M==0) cost++;
  long best=cost; double temp=2.0;
  for(long it=0;it<iters && cost>0;it++){
    int i=rnd()%t; uint32_t old=T[i], nw;
    if(rnd()%3) nw=old^(1u<<(rnd()%N)); else nw=rnd()&full;
    if(!nw) continue;
    long d=0;
    for(uint32_t x=1;x<X;x++){
      int a=__builtin_parity(old&x), b=__builtin_parity(nw&x);
      if(a==b) continue;
      int w=base[x]+cnt[x];
      d -= (w%M==0); d += ((w-a+b)%M==0);
    }
    if(d<=0 || exp(-d/temp) > (rnd()%1000000)/1e6){
      for(uint32_t x=1;x<X;x++) cnt[x]+=__builtin_parity(nw&x)-__builtin_parity(old&x);
      T[i]=nw; cost+=d; if(cost<best){best=cost;}
    }
    temp*=0.99999; if(temp<0.05) temp=1.5;
  }
  printf("M=%d N=%d t=%d len=%d cost=%ld best=%ld\n",M,N,t,N+t,cost,best);
  if(cost==0){ printf("COLS"); for(int i=0;i<t;i++) printf(" %u",T[i]); printf("\n"); }
  return 0;
}
