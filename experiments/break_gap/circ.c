// Circulant w-local codes mod M on Z_N with window L.
// Columns: for each i in Z_N and each pattern P (0 in P subset [0,L), |P|<=w), a_P copies of i+P.
// wt(V) = sum_i g(V_i..V_{i+L-1}),  g(u) = sum_P a_P * parity(u & P)  (mod M).
// count0() = exact number of V in F2^N (incl. 0) with wt(V) = 0 mod M, via transfer DP (int128).
// Simulated annealing over a_P in Z_M minimizing #bad = count0-1.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <time.h>
typedef unsigned __int128 u128;
int N,L,W,M,NP; int pat[4096]; int a[4096]; int g[1<<16];
static u128 dp[2][1<<15][48];
void buildg(){ for(int u=0;u<(1<<L);u++){int s=0;for(int p=0;p<NP;p++) if(a[p]&&(__builtin_popcount(u&pat[p])&1)) s+=a[p]; g[u]=s%M;} }
u128 count0(){ int S=1<<(L-1); u128 tot=0;
 for(int s0=0;s0<S;s0++){ // first L-1 bits V_0..V_{L-2} encoded bit j = V_j
   int c=0; memset(dp[c],0,sizeof(u128)*S*48); dp[c][s0][0]=1;
   // state holds last L-1 bits: bit j = V_{t+j} for window starting at t
   for(int t=0;t<N;t++){ // append bit V_{t+L-1}; window t complete
     int n=c^1; for(int st=0;st<S;st++) memset(dp[n][st],0,sizeof(u128)*M);
     int forced=-1; int idx=t+L-1; if(idx>=N) forced=(s0>>(idx-N))&1;
     for(int st=0;st<S;st++){ u128*row=dp[c][st]; int any=0; for(int r=0;r<M;r++) if(row[r]){any=1;break;} if(!any)continue;
       for(int bit=0;bit<2;bit++){ if(forced>=0&&bit!=forced)continue;
         int u=st|(bit<<(L-1)); int gv=g[u]; int ns=u>>1; u128*nr=dp[n][ns];
         for(int r=0;r<M;r++) if(row[r]){int rr=r+gv; if(rr>=M)rr-=M; nr[rr]+=row[r];} } }
     c=n; }
   tot+=dp[c][s0][0]; }
 return tot; }
double lg(u128 x){return log2((double)x+1.0);}
void pr128(u128 x){char b[64];int i=63;b[i]=0;if(!x){printf("0");return;}while(x){b[--i]='0'+(int)(x%10);x/=10;}printf("%s",b+i);}
int main(int argc,char**argv){N=atoi(argv[1]);L=atoi(argv[2]);W=atoi(argv[3]);M=atoi(argv[4]);long iters=atol(argv[5]);unsigned seed=argc>6?atoi(argv[6]):time(0);srand(seed);
 NP=0; for(int u=1;u<(1<<L);u++) if((u&1)&&__builtin_popcount(u)<=W) pat[NP++]=u;
 for(int p=0;p<NP;p++) a[p]=rand()%M; buildg(); u128 cur=count0()-1; u128 best=cur; int besta[4096]; memcpy(besta,a,sizeof(int)*NP);
 double T=2.0;
 for(long it=0;it<iters && best>0;it++){ int p=rand()%NP; int old=a[p]; a[p]=rand()%M; buildg(); u128 nw=count0()-1;
   double dl=lg(nw)-lg(cur); if(dl<=0 || exp(-dl/T)>(double)rand()/RAND_MAX){cur=nw; if(nw<best){best=nw;memcpy(besta,a,sizeof(int)*NP);}} else {a[p]=old;}
   T*=0.9995; if(T<0.02)T=0.02;
   if(it%200==0){printf("it %ld T %.3f cur ",it,T);pr128(cur);printf(" best ");pr128(best);printf("\n");fflush(stdout);} }
 printf("FINAL N=%d L=%d w=%d M=%d seed=%u best_bad=",N,L,W,M,seed);pr128(best);printf("\nCOEFS");for(int p=0;p<NP;p++) if(besta[p]) printf(" %x:%d",pat[p],besta[p]);printf("\n");}
