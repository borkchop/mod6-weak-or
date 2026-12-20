// q-first local search at d = 2: fix q in F2[x] (deg <= 2, q(0) = 0), simulated annealing over the F3 coefficients of b
// (deg <= 2, b(0) = 0) minimizing V(b) = #{x != 0 : q(x) = 0, b(x) = 0}.  V = 0 is a valid pair.
// For each solution print c/m (rd_highrank format) so ranks can be measured with `rd_highrank stdin N`.
// usage: rd_qfirst N qmode restarts flips seed [T0]      qmode: rand | or5 (OR of two parities on halves) | e2
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
int N,K; uint32_t mon[200]; int coef[200]; uint32_t pts[1<<14]; int L; int bv[1<<14]; int qv[1<<14];
int *cov[200]; int ncov[200];
static unsigned long long rs=88172645463325252ULL; unsigned rnd(){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return (unsigned)rs;}
int main(int argc,char**argv){ N=atoi(argv[1]); const char*qm=argv[2]; int restarts=atoi(argv[3]); long flips=atol(argv[4]); rs+=atoi(argv[5])*104729ULL;
 K=0; for(int i=0;i<N;i++) mon[K++]=1u<<i; for(int i=0;i<N;i++) for(int j=i+1;j<N;j++) mon[K++]=(1u<<i)|(1u<<j);
 int qc[200]={0};
 if(!strcmp(qm,"rand")) for(int k=0;k<K;k++) qc[k]=rnd()&1;
 else if(!strcmp(qm,"e2")) for(int k=N;k<K;k++) qc[k]=1;
 else if(!strcmp(qm,"or5")){ int h=N/2; for(int k=0;k<N;k++) qc[k]=1; for(int k=N;k<K;k++){int a=__builtin_ctz(mon[k]),b=31-__builtin_clz(mon[k]); qc[k]=(a<h)!=(b<h);} }
 L=0; for(uint32_t x=1;x<(1u<<N);x++){ int q=0; for(int k=0;k<K;k++) if(qc[k]&&(mon[k]&x)==mon[k]) q^=1; if(!q) pts[L++]=x; }
 for(int k=0;k<K;k++){ cov[k]=malloc(sizeof(int)*L); ncov[k]=0; for(int p=0;p<L;p++) if((mon[k]&pts[p])==mon[k]) cov[k][ncov[k]++]=p; }
 printf("# q:"); for(int k=0;k<K;k++) if(qc[k]) printf(" %x",mon[k]); printf("  |Z(q)\\0|=%d\n",L);
 int sols=0, bestV=1<<30;
 for(int r=0;r<restarts;r++){
   for(int k=0;k<K;k++) coef[k]=rnd()%3; for(int p=0;p<L;p++){int v=0; for(int k=0;k<K;k++) if(coef[k]&&(mon[k]&pts[p])==mon[k]) v+=coef[k]; bv[p]=v%3;}
   int V=0; for(int p=0;p<L;p++) V+=(bv[p]==0); int minV=V;
   double T0=argc>6?atof(argv[6]):1.5;
   for(long f=0;f<flips&&V>0;f++){ // simulated annealing over all single-coefficient moves
     int k=rnd()%K, s=1+rnd()%2; int d=0; for(int t=0;t<ncov[k];t++){int pp=cov[k][t]; int o=bv[pp]; int nw=(o+s)%3; d+=(nw==0)-(o==0);}
     double T=T0*(1.0-(double)f/flips)+0.05;
     if(d<=0 || (rnd()+0.5)/4294967296.0 < __builtin_exp(-d/T)){ coef[k]=(coef[k]+s)%3; for(int t=0;t<ncov[k];t++){int pp=cov[k][t]; int o=bv[pp]; int nw=(o+s)%3; bv[pp]=nw;} V+=d; }
     if(V<minV) minV=V; }
   if(minV<bestV) bestV=minV;
   if(V==0){ sols++; for(int k=0;k<N;k++) printf("%d",coef[k]); printf(" "); for(int k=N;k<K;k++) printf("%d",coef[k]); printf("\n"); fflush(stdout);} }
 printf("# N=%d restarts=%d solutions=%d bestV=%d\n",N,restarts,sols,bestV); }
