// Block-cube relaxation of subspace-freeness for quadratic b over F3.
// b(x) = x^T M x (M symmetric over F3; M_ii = linear coef, M_ij = 2*c_ij).  A 3-dim block cube
// {1_A,1_B,1_C and unions} lies in Z(b)u{0} iff the 3x3 Gram matrix [1_X^T M 1_Y] vanishes.
// Count unordered triples of disjoint nonempty A,B,C with zero Gram; anneal M to minimise it.
// usage: bcube N seeds iters T0 seedoffset [init: r=random, n=random norm form]
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
int N; int M[32][32]; long long cap;
static unsigned long long rs=88172645463325252ULL; unsigned rnd(){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return (unsigned)rs;}
int r[4][32]; int G[4][4]; int nonempty[4]; long long cnt; int asg[32]; int dump=0; unsigned msk[4];
void rec2(int k,int opened){
  if(cnt>=cap) return;
  if(k==N){ if(opened==3 && !G[1][1]&&!G[2][2]&&!G[3][3]&&!G[1][2]&&!G[1][3]&&!G[2][3]){ cnt++; if(dump) printf("T %u %u %u\n",msk[1],msk[2],msk[3]); } return; }
  if(opened + (N-k) < 3) return;
  rec2(k+1,opened); // k in no class
  for(int X=1;X<=opened+1 && X<=3;X++){
    // add k to X
    int sv[4]; for(int Y=1;Y<=3;Y++) sv[Y]=(Y==X)?G[X][X]:G[X<Y?X:Y][X<Y?Y:X];
    G[X][X]=(G[X][X]+2*r[X][k]+M[k][k])%3;
    for(int Y=1;Y<=3;Y++) if(Y!=X){int a=X<Y?X:Y,b=X<Y?Y:X; G[a][b]=(G[a][b]+r[Y][k])%3;}
    for(int j=k+1;j<N;j++) r[X][j]=(r[X][j]+M[j][k])%3;
    msk[X]|=1u<<k; rec2(k+1, X>opened?X:opened); msk[X]&=~(1u<<k);
    for(int j=k+1;j<N;j++) r[X][j]=(r[X][j]+3-M[j][k])%3;
    for(int Y=1;Y<=3;Y++){ if(Y==X) G[X][X]=sv[Y]; else {int a=X<Y?X:Y,b=X<Y?Y:X; G[a][b]=sv[Y];} }
  }
}
long long count(long long c){ cap=c; cnt=0; memset(r,0,sizeof r); memset(G,0,sizeof G); rec2(0,0); return cnt; }
int main(int argc,char**argv){
 if(getenv("FIND")){ // FIND="N cap" ; M on stdin as N*N digits
   int cp; sscanf(getenv("FIND"),"%d %d",&N,&cp); for(int i=0;i<N;i++) for(int j=0;j<N;j++){int c; do c=getchar(); while(c<'0'||c>'2'); M[i][j]=c-'0';}
   dump=1; memset(msk,0,sizeof msk); long long c=count(cp); printf("COUNT %lld\n",c); return 0; }
 N=atoi(argv[1]); int seeds=atoi(argv[2]); long iters=atol(argv[3]); double T0=atof(argv[4]); rs+=atoi(argv[5]); char init=argc>6?argv[6][0]:'r';
 long long best_overall=-1;
 for(int s=0;s<seeds;s++){
  if(init=='n'){ // random norm form L1^2+L2^2: M = h1 h1^T + h2 h2^T
    int h[2][32]; for(int t=0;t<2;t++) for(int i=0;i<N;i++) h[t][i]=rnd()%3;
    for(int i=0;i<N;i++) for(int j=0;j<N;j++) M[i][j]=(h[0][i]*h[0][j]+h[1][i]*h[1][j])%3;
  } else if(init=='z'){ memset(M,0,sizeof M); } else { for(int i=0;i<N;i++) for(int j=i;j<N;j++) M[i][j]=M[j][i]=rnd()%3; }
  if(getenv("DUMP")){printf("M"); for(int i=0;i<N;i++) for(int j=0;j<N;j++) printf(" %d",M[i][j]); printf("\n");}
  long long cur=count(1LL<<60);
  for(long it=0;it<iters && cur>0;it++){
    int i=rnd()%N,j=rnd()%N; int old=M[i][j]; int nv=(old+1+rnd()%2)%3; M[i][j]=M[j][i]=nv;
    double T=T0*(1.0-(double)it/iters)+1e-4; double u=(rnd()+0.5)/4294967296.0; double thr=(cur+1)*pow(u,-T)-1;
    long long nw=count((long long)thr+1);
    if(nw<=thr) cur=nw; else M[i][j]=M[j][i]=old;
  }
  printf("seed %d: min zero-Gram disjoint triples = %lld\n",s,cur);
  if(cur==0){ printf("  M:"); for(int i=0;i<N;i++){printf(" "); for(int j=0;j<N;j++) printf("%d",M[i][j]);} printf("\n"); }
  fflush(stdout); if(best_overall<0||cur<best_overall) best_overall=cur; }
 printf("SUMMARY N=%d: best %lld\n",N,best_overall); }
