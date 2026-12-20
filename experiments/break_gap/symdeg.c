// Exact max N for SYMMETRIC weak-OR pairs with deg q <= dq (F2), deg b <= db (F3), sign-switching b.
// For each q in span{C(w,j) mod 2 : 1<=j<=dq} and each N, decide if some b in span{C(w,j) mod 3: 1<=j<=db}
// is nonzero at every w in [1..N] with q(w)=0 (exact DFS with incremental F3 elimination).
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int dq,db; int B[512][32]; int Q[512][32];
static int binom(int a,int b){if(b<0||b>a)return 0;long long r=1;for(int i=0;i<b;i++)r=r*(a-i)/(i+1);return (int)r;}
static int lucas(int a,int b,int p){int r=1;while(a||b){int x=a%p,y=b%p;if(y>x)return 0;r=r*binom(x,y)%p;a/=p;b/=p;}return r;}
int Z[512],nz,rows[32][32],val[32],piv[32],rk;
int dfs(int i){ if(i==nz)return 1; int r[32];int v=0;for(int k=0;k<db;k++)r[k]=B[Z[i]][k];
 for(int t=0;t<rk;t++){int c=piv[t];if(r[c]){int f=r[c];for(int k=0;k<db;k++)r[k]=(r[k]+9-f*rows[t][k])%3;v=(v+f*val[t])%3;}}
 int c=-1;for(int k=0;k<db;k++)if(r[k]){c=k;break;}
 if(c<0)return v?dfs(i+1):0;
 int inv=r[c]==1?1:2;for(int k=0;k<db;k++)r[k]=r[k]*inv%3;
 for(int s=1;s<=2;s++){memcpy(rows[rk],r,sizeof r);val[rk]=((s-v+3)%3)*inv%3;piv[rk]=c;rk++;int o=dfs(i+1);rk--;if(o)return 1;}
 return 0;}
int main(int c,char**v){dq=atoi(v[1]);db=atoi(v[2]);int NMAX=atoi(v[3]);
 for(int w=0;w<=NMAX;w++){for(int j=1;j<=db;j++)B[w][j-1]=lucas(w,j,3);for(int j=1;j<=dq;j++)Q[w][j-1]=lucas(w,j,2);}
 int best=0;long bq=0;
 for(long qm=1;qm<(1L<<dq);qm++){ // binary search not valid (monotone yes: valid at N => valid at N-1)
   int lo=best;  // try to exceed best
   for(int N=best+1;N<=NMAX;N++){ nz=0;for(int w=1;w<=N;w++){int s=0;for(int j=0;j<dq;j++)if(qm>>j&1)s^=Q[w][j];if(!s)Z[nz++]=w;}
     rk=0; if(dfs(0)){best=N;bq=qm;} else break; }
   (void)lo;}
 printf("dq=%d db=%d symmetric max N=%d (q mask %lx)\n",dq,db,best,bq);}
