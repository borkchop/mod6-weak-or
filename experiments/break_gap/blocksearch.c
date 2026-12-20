// Exact search for block-symmetric weak-OR pairs.
// Variables split into m blocks of sizes n[0..m-1]; q (F2) and b (F3) are polynomials in
// block weights spanned by prod_i C(w_i, j_i), 1 <= sum j_i <= d (these are exactly the
// S_{n1} x ... x S_{nm}-invariant multilinear polynomials of degree <= d).
// For every q, decide whether some b is nonzero on Z(q)\{0} (grid points), by DFS over
// grid points with incremental F3 Gaussian elimination, branching b(z) in {1,2} only on
// points whose evaluation row is independent of earlier rows.
// usage: blocksearch d n1 n2 ... [-all]   prints first (or all) witnesses.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define MAXM 64
#define MAXP 20000
int d,m,n[8],NM,J[MAXM][8];int NP; int pt[MAXP][8];
unsigned char E2[MAXP][MAXM],E3[MAXP][MAXM];
static int binom(int a,int b){if(b<0||b>a)return 0;long long r=1;for(int i=0;i<b;i++)r=r*(a-i)/(i+1);return (int)r;}
static int lucas(int a,int b,int p){int r=1;while(a||b){int x=a%p,y=b%p;if(y>x)return 0;r=r*binom(x,y)%p;a/=p;b/=p;}return r;}
void genmon(int i,int left,int*cur){ if(i==m){int s=0;for(int k=0;k<m;k++)s+=cur[k];if(s>0){memcpy(J[NM],cur,sizeof(int)*m);NM++;}return;}
 for(int j=0;j<=left;j++){cur[i]=j;genmon(i+1,left-j,cur);} }
void genpt(int i,int*cur){ if(i==m){int s=0;for(int k=0;k<m;k++)s+=cur[k]; if(s>0){memcpy(pt[NP],cur,sizeof(int)*m);NP++;}return;}
 for(int w=0;w<=n[i];w++){cur[i]=w;genpt(i+1,cur);} }
// DFS state
int Z[MAXP],nz; int rowsB[MAXM][MAXM],valB[MAXM],pivB[MAXM],rk; long long nodes;
int solb[MAXM];
static int reduce(const unsigned char*e,int*out,int*val){ // reduce row e against basis; returns index of first nonzero or -1; val accum
 int r[MAXM];for(int k=0;k<NM;k++)r[k]=e[k];int v=0;
 for(int i=0;i<rk;i++){int c=pivB[i];if(r[c]){int f=r[c];for(int k=0;k<NM;k++)r[k]=(r[k]+3*3-f*rowsB[i][k])%3;v=(v+f*valB[i])%3;}}
 memcpy(out,r,sizeof(int)*NM);*val=v;for(int k=0;k<NM;k++)if(r[k])return k;return -1;}
int dfs(int idx){ nodes++; if(nodes>200000000LL) return -1;
 if(idx==nz){ // reconstruct b: solve basis
   return 1;}
 int r[MAXM],v;int c=reduce(E3[Z[idx]],r,&v);
 if(c<0){ return v? dfs(idx+1):0; }
 // normalize pivot to 1
 int inv=(r[c]==1)?1:2; for(int k=0;k<NM;k++)r[k]=r[k]*inv%3;
 for(int s=1;s<=2;s++){ // value of b at this point = s ; reduced row value target = (s - v)*inv
   memcpy(rowsB[rk],r,sizeof(int)*NM);valB[rk]=((s-v+3)%3)*inv%3;pivB[rk]=c;rk++;
   int res=dfs(idx+1); rk--; if(res) return res; }
 return 0;}
int main(int argc,char**argv){ d=atoi(argv[1]); m=0; int all=0;
 for(int i=2;i<argc;i++){ if(!strcmp(argv[i],"-all"))all=1; else n[m++]=atoi(argv[i]);}
 int cur[8];NM=0;genmon(0,d,cur);NP=0;genpt(0,cur);
 for(int p=0;p<NP;p++)for(int k=0;k<NM;k++){int a2=1,a3=1;for(int i=0;i<m;i++){a2*=lucas(pt[p][i],J[k][i],2);a3*=lucas(pt[p][i],J[k][i],3);}E2[p][k]=a2&1;E3[p][k]=a3%3;}
 // order points by total weight (helps pruning)
 int N=0;for(int i=0;i<m;i++)N+=n[i];
 long long found=0,undec=0; long long nq=1LL<<NM;
 for(long long qm=1;qm<nq;qm++){
   nz=0; for(int w=1;w<=N;w++) for(int p=0;p<NP;p++){int s=0;for(int i=0;i<m;i++)s+=pt[p][i]; if(s!=w)continue;
     int val=0;for(int k=0;k<NM;k++) if((qm>>k)&1) val^=E2[p][k]; if(!val) Z[nz++]=p;}
   rk=0;nodes=0;int res=dfs(0);
   if(res<0){undec++;continue;}
   if(res==1){found++; if(found<=3||all){printf("WITNESS q-mask=%llx |Z|=%d monomials(j..):",qm,nz);
       for(int k=0;k<NM;k++) if((qm>>k)&1){printf(" (");for(int i=0;i<m;i++)printf("%d",J[k][i]);printf(")");} printf("\n");}
     if(!all) break;}
 }
 printf("d=%d blocks=",d);for(int i=0;i<m;i++)printf("%d ",n[i]);printf("N=%d monomials=%d: found=%lld undecided=%lld\n",N,NM,found,undec);
}
