// Fixed SYMMETRIC q (q = sum_{j in mask} e_j over F2, a function of total weight) and
// m-block-symmetric F3 polynomial b of degree <= db (span of prod_i C(w_i,j_i), 1<=sum j<=db).
// Exact DFS (incremental F3 elimination) over block-weight points z != 0 with q(|z|)=0.
// usage: fixq_blocks qmask(hex) db n1 n2 ... nm
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define MAXM 400
#define MAXP 400000
int m,n[12],db,NM,J[MAXM][12]; int NP; static unsigned char E[MAXP][MAXM]; int ptw[MAXP][12];
static int binom(int a,int b){if(b<0||b>a)return 0;long long r=1;for(int i=0;i<b;i++)r=r*(a-i)/(i+1);return (int)r;}
static int lucas(int a,int b,int p){int r=1;while(a||b){int x=a%p,y=b%p;if(y>x)return 0;r=r*binom(x,y)%p;a/=p;b/=p;}return r;}
void genmon(int i,int left,int*cur){ if(i==m){int s=0;for(int k=0;k<m;k++)s+=cur[k];if(s>0){memcpy(J[NM],cur,sizeof(int)*m);NM++;}return;} for(int j=0;j<=left;j++){cur[i]=j;genmon(i+1,left-j,cur);} }
long qmask; int qof(int w){int q=0;for(int j=1;j<=30;j++) if(qmask>>(j-1)&1) q^=lucas(w,j,2);return q;}
int cnt; int tmp[12];
void genpt(int i,int*cur,int pass){ if(i==m){int s=0;for(int k=0;k<m;k++)s+=cur[k]; if(s>0 && !qof(s)){ if(pass==0) cnt++; else { if(NP>=MAXP){fprintf(stderr,"too many pts\n");exit(1);} memcpy(ptw[NP],cur,sizeof(int)*m); NP++; } } return;}
 for(int w=0;w<=n[i];w++){cur[i]=w;genpt(i+1,cur,pass);} }
static unsigned char rows[MAXM][MAXM]; int val[MAXM],piv[MAXM],rk; long long nodes,lim=2000000000LL; int order[MAXP];
int dfs(int ii){ nodes++; if(nodes>lim) return -1; if(ii==NP) return 1; int p=order[ii];
 unsigned char r[MAXM]; memcpy(r,E[p],NM); int v=0;
 for(int t=0;t<rk;t++){int c=piv[t]; if(r[c]){int f=r[c]; for(int k=c;k<NM;k++) if(rows[t][k]) r[k]=(r[k]+9-f*rows[t][k])%3; v=(v+f*val[t])%3;}}
 int c=-1; for(int k=0;k<NM;k++) if(r[k]){c=k;break;}
 if(c<0) return v?dfs(ii+1):0;
 int inv=r[c]==1?1:2; for(int k=c;k<NM;k++) r[k]=r[k]*inv%3;
 for(int s=1;s<=2;s++){ memcpy(rows[rk],r,NM); val[rk]=((s-v+3)%3)*inv%3; piv[rk]=c; rk++; int o=dfs(ii+1); if(o) return o; rk--; }
 return 0; }
int cmpw(const void*a,const void*b){int x=*(int*)a,y=*(int*)b;int sx=0,sy=0;for(int i=0;i<m;i++){sx+=ptw[x][i];sy+=ptw[y][i];}return sx-sy;}
int main(int argc,char**argv){ qmask=strtol(argv[1],0,16); db=atoi(argv[2]); m=0; for(int i=3;i<argc;i++){ if(argv[i][0]=='L'){lim=atoll(argv[i]+1);continue;} n[m++]=atoi(argv[i]); }
 int cur[12]; NM=0; genmon(0,db,cur); NP=0; genpt(0,cur,1);
 for(int p=0;p<NP;p++) for(int k=0;k<NM;k++){int a=1;for(int i=0;i<m;i++) a*=lucas(ptw[p][i],J[k][i],3); E[p][k]=a%3;}
 for(int p=0;p<NP;p++) order[p]=p; qsort(order,NP,sizeof(int),cmpw);
 int N=0; for(int i=0;i<m;i++) N+=n[i];
 rk=0; int res=dfs(0);
 printf("q=%lx db=%d blocks",qmask,db); for(int i=0;i<m;i++) printf(" %d",n[i]); printf(" N=%d pts=%d unknowns=%d -> %s nodes=%lld\n",N,NP,NM,res==1?"FOUND":res==0?"NONE":"UNDECIDED",nodes);
 if(res==1){ int b[MAXM]={0}; for(int t=rk-1;t>=0;t--){int v=val[t]; for(int k=piv[t]+1;k<NM;k++) if(rows[t][k]) v=(v-rows[t][k]*b[k]+9)%3; b[piv[t]]=v;}
   printf("B"); for(int k=0;k<NM;k++) if(b[k]){printf(" (");for(int i=0;i<m;i++)printf("%d%s",J[k][i],i<m-1?",":"");printf("):%d",b[k]);} printf("\n"); }
}
