// Low-rank half of the d = 2 rank dichotomy: exact N_max for b = G(Hx).
// G : F3^m -> F3 is fixed through its zero set Z(G) (a bitmask over the 3^m points, point index = sum y_k 3^k).
// H ranges over all column multisets (DFS, nondecreasing column index).  b(x) = G(Hx) on {0,1}^N.
// A pair exists iff there is q in F2[x], deg <= 2, q(0) = 0, q = 1 on Z(b)\{0}; equivalently e_0 is NOT in the
// F2-span of the RM(2,N) evaluation vectors (const, x_i, x_i x_j) of the points of Z(b)\{0}.
// Validity is closed under deleting a column (restrict x_n = 0), so the DFS only extends valid multisets.
// env DUMP=n prints every valid multiset of size n (column indices) before the summary.
// usage: rd_lowrank m zmask_hex Nmax [time_limit_s] [seed: random column order, for time-limited lower bounds]
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <time.h>
typedef unsigned __int128 u128;
int m,P,Nmax; uint64_t zmask[2]; int add[81][81]; int isz[81];
static uint8_t *Y[16]; // Y[n][x] for x < 2^n : index of Hx
long long cnt[20]; int best=0; int wit[20], cur[20]; double tlim; clock_t t0; int aborted=0; long long nodes=0; int ord[81]; int dumpn=-1;
static inline int off(int n){return 1+n*(n+1)/2;}
static inline int hb(u128 r){ uint64_t hi=(uint64_t)(r>>64); return hi?127-__builtin_clzll(hi):63-__builtin_clzll((uint64_t)r); }
static int insert(u128*piv,u128 r){ while(r){int p=hb(r); if(!piv[p]){piv[p]=r; return p;} r^=piv[p];} return -1; }
// row of point x (bits < n+1 used) given precomputed rowcache for lower part
static u128 rowc[1<<15];
void dfs(int n,int start,u128*piv){ // n columns placed; Y[n] filled for x<2^n; piv = basis of Z among x<2^n
 nodes++; cnt[n]++; if(dumpn==n){ for(int i=0;i<n;i++) printf("%d ",cur[i]); printf("\n"); } if(n>best){best=n; memcpy(wit,cur,sizeof(int)*n);}
 if(n==Nmax) return;
 if((nodes&1023)==0 && (double)(clock()-t0)/CLOCKS_PER_SEC>tlim){aborted=1;}
 if(aborted) return;
 u128 np[128];
 for(int vi=start; vi<P && !aborted; vi++){ int v=ord[vi];
   memcpy(np,piv,sizeof(np)); int ok=1; uint32_t hbit=1u<<n; int o=off(n);
   for(uint32_t x=0;x<hbit;x++){ int y=add[Y[n][x]][v]; Y[n+1][x]=Y[n][x]; Y[n+1][x|hbit]=y;
     u128 r=rowc[x] | ((u128)1<<o); for(int i=0;i<n;i++) if(x>>i&1) r|=(u128)1<<(o+1+i);
     rowc[x|hbit]=r;
     if(isz[y]){ if(insert(np,r)==0){ok=0;break;} } }
   if(!ok) continue;
   cur[n]=v; dfs(n+1,vi,np); }
}
int main(int argc,char**argv){ m=atoi(argv[1]); P=1; for(int i=0;i<m;i++) P*=3; Nmax=atoi(argv[3]); tlim=argc>4?atof(argv[4]):50; unsigned sd=argc>5?atoi(argv[5]):0;
 unsigned long long lo=0,hi=0; const char*s=argv[2]; int L=strlen(s); // hex up to 81 bits
 for(int i=0;i<L;i++){ int c=s[i]; int d=c<='9'?c-'0':(c|32)-'a'+10; hi=(hi<<4)|(lo>>60); lo=(lo<<4)|d; }
 zmask[0]=lo; zmask[1]=hi; for(int a=0;a<P;a++) isz[a]=a<64?(lo>>a&1):(hi>>(a-64)&1);
 for(int a=0;a<P;a++) for(int b=0;b<P;b++){ int r=0,pw=1,aa=a,bb=b; for(int k=0;k<m;k++){ r+=((aa%3+bb%3)%3)*pw; pw*=3; aa/=3; bb/=3;} add[a][b]=r; }
 if(getenv("DUMP")) dumpn=atoi(getenv("DUMP")); for(int a=0;a<P;a++) ord[a]=a; if(sd){ srand(sd); for(int a=P-1;a>0;a--){int j=rand()%(a+1); int t=ord[a]; ord[a]=ord[j]; ord[j]=t;} }
 if(!isz[0]){printf("G(0)!=0\n");return 1;}
 for(int n=0;n<=Nmax;n++) Y[n]=calloc(1u<<n,1);
 u128 piv[128]; memset(piv,0,sizeof(piv)); rowc[0]=1; t0=clock();
 dfs(0,0,piv);
 printf("m=%d Z=%s Nmax_found=%d %s nodes=%lld time=%.1fs\n  valid multisets by N:",m,argv[2],best,aborted?"(ABORTED: lower bound only)":"(exhaustive)",nodes,(double)(clock()-t0)/CLOCKS_PER_SEC);
 for(int n=1;n<=best;n++) printf(" %d:%lld",n,cnt[n]); printf("\n  witness columns (F3^m points, digits y_0..y_{m-1}):");
 for(int i=0;i<best;i++){ printf(" "); int a=wit[i]; for(int k=0;k<m;k++){printf("%d",a%3);a/=3;} } printf("\n");
}
