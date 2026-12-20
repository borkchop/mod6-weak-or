// Low-rank half of the d = 2 rank dichotomy: exact N_max for b = G(Hx).
// G : F3^m -> F3 is fixed through its zero set Z(G) (a bitmask over the 3^m points, point index = sum y_k 3^k).
// H ranges over all column multisets (DFS, nondecreasing column index).  b(x) = G(Hx) on {0,1}^N.
// A pair exists iff there is q in F2[x], deg <= 2, q(0) = 0, q = 1 on Z(b)\{0}; equivalently e_0 is NOT in the
// F2-span of the RM(2,N) evaluation vectors (const, x_i, x_i x_j) of the points of Z(b)\{0}.
// Validity is closed under deleting a column (restrict x_n = 0), so the DFS only extends valid multisets.
//
// Symmetry (default on): A in GL(m,3) with A(Z(G)) = Z(G) maps H to AH without changing Z(b), hence validity.
// Orderly generation: a multiset (sorted column tuple) is kept only if it is the lexicographic minimum of its
// sorted images under Stab(Z).  Prefixes of lex-min sorted tuples are lex-min, so every orbit is reached exactly
// once.  "orbits" counts canonical nodes; "multisets" re-weights each by |Stab| / |Aut| (= the plain count).
//
// usage: rd_lowrank m zmask_hex Nmax [time_limit_s] [seed]
// env:  SYM=0        plain multiset DFS (no symmetry; seed > 0 randomizes the column order, lower bounds only)
//       PREFIX=a,b,c start from this canonical valid prefix (column indices); counts cover its subtree only
//       CHILDREN=1   print the canonical valid one-column extensions of PREFIX ("child a,b,c,d w") and exit
//       DUMP=n       print every canonical valid multiset of size n ("dump a b c ...")
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <time.h>
#include "rd_f3sym.h"
typedef unsigned __int128 u128;
int m,P,Nmax; int isz[81];
static uint8_t *Y[17];                      // Y[n][x], x < 2^n : index of Hx
static u128 rowc[1<<16];                     // RM(2) evaluation row of x
long long cnt[20]; double wcnt[20]; int best=0; int wit[20], cur[20];
double tlim; clock_t t0; int aborted=0; long long nodes=0; int ord[81]; int dumpn=-1, sym=1, children=0;
int nstab=1; int *stab=0;                    // stabilizer as point permutations (identity first)
static inline int off(int n){return 1+n*(n+1)/2;}
static inline int hb(u128 r){ uint64_t hi=(uint64_t)(r>>64); return hi?127-__builtin_clzll(hi):63-__builtin_clzll((uint64_t)r); }
static int insert(u128*piv,u128 r){ while(r){int p=hb(r); if(!piv[p]){piv[p]=r; return p;} r^=piv[p];} return -1; }
// canonicity of cur[0..n-1] (sorted); returns 0 if some image sorts lex-smaller, else |Aut| (images equal to cur)
static int canon(int n){ int aut=0;
  for(int g=0;g<nstab;g++){ const int*pm=stab+g*P; int im[20];
    for(int i=0;i<n;i++){ int v=pm[cur[i]],j=i; while(j>0&&im[j-1]>v){im[j]=im[j-1];j--;} im[j]=v; }
    int c=0; for(int i=0;i<n;i++){ if(im[i]!=cur[i]){ c=im[i]<cur[i]?-1:1; break; } }
    if(c<0) return 0; if(c==0) aut++; }
  return aut; }
// append column v as variable n: fills Y[n+1], rowc; returns 0 iff e_0 enters the span
static int extend(int n,int v,u128*np){ uint32_t hbit=1u<<n; int o=off(n);
  for(uint32_t x=0;x<hbit;x++){ int y=f3_add[Y[n][x]][v]; Y[n+1][x]=Y[n][x]; Y[n+1][x|hbit]=y;
    u128 r=rowc[x]|((u128)1<<o); for(int i=0;i<n;i++) if(x>>i&1) r|=(u128)1<<(o+1+i);
    rowc[x|hbit]=r; if(isz[y] && insert(np,r)==0) return 0; }
  return 1; }
void dfs(int n,int start,u128*piv,int aut){
  nodes++; cnt[n]++; wcnt[n]+=(double)nstab/aut;
  if(dumpn==n){ printf("dump"); for(int i=0;i<n;i++) printf(" %d",cur[i]); printf("\n"); }
  if(n>best){best=n; memcpy(wit,cur,sizeof(int)*n);}
  if(n==Nmax) return;
  if((nodes&255)==0 && (double)(clock()-t0)/CLOCKS_PER_SEC>tlim) aborted=1;
  if(aborted) return;
  u128 np[128];
  for(int vi=start; vi<P && !aborted; vi++){ int v=ord[vi]; cur[n]=v; int a=1;
    if(sym && !(a=canon(n+1))) continue;
    memcpy(np,piv,sizeof(np)); if(!extend(n,v,np)) continue;
    if(children){ printf("child"); for(int i=0;i<=n;i++) printf("%c%d",i?',':' ',cur[i]); printf(" %.17g\n",(double)nstab/a); continue; }
    dfs(n+1,vi,np,a); }
}
int main(int argc,char**argv){ m=atoi(argv[1]); f3_init(m); P=f3_P; Nmax=atoi(argv[3]); tlim=argc>4?atof(argv[4]):50; unsigned sd=argc>5?atoi(argv[5]):0;
  unsigned long long lo=0,hi=0; const char*s=argv[2]; int L=strlen(s);
  for(int i=0;i<L;i++){ int c=s[i]; int d=c<='9'?c-'0':(c|32)-'a'+10; hi=(hi<<4)|(lo>>60); lo=(lo<<4)|d; }
  for(int a=0;a<P;a++) isz[a]=a<64?(lo>>a&1):(hi>>(a-64)&1);
  if(!isz[0]){printf("G(0)!=0\n");return 1;}
  if(Nmax>15){printf("Nmax <= 15 (128-bit RM(2) rows)\n");return 1;}
  if(getenv("DUMP")) dumpn=atoi(getenv("DUMP")); if(getenv("SYM")) sym=atoi(getenv("SYM")); children=getenv("CHILDREN")!=0;
  for(int a=0;a<P;a++) ord[a]=a;
  if(!sym && sd){ srand(sd); for(int a=P-1;a>0;a--){int j=rand()%(a+1); int t=ord[a]; ord[a]=ord[j]; ord[j]=t;} }
  if(sym) nstab=stab_compute(isz,&stab);
  for(int n=0;n<=Nmax;n++) Y[n]=calloc(1u<<n,1);
  u128 piv[128]; memset(piv,0,sizeof(piv)); rowc[0]=1; t0=clock();
  int n0=0; if(getenv("PREFIX")&&*getenv("PREFIX")){ const char*p=getenv("PREFIX"); while(*p){ cur[n0]=atoi(p); n0++; while(*p&&*p!=',') p++; if(*p) p++; } }
  int aut=sym?nstab:1;  // empty prefix: Aut = Stab
  for(int n=0;n<n0;n++){ if(sym){ if(!(aut=canon(n+1))){ printf("prefix not canonical\n"); return 1; } }
    if(!extend(n,cur[n],piv)){ printf("prefix not valid\n"); return 1; } }
  if(children && n0==Nmax) return 0;
  int start=0; if(n0) for(int vi=0;vi<P;vi++) if(ord[vi]==cur[n0-1]) start=vi;
  dfs(n0,start,piv,aut);
  if(children) return 0;
  printf("m=%d Z=%s |Stab|=%d prefix=%s Nmax_found=%d %s nodes=%lld time=%.1fs\n  canonical (orbits) by N:",m,argv[2],nstab,
         getenv("PREFIX")?getenv("PREFIX"):"-",best,aborted?"(ABORTED: lower bound only)":"(exhaustive)",nodes,(double)(clock()-t0)/CLOCKS_PER_SEC);
  for(int n=n0;n<=best;n++) printf(" %d:%lld",n,cnt[n]); printf("\n  multisets (orbit-weighted) by N:");
  for(int n=n0;n<=best;n++) printf(" %d:%.0f",n,wcnt[n]); printf("\n  witness columns (F3^m points, digits y_0..y_{m-1}):");
  for(int i=0;i<best;i++){ printf(" "); int a=wit[i]; for(int k=0;k<m;k++){printf("%d",a%3);a/=3;} } printf("\n");
}
