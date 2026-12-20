// Exhaustive over ALL m x N ternary H (column multisets from F_3^m): Zb = {x in {0,1}^N \ 0 : Hx = 0 mod 3}
// (= zero set of b = N_m(Hx) for an anisotropic norm form).  For each H, exact F2 solve: is there q of
// degree <= dq with q = 1 on Zb?  Also reports pk = max number of pairwise-disjoint zero-sum column
// subsets (block-cube obstruction: pk >= dq+1 kills every q).
// usage: kerq m dq N [maxprint]
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
int m,dq,N,T; int col[32]; int vadd[81][81]; int nmon; uint32_t mon[8000]; int W;
uint64_t basis[8000][126]; int bpiv[8000],brhs[8000],rk;
int addrow(uint32_t x){ uint64_t row[126]={0}; for(int k=0;k<nmon;k++) if((mon[k]&x)==mon[k]) row[k>>6]|=1ULL<<(k&63);
 int rhs=1; for(int r=0;r<rk;r++){int p=bpiv[r]; if(row[p>>6]>>(p&63)&1){for(int w=0;w<W;w++)row[w]^=basis[r][w]; rhs^=brhs[r];}}
 int p=-1; for(int w=0;w<W&&p<0;w++) if(row[w]) p=w*64+__builtin_ctzll(row[w]);
 if(p<0) return rhs?-1:0; memcpy(basis[rk],row,sizeof(row)); bpiv[rk]=p; brhs[rk]=rhs; rk++; return 1; }
uint32_t Z[1<<20]; int nz; uint8_t *isz;
int pack(int need,uint32_t used,int start){ // can we find `need` disjoint zero-sum sets avoiding `used`?
 if(need==0) return 1; for(int i=start;i<nz;i++) if(!(Z[i]&used)) if(pack(need-1,used|Z[i],i+1)) return 1; return 0; }
long long tot,good,killedpk; int maxprint;
void test(){ // columns col[0..N-1]
 nz=0; int s=0; // Gray code over x, track sum Hx as packed base-3 vector index
 uint32_t x=0; int sv=0;
 for(uint32_t g=1; g<(1u<<N); g++){ int i=__builtin_ctz(g); if(x>>i&1){ x^=1u<<i; sv=vadd[sv][ (col[i]==0)?0: /*negate*/ 0 ]; /* handled below */ }
   else { x^=1u<<i; }
   (void)s; }
 // simpler direct: enumerate all x and compute sum (N<=16)
 nz=0; for(uint32_t y=1;y<(1u<<N);y++){ int v=0; for(int i=0;i<N;i++) if(y>>i&1) v=vadd[v][col[i]]; if(v==0) Z[nz++]=y; }
 rk=0; int ok=1; for(int i=0;i<nz&&ok;i++) if(addrow(Z[i])<0) ok=0;
 int pk=pack(dq+1,0,0);
 tot++; if(pk) killedpk++;
 if(ok){ good++; if(good<=maxprint){ printf("GOOD H columns:"); for(int i=0;i<N;i++){printf(" ");int c=col[i];for(int r=0;r<m;r++){printf("%d",c%3);c/=3;}} printf("  |Z|=%d blockcube_kill=%d\n",nz,pk);} }
 if(ok && pk) printf("BUG: q exists but block cube found\n"); }
void rec(int i,int lo){ if(i==N){test();return;} for(int c=lo;c<T;c++){col[i]=c;rec(i+1,c);} }
int main(int argc,char**argv){ m=atoi(argv[1]); dq=atoi(argv[2]); N=atoi(argv[3]); maxprint=argc>4?atoi(argv[4]):3; T=1; for(int i=0;i<m;i++)T*=3;
 for(int a=0;a<T;a++) for(int b=0;b<T;b++){ int r=0,p=1,x=a,y=b; for(int k=0;k<m;k++){ r+=((x%3+y%3)%3)*p; p*=3; x/=3; y/=3;} vadd[a][b]=r; }
 nmon=0; for(uint32_t t=1;t<(1u<<N);t++) if(__builtin_popcount(t)<=dq) mon[nmon++]=t; W=(nmon+63)/64;
 if(argc>5){ for(int i=0;i<N;i++){ int c=0,p=1; for(int r=0;r<m;r++){ c+=(argv[5][i*(m+1)+r]-'0')*p; p*=3;} col[i]=c; } test(); } else rec(0,0);
 printf("m=%d dq=%d N=%d: %lld column-multisets, %lld admit q (weak-OR pair with b=N_m(Hx)), %lld killed by %d disjoint zero-sum blocks\n",m,dq,N,tot,good,killedpk,dq+1); }
