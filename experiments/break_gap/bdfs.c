// Exact: given q (F2 polynomial as list of monomial masks) on N vars, decide whether some F3
// polynomial b of degree <= db (zero constant, ALL monomials, no symmetry) is nonzero on Z(q)\{0}.
// DFS over points of Z(q)\{0} in weight order; incremental F3 elimination; branch b(z) in {1,2}
// only on independent rows. Prints b (coefficient list) if found.
// usage: bdfs N db qspec   qspec: "par" (parity of all), "sym:<mask>" (sum of e_j for bits j of mask),
//        or "mons:<hex,hex,...>"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#define MAXU 600
int N,db,NM; uint32_t mon[MAXU]; uint32_t *Z; int nz;
static uint8_t rows[MAXU][MAXU]; int val[MAXU],piv[MAXU],rk; long long nodes, nodelim=4000000000LL;
uint8_t (*E)[MAXU];
int dfs(int i){ nodes++; if(nodes>nodelim) return -1; if(i==nz) return 1;
 uint8_t r[MAXU]; memcpy(r,E[i],NM); int v=0;
 for(int t=0;t<rk;t++){int c=piv[t]; if(r[c]){int f=r[c]; uint8_t*R=rows[t]; for(int k=c;k<NM;k++) if(R[k]) r[k]=(r[k]+3*3-f*R[k])%3; v=(v+f*val[t])%3;}}
 int c=-1; for(int k=0;k<NM;k++) if(r[k]){c=k;break;}
 if(c<0) return v? dfs(i+1):0;
 int inv=r[c]==1?1:2; for(int k=c;k<NM;k++) r[k]=r[k]*inv%3;
 for(int s=1;s<=2;s++){ memcpy(rows[rk],r,NM); val[rk]=((s-v+3)%3)*inv%3; piv[rk]=c; rk++;
   int o=dfs(i+1); if(o){ if(o==1 && rk>0){} return o;} rk--; }
 return 0; }
int main(int argc,char**argv){ N=atoi(argv[1]); db=atoi(argv[2]); char*qs=argv[3]; if(argc>4) nodelim=atoll(argv[4]);
 NM=0; for(int k=1;k<=db;k++) for(uint32_t T=1;T<(1u<<N);T++) if(__builtin_popcount(T)==k) mon[NM++]=T;
 Z=malloc(sizeof(uint32_t)<<N); nz=0;
 for(int w=1;w<=N;w++) for(uint32_t x=1;x<(1u<<N);x++){ if(__builtin_popcount(x)!=w) continue; int q=0;
   if(!strcmp(qs,"par")) q=w&1;
   else if(!strncmp(qs,"sym:",4)){ int mk=strtol(qs+4,0,16); for(int j=1;j<=N;j++) if(mk>>(j-1)&1){ long c=1; for(int t=0;t<j;t++) c=c*(w-t)/(t+1); q^=c&1; } }
   else { char*p=qs+5; while(*p){ uint32_t T=strtoul(p,&p,16); if((T&x)==T) q^=1; if(*p==',')p++; } }
   if(!q) Z[nz++]=x; }
 E=malloc((size_t)nz*MAXU);
 for(int i=0;i<nz;i++) for(int k=0;k<NM;k++) E[i][k]=((mon[k]&Z[i])==mon[k]);
 rk=0; int res=dfs(0);
 printf("N=%d db=%d q=%s |Z\\0|=%d unknowns=%d -> %s (nodes %lld)\n",N,db,qs,nz,NM,res==1?"FOUND":res==0?"NONE (exhaustive)":"UNDECIDED",nodes);
 if(res==1){ // back-substitute b from echelon rows (free vars = 0)
   int b[MAXU]={0}; for(int t=rk-1;t>=0;t--){ int v=val[t]; for(int k=piv[t]+1;k<NM;k++) if(rows[t][k]) v=(v-rows[t][k]*b[k]+9)%3; b[piv[t]]=v; }
   printf("B");for(int k=0;k<NM;k++) if(b[k]) printf(" %x:%d",mon[k],b[k]); printf("\n"); }
}
