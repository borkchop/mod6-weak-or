// b-first CEGAR for weak-OR pairs with deg q <= 3 (F2) and deg b <= 3 (F3) on N <= 30 variables.
// b = symmetric part (s1 e1 + s2 e2 + s3 e3) + sparse perturbation terms (mask:coef).
// Exact: decides whether ANY q (all C(N,<=3) monomials) has q = 1 on Zb = {x != 0 : b(x) = 0}.
// usage: cegar3 N s1 s2 s3 [hexmask:coef ...]
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <unistd.h>
#define MAXMON 4600
#define WQ ((MAXMON+63)/64)
int N; uint32_t mon[MAXMON]; int NMON; int monidx3(uint32_t T);
uint8_t *bv; uint64_t *Zb, *qv;
static uint64_t basis[MAXMON][WQ]; static uint8_t brhs[MAXMON]; static int bpiv[MAXMON]; int rk; static int pivot_of[MAXMON];
int W;
// map subset (|T|<=3) -> monomial index via sorted lists
int findmon(uint32_t T){ int lo=0,hi=NMON-1; while(lo<=hi){int m=(lo+hi)/2; if(mon[m]==T) return m; if(mon[m]<T) lo=m+1; else hi=m-1;} return -1; }
int cmpu(const void*a,const void*b){uint32_t x=*(uint32_t*)a,y=*(uint32_t*)b;return x<y?-1:x>y;}
int addrow(uint32_t x){ // returns 1 added, 0 redundant-consistent, -1 inconsistent
 uint64_t row[WQ]; memset(row,0,sizeof(uint64_t)*W); int idx[32],k=0; for(int i=0;i<N;i++) if(x>>i&1) idx[k++]=i;
 for(int a=0;a<k;a++){ int m=findmon(1u<<idx[a]); row[m>>6]|=1ULL<<(m&63);
   for(int b=a+1;b<k;b++){ m=findmon((1u<<idx[a])|(1u<<idx[b])); row[m>>6]|=1ULL<<(m&63);
     for(int c=b+1;c<k;c++){ m=findmon((1u<<idx[a])|(1u<<idx[b])|(1u<<idx[c])); row[m>>6]|=1ULL<<(m&63);} } }
 int rhs=1;
 for(int r=0;r<rk;r++){ int p=bpiv[r]; if(row[p>>6]>>(p&63)&1){ for(int w=0;w<W;w++) row[w]^=basis[r][w]; rhs^=brhs[r]; } }
 int p=-1; for(int w=0;w<W&&p<0;w++) if(row[w]) p=w*64+__builtin_ctzll(row[w]);
 if(p<0) return rhs? -1:0;
 // keep fully reduced: eliminate p from existing rows
 for(int r=0;r<rk;r++) if(basis[r][p>>6]>>(p&63)&1){ for(int w=0;w<W;w++) basis[r][w]^=row[w]; brhs[r]^=rhs; }
 memcpy(basis[rk],row,sizeof(uint64_t)*W); brhs[rk]=rhs; bpiv[rk]=p; rk++; return 1; }
void solve_q(uint8_t*qc){ memset(qc,0,NMON); for(int r=0;r<rk;r++) qc[bpiv[r]]=brhs[r]; } // RREF, free vars = 0
void eval_q(uint8_t*qc){ size_t nw=(1ULL<<N)/64; if(nw==0) nw=1; memset(qv,0,nw*8);
 for(int m=0;m<NMON;m++) if(qc[m]) qv[mon[m]>>6]|=1ULL<<(mon[m]&63);
 static const uint64_t msk[6]={0x5555555555555555ULL,0x3333333333333333ULL,0x0F0F0F0F0F0F0F0FULL,0x00FF00FF00FF00FFULL,0x0000FFFF0000FFFFULL,0x00000000FFFFFFFFULL};
 for(int i=0;i<6&&i<N;i++){ int s=1<<i; for(size_t w=0;w<nw;w++) qv[w]^=(qv[w]&msk[i])<<s; }
 for(int i=6;i<N;i++){ size_t s=1ULL<<(i-6); for(size_t w=0;w<nw;w++) if(w&s) qv[w]^=qv[w^s]; } }
int main(int argc,char**argv){ N=atoi(argv[1]); int s1=atoi(argv[2]),s2=atoi(argv[3]),s3=atoi(argv[4]);
 NMON=0; for(uint32_t T=1;T<(1u<<N) && NMON<MAXMON; T++) { /* too slow for N=28; generate combinatorially */ break; }
 NMON=0; for(int a=0;a<N;a++){ mon[NMON++]=1u<<a; for(int b=a+1;b<N;b++){ mon[NMON++]=(1u<<a)|(1u<<b); for(int c=b+1;c<N;c++) mon[NMON++]=(1u<<a)|(1u<<b)|(1u<<c);} }
 qsort(mon,NMON,sizeof(uint32_t),cmpu); W=(NMON+63)/64;
 size_t NP=1ULL<<N; bv=calloc(NP,1); Zb=calloc(NP/64+1,8); qv=calloc(NP/64+1,8);
 // coefficients of b
 for(int m=0;m<NMON;m++){ int k=__builtin_popcount(mon[m]); bv[mon[m]]=(k==1?s1:k==2?s2:s3)%3; }
 for(int i=5;i<argc;i++){ uint32_t T; int c; sscanf(argv[i],"%x:%d",&T,&c); bv[T]=(bv[T]+c)%3; }
 for(int i=0;i<N;i++){ size_t s=1ULL<<i; for(size_t base=0;base<NP;base+=2*s){ uint8_t*hi=bv+base+s,*lo=bv+base; for(size_t t=0;t<s;t++){ uint8_t v=hi[t]+lo[t]; hi[t]=v-(v>=3)*3; } } }
 size_t nz=0; for(size_t x=1;x<NP;x++) if(!bv[x]){ Zb[x>>6]|=1ULL<<(x&63); nz++; }
 printf("N=%d b=%d*e1+%d*e2+%d*e3 + %d perturbation terms; |Zb\\0|=%zu density=%.4f; q-monomials=%d\n",N,s1,s2,s3,argc-5,nz,(double)nz/NP,NMON); fflush(stdout);
 uint8_t *qc=malloc(NMON); rk=0; int iter=0;
 // seed with low-weight zeros
 for(size_t x=1;x<NP && rk<NMON;x++) if(!bv[x] && __builtin_popcountll(x)<=3){ if(addrow(x)<0){ printf("INCONSISTENT at seed (weight<=3 zeros)\n"); return 0; } }
 while(1){ iter++; solve_q(qc); eval_q(qc);
   size_t nbad=0; int added=0, incons=0; size_t nw=NP/64;
   for(size_t w=0;w<nw;w++){ uint64_t bad=Zb[w]&~qv[w]; while(bad){ int t=__builtin_ctzll(bad); bad&=bad-1; nbad++;
       if(added<256*(1+iter/2) && (nbad%7==1)){ int r=addrow((uint32_t)(w*64+t)); if(r<0){incons=1;} else added+=r; } } }
   printf("iter %d rank %d violations(q=0 on Zb) %zu added %d\n",iter,rk,nbad,added); fflush(stdout);
   if(nbad==0){ { char fn[256]; snprintf(fn,256,"runs/qfound_N%d_%ld.txt",N,(long)getpid()); FILE*f=fopen(fn,"w"); int cnt=0; for(int m=0;m<NMON;m++) if(qc[m]){fprintf(f,"%x\n",mon[m]);cnt++;} fclose(f); printf("FOUND q with %d monomials -> %s\n",cnt,fn);} return 0; }
   if(incons){ printf("INCONSISTENT: no degree-3 q works for this b (rank %d)\n",rk); return 0; }
   if(added==0){ // all sampled were redundant-consistent?? add any violator directly
     for(size_t w=0;w<nw && !added;w++){ uint64_t bad=Zb[w]&~qv[w]; if(bad){ int r=addrow((uint32_t)(w*64+__builtin_ctzll(bad))); if(r<0){printf("INCONSISTENT (rank %d)\n",rk);return 0;} added+=r; } } }
 } }
