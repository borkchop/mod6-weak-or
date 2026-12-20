// b-first exact search for weak-OR pairs.
// Enumerate G-invariant F3 polynomials b of degree <= db (G given by generator permutations),
// zero constant term.  Zb = {x != 0 : b(x) = 0}.  Then decide (exactly, Gaussian elimination
// over F2) whether some q of degree <= dq (ALL monomials, no invariance) has q = 1 on Zb.
// Any solution (q, b) is a weak-OR pair: b != 0 on Z(q)\{0}.
// usage: bfirst N dq db "gen1;gen2;..." [maxsol]   gen = comma-separated images of 0..N-1
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#define MAXN 24
int N,dq,db,ng,gens[8][MAXN];
int nmonq; uint32_t monq[4096];           // q monomials (subsets) |T|<=dq, T nonempty
int norb; int orbid_of_size; // orbits of b-monomials
uint32_t bmon[20000]; int bmon_orb[20000]; int nbmon;
uint32_t apply(int g,uint32_t T){uint32_t r=0;for(int i=0;i<N;i++)if(T>>i&1)r|=1u<<gens[g][i];return r;}
int findmon(uint32_t T){for(int i=0;i<nbmon;i++)if(bmon[i]==T)return i;return -1;}
#define W 64  /* words for q-monomial bitsets: up to 4096 monomials */
int WQ;
uint64_t basis[4096][W]; int bpiv[4096]; int brhs[4096]; int rk; int pivrow[4096];
signed char *bval;
int main(int argc,char**argv){N=atoi(argv[1]);dq=atoi(argv[2]);db=atoi(argv[3]);char*gs=strdup(argv[4]);long maxsol=argc>5?atol(argv[5]):5;
 ng=0; for(char*tok=strtok(gs,";");tok;tok=strtok(NULL,";")){int k=0;char*p=tok;while(*p){gens[ng][k++]=strtol(p,&p,10);if(*p==',')p++;}if(k!=N){fprintf(stderr,"bad gen\n");return 1;}ng++;}
 // q monomials
 nmonq=0; for(uint32_t T=1;T<(1u<<N);T++) if(__builtin_popcount(T)<=dq) monq[nmonq++]=T;
 WQ=(nmonq+63)/64;
 // b monomials & orbits
 nbmon=0; for(uint32_t T=1;T<(1u<<N);T++) if(__builtin_popcount(T)<=db){bmon[nbmon]=T;bmon_orb[nbmon]=-1;nbmon++;}
 norb=0; int *stack=malloc(sizeof(int)*nbmon);
 for(int i=0;i<nbmon;i++) if(bmon_orb[i]<0){int sp=0;stack[sp++]=i;bmon_orb[i]=norb;
   while(sp){int j=stack[--sp];for(int g=0;g<ng;g++){int k=findmon(apply(g,bmon[j]));if(bmon_orb[k]<0){bmon_orb[k]=norb;stack[sp++]=k;}}}
   norb++;}
 fprintf(stderr,"N=%d dq=%d db=%d qmonomials=%d b-orbits=%d -> %.0f candidates\n",N,dq,db,nmonq,norb,0.0);
 long long ncand=1; for(int i=0;i<norb;i++) ncand*=3;
 int *orbval=calloc(norb,sizeof(int)); bval=malloc(1u<<N); long nsol=0;
 for(long long c=1;c<ncand;c++){
   long long t=c; for(int i=0;i<norb;i++){orbval[i]=t%3;t/=3;}
   // zeta transform: bval[x] = sum_{T subset x} coef_T mod 3
   memset(bval,0,1u<<N); for(int i=0;i<nbmon;i++) bval[bmon[i]]=orbval[bmon_orb[i]];
   for(int i=0;i<N;i++) for(uint32_t x=0;x<(1u<<N);x++) if(x>>i&1){int v=bval[x]+bval[x^(1u<<i)]; bval[x]=v>=3?v-3:v;}
   // F2 elimination: rows for x in Zb
   rk=0; int ok=1;
   for(uint32_t x=1;x<(1u<<N)&&ok;x++){ if(bval[x])continue;
     uint64_t row[W]={0}; for(int m=0;m<nmonq;m++) if((monq[m]&x)==monq[m]) row[m>>6]|=1ULL<<(m&63);
     int rhs=1;
     for(int r=0;r<rk;r++){int p=bpiv[r]; if(row[p>>6]>>(p&63)&1){for(int w=0;w<WQ;w++)row[w]^=basis[r][w];rhs^=brhs[r];}}
     int p=-1; for(int w=0;w<WQ&&p<0;w++) if(row[w]) p=w*64+__builtin_ctzll(row[w]);
     if(p<0){ if(rhs) ok=0; continue;}
     memcpy(basis[rk],row,sizeof(uint64_t)*WQ); bpiv[rk]=p; brhs[rk]=rhs; rk++;
   }
   if(ok){ nsol++; if(nsol<=maxsol){
       // back-substitute a particular q (free vars 0)
       int qc[4096]={0};
       for(int r=rk-1;r>=0;r--){int v=brhs[r]; for(int m=0;m<nmonq;m++) if(m!=bpiv[r] && (basis[r][m>>6]>>(m&63)&1)) v^=qc[m]; qc[bpiv[r]]=v;}
       printf("SOL b:");for(int i=0;i<nbmon;i++) if(orbval[bmon_orb[i]]) printf(" %x=%d",bmon[i],orbval[bmon_orb[i]]);
       printf(" | q:");for(int m=0;m<nmonq;m++) if(qc[m]) printf(" %x",monq[m]); printf("\n"); fflush(stdout);} }
 }
 fprintf(stderr,"done: %lld b's, %ld solutions\n",ncand-1,nsol);
}
