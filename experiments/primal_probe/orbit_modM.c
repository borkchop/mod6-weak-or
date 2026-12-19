/* Codes [I_N | T] whose extra columns T form a union (multiset) of orbits of the cyclic
   coordinate shift Z_N acting on F_2^N.  Such codes are Z_N-invariant, so it suffices to test
   one x per orbit.  Reports, for each total extra length t <= tmax, whether some multiset of
   orbits gives no nonzero codeword weight divisible by M.
   Usage: orbit_modM M N tmax [maxBigOrbits] */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int M,N,tmax,maxbig; unsigned full;
int norb; unsigned rep[70000]; int osz[70000];
int **contrib; int *wbase; int found[200];
int chosen[64], nch;
static unsigned rot(unsigned x){ return ((x<<1)|(x>>(N-1)))&full; }
int cur[70000];
void report(int t){
  if(found[t]) return; found[t]=1;
  printf("t=%d len=%d orbits:",t,N+t);
  for(int i=0;i<nch;i++) printf(" %u(%d)",rep[chosen[i]],osz[chosen[i]]); printf("\n"); fflush(stdout);
}
long nodes=0;
void dfs(int start,int t,int big){ nodes++;
  /* check current */
  int ok=1; for(int j=1;j<norb;j++) if((wbase[j]+cur[j])%M==0){ok=0;break;}
  if(ok) report(t);
  for(int o=start;o<norb;o++){
    if(t+osz[o]>tmax) continue;
    if(rep[o]==0) continue;
    int nb=big+(osz[o]==N);
    if(nb>maxbig) continue;
    for(int j=0;j<norb;j++) cur[j]+=contrib[o][j];
    chosen[nch++]=o;
    dfs(o,t+osz[o],nb);
    nch--;
    for(int j=0;j<norb;j++) cur[j]-=contrib[o][j];
  }
}
int main(int argc,char**argv){
  M=atoi(argv[1]);N=atoi(argv[2]);tmax=atoi(argv[3]); maxbig=argc>4?atoi(argv[4]):2;
  full=(1u<<N)-1;
  char *seen=calloc(1u<<N,1);
  for(unsigned x=0;x<=full;x++){ if(seen[x]) continue; unsigned y=x; int c=0;
    do{ seen[y]=1; y=rot(y); c++; }while(y!=x); rep[norb]=x; osz[norb]=c; norb++; }
  fprintf(stderr,"%d orbits\n",norb);
  contrib=malloc(norb*sizeof(int*)); wbase=malloc(norb*sizeof(int));
  for(int j=0;j<norb;j++) wbase[j]=__builtin_popcount(rep[j]);
  for(int o=0;o<norb;o++){ contrib[o]=calloc(norb,sizeof(int));
    unsigned y=rep[o];
    for(int c=0;c<osz[o];c++){ for(int j=0;j<norb;j++) contrib[o][j]+=__builtin_parity(y&rep[j]); y=rot(y);} }
  dfs(0,0,0);
  fprintf(stderr,"nodes %ld\n",nodes);
  for(int t=0;t<=tmax;t++) if(found[t]) {printf("min t=%d (len %d)\n",t,N+t); break;}
  return 0; }
