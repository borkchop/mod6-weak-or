// Exact decision of the (deg q, deg b) = (1,2) problem with q = parity of ALL N variables
// (equivalently the M=6 graph-cut problem with every vertex odd).
// Unknowns: vertex labels c_i in F3 (sorted nondecreasing: S_N symmetry), edge labels
// e_ij = b({i,j}) in {1,2}.  Degree-2 interpolation gives, for |S| = k even:
//   b(S) = E(S) - (k-2) * c(S)   (mod 3),   E(S) = sum of edge labels inside S.
// Need b(S) != 0 for every even |S| >= 2.  Vertex-by-vertex DFS; prints a witness or NONE.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int N,nA,nB; int c[16]; int lab[16][16]; unsigned char Ev[16][1<<16], Cv[16][1<<16]; long long nodes; int found;
int dfs(int v){ // vertices 0..v-1 placed; Ev[v-1] holds E for masks within [0,v)
 if(v==N){found=1;return 1;}
 int full=1<<v;
 for(int cv=((v>0 && v!=nB)?c[v-1]:0); cv<3; cv++){ c[v]=cv;
  for(int ev=0; ev<(1<<v); ev++){ nodes++;
    for(int u=0;u<v;u++) lab[u][v]=lab[v][u]=(ev>>u&1)?2:1;
    // compute masks containing v
    unsigned char *E0=Ev[v>0?v-1:0], *C0=Cv[v>0?v-1:0], *E1=Ev[v], *C1=Cv[v];
    if(v==0){E1[0]=0;C1[0]=0;E1[1]=0;C1[1]=cv; if(nB==0 && cv==0) continue;}
    else { memcpy(E1,E0,full); memcpy(C1,C0,full); }
    int ok=1;
    for(int m=0;m<full && v>0;m++){ int s=E0[m]; for(int u=0;u<v;u++) if(m>>u&1) s+=lab[u][v];
      int k=__builtin_popcount(m)+1; int kb=__builtin_popcount((m|full)&((1<<nB)-1)); int e=s%3, cc=(C0[m]+cv)%3; E1[m|full]=e; C1[m|full]=cc;
      if(!(kb&1)){ int bval=((e-(k-2)*cc)%3+3)%3; if(!bval){ok=0;break;} } }
    if(ok && dfs(v+1)) return 1;
    if(v==0) break; } }
 return 0; }
int main(int argc,char**argv){ N=atoi(argv[1]); nA=argc>2?atoi(argv[2]):0; nB=N-nA; int r=dfs(0);
 printf("N=%d (q=parity, deg b=2): %s nodes=%lld\n",N,r?"FOUND":"NONE (exhaustive)",nodes);
 if(r){ printf("c:");for(int i=0;i<N;i++)printf(" %d",c[i]); printf("\nedges(=b(ij)):\n"); for(int i=0;i<N;i++){for(int j=0;j<N;j++) printf("%d",i==j?0:lab[i][j]); printf("\n");} } }
