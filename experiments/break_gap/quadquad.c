// Exact decision: does a weak-OR pair (q over F2, b over F3), both of degree <= 2 with zero
// constant term, exist on N variables?  Unknowns: coefficients q_v,q_uv in F2 and c_v,c_uv in F3.
// Edge-by-edge DFS: after fixing edge (u,v) (u<v), every subset S with max(S)=v and second-largest
// element u is fully determined and is checked: q(S)=0 => b(S)!=0.
// Symmetry breaking: vertex label pairs (q_v,c_v) nondecreasing in vertex order (S_N), and
// global b -> 2b handled by requiring c of the first vertex with q_v=0... (omitted; harmless).
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define MX 16
int N; int qv[MX],cv[MX],qe[MX][MX],ce[MX][MX];
static unsigned char QS[1<<MX], BS[1<<MX];   // values q(S), b(S) for S subset of placed vertices
static unsigned char PQ[MX][1<<MX], PB[MX][1<<MX]; // per vertex v: partial sums over M' subset {0..u}
long long nodes; int found;
int edge(int v,int u);
int vertex(int v){
 if(v==N){found=1;return 1;}
 int lo = v? qv[v-1]*3+cv[v-1] : 0;
 for(int lab=lo; lab<6; lab++){ qv[v]=lab/3; cv[v]=lab%3;
   if(qv[v]==0 && cv[v]==0) continue;      // singleton {v} must satisfy weak-OR
   PQ[v][0]=0; PB[v][0]=0;
   QS[1<<v]=qv[v]; BS[1<<v]=cv[v];
   if(v==0){ if(vertex(1)) return 1; continue; }
   if(edge(v,0)) return 1; }
 return 0; }
int edge(int v,int u){ // assign edge (u,v); masks over {0..u}
 int hi=1<<u;
 for(int lab=0;lab<6;lab++){ nodes++; qe[u][v]=lab/3; ce[u][v]=lab%3; int ok=1;
   for(int M=0;M<hi;M++){ // M' = M | {u}
     int Mp=M|hi; int pq=PQ[v][M]^qe[u][v]; int pb=PB[v][M]+ce[u][v]; if(pb>=3)pb-=3;
     PQ[v][Mp]=pq; PB[v][Mp]=pb;
     int S=Mp|(1<<v); int q=QS[Mp]^qv[v]^pq; int b=(BS[Mp]+cv[v]+pb)%3;
     QS[S]=q; BS[S]=b;
     if(q==0 && b==0){ok=0;break;} }
   if(!ok) continue;
   if(u+1<v){ if(edge(v,u+1)) return 1; }
   else { if(vertex(v+1)) return 1; } }
 return 0; }
int main(int argc,char**argv){ N=atoi(argv[1]); QS[0]=0;BS[0]=0; int r=vertex(0);
 printf("N=%d deg(q),deg(b)<=2: %s nodes=%lld\n",N,r?"FOUND":"NONE (exhaustive)",nodes);
 if(r){ printf("q_v:");for(int i=0;i<N;i++)printf("%d",qv[i]); printf("  c_v:");for(int i=0;i<N;i++)printf("%d",cv[i]); printf("\nq_e/c_e upper:\n");
   for(int i=0;i<N;i++){for(int j=0;j<N;j++) printf(j>i?"%d%d ":"   ",qe[i][j],ce[i][j]); printf("\n");} } }
