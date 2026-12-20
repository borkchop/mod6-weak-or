// Exhaustive check of q=e1+e2+e3 (F2), b=2e2+e3 (F3) on all 2^N points,
// evaluating e1,e2,e3 incrementally along a Gray code (no use of symmetry shortcuts
// beyond the update rule e_j(x+e_i) = e_j(x) + e_{j-1}(x) when x_i: 0->1).
#include <stdio.h>
#include <stdlib.h>
int main(int c,char**v){int N=atoi(v[1]);long long e1=0,e2=0,e3=0;unsigned long long x=0,viol=0,first=0;
 for(unsigned long long g=1; g < (1ULL<<N); g++){int i=__builtin_ctzll(g);unsigned long long bit=1ULL<<i;
  if(x&bit){x^=bit; e1-=1; e2-=e1; e3-=e2;}   // remove: e1'=e1-1, e2'=e2-e1', e3'=e3-e2'
  else {e3+=e2; e2+=e1; e1+=1; x^=bit;}
  int q=(int)((e1+e2+e3)&1); int b=(int)((2*e2+e3)%3);
  if(q==0 && b==0){viol++; if(!first) first=x;}}
 printf("N=%d violations=%llu first=%llx (weight %d)\n",N,viol,first,__builtin_popcountll(first));}
