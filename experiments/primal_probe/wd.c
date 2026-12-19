/* weight distribution of binary code spanned by k rows of length n<=128 (hex pairs hi lo), Gray code */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef unsigned __int128 u128;
int main(){ int n,k; if(scanf("%d %d",&n,&k)!=2) return 1;
  u128 *R=malloc(k*sizeof(u128));
  for(int i=0;i<k;i++){ unsigned long long hi,lo; scanf("%llx %llx",&hi,&lo); R[i]=((u128)hi<<64)|lo; }
  long long *A=calloc(n+1,sizeof(long long)); u128 c=0; A[0]=1;
  for(uint64_t g=1; g < (1ULL<<k); g++){ int b=__builtin_ctzll(g); c^=R[b];
    int w=__builtin_popcountll((unsigned long long)c)+__builtin_popcountll((unsigned long long)(c>>64)); A[w]++; }
  for(int i=0;i<=n;i++) printf("%lld ",A[i]); printf("\n"); return 0; }
