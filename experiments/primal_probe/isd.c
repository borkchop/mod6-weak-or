// Lee-Brickell ISD over F3 for mu_3(abar): min wt c=bhat, b supported on supp(q) u {0}, b(0)!=0.
// usage: isd N ttfile iters seed [p]
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef uint64_t u64;
static u64 rs=88172645463325252ULL; static inline u64 rnd(){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return rs;}
int N,n,W,K; 
static inline void add(u64*a1,u64*a2,const u64*b1,const u64*b2,int neg){ // a += (neg? -b : b)
 for(int w=0;w<W;w++){u64 x1=a1[w],x2=a2[w],y1=neg?b2[w]:b1[w],y2=neg?b1[w]:b2[w];
  u64 t=(x1|y2)^(x2|y1); a1[w]=(x2|y2)^t; a2[w]=(x1|y1)^t;}}
static inline int getv(u64*a1,u64*a2,int j){ if((a1[j>>6]>>(j&63))&1) return 1; if((a2[j>>6]>>(j&63))&1) return 2; return 0;}
int main(int argc,char**argv){
 N=atoi(argv[1]); n=1<<N; W=(n+63)/64; long iters=atol(argv[3]); rs^=atol(argv[4])*0x9E3779B97F4A7C15ULL; int p=argc>5?atoi(argv[5]):2;
 char*tt=malloc(n+2); FILE*f=fopen(argv[2],"r"); if(fscanf(f,"%s",tt)!=1)return 1; fclose(f);
 int*E=malloc(n*sizeof(int)); K=0; E[K++]=0; for(int x=1;x<n;x++) if(tt[x]=='1') E[K++]=x;
 u64*R1=calloc((size_t)K*W,8),*R2=calloc((size_t)K*W,8); int*perm=malloc(n*4),*pinv=malloc(n*4);
 u64*c1=malloc(W*8),*c2=malloc(W*8); int best=1<<30; int*bestc=malloc(n*4);
 int*pivcol=malloc(K*4);
 for(long it=0;it<iters;it++){
  for(int i=0;i<n;i++)perm[i]=i; for(int i=n-1;i>0;i--){int j=rnd()%(i+1);int t=perm[i];perm[i]=perm[j];perm[j]=t;}
  for(int i=0;i<n;i++)pinv[perm[i]]=i; // column T goes to position pinv[T]
  memset(R1,0,(size_t)K*W*8); memset(R2,0,(size_t)K*W*8);
  for(int r=0;r<K;r++){int x=E[r]; for(int T=0;T<n;T++){int pos=pinv[T]; if(__builtin_popcount(x&T)&1) R2[(size_t)r*W+(pos>>6)]|=1ULL<<(pos&63); else R1[(size_t)r*W+(pos>>6)]|=1ULL<<(pos&63);}}
  // RREF
  int rank=0;
  for(int col=0;col<n && rank<K;col++){
   int pr=-1; for(int r=rank;r<K;r++) if(getv(R1+(size_t)r*W,R2+(size_t)r*W,col)){pr=r;break;}
   if(pr<0) continue;
   if(pr!=rank){ for(int w=0;w<W;w++){u64 t=R1[(size_t)pr*W+w];R1[(size_t)pr*W+w]=R1[(size_t)rank*W+w];R1[(size_t)rank*W+w]=t; t=R2[(size_t)pr*W+w];R2[(size_t)pr*W+w]=R2[(size_t)rank*W+w];R2[(size_t)rank*W+w]=t;}}
   u64*a1=R1+(size_t)rank*W,*a2=R2+(size_t)rank*W;
   if(getv(a1,a2,col)==2){ for(int w=0;w<W;w++){u64 t=a1[w];a1[w]=a2[w];a2[w]=t;} }
   for(int r=0;r<K;r++) if(r!=rank){int v=getv(R1+(size_t)r*W,R2+(size_t)r*W,col); if(v) add(R1+(size_t)r*W,R2+(size_t)r*W,a1,a2,v==1);}
   pivcol[rank]=col; rank++;
  }
  // p=1 and p=2 combos
  for(int i=0;i<rank;i++){
   u64*a1=R1+(size_t)i*W,*a2=R2+(size_t)i*W;
   for(int j=i; j<rank; j++){
    for(int s=0;s<(j==i?1:2);s++){
     memcpy(c1,a1,W*8);memcpy(c2,a2,W*8);
     if(j!=i) add(c1,c2,R1+(size_t)j*W,R2+(size_t)j*W,s);
     int w1=0,w2=0; for(int w=0;w<W;w++){w1+=__builtin_popcountll(c1[w]);w2+=__builtin_popcountll(c2[w]);}
     if(w1+w2<best && ((w1-w2)%3+3)%3!=0){best=w1+w2; for(int T=0;T<n;T++) bestc[T]=getv(c1,c2,pinv[T]);
       fprintf(stderr,"it %ld best %d\n",it,best);}
    }
    if(p<2) break;
   }
  }
 }
 printf("%d\n",best); for(int T=0;T<n;T++) printf("%d",bestc[T]); printf("\n");
}
