// Win-win coupled probe (deg q = deg b = d, small N).
// 1. Local search over F3 polynomials b (deg <= d, b(0)=0) minimizing the number of (d+1)-dim F2-linear
//    subspaces V with V\{0} inside Z(b) = {x != 0 : b(x) = 0}.
// 2. For subspace-free b: exact F2 solve for q (deg <= d, q = 1 on Z(b)).  Consistent -> weak-OR pair,
//    brute-verified on all 2^N - 1 points.  Inconsistent -> extract an odd circuit S of the constraint rows
//    (S u {0} is an RM(N-d-1,N) codeword, i.e. sum over S u {0} of every monomial of degree <= d vanishes,
//    while |S| is odd), minimize it by deletion, and print its structure.
// usage: coupled N d seeds iters
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
int N,d,NB,NQ; uint32_t bmon[2000],qmon[2000]; int bc[2000]; uint8_t bval[1<<16]; uint8_t inZ[1<<16]; uint32_t Z[1<<16]; int nz;
static unsigned long long rs=88172645463325252ULL; unsigned rnd(){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return (unsigned)rs;}
void compute(){ memset(bval,0,1u<<N); for(int k=0;k<NB;k++) bval[bmon[k]]=bc[k];
 for(int i=0;i<N;i++) for(uint32_t x=0;x<(1u<<N);x++) if(x>>i&1){int v=bval[x]+bval[x^(1u<<i)]; bval[x]=v>=3?v-3:v;}
 nz=0; for(uint32_t x=1;x<(1u<<N);x++){ inZ[x]=(bval[x]==0); if(inZ[x]) Z[nz++]=x; } inZ[0]=1; }
// count (d+1)-dim subspaces in Z u {0} (each counted once via ordered canonical bases: u1<u2<..., new vector minimal in its coset? -> just count increasing bases, capped)
long long cap=1000000000LL;
long long cnt_rec(int depth,uint32_t*span,int ssz,int start){
 if(depth==d+1) return 1; long long c=0;
 for(int i=start;i<nz;i++){ uint32_t u=Z[i]; int ok=1;
   for(int s=0;s<ssz;s++){ if(!inZ[u^span[s]]){ok=0;break;} }
   if(!ok) continue;
   // u not in span (span elements are in Z; u in span iff u == some span element)
   int in=0; for(int s=0;s<ssz;s++) if(span[s]==u){in=1;break;} if(in) continue;
   uint32_t ns[64]; for(int s=0;s<ssz;s++){ns[s]=span[s]; ns[ssz+s]=span[s]^u;}
   c+=cnt_rec(depth+1,ns,2*ssz,i+1); if(c>=cap) return c; }
 return c; }
long long count_sub(){ uint32_t span[1]={0}; return cnt_rec(0,span,1,0); }
// ---- F2 solve with combination tracking ----
int WQ,WC; uint64_t *brow,*bcomb; int *bpiv,rk;
uint64_t *qrow(uint32_t x,uint64_t*r){ memset(r,0,8*WQ); for(int k=0;k<NQ;k++) if((qmon[k]&x)==qmon[k]) r[k>>6]|=1ULL<<(k&63); return r; }
// returns -1 consistent (q in qc), else fills cert (indices into list) and returns its size
int solve(uint32_t*list,int n,uint8_t*qc,int*cert){
 rk=0; uint64_t r[64],c[1100];
 for(int i=0;i<n;i++){ qrow(list[i],r); memset(c,0,8*WC); c[i>>6]|=1ULL<<(i&63); int rhs=1;
   for(int t=0;t<rk;t++){int p=bpiv[t]; if(r[p>>6]>>(p&63)&1){ for(int w=0;w<WQ;w++) r[w]^=brow[t*WQ+w]; for(int w=0;w<WC;w++) c[w]^=bcomb[t*(WC+1)+w]; rhs^=1&(int)(bcomb[t*(WC+1)+WC]); }}
   int p=-1; for(int w=0;w<WQ&&p<0;w++) if(r[w]) p=w*64+__builtin_ctzll(r[w]);
   if(p<0){ // dependent: combination c sums rows to 0; parity of RHS = popcount(c) mod 2
     int pc=0; for(int w=0;w<WC;w++) pc+=__builtin_popcountll(c[w]);
     if(pc&1){ int k=0; for(int j=0;j<n;j++) if(c[j>>6]>>(j&63)&1) cert[k++]=j; return k; } continue; }
   memcpy(brow+rk*WQ,r,8*WQ); memcpy(bcomb+rk*(WC+1),c,8*WC); // store parity in extra word
   int pc=0; for(int w=0;w<WC;w++) pc+=__builtin_popcountll(c[w]); bcomb[rk*(WC+1)+WC]=pc&1; bpiv[rk]=p; rk++; }
 // back-substitute
 memset(qc,0,NQ); for(int t=rk-1;t>=0;t--){ int v=(int)bcomb[t*(WC+1)+WC]; for(int k=0;k<NQ;k++) if(k!=bpiv[t] && (brow[t*WQ+(k>>6)]>>(k&63)&1)) v^=qc[k]; qc[bpiv[t]]=v; }
 return -1; }
int main(int argc,char**argv){ N=atoi(argv[1]); d=atoi(argv[2]); int seeds=atoi(argv[3]); long iters=atol(argv[4]); rs+=argc>5?atoi(argv[5]):0;
 NB=0; for(uint32_t T=1;T<(1u<<N);T++) if(__builtin_popcount(T)<=d){bmon[NB]=T; qmon[NB]=T; NB++;} NQ=NB;
 WQ=(NQ+63)/64; WC=((1<<N)+63)/64; if(WC>1099) WC=1099;
 brow=malloc(8L*WQ*NQ*2); bcomb=malloc(8L*(WC+1)*NQ*2); bpiv=malloc(sizeof(int)*NQ*2);
 // NOTE: the solve stores combination words with stride WC+1; fix indexing
 int found_free=0, wins=0;
 for(int sd=0;sd<seeds;sd++){
   for(int k=0;k<NB;k++) bc[k]=rnd()%3; cap=1000000000LL;
   if(getenv("BM")){ // b given as symmetric F3 matrix rows separated by spaces: b = sum M_ii x_i + 2 sum_{i<j} M_ij x_i x_j
     const char*p=getenv("BM"); int Mx[32][32]; int i=0,j=0; for(;*p;p++){ if(*p==' '){ if(j){i++;j=0;} continue;} Mx[i][j++]=*p-'0'; }
     for(int k=0;k<NB;k++){ uint32_t T=bmon[k]; if(__builtin_popcount(T)==1){int a=__builtin_ctz(T); bc[k]=Mx[a][a];} else {int a=__builtin_ctz(T); int c=31-__builtin_clz(T); bc[k]=(2*Mx[a][c])%3;} } } compute(); long long cur=count_sub();
   double T0=argc>6?atof(argv[6]):0.3;
   for(long it=0;it<iters && cur>0;it++){ static int sv[2000]; memcpy(sv,bc,sizeof(int)*NB); int k=rnd()%NB; bc[k]=(bc[k]+1+rnd()%2)%3;
     if(rnd()%4==0){ k=rnd()%NB; bc[k]=rnd()%3; } // occasional double move (second coef not undone individually)
     double T=T0*(1.0-(double)it/iters)+1e-3; double u=(rnd()+0.5)/4294967296.0;
     // accept iff log(nw+1) <= log(cur+1) - T*log(u)  -> nw <= (cur+1)*u^{-T} - 1
     double thr=(cur+1)*__builtin_pow(u,-T)-1; cap=(long long)thr+1; compute(); long long nw=count_sub();
     if(nw<=thr){cur=nw;} else {memcpy(bc,sv,sizeof(int)*NB);} 
     if(it%2000==0){fprintf(stderr,"  it %ld cur %lld\n",it,cur);} }
   cap=1000000000LL;
   compute(); cur=count_sub();
   if(cur && getenv("QUIET")) continue;
   printf("seed %d: subspaces(d+1) in Z(b) = %lld, |Z\\0| = %d (density %.3f)\n",sd,cur,nz,(double)nz/(1<<N)); fflush(stdout);
   if(cur) continue; found_free++;
   static uint8_t qc[2000]; static int cert[70000]; int k=solve(Z,nz,qc,cert);
   if(k<0){ // verify
     long bad=0; for(uint32_t x=1;x<(1u<<N);x++){int q=0; for(int m=0;m<NQ;m++) if(qc[m]&&(qmon[m]&x)==qmon[m]) q^=1; if(!q && !bval[x]) bad++;}
     printf("  *** WIN: q exists; brute-force violations = %ld\n  b:",bad); for(int m=0;m<NB;m++) if(bc[m]) printf(" %x:%d",bmon[m],bc[m]); printf("\n  q:"); for(int m=0;m<NQ;m++) if(qc[m]) printf(" %x",qmon[m]); printf("\n"); wins++; continue; }
   // minimize certificate by deletion filter (several random orders), keep smallest
   static uint32_t best[70000]; int bestk=k; for(int i=0;i<k;i++) best[i]=Z[cert[i]];
   for(int rep=0;rep<20;rep++){ static uint32_t S[70000]; int s=0;
     // fresh certificate from shuffled Z
     uint32_t *perm=malloc(4*nz); memcpy(perm,Z,4*nz); for(int i=nz-1;i>0;i--){int j=rnd()%(i+1);uint32_t t=perm[i];perm[i]=perm[j];perm[j]=t;}
     int kk=solve(perm,nz,qc,cert); for(int i=0;i<kk;i++) S[s++]=perm[cert[i]]; free(perm);
     // deletion filter
     for(int i=0;i<s;){ static uint32_t T[70000]; int t=0; for(int j=0;j<s;j++) if(j!=i) T[t++]=S[j];
       static int c2[70000]; int r2=solve(T,t,qc,c2); if(r2>=0){ s=0; for(int j=0;j<r2;j++) S[s++]=T[c2[j]]; i=0; } else i++; }
     if(s<bestk){bestk=s; memcpy(best,S,4*s);} }
   // analysis
   uint32_t basis[32]; int r=0; for(int i=0;i<bestk;i++){ uint32_t v=best[i]; for(int j=0;j<r;j++) if((v^basis[j])<v) v^=basis[j]; if(v){ basis[r++]=v; for(int j=r-1;j>0&&basis[j]>basis[j-1];j--){uint32_t t=basis[j];basis[j]=basis[j-1];basis[j-1]=t;} } }
   uint32_t ab[32]; int ar=0; for(int i=1;i<bestk;i++){ uint32_t v=best[i]^best[0]; for(int j=0;j<ar;j++) if((v^ab[j])<v) v^=ab[j]; if(v){ab[ar++]=v; for(int j=ar-1;j>0&&ab[j]>ab[j-1];j--){uint32_t t=ab[j];ab[j]=ab[j-1];ab[j-1]=t;}} }
   int wt[33]={0}; for(int i=0;i<bestk;i++) wt[__builtin_popcount(best[i])]++;
   // b on span(S): fraction of span in Z
   long spz=0, sps=1L<<r; for(long m=1;m<sps;m++){ uint32_t v=0; for(int j=0;j<r;j++) if(m>>j&1) v^=basis[j]; spz+=inZ[v]; }
   // check RM dual property directly: sum over S u {0} of each monomial deg<=d is 0
   int dualok=1; for(int m=0;m<NQ;m++){int c=0; for(int i=0;i<bestk;i++) if((qmon[m]&best[i])==qmon[m]) c^=1; if(c) dualok=0;}
   printf("  b:"); for(int m=0;m<NB;m++) if(bc[m]) printf(" %x:%d",bmon[m],bc[m]); printf("\n");
   printf("  INCONSISTENT: minimal odd circuit |S| = %d (|S u 0| = %d), RM-dual check %s, linear dim span(S) = %d, affine dim = %d, span zeros %ld/%ld\n  weights:",bestk,bestk+1,dualok?"OK":"FAIL",r,ar,spz,sps-1);
   for(int w=0;w<=N;w++) if(wt[w]) printf(" w%d:%d",w,wt[w]); printf("\n  S:"); for(int i=0;i<bestk;i++) printf(" %x",best[i]); printf("\n"); fflush(stdout);
 }
 printf("SUMMARY N=%d d=%d: %d seeds, %d subspace-free b, %d wins\n",N,d,seeds,found_free,wins); }
