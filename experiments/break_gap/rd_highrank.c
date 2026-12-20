// High-rank half of the d = 2 rank dichotomy: statistics of quadratic b over F3 on {0,1}^N against F3 rank.
// For each b (coefficients c_i, m_ij in F3; b = sum c_i x_i + sum_{i<j} m_ij x_i x_j):
//   rB   = rank_F3 of the polar form B(x,y) = b(x+y)-b(x)-b(y)  (zero diagonal, off-diagonal m_ij)
//   rmin = min over diagonal D of rank(S_off + D)   (on {0,1}^N, x_i^2 = x_i moves D into the linear part)
//   mmin = min over D of rank [S_off + D ; c - D]   (least number of F3 linear forms b is a function of)
//   |Z|  = #{x != 0 : b(x) = 0};  erank = F2-rank of the RM(2,N) evaluation vectors (1, x_i, x_i x_j) of Z\{0};
//   kappa = dim RM(2,N) - erank (quadrics vanishing on Z\{0});  cons = 1 iff e_0 not in the span (q exists).
//   (env NORANK=1 skips the 3^N rank minimization; ranks print as -1)
//   bias = |E_{x in {0,1}^N} w^{b(x)}| (compare 3^{-rmin/2}, its value on F3^N);  U3 = ||1_Z - delta||_{U^3(F2^N)}.
// modes:  rand N count seed [u3]      uniform random b, one line each
//         grow N0 N1 pool tries seed [bias=1: keep highest-rmin valid b; 0: keep a random sample] grow valid b one variable at a time (random extensions), report rank profile
//         exhaust N0 N1 npar seed keep  all 3^{n+1} extensions of npar parents; keep highest-rmin valid
//                                       (env NOSORT=1: keep a random sample; DUMPB=n: print every kept valid b at N = n)
//         stdin N                    lines "c m" from stdin
//         eval N "c..." "m..."        one given b (c: N digits, m: upper triangle row-major digits)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <math.h>
typedef unsigned __int128 u128;
#define MAXN 17
int N; int c[MAXN], mq[MAXN][MAXN];
static unsigned long long rs=88172645463325252ULL; unsigned rnd(){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return (unsigned)rs;}
static uint8_t bval[1<<MAXN];
void evalb(int n){ bval[0]=0; for(uint32_t x=1;x<(1u<<n);x++){ int k=31-__builtin_clz(x); uint32_t y=x^(1u<<k); int v=bval[y]+c[k]; for(int j=0;j<k;j++) if(y>>j&1) v+=mq[j][k]; bval[x]=v%3; } }
// ---- bitsliced F3 rank ----
typedef struct{uint32_t a,b;} f3v; // a: coord==1, b: coord==2
static inline f3v f3add(f3v x,f3v y){ uint32_t t=(x.a|y.b)^(x.b|y.a); f3v r; r.a=(x.b|y.b)^t; r.b=(x.a|y.a)^t; return r; }
static inline f3v f3neg(f3v x){ f3v r={x.b,x.a}; return r; }
int f3rank(f3v*R,int rows,int cols){ int r=0; for(int col=0;col<cols&&r<rows;col++){ uint32_t bit=1u<<col; int p=-1;
   for(int i=r;i<rows;i++) if((R[i].a|R[i].b)&bit){p=i;break;} if(p<0) continue;
   f3v t=R[p];R[p]=R[r];R[r]=t; if(R[r].b&bit) R[r]=f3neg(R[r]);
   for(int i=r+1;i<rows;i++){ if(R[i].a&bit) R[i]=f3add(R[i],f3neg(R[r])); else if(R[i].b&bit) R[i]=f3add(R[i],R[r]); }
   r++; } return r; }
static inline void setv(f3v*v,int i,int val){ uint32_t bit=1u<<i; v->a&=~bit; v->b&=~bit; if(val==1) v->a|=bit; else if(val==2) v->b|=bit; }
void ranks(int n,int*rB,int*rmin,int*mmin){ f3v S[MAXN+1],T[MAXN+1]; for(int i=0;i<n;i++){ S[i].a=S[i].b=0; for(int j=0;j<n;j++) if(i!=j){ int v=(2*mq[i<j?i:j][i<j?j:i])%3; setv(&S[i],j,v);} }
 memcpy(T,S,sizeof(f3v)*n); *rB=f3rank(T,n,n); int best=99,bestm=99; int D[MAXN]={0}; long tot=1; for(int i=0;i<n;i++) tot*=3;
 for(long k=0;k<tot;k++){ long kk=k; for(int i=0;i<n;i++){D[i]=kk%3;kk/=3;}
   for(int i=0;i<n;i++){T[i]=S[i]; setv(&T[i],i,D[i]);} f3v L={0,0}; for(int i=0;i<n;i++) setv(&L,i,((c[i]-D[i])%3+3)%3);
   T[n]=L; f3v U[MAXN+1]; memcpy(U,T,sizeof(f3v)*(n+1)); int r=f3rank(T,n,n); int mm=f3rank(U,n+1,n); if(r<best) best=r; if(mm<bestm) bestm=mm; }
 *rmin=best; *mmin=bestm; }
// ---- F2 evaluation rank over RM(2,N) ----
static inline int hb(u128 r){ uint64_t h=(uint64_t)(r>>64); return h?127-__builtin_clzll(h):63-__builtin_clzll((uint64_t)r); }
static int pidx[MAXN][MAXN];
u128 erow(uint32_t x,int n){ u128 r=1; for(int i=0;i<n;i++) if(x>>i&1){ r|=(u128)1<<(1+i); for(int j=i+1;j<n;j++) if(x>>j&1) r|=(u128)1<<pidx[i][j]; } return r; }
int erank(int n,int*cons,int*nz){ u128 piv[128]; memset(piv,0,sizeof(piv)); int rk=0; *nz=0;
 for(uint32_t x=1;x<(1u<<n);x++) if(bval[x]==0){ (*nz)++; u128 r=erow(x,n); while(r){int p=hb(r); if(!piv[p]){piv[p]=r;rk++;break;} r^=piv[p];} }
 *cons=!piv[0]; return rk; }
double cubebias(int n){ long k[3]={0,0,0}; for(uint32_t x=0;x<(1u<<n);x++) k[bval[x]]++; double s=(double)k[0]*k[0]+(double)k[1]*k[1]+(double)k[2]*k[2]-(double)k[0]*k[1]-(double)k[1]*k[2]-(double)k[0]*k[2]; return sqrt(s)/(double)(1u<<n); }
// ||g||_{U3}^8 = E_{h1} sum_xi Dhat_{h1}(xi)^4, D_{h1}(x)=g(x)g(x+h1), Dhat normalized
double u3(int n){ uint32_t M=1u<<n; double *g=malloc(8*M),*D=malloc(8*M); long z=0; for(uint32_t x=0;x<M;x++) z+=(bval[x]==0); double dl=(double)z/M; for(uint32_t x=0;x<M;x++) g[x]=(bval[x]==0)-dl;
 double acc=0; for(uint32_t h=0;h<M;h++){ for(uint32_t x=0;x<M;x++) D[x]=g[x]*g[x^h];
   for(uint32_t len=1;len<M;len<<=1) for(uint32_t i=0;i<M;i+=2*len) for(uint32_t j=i;j<i+len;j++){double u=D[j],v=D[j+len];D[j]=u+v;D[j+len]=u-v;}
   double s=0; for(uint32_t x=0;x<M;x++){double t=D[x]/M; s+=t*t*t*t;} acc+=s; }
 free(g);free(D); return pow(acc/M,1.0/8); }
void randb(int n){ for(int i=0;i<n;i++){c[i]=rnd()%3; for(int j=i+1;j<n;j++) mq[i][j]=rnd()%3;} }
int dimRM(int n){return 1+n+n*(n-1)/2;}
void setup(int n){ int k=1+n; for(int i=0;i<n;i++) for(int j=i+1;j<n;j++) pidx[i][j]=k++; }
void report(int n,int wantu3){ int rB=-1,rmin=-1,mmin=-1,cons,nz; evalb(n); if(!getenv("NORANK")) ranks(n,&rB,&rmin,&mmin); int er=-1; cons=-1; nz=0; if(dimRM(n)<=128) er=erank(n,&cons,&nz); else { for(uint32_t x=1;x<(1u<<n);x++) nz+=(bval[x]==0); }
 double bi=cubebias(n); printf("N=%d rB=%d rmin=%d mmin=%d |Z|=%d erank=%d/%d kappa=%d cons=%d bias=%.4f 3^-r/2=%.4f",n,rB,rmin,mmin,nz,er,dimRM(n),dimRM(n)-er,cons,bi,pow(3,-rmin/2.0));
 if(wantu3){ double dl=(nz+1.0)/(1u<<n); printf(" U3=%.4f need<%.4f",u3(n),dl/2-2.0/(1u<<n)); } printf("\n"); }
typedef struct{int c[MAXN]; int m[MAXN][MAXN]; int rmin;} B;
int main(int argc,char**argv){ const char*mode=argv[1];
 if(!strcmp(mode,"rand")){ N=atoi(argv[2]); int cnt=atoi(argv[3]); rs+=atoi(argv[4])*7919ULL; int wu=argc>5?atoi(argv[5]):0; setup(N);
   for(int s=0;s<cnt;s++){ randb(N); report(N,wu);} }
 else if(!strcmp(mode,"eval")){ N=atoi(argv[2]); setup(N); const char*cs=argv[3],*ms=argv[4]; for(int i=0;i<N;i++) c[i]=cs[i]-'0'; int k=0; for(int i=0;i<N;i++) for(int j=i+1;j<N;j++) mq[i][j]=ms[k++]-'0'; report(N,argc>5); }
 else if(!strcmp(mode,"stdin")){ N=atoi(argv[2]); setup(N); char cs[64],ms[256]; while(scanf("%63s %255s",cs,ms)==2){ for(int i=0;i<N;i++) c[i]=cs[i]-'0'; int k=0; for(int i=0;i<N;i++) for(int j=i+1;j<N;j++) mq[i][j]=ms[k++]-'0'; report(N,0);} }
 else if(!strcmp(mode,"exhaust")){ // all 3^{n+1} one-variable extensions of each parent; keep the highest-rmin valid ones
   int N0=atoi(argv[2]),N1=atoi(argv[3]),npar=atoi(argv[4]); rs+=atoi(argv[5])*7919ULL; int keep=atoi(argv[6]);
   B*P=malloc(sizeof(B)*keep),*Q=malloc(sizeof(B)*keep); int np=0;
   setup(N0); while(np<npar){ randb(N0); evalb(N0); int cons,nz; erank(N0,&cons,&nz); if(cons){ memcpy(P[np].c,c,sizeof c); memcpy(P[np].m,mq,sizeof mq); np++; } }
   for(int n=N0;n<N1;n++){ setup(n+1); long tot=0,okc=0; int nq=0; long ext=1; for(int i=0;i<=n;i++) ext*=3; int maxr=-1;
     for(int p=0;p<np;p++){ memcpy(c,P[p].c,sizeof c); memcpy(mq,P[p].m,sizeof mq); evalb(n);
       u128 piv0[128]; memset(piv0,0,sizeof piv0); for(uint32_t x=1;x<(1u<<n);x++) if(bval[x]==0){u128 r=erow(x,n); while(r){int pp=hb(r); if(!piv0[pp]){piv0[pp]=r;break;} r^=piv0[pp];}}
       static u128 rowhi[1<<MAXN]; for(uint32_t x=0;x<(1u<<n);x++) rowhi[x]=erow(x|(1u<<n),n+1);
       static int sm[1<<MAXN];
       for(long e=0;e<ext;e++){ long ee=e; int cn=ee%3; ee/=3; int col[MAXN]; for(int i=0;i<n;i++){col[i]=ee%3; ee/=3;}
         sm[0]=0; for(uint32_t x=1;x<(1u<<n);x++){int k=__builtin_ctz(x); sm[x]=sm[x&(x-1)]+col[k];}
         u128 piv[128]; memcpy(piv,piv0,sizeof piv); int ok=1; tot++;
         for(uint32_t x=0;x<(1u<<n)&&ok;x++){ if((bval[x]+cn+sm[x])%3) continue; u128 r=rowhi[x]; while(r){int pp=hb(r); if(!piv[pp]){piv[pp]=r; if(pp==0) ok=0; break;} r^=piv[pp];} }
         if(!ok) continue; okc++;
         B nb; memcpy(nb.c,P[p].c,sizeof c); memcpy(nb.m,P[p].m,sizeof mq); nb.c[n]=cn; for(int i=0;i<n;i++) nb.m[i][n]=col[i];
         if(nq<keep) Q[nq++]=nb; else { long j=rnd()%okc; if(j<keep) Q[j]=nb; } } }
     int hist[MAXN+2]={0},mh[MAXN+3]={0};
     for(int k=0;k<nq;k++){ memcpy(c,Q[k].c,sizeof c); memcpy(mq,Q[k].m,sizeof mq); int rB,rm,mm; ranks(n+1,&rB,&rm,&mm); Q[k].rmin=(rm<<12)|(rnd()&4095); hist[rm]++; mh[mm]++; if(rm>maxr) maxr=rm; }
     if(!getenv("NOSORT")) for(int a=0;a<nq;a++) for(int b2=a+1;b2<nq;b2++) if(Q[b2].rmin>Q[a].rmin){B t=Q[a];Q[a]=Q[b2];Q[b2]=t;}
     if(getenv("DUMPB")&&atoi(getenv("DUMPB"))==n+1) for(int k=0;k<nq;k++){ printf("b "); for(int i=0;i<=n;i++) printf("%d",Q[k].c[i]); printf(" "); for(int i=0;i<=n;i++) for(int j=i+1;j<=n;j++) printf("%d",Q[k].m[i][j]); printf(" rmin=%d\n",Q[k].rmin>>12); }
     printf("N=%d: %d parents, %ld extensions, %ld valid; rmin of %d kept:",n+1,np,tot,okc,nq); for(int r=0;r<=n+1;r++) if(hist[r]) printf(" r%d:%d",r,hist[r]);
     printf(" | mmin:"); for(int r=0;r<=n+2;r++) if(mh[r]) printf(" m%d:%d",r,mh[r]); printf("\n");
     if(nq){ printf("   max-rmin b: c="); for(int i=0;i<=n;i++) printf("%d",Q[0].c[i]); printf(" m="); for(int i=0;i<=n;i++) for(int j=i+1;j<=n;j++) printf("%d",Q[0].m[i][j]); printf(" (rmin %d)\n",Q[0].rmin>>12);}
     fflush(stdout); if(!nq) break; np=nq<npar?nq:npar; for(int k=0;k<np;k++) P[k]=Q[k]; } }
 else if(!strcmp(mode,"grow")){ int N0=atoi(argv[2]),N1=atoi(argv[3]),pool=atoi(argv[4]),tries=atoi(argv[5]); rs+=atoi(argv[6])*7919ULL; int bias=argc>7?atoi(argv[7]):1;
   B*P=malloc(sizeof(B)*pool),*Q=malloc(sizeof(B)*pool*4); int np=0;
   while(np<pool){ N=N0; randb(N0); evalb(N0); setup(N0); int cons,nz; erank(N0,&cons,&nz); if(cons){ memcpy(P[np].c,c,sizeof c); memcpy(P[np].m,mq,sizeof mq); np++; } }
   for(int n=N0;n<N1;n++){ setup(n+1); int nq=0; long att=0,ok=0;
     for(int p=0;p<np;p++){ for(int t=0;t<tries;t++){ memcpy(c,P[p].c,sizeof c); memcpy(mq,P[p].m,sizeof mq); c[n]=rnd()%3; for(int i=0;i<n;i++) mq[i][n]=rnd()%3;
         evalb(n+1); int cons,nz; erank(n+1,&cons,&nz); att++; if(!cons) continue; ok++;
         if(nq<pool*4){ memcpy(Q[nq].c,c,sizeof c); memcpy(Q[nq].m,mq,sizeof mq); nq++; } else { int k=rnd()%nq; memcpy(Q[k].c,c,sizeof c); memcpy(Q[k].m,mq,sizeof mq);} } }
     // rank profile of a sample of the valid extensions; keep the highest-rmin ones (ties random)
     int hist[MAXN+1]={0},mh[MAXN+2]={0}; int ns=nq<pool*2?nq:pool*2;
     for(int k=0;k<ns;k++){ memcpy(c,Q[k].c,sizeof c); memcpy(mq,Q[k].m,sizeof mq); int rB,rm,mm; ranks(n+1,&rB,&rm,&mm); Q[k].rmin=(bias?rm*64:0)+(rnd()&63)+(rm<<12); hist[rm]++; mh[mm]++; }
     for(int a=0;a<ns;a++) for(int b2=a+1;b2<ns;b2++) if((Q[b2].rmin&4095)>(Q[a].rmin&4095)){B t=Q[a];Q[a]=Q[b2];Q[b2]=t;}
     printf("N=%d: tried %ld extensions, %ld valid; rmin histogram of %d sampled valid:",n+1,att,ok,ns); for(int r=0;r<=n+1;r++) if(hist[r]) printf(" r%d:%d",r,hist[r]);
     printf("  | mmin:"); for(int r=0;r<=n+2;r++) if(mh[r]) printf(" m%d:%d",r,mh[r]); printf("\n"); fflush(stdout);
     if(!ns) break; np=ns<pool?ns:pool; for(int k=0;k<np;k++) P[k]=Q[k];
     if(np){ printf("   top b: c="); for(int i=0;i<=n;i++) printf("%d",P[0].c[i]); printf(" m="); for(int i=0;i<=n;i++) for(int j=i+1;j<=n;j++) printf("%d",P[0].m[i][j]); printf(" (rmin %d)\n",P[0].rmin>>12); }
   } }
}
