// Why do valid N = 9 pairs die at N = 10?  For a valid parent b on 9 variables, every one-variable extension is
//   b'(x, x10) = b(x) + x10 * l(x),   l(x) = c + sum_i m_i x_i  (an affine F3 form; 3^10 choices),
// and every degree-2 q' restricts to a valid q for b at x10 = 0, so q' = q + x10 * lambda(x) with lambda affine
// over F2.  Writing f = 1 + q (f vanishes on Z(b)\0, f(0) = 1), the extension is valid iff some such f agrees
// with an affine F2 function on the slice  W_l = { x in F2^9 : b(x) + l(x) = 0 }.
// The smallest slice certificate is a 2-flat {a, a+u, a+d, a+u+d} in W_l with f-sum 1 (= polar B_f(u,d) = 1):
// "w4".  A 3-dim linear subspace V of F2^10 with V\0 in Z(b') and V not inside x10 = 0 is the weight-8 dual
// codeword through the new variable: "w8"  (= a 2-subspace V0 of Z(b) u 0 with a translate a+V0 inside W_l).
// Per parent this prints: kappa of the parent (dim of {f in RM(2,9) : f = 0 on Z\0}), and over all 3^10 extensions:
// valid count by the full N = 10 F2 solve and by the slice test (must agree), kappa_10 histogram,
// |W| range, count with a w4 slice certificate (when kappa = 1), and, on every `stride`-th extension, w8.
// env COUNT8=1: also count the weight-8 codewords through x10 (min / mean over the sampled extensions).
// usage: rd_cliff stride < parents   (lines "c m": 9 digits, then the 36 upper-triangle digits, as rd_highrank)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef unsigned __int128 u128;
#define N0 9
static int c[N0], mq[N0][N0]; static uint8_t bv[1<<N0]; static int pidx[N0+1][N0+1];
static inline int hb(u128 r){ uint64_t h=(uint64_t)(r>>64); return h?127-__builtin_clzll(h):63-__builtin_clzll((uint64_t)r); }
static u128 erow(uint32_t x,int n){ u128 r=1; for(int i=0;i<n;i++) if(x>>i&1){ r|=(u128)1<<(1+i); for(int j=i+1;j<n;j++) if(x>>j&1) r|=(u128)1<<pidx[i][j]; } return r; }
static int ins(u128*piv,u128 r){ while(r){int p=hb(r); if(!piv[p]){piv[p]=r; return p;} r^=piv[p];} return -1; }
int main(int argc,char**argv){ int stride=argc>1?atoi(argv[1]):50; int count8=getenv("COUNT8")!=0; char cs[64],ms[128]; int par=0;
  { int k=1+N0+1; for(int i=0;i<=N0;i++) for(int j=i+1;j<=N0;j++) pidx[i][j]=k++; } // N = 10 indexing (x10 = var 9)
  const int D9=1+N0+N0*(N0-1)/2; // 46 = dim RM(2,9)
  while(scanf("%63s %127s",cs,ms)==2){ par++;
    for(int i=0;i<N0;i++) c[i]=cs[i]-'0'; int k=0; for(int i=0;i<N0;i++) for(int j=i+1;j<N0;j++) mq[i][j]=ms[k++]-'0';
    for(uint32_t x=0;x<(1u<<N0);x++){ int v=0; for(int i=0;i<N0;i++) if(x>>i&1){ v+=c[i]; for(int j=i+1;j<N0;j++) if(x>>j&1) v+=mq[i][j]; } bv[x]=v%3; }
    // parent: RM(2,9) evaluation rows of Z\0 (same bit layout as N = 10 restricted to x10 = 0)
    u128 piv0[128]; memset(piv0,0,sizeof piv0); int nz=0;
    for(uint32_t x=1;x<(1u<<N0);x++) if(!bv[x]){ nz++; if(ins(piv0,erow(x,N0))==0){ printf("parent %d INVALID\n",par); goto next; } }
    // nullspace {f : <f, ev(z)> = 0 for z in Z\0} via the transposed system: brute-force over a basis is heavy;
    // instead solve for f column-wise: rows R_z (46 bits) ; f in nullspace iff R f = 0.  Gaussian on R.
    { int rk=0; uint64_t R[600]; int nr=0; for(uint32_t x=1;x<(1u<<N0);x++) if(!bv[x]){ u128 e=erow(x,N0); uint64_t r=0; // compress the 46 parent coords
          int col=0; r|=(uint64_t)(e&1)<<col++; for(int i=0;i<N0;i++) r|=(uint64_t)((e>>(1+i))&1)<<col++; for(int i=0;i<N0;i++) for(int j=i+1;j<N0;j++) r|=(uint64_t)((e>>pidx[i][j])&1)<<col++; R[nr++]=r; }
      int pivcol[64]; for(int cl=0;cl<D9;cl++){ int p=-1; for(int i=rk;i<nr;i++) if(R[i]>>cl&1){p=i;break;} if(p<0) continue; uint64_t t=R[p];R[p]=R[rk];R[rk]=t;
        for(int i=0;i<nr;i++) if(i!=rk && (R[i]>>cl&1)) R[i]^=R[rk]; pivcol[rk++]=cl; }
      int kappa=D9-rk; uint64_t ns[64]; int nn=0; int isp[64]={0}; for(int i=0;i<rk;i++) isp[pivcol[i]]=1;
      for(int fc=0;fc<D9;fc++) if(!isp[fc]){ uint64_t v=1ULL<<fc; for(int i=0;i<rk;i++) if(R[i]>>fc&1) v|=1ULL<<pivcol[i]; ns[nn++]=v; }
      // f0 with constant coefficient 1, h_j with constant 0
      int i0=-1; for(int i=0;i<nn;i++) if(ns[i]&1){i0=i;break;} if(i0<0){ printf("parent %d: no f with f(0)=1 ?!\n",par); goto next; }
      uint64_t f0=ns[i0]; uint64_t h[64]; int nh=0; for(int i=0;i<nn;i++) if(i!=i0) h[nh++]=(ns[i]&1)?ns[i]^f0:ns[i];
      // values: monomial bit layout col: 0 const, 1..9 linear, then pairs
      static uint8_t fv[1<<N0], hv[64][1<<N0];
      for(uint32_t x=0;x<(1u<<N0);x++){ uint64_t mono=1; int col=1; for(int i=0;i<N0;i++,col++) if(x>>i&1) mono|=1ULL<<col;
          for(int i=0;i<N0;i++) for(int j=i+1;j<N0;j++,col++) if((x>>i&1)&&(x>>j&1)) mono|=1ULL<<col;
          fv[x]=__builtin_popcountll(mono&f0)&1; for(int j=0;j<nh;j++) hv[j][x]=__builtin_popcountll(mono&h[j])&1; }
      // parent 2-subspaces {0,u,v,u+v} inside Z u 0 (for w8)
      static uint32_t V0[200000][2]; int nv0=0; for(uint32_t u=1;u<(1u<<N0);u++) if(!bv[u]) for(uint32_t v=u+1;v<(1u<<N0);v++) if(!bv[v] && !bv[u^v] && (u^v)>v && nv0<200000){V0[nv0][0]=u;V0[nv0][1]=v;nv0++;}
      long c8min=1L<<40,c8sum=0; long ext=0,valid_full=0,valid_slice=0,disagree=0,w4=0,w8s=0,w8n=0,k10hist[60]={0},Wmin=1<<30,Wmax=0;
      static uint8_t inW[1<<N0]; static int sm[1<<N0];
      for(long e=0;e<59049;e++){ long ee=e; int cn=ee%3; ee/=3; int col[N0]; for(int i=0;i<N0;i++){col[i]=ee%3; ee/=3;}
        sm[0]=0; for(uint32_t x=1;x<(1u<<N0);x++){int kk=__builtin_ctz(x); sm[x]=sm[x&(x-1)]+col[kk];}
        int nW=0; uint32_t Wl[1<<N0]; for(uint32_t x=0;x<(1u<<N0);x++){ inW[x]=((bv[x]+cn+sm[x])%3==0); if(inW[x]) Wl[nW++]=x; }
        if(nW<Wmin) Wmin=nW; if(nW>Wmax) Wmax=nW; ext++;
        // full N = 10 solve: parent basis + new-half rows (x10 = 1 -> bit 1+9 and pairs (i,9))
        u128 piv[128]; memcpy(piv,piv0,sizeof piv); int okf=1; int rk10=0; for(int p=0;p<128;p++) if(piv[p]) rk10++;
        for(int t=0;t<nW;t++){ int p=ins(piv,erow(Wl[t]|(1u<<N0),N0+1)); if(p>=0){rk10++; if(p==0) okf=0;} }
        // (continue inserting after e_0 appears, to get the full rank)
        k10hist[56-rk10]++; valid_full+=okf;
        // slice test: unknowns t_j (nh) + lambda (10): rows [h_j(x) | 1 | x] = f0(x)
        { u128 sp[128]; memset(sp,0,sizeof sp); int oks=1; for(int t=0;t<nW&&oks;t++){ uint32_t x=Wl[t]; u128 r=(u128)fv[x]; // bit 0 = rhs
              for(int j=0;j<nh;j++) if(hv[j][x]) r|=(u128)1<<(1+j); r|=(u128)1<<(1+nh); for(int i=0;i<N0;i++) if(x>>i&1) r|=(u128)1<<(2+nh+i);
              if(ins(sp,r)==0) oks=0; }
          valid_slice+=oks; if(oks!=okf) disagree++; }
        // w4: 2-flat in W with f0-sum 1 (only a certificate when kappa = 1)
        if(nh==0){ int found=0; for(uint32_t d=1;d<(1u<<N0)&&!found;d++){ int seen=0; for(int t=0;t<nW;t++){ uint32_t a=Wl[t]; if(a>(a^d)||!inW[a^d]) continue; int val=fv[a]^fv[a^d]; seen|=1<<val; if(seen==3){found=1;break;} } } w4+=found; }
        // w8 on a stride sample
        if(e%stride==0){ int found=0; for(int s=0;s<nv0&&!found;s++){ uint32_t u=V0[s][0],v=V0[s][1]; for(int t=0;t<nW;t++){ uint32_t a=Wl[t]; if(inW[a^u]&&inW[a^v]&&inW[a^u^v]){found=1;break;} } } w8s++; w8n+=found;
          if(count8){ long h=0; for(int s=0;s<nv0;s++){ uint32_t u=V0[s][0],v=V0[s][1]; for(int t=0;t<nW;t++){ uint32_t a=Wl[t]; if(inW[a^u]&&inW[a^v]&&inW[a^u^v]) h++; } }
            h/=4; if(h<c8min) c8min=h; c8sum+=h; } }
      }
      printf("parent %d: |Z\\0|=%d kappa=%d (q %s), parent 2-subspaces in Z u 0: %d\n",par,nz,kappa,nh?"NOT unique":"unique",nv0);
      printf("  extensions %ld: valid(full N=10 solve)=%ld valid(slice test)=%ld disagreements=%ld; |W| in [%ld,%ld]\n",ext,valid_full,valid_slice,disagree,Wmin,Wmax);
      printf("  kappa_10 (RM(2,10) dim 56 minus eval rank):"); for(int i=0;i<60;i++) if(k10hist[i]) printf(" %d:%ld",i,k10hist[i]); printf("\n");
      if(nh==0) printf("  w4 slice certificate (2-flat in W with f-sum 1): %ld / %ld\n",w4,ext);
      printf("  w8 (3-dim subspace through x10, i.e. weight-8 dual codeword): %ld / %ld sampled\n",w8n,w8s);
      if(count8) printf("  number of such 3-subspaces per extension: min %ld, mean %.1f\n",c8min,(double)c8sum/w8s); fflush(stdout);
    }
    next:;
  }
}
