/* Exact search over 2-block-symmetric degree-<=4 weak-OR pairs on N = n1 + n2 points.
 * q = sum a_{ij} C(wA,i) C(wB,j) mod 2, b = sum c_{ij} C(wA,i) C(wB,j) mod 3, 1 <= i+j <= 4.
 * b-first: enumerate all b up to sign; q must be 1 on Z(b)\0, an F2 linear system.
 * usage: block2 N n1 [d]  -> prints count of b admitting q, and first witness. */
#include <stdio.h>
#include <stdlib.h>
static long C(int n,int k){ if(k<0||k>n) return 0; long r=1; for(int i=0;i<k;i++) r=r*(n-i)/(i+1); return r; }
int main(int argc,char**argv){
  int N=atoi(argv[1]), n1=atoi(argv[2]), d=argc>3?atoi(argv[3]):4, n2=N-n1;
  int mi[64],mj[64],M=0;
  for(int t=1;t<=d;t++) for(int i=t;i>=0;i--){ mi[M]=i; mj[M]=t-i; M++; }
  int P=0; static int pa[4096],pb[4096];
  for(int a=0;a<=n1;a++) for(int b=0;b<=n2;b++) if(a||b){ pa[P]=a; pb[P]=b; P++; }
  static unsigned char col[64][4096]; static unsigned qrow[4096];
  for(int p=0;p<P;p++){ qrow[p]=0; for(int m=0;m<M;m++){ long v=C(pa[p],mi[m])*C(pb[p],mj[m]); col[m][p]=v%3; if(v&1) qrow[p]|=1u<<m; } }
  static unsigned char val[4096]; int dig[64]={0};
  for(int p=0;p<P;p++) val[p]=0;
  long found=0, tested=0;
  /* odometer over F3^M; skip b whose first nonzero digit (from top index M-1) is 2 */
  for(;;){
    int m=0;
    while(m<M){ dig[m]=(dig[m]+1)%3; for(int p=0;p<P;p++){ val[p]+=col[m][p]; if(val[p]>=3) val[p]-=3; } if(dig[m]) break; m++; }
    if(m==M) break;
    int top=M-1; while(top>=0&&!dig[top]) top--; if(dig[top]!=1) continue;
    tested++;
    unsigned basis[32]={0}; int ok=1;
    for(int p=0;p<P&&ok;p++) if(!val[p]){
      unsigned r=qrow[p]|(1u<<M);
      for(int k=M-1;k>=0;k--) if((r>>k)&1){ if(basis[k]) r^=basis[k]; else { basis[k]=r; r=0; break; } }
      if(r==(1u<<M)) ok=0; /* 0 = 1 */
      else if(r) { /* r had no pivot among coefficient bits but nonzero only in rhs handled above */ }
    }
    if(ok){ found++; if(found<=3){ printf("WITNESS N=%d n1=%d b:",N,n1); for(int k=0;k<M;k++) printf(" c(%d,%d)=%d",mi[k],mj[k],dig[k]); printf("\n"); } }
  }
  printf("N=%d split=%d+%d d=%d monomials=%d points=%d b_tested=%ld b_admitting_q=%ld\n",N,n1,n2,d,M,P,tested,found);
  return 0;
}
