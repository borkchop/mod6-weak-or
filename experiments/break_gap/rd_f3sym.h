// Linear symmetries of a zero set Z ⊆ F3^m (m <= 4), as permutations of the 3^m points.
// Point index = sum_k y_k 3^k.  stab_compute() lists every A in GL(m,3) with A(Z) = Z.
// Method: pick a basis z_1..z_m greedily inside Z (completed by unit vectors if Z does not span);
// A is fixed by the images w_i = A z_i, with w_i in Z whenever z_i in Z.  Each candidate tuple is
// expanded to all points through their coordinates in that basis, then kept iff it is a bijection
// that maps Z into Z.
#ifndef RD_F3SYM_H
#define RD_F3SYM_H
#include <stdlib.h>
#include <string.h>
#define F3MAXP 81
static int f3_m, f3_P;
static int f3_add[F3MAXP][F3MAXP], f3_mul2[F3MAXP];
static void f3_init(int m){ f3_m=m; f3_P=1; for(int i=0;i<m;i++) f3_P*=3;
  for(int a=0;a<f3_P;a++){ int r=0,pw=1,aa=a; for(int k=0;k<m;k++){ r+=((2*(aa%3))%3)*pw; pw*=3; aa/=3; } f3_mul2[a]=r;
    for(int b=0;b<f3_P;b++){ int s=0; pw=1; int x=a,y=b; for(int k=0;k<m;k++){ s+=((x%3+y%3)%3)*pw; pw*=3; x/=3; y/=3; } f3_add[a][b]=s; } } }
static int f3_scale(int c,int a){ return c==0?0:(c==1?a:f3_mul2[a]); }
// span test: is v in span of the k vectors bas[] ?  (brute force over 3^k combinations, k <= 4)
static int f3_inspan(const int*bas,int k,int v){ int tot=1; for(int i=0;i<k;i++) tot*=3;
  for(int c=0;c<tot;c++){ int s=0,cc=c; for(int i=0;i<k;i++){ s=f3_add[s][f3_scale(cc%3,bas[i])]; cc/=3; } if(s==v) return 1; } return 0; }
// returns number of stabilizer elements; perms (n x P ints) allocated with malloc
static int stab_compute(const int*isz,int**perms_out){
  int m=f3_m,P=f3_P,bas[4],k=0,inZb[4];
  for(int v=1;v<P&&k<m;v++) if(isz[v] && !f3_inspan(bas,k,v)){ bas[k]=v; inZb[k]=1; k++; }
  for(int i=0;i<m&&k<m;i++){ int v=1; for(int j=0;j<i;j++) v*=3; if(!f3_inspan(bas,k,v)){ bas[k]=v; inZb[k]=0; k++; } }
  // coordinates of every point in basis bas
  static int coord[F3MAXP][4]; int tot=1; for(int i=0;i<m;i++) tot*=3;
  for(int c=0;c<tot;c++){ int s=0,cc=c,cf[4]; for(int i=0;i<m;i++){ cf[i]=cc%3; s=f3_add[s][f3_scale(cc%3,bas[i])]; cc/=3; } memcpy(coord[s],cf,sizeof(cf)); }
  int zl[F3MAXP],nz=0; for(int v=0;v<P;v++) if(isz[v]) zl[nz++]=v;
  int cap=1024,n=0; int*perms=malloc(sizeof(int)*P*cap);
  int choice[4]={0,0,0,0};
  for(;;){ int w[4]; for(int i=0;i<m;i++) w[i]=inZb[i]?zl[choice[i]]:choice[i];
    int img[F3MAXP], seen[F3MAXP]; memset(seen,0,sizeof(seen)); int ok=1;
    for(int v=0;v<P&&ok;v++){ int s=0; for(int i=0;i<m;i++) s=f3_add[s][f3_scale(coord[v][i],w[i])];
      if(seen[s]||isz[v]!=isz[s]) ok=0; else { seen[s]=1; img[v]=s; } }
    if(ok){ if(n==cap){ cap*=2; perms=realloc(perms,sizeof(int)*P*cap);} memcpy(perms+n*P,img,sizeof(int)*P); n++; }
    int i=0; for(;i<m;i++){ choice[i]++; if(choice[i]<(inZb[i]?nz:P)) break; choice[i]=0; } if(i==m) break; }
  *perms_out=perms; return n; }
#endif
