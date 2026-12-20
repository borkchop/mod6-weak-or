// Completeness check for the m = 4 zero-set classes used by rd_lowrank.
// 1. Enumerate all 3^14 quadratics G on F3^4 with G(0) = 0; for each zero set Z keep the least
//    m_eff = rank_F3 [S ; a] over the G with that zero set.  Count the zero sets with least m_eff = 4
//    (these, and only these, need m = 4 linear forms).
// 2. For the representatives given on stdin ("4 mask label" lines): |Stab| (rd_f3sym.h), pairwise
//    isomorphism under GL(4,3), least m_eff of the representative's zero set, and the orbit sum
//    sum |GL(4,3)| / |Stab|.  The list is complete and irredundant iff the reps are pairwise
//    non-isomorphic, all have least m_eff = 4, and the orbit sum equals the count from step 1.
// usage: rd_m4classes < reps_file        |   rd_m4classes reps MASK  (list the G with zero set MASK, up to scalar)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include "rd_f3sym.h"
typedef struct{ uint64_t lo; uint32_t hi; uint8_t me; } Ent;
static int cmpe(const void*a,const void*b){ const Ent*x=a,*y=b; if(x->hi!=y->hi) return x->hi<y->hi?-1:1; if(x->lo!=y->lo) return x->lo<y->lo?-1:1; return x->me-y->me; }
static int rank3(int M[5][4],int rows){ int r=0; for(int c=0;c<4&&r<rows;c++){ int p=-1; for(int i=r;i<rows;i++) if(M[i][c]){p=i;break;} if(p<0) continue;
    for(int k=0;k<4;k++){int t=M[p][k];M[p][k]=M[r][k];M[r][k]=t;} int inv=M[r][c];
    for(int k=0;k<4;k++) M[r][k]=(M[r][k]*inv)%3;
    for(int i=0;i<rows;i++) if(i!=r&&M[i][c]){ int f=M[i][c]; for(int k=0;k<4;k++) M[i][k]=((M[i][k]-f*M[r][k])%3+3)%3; } r++; } return r; }
// is there A in GL(4,3) with A(Za) = Zb ?
static int iso(const int*za,const int*zb){ int P=f3_P,m=f3_m,bas[4],k=0,inZb[4];
  int na=0,nb=0; for(int v=0;v<P;v++){na+=za[v];nb+=zb[v];} if(na!=nb) return 0;
  for(int v=1;v<P&&k<m;v++) if(za[v]&&!f3_inspan(bas,k,v)){bas[k]=v;inZb[k]=1;k++;}
  for(int i=0;i<m&&k<m;i++){int v=1; for(int j=0;j<i;j++) v*=3; if(!f3_inspan(bas,k,v)){bas[k]=v;inZb[k]=0;k++;}}
  static int coord[81][4]; for(int c=0;c<81;c++){ int s=0,cc=c,cf[4]; for(int i=0;i<4;i++){cf[i]=cc%3; s=f3_add[s][f3_scale(cc%3,bas[i])]; cc/=3;} memcpy(coord[s],cf,sizeof cf); }
  int zl[81],nz=0; for(int v=0;v<P;v++) if(zb[v]) zl[nz++]=v; int ch[4]={0,0,0,0};
  for(;;){ int w[4]; for(int i=0;i<4;i++) w[i]=inZb[i]?zl[ch[i]]:ch[i]; int seen[81]={0},ok=1;
    for(int v=0;v<P&&ok;v++){ int s=0; for(int i=0;i<4;i++) s=f3_add[s][f3_scale(coord[v][i],w[i])]; if(seen[s]||za[v]!=zb[s]) ok=0; else seen[s]=1; }
    if(ok) return 1; int i=0; for(;i<4;i++){ ch[i]++; if(ch[i]<(inZb[i]?nz:P)) break; ch[i]=0; } if(i==4) return 0; } }
int main(int argc,char**argv){ f3_init(4); int pt[81][4]; for(int v=0;v<81;v++){int a=v; for(int k=0;k<4;k++){pt[v][k]=a%3;a/=3;}}
  long NG=1; for(int i=0;i<14;i++) NG*=3; Ent*E=malloc(sizeof(Ent)*NG);
  for(long g=0;g<NG;g++){ long gg=g; int a[4],q[4][4]; for(int i=0;i<4;i++){a[i]=gg%3;gg/=3;} for(int i=0;i<4;i++) for(int j=i;j<4;j++){q[i][j]=gg%3;gg/=3;}
    uint64_t lo=0; uint32_t hi=0; for(int v=0;v<81;v++){ int s=0; for(int i=0;i<4;i++){ s+=a[i]*pt[v][i]; for(int j=i;j<4;j++) s+=q[i][j]*pt[v][i]*pt[v][j]; } if(s%3==0){ if(v<64) lo|=1ULL<<v; else hi|=1u<<(v-64);} }
    int M[5][4]; for(int i=0;i<4;i++) for(int j=0;j<4;j++) M[i][j]= i==j?q[i][i]:(2*q[i<j?i:j][i<j?j:i])%3; for(int j=0;j<4;j++) M[4][j]=a[j];
    E[g].lo=lo; E[g].hi=hi; E[g].me=rank3(M,5); }
  if(argc>2 && !strcmp(argv[1],"reps")){ // list every G (up to the scalar 2) whose zero set is the given mask:
    // 14 digits a_0..a_3 then q_ij (i <= j, row-major), as enumerated above
    unsigned long long lo=0,hi=0; for(char*p=argv[2];*p;p++){ int d=*p<='9'?*p-'0':(*p|32)-'a'+10; hi=(hi<<4)|(lo>>60); lo=(lo<<4)|d; }
    for(long g=0;g<NG;g++) if(E[g].lo==lo && E[g].hi==(uint32_t)hi){ long gg=g; int dg[14]; for(int i=0;i<14;i++){dg[i]=gg%3;gg/=3;}
        int f=0; while(f<14&&!dg[f]) f++; if(f<14&&dg[f]==1){ for(int i=0;i<14;i++) printf("%d",dg[i]); printf("\n"); } }
    return 0; }
  qsort(E,NG,sizeof(Ent),cmpe); long distinct=0,need4=0;
  for(long i=0;i<NG;){ long j=i; while(j<NG&&E[j].lo==E[i].lo&&E[j].hi==E[i].hi) j++; distinct++; if(E[i].me==4) need4++; i=j; }
  printf("quadratics: %ld, distinct zero sets: %ld, zero sets needing m_eff = 4: %ld\n",NG,distinct,need4);
  char lab[64][64]; int zs[64][81]; int R=0; char buf[256];
  while(fgets(buf,sizeof buf,stdin)){ int m; char mk[64]; if(sscanf(buf,"%d %63s %63s",&m,mk,lab[R])!=3) continue;
    unsigned long long lo=0,hi=0; for(char*p=mk;*p;p++){ int d=*p<='9'?*p-'0':(*p|32)-'a'+10; hi=(hi<<4)|(lo>>60); lo=(lo<<4)|d; }
    for(int v=0;v<81;v++) zs[R][v]=v<64?(lo>>v&1):(hi>>(v-64)&1); R++; }
  double orb=0; long GL=80L*78*72*54;
  for(int r=0;r<R;r++){ int*pm; int ns=stab_compute(zs[r],&pm); free(pm);
    uint64_t lo=0; uint32_t hi=0; for(int v=0;v<81;v++) if(zs[r][v]){ if(v<64) lo|=1ULL<<v; else hi|=1u<<(v-64);} Ent key={lo,hi,0};
    Ent*f=bsearch(&key,E,NG,sizeof(Ent),cmpe); // finds some entry; scan back to least m_eff
    int me=-1; if(!f){ long L=0,H=NG; while(L<H){ long M2=(L+H)/2; if(E[M2].hi<hi||(E[M2].hi==hi&&E[M2].lo<lo)) L=M2+1; else H=M2; } if(L<NG&&E[L].lo==lo&&E[L].hi==hi) me=E[L].me; }
    else { while(f>E&&(f-1)->lo==lo&&(f-1)->hi==hi) f--; me=f->me; }
    int dup=-1; for(int s=0;s<r;s++) if(iso(zs[s],zs[r])){dup=s;break;}
    printf("%-22s |Z|=%2d |Stab|=%5d least m_eff=%d orbit=%ld %s%s\n",lab[r],__builtin_popcountll(lo)+__builtin_popcount(hi),ns,me,GL/ns,dup>=0?"ISOMORPHIC to ":"new",dup>=0?lab[dup]:"");
    if(dup<0) orb+=(double)GL/ns; }
  printf("orbit sum over non-isomorphic reps = %.0f  (needed %ld) -> %s\n",orb,need4,orb==need4?"COMPLETE":"INCOMPLETE"); }
