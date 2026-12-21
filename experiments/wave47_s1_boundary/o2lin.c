/* Exact, unrestricted binary origin degree o2(Z(F)) for linear ternary F.
 *
 * F(x) = sum_i c_i x_i over F_3, with c = (0^n0, 1^n1, 2^n2).  Z(F) = {x : F(x) = 0},
 * which always contains 0.  o2(Z) is the least k such that a multilinear binary g of
 * degree <= k has g(0) = 1 and g = 0 on Z \ {0}.  (q = 1 + g is then a binary q with
 * q(0) = 0 and F in {+-1} on Z(q) \ {0}, i.e. s3(Z(q)) <= 1, and deg q = o2(Z).)
 *
 * Every g ranges over ALL monomials of degree <= k (no symmetry assumption).
 * Engine: echelon form over F_2 with pivot = highest monomial column (constant column 0
 * lowest), cutting planes (extract the particular g, evaluate it on the whole cube by a
 * zeta transform, insert only violated zeros).  Each stored row carries the set of
 * inserted points it combines, so an "o2 > k" answer yields an explicit unrestricted dual
 *   y = indicator of {0} + (combined points),  with  sum_{x in supp y, x >= m} 1 = 0 (mod 2)
 * for every monomial |m| <= k.  "o2 <= k" answers yield the explicit g.
 *
 * usage: o2lin N n0 n1 n2 KMAX OUTPREFIX
 *   prints  N n0 n1 n2 o2 (or >KMAX) and writes OUTPREFIX.g (ANF masks of g, hex) and
 *   OUTPREFIX.y (points of the dual at k = o2-1, hex) when they exist.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <time.h>

static int N, n0, n1, n2;
static uint32_t L;
static double now(void){struct timespec t;clock_gettime(CLOCK_MONOTONIC,&t);return t.tv_sec+1e-9*t.tv_nsec;}

static int inZ(uint32_t x){
    uint32_t m1 = ((1u<<n1)-1)<<n0, m2 = ((1u<<n2)-1)<<(n0+n1);
    int f = __builtin_popcount(x&m1) + 2*__builtin_popcount(x&m2);
    return f%3==0;
}

typedef struct {
    int k, C, W, WC;
    uint32_t *mons;
    uint64_t *miss;     /* N x W: monomials not containing i */
    uint64_t **R;       /* pivot-indexed rows (W words) */
    uint64_t **Q;       /* combination over point ids (WC words) */
    uint64_t *pivmask;
    int *plist, rank;
    uint32_t *pts; int npts;  /* inserted point ids -> point */
    uint8_t *val;
} Eng;

static Eng *eng_new(int k){
    Eng *E = calloc(1,sizeof *E);
    E->k=k; int C=0;
    for(uint32_t s=0;s<L;s++) if(__builtin_popcount(s)<=k) C++;
    E->C=C; E->W=(C+63)>>6; E->WC=(C+64)>>6;
    E->mons=malloc(C*sizeof(uint32_t)); C=0;
    for(int d=0;d<=k;d++) for(uint32_t s=0;s<L;s++) if(__builtin_popcount(s)==d) E->mons[C++]=s;
    E->miss=calloc((size_t)N*E->W,8);
    for(int j=0;j<E->C;j++) for(int i=0;i<N;i++) if(!((E->mons[j]>>i)&1)) E->miss[(size_t)i*E->W+(j>>6)]|=1ULL<<(j&63);
    E->R=calloc(E->C,sizeof(uint64_t*)); E->Q=calloc(E->C,sizeof(uint64_t*));
    E->pivmask=calloc(E->W,8); E->plist=malloc(E->C*sizeof(int));
    E->pts=malloc((E->C+1)*sizeof(uint32_t)); E->val=calloc(L,1);
    return E;
}
static void eng_free(Eng *E){
    for(int i=0;i<E->C;i++){free(E->R[i]);free(E->Q[i]);}
    free(E->R);free(E->Q);free(E->mons);free(E->miss);free(E->pivmask);free(E->plist);free(E->pts);free(E->val);free(E);
}
static void row_of(const Eng *E,uint32_t x,uint64_t *a){
    int W=E->W,C=E->C;
    for(int i=0;i<W;i++) a[i]=~0ULL;
    if(C&63) a[W-1]=(1ULL<<(C&63))-1;
    uint32_t m=(L-1)^x;
    while(m){const uint64_t *mk=E->miss+(size_t)__builtin_ctz(m)*W; for(int i=0;i<W;i++) a[i]&=mk[i]; m&=m-1;}
}
/* returns 0 new pivot, 1 dependent, 2 contradiction (constant column became pivot) */
static int insert(Eng *E,uint32_t x,uint64_t *a,uint64_t *q){
    int W=E->W,WC=E->WC;
    row_of(E,x,a);
    memset(q,0,WC*8);
    int id=E->npts; q[id>>6]|=1ULL<<(id&63);
    for(int w=W-1;w>=0;w--){
        for(;;){
            uint64_t m=a[w]&E->pivmask[w];
            if(!m) break;
            int h=(w<<6)+63-__builtin_clzll(m);
            const uint64_t *r=E->R[h],*rq=E->Q[h];
            for(int i=0;i<=w;i++) a[i]^=r[i];
            for(int i=0;i<WC;i++) q[i]^=rq[i];
        }
        if(a[w]){
            int h=(w<<6)+63-__builtin_clzll(a[w]);
            E->R[h]=malloc(W*8); memcpy(E->R[h],a,W*8);
            E->Q[h]=malloc(WC*8); memcpy(E->Q[h],q,WC*8);
            E->pivmask[w]|=1ULL<<(h&63);
            E->plist[E->rank++]=h; E->pts[E->npts++]=x;
            return h==0?2:0;
        }
    }
    return 1;
}
static void zeta2(uint8_t *a){for(int i=0;i<N;i++){uint32_t b=1u<<i;for(uint32_t m=0;m<L;m++) if(m&b) a[m]^=a[m^b];}}
static int cmpint(const void*a,const void*b){return *(int*)a-*(int*)b;}
/* particular g: c_0 = 1, free = 0, pivots ascending */
static void extract(Eng *E,uint64_t *cb){
    int W=E->W;
    memset(cb,0,W*8); cb[0]=1;
    int *pl=malloc(E->rank*sizeof(int)); memcpy(pl,E->plist,E->rank*sizeof(int));
    qsort(pl,E->rank,sizeof(int),cmpint);
    for(int t=0;t<E->rank;t++){
        int p=pl[t]; const uint64_t *r=E->R[p]; uint64_t par=0;
        for(int i=0;i<=(p>>6);i++) par^=r[i]&cb[i];
        par&=~0ULL; /* bit p of cb is 0 here */
        if(__builtin_parityll(par)) cb[p>>6]|=1ULL<<(p&63);
    }
    free(pl);
    memset(E->val,0,L);
    for(int j=0;j<E->C;j++) E->val[E->mons[j]]=(cb[j>>6]>>(j&63))&1;
    zeta2(E->val);
}

static uint32_t *Zl; static int nZ;

/* returns 1 if o2 <= k (g in cb), 0 if not (contradiction row Q[0]) */
static int test(Eng *E,uint64_t *cb){
    uint64_t *a=malloc(E->W*8),*q=malloc(E->WC*8);
    int B=64;
    for(;;){
        extract(E,cb);
        int tried=0;
        for(int i=0;i<nZ&&tried<B;i++){
            uint32_t x=Zl[i];
            if(!E->val[x]) continue;
            tried++;
            int r=insert(E,x,a,q);
            if(r==2){free(a);free(q);return 0;}
        }
        if(!tried){free(a);free(q);return 1;}
        if(B<4096) B*=2;
    }
}

int main(int argc,char**argv){
    if(argc<7){fprintf(stderr,"usage: o2lin N n0 n1 n2 KMAX OUTPREFIX\n");return 1;}
    N=atoi(argv[1]);n0=atoi(argv[2]);n1=atoi(argv[3]);n2=atoi(argv[4]);
    int KMAX=atoi(argv[5]); const char*pre=argv[6];
    if(n0+n1+n2!=N||N>24){fprintf(stderr,"bad sizes\n");return 1;}
    L=1u<<N;
    Zl=malloc(L*sizeof(uint32_t)); nZ=0;
    for(int w=1;w<=N;w++) for(uint32_t x=1;x<L;x++) if(__builtin_popcount(x)==w&&inZ(x)) Zl[nZ++]=x;
    double t0=now();
    char fn[512];
    for(int k=0;k<=KMAX&&k<=N;k++){
        Eng *E=eng_new(k);
        uint64_t *cb=malloc(E->W*8);
        int ok=(nZ==0)?(extract(E,cb),1):(k==0?0:test(E,cb));
        if(k==0&&nZ>0){ /* contradiction is the single point Zl[0] with the constant row */
            snprintf(fn,sizeof fn,"%s.y",pre); FILE*f=fopen(fn,"w");
            fprintf(f,"# N=%d n0=%d n1=%d n2=%d dual for o2>0\n0\n%x\n",N,n0,n1,n2,Zl[0]); fclose(f);
        }
        if(ok){
            snprintf(fn,sizeof fn,"%s.g",pre); FILE*f=fopen(fn,"w");
            fprintf(f,"# N=%d n0=%d n1=%d n2=%d o2=%d g ANF masks\n",N,n0,n1,n2,k);
            for(int j=0;j<E->C;j++) if((cb[j>>6]>>(j&63))&1) fprintf(f,"%x\n",E->mons[j]);
            fclose(f);
            printf("%d\t%d\t%d\t%d\t%d\t%.2f\n",N,n0,n1,n2,k,now()-t0);
            eng_free(E);free(cb);return 0;
        }
        if(k>0){
            snprintf(fn,sizeof fn,"%s.y",pre); FILE*f=fopen(fn,"w");
            fprintf(f,"# N=%d n0=%d n1=%d n2=%d dual for o2>%d\n0\n",N,n0,n1,n2,k);
            const uint64_t *q=E->Q[0];
            for(int i=0;i<E->npts;i++) if((q[i>>6]>>(i&63))&1) fprintf(f,"%x\n",E->pts[i]);
            fclose(f);
        }
        eng_free(E);free(cb);
    }
    printf("%d\t%d\t%d\t%d\t>%d\t%.2f\n",N,n0,n1,n2,KMAX,now()-t0);
    return 0;
}
