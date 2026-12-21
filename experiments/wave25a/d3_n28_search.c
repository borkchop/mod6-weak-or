/* Wave 25A: structured d=3 searches at N=28, plus d=2 local search driver.
 * Compile: gcc -O3 -o /tmp/wave25a_d3 d3_n28_search.c
 */
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

static int binom2(int n, int k) {
    if (k < 0 || k > n) return 0;
    return ((k & n) == k) ? 1 : 0;
}
static int binom3(int n, int k) {
    if (k < 0 || k > n) return 0;
    static const int C[3][3] = {{1,0,0},{1,1,0},{1,2,1}};
    int r = 1;
    while (n || k) {
        int ni = n % 3, ki = k % 3;
        if (ki > ni) return 0;
        r = (r * C[ni][ki]) % 3;
        n /= 3; k /= 3;
    }
    return r;
}

/* ---- three-block cubic ---- */
/* types: all (i,j,k) with 1 <= i+j+k <= 3, i,j,k >= 0 */
typedef struct { int i,j,k; } T3;
static T3 ty[32];
static int nty;

static void build_ty(void) {
    nty = 0;
    for (int s = 1; s <= 3; s++)
        for (int i = 0; i <= s; i++)
            for (int j = 0; j <= s - i; j++) {
                int k = s - i - j;
                ty[nty].i = i; ty[nty].j = j; ty[nty].k = k; nty++;
            }
}

static int feat2_3(int wA, int wB, int wC, T3 t) {
    return binom2(wA,t.i) & binom2(wB,t.j) & binom2(wC,t.k);
}
static int feat3_3(int wA, int wB, int wC, T3 t) {
    return (binom3(wA,t.i) * binom3(wB,t.j) % 3) * binom3(wC,t.k) % 3;
}

static int eval2_3(int wA,int wB,int wC,const int *c) {
    int v=0;
    for (int t=0;t<nty;t++) if (c[t] && feat2_3(wA,wB,wC,ty[t])) v ^= 1;
    return v;
}
static int eval3_3(int wA,int wB,int wC,const int *c) {
    int v=0;
    for (int t=0;t<nty;t++) v += c[t] * feat3_3(wA,wB,wC,ty[t]);
    return v % 3;
}

static int ZA[4096], ZB[4096], ZC[4096], NZ;
static int FC[32];

static int searchF3(int idx) {
    if (idx == nty) {
        for (int p=0;p<NZ;p++) if (eval3_3(ZA[p],ZB[p],ZC[p],FC)==0) return 0;
        return 1;
    }
    for (int v=0; v<3; v++) {
        FC[idx]=v;
        int bad=0;
        for (int p=0;p<NZ;p++) {
            int det=1;
            for (int t=idx+1;t<nty;t++) if (feat3_3(ZA[p],ZB[p],ZC[p],ty[t])) { det=0; break; }
            if (det && eval3_3(ZA[p],ZB[p],ZC[p],FC)==0) { bad=1; break; }
        }
        if (!bad && searchF3(idx+1)) return 1;
    }
    FC[idx]=0;
    return 0;
}

static int try_three(int a,int b,int c, int qlimit, double budget) {
    int QC[32];
    int nq = 1 << nty;
    if (qlimit > 0 && qlimit < nq) nq = qlimit;
    clock_t t0 = clock();
    int checked=0;
    for (int mq=0; mq<nq; mq++) {
        for (int t=0;t<nty;t++) QC[t]=(mq>>t)&1;
        NZ=0;
        for (int wA=0;wA<=a;wA++)
        for (int wB=0;wB<=b;wB++)
        for (int wC=0;wC<=c;wC++) {
            if (!wA && !wB && !wC) continue;
            if (eval2_3(wA,wB,wC,QC)==0) {
                ZA[NZ]=wA; ZB[NZ]=wB; ZC[NZ]=wC; NZ++;
            }
        }
        memset(FC,0,sizeof FC);
        if (NZ==0 || searchF3(0)) {
            printf("HIT threeblock d=3 (%d,%d,%d) mq=%d NZ=%d F=", a,b,c,mq,NZ);
            for (int t=0;t<nty;t++) printf("%d", FC[t]);
            printf("\n");
            return 1;
        }
        checked++;
        if ((checked & 4095)==0) {
            double sec=(double)(clock()-t0)/CLOCKS_PER_SEC;
            if (sec > budget) {
                printf("TIMEOUT threeblock (%d,%d,%d) mq=%d/%d sec=%.1f\n", a,b,c,mq,nq,sec);
                return -1;
            }
        }
    }
    double sec=(double)(clock()-t0)/CLOCKS_PER_SEC;
    printf("UNSAT threeblock (%d,%d,%d) q=%d time=%.2fs\n", a,b,c,nq,sec);
    return 0;
}

/* ---- d=2 local search, reused here for N=11,12 with more restarts ---- */
static int popcnt(uint32_t x){ return __builtin_popcount(x); }

static int zeros_quad(int N, const uint8_t *ql, const uint8_t *qp,
                      const uint8_t *fl, const uint8_t *fp) {
    uint32_t lim=1u<<N; int z=0;
    for (uint32_t m=1;m<lim;m++) {
        int q=0,f=0,idx=0;
        for (int i=0;i<N;i++) if ((m>>i)&1u) { q ^= ql[i]; f += fl[i]; }
        for (int i=0;i<N;i++) for (int j=i+1;j<N;j++,idx++)
            if (((m>>i)&1u)&&((m>>j)&1u)) { q ^= qp[idx]; f += fp[idx]; }
        if ((q&1)==0 && (f%3)==0) z++;
    }
    return z;
}

static void d2_local(int N, int restarts, int steps) {
    int np=N*(N-1)/2;
    uint8_t ql[32],qp[512],fl[32],fp[512];
    int best=1<<30;
    unsigned rng=0xC0FFEEu ^ (unsigned)N;
    clock_t t0=clock();
    for (int r=0;r<restarts;r++) {
        /* mix of random and structured seeds */
        for (int i=0;i<N;i++) {
            rng=rng*1664525u+1013904223u;
            ql[i]= (r%3==0) ? 1 : (rng&1);
            rng=rng*1664525u+1013904223u;
            fl[i]= (r%3==0) ? 1 : (rng%3);
        }
        int idx=0;
        for (int i=0;i<N;i++) for (int j=i+1;j<N;j++,idx++) {
            rng=rng*1664525u+1013904223u;
            if (r%5==0) { /* palindrome-like on first even prefix */
                int pair = (i + j == N-2) || (N%2==0 && i+j==N-1);
                qp[idx]= pair; fp[idx]= pair?2:0;
            } else if (r%5==1) { /* cycle */
                int cyc = (j==i+1) || (i==0 && j==N-1);
                qp[idx]=cyc; fp[idx]=cyc?1:0;
            } else if (r%5==2) { /* complete */
                qp[idx]=1; fp[idx]= rng%3;
            } else {
                qp[idx]=rng&1; rng=rng*1664525u+1013904223u; fp[idx]=rng%3;
            }
        }
        int cur=zeros_quad(N,ql,qp,fl,fp);
        for (int s=0;s<steps;s++) {
            rng=rng*1664525u+1013904223u;
            int kind=rng%4, id, old;
            if (kind==0){ id=rng%N; old=ql[id]; ql[id]^=1; }
            else if (kind==1){ id=rng%np; old=qp[id]; qp[id]^=1; }
            else if (kind==2){ id=rng%N; old=fl[id]; fl[id]=(fl[id]+1+(rng>>5)%2)%3; }
            else { id=rng%np; old=fp[id]; fp[id]=(fp[id]+1+(rng>>5)%2)%3; }
            int nxt=zeros_quad(N,ql,qp,fl,fp);
            int temp = ((rng>>11)&255) < (s<steps/2 ? 12 : 3);
            if (nxt<=cur || temp) cur=nxt;
            else {
                if (kind==0) ql[id]=old;
                else if (kind==1) qp[id]=old;
                else if (kind==2) fl[id]=old;
                else fp[id]=old;
            }
            if (cur<best) {
                best=cur;
                printf("d2local N=%d r=%d s=%d zeros=%d\n", N,r,s,best);
                fflush(stdout);
                if (best==0) {
                    printf("D2_CAPTURE N=%d\n", N);
                    printf("ql:"); for(int i=0;i<N;i++) printf("%d",ql[i]); printf("\n");
                    printf("qp:"); for(int i=0;i<np;i++) printf("%d",qp[i]); printf("\n");
                    printf("fl:"); for(int i=0;i<N;i++) printf("%d",fl[i]); printf("\n");
                    printf("fp:"); for(int i=0;i<np;i++) printf("%d",fp[i]); printf("\n");
                    return;
                }
            }
        }
        double sec=(double)(clock()-t0)/CLOCKS_PER_SEC;
        if (sec>160) { printf("D2_LOCAL_TIMEOUT N=%d best=%d\n", N,best); return; }
    }
    printf("D2_LOCAL_BEST N=%d zeros=%d\n", N,best);
}

/* Circulant cubic on N vertices: linear, dist quadratic, and cubic triangles
 * classified by sorted circular gaps. Exhaust only if the type count is small.
 * For N=11 d=2 we already swept circulant quadratics. For N=28, sample. */
static int circ_cubic_eval_q(int N, uint32_t m, int lin, const int *qd, int nt, const int *tc, const int trip[][3]) {
    int v = lin & popcnt(m) & 1;
    v = lin ? (popcnt(m)&1) : 0;
    for (int d=1; d<=N/2; d++) if (qd[d]) {
        int cnt=0;
        for (int i=0;i<N;i++) {
            int j=(i+d)%N;
            if (j>i && ((m>>i)&1) && ((m>>j)&1)) cnt++;
            if (N%2==0 && d==N/2 && j<i && ((m>>i)&1) && ((m>>j)&1)) cnt++;
        }
        if (cnt&1) v ^= 1;
    }
    for (int t=0;t<nt;t++) if (tc[t]) {
        int a=trip[t][0], b=trip[t][1], c=trip[t][2];
        /* this is a single representative; circulant cubics need the orbit. Skip here. */
        (void)a;(void)b;(void)c;
    }
    return v;
}

/* Sample random cubics at N=28 using incremental-unfriendly but sampled check.
 * Full 2^28 check only if sample zeros==0. */
static int cubic_eval_q(int N, uint32_t m,
                        const uint8_t *lin, const uint8_t *pair, const uint8_t *trip,
                        int np, int nt, const int trips[][3], const int pairs[][2]) {
    int v=0;
    for (int i=0;i<N;i++) if ((m>>i)&1u) v ^= lin[i];
    for (int p=0;p<np;p++) {
        int i=pairs[p][0], j=pairs[p][1];
        if (((m>>i)&1u)&&((m>>j)&1u)) v ^= pair[p];
    }
    for (int t=0;t<nt;t++) {
        int i=trips[t][0], j=trips[t][1], k=trips[t][2];
        if (((m>>i)&1u)&&((m>>j)&1u)&&((m>>k)&1u)) v ^= trip[t];
    }
    return v;
}
static int cubic_eval_f(int N, uint32_t m,
                        const uint8_t *lin, const uint8_t *pair, const uint8_t *trip,
                        int np, int nt, const int trips[][3], const int pairs[][2]) {
    int v=0;
    for (int i=0;i<N;i++) if ((m>>i)&1u) v += lin[i];
    for (int p=0;p<np;p++) {
        int i=pairs[p][0], j=pairs[p][1];
        if (((m>>i)&1u)&&((m>>j)&1u)) v += pair[p];
    }
    for (int t=0;t<nt;t++) {
        int i=trips[t][0], j=trips[t][1], k=trips[t][2];
        if (((m>>i)&1u)&&((m>>j)&1u)&&((m>>k)&1u)) v += trip[t];
    }
    return v%3;
}

static int full_cubic_weak(int N,
    const uint8_t *ql,const uint8_t *qp,const uint8_t *qt,
    const uint8_t *fl,const uint8_t *fp,const uint8_t *ft,
    int np,int nt,const int trips[][3],const int pairs[][2], uint32_t *wit) {
    uint32_t lim=1u<<N;
    for (uint32_t m=1;m<lim;m++) {
        if (cubic_eval_q(N,m,ql,qp,qt,np,nt,trips,pairs)==0 &&
            cubic_eval_f(N,m,fl,fp,ft,np,nt,trips,pairs)==0) {
            if (wit) *wit=m; return 0;
        }
    }
    return 1;
}

static void d3_sample(int N, int trials) {
    int pairs[1024][2]; int np=0;
    for (int i=0;i<N;i++) for (int j=i+1;j<N;j++) { pairs[np][0]=i; pairs[np][1]=j; np++; }
    /* triples too many to store all for N=28: C(28,3)=3276 */
    static int trips[4096][3]; int nt=0;
    for (int i=0;i<N;i++) for (int j=i+1;j<N;j++) for (int k=j+1;k<N;k++) {
        trips[nt][0]=i; trips[nt][1]=j; trips[nt][2]=k; nt++;
    }
    uint8_t ql[32], fl[32];
    static uint8_t qp[1024], fp[1024], qt[4096], ft[4096];
    unsigned rng=1234567u;
    int best=1<<30;
    clock_t t0=clock();
    /* seed 0: symmetric e1+e2+e3 / 2e2+e3 */
    for (int trial=0; trial<trials; trial++) {
        if (trial==0) {
            for (int i=0;i<N;i++){ ql[i]=1; fl[i]=0; }
            for (int p=0;p<np;p++){ qp[p]=1; fp[p]=2; }
            for (int t=0;t<nt;t++){ qt[t]=1; ft[t]=1; }
        } else if (trial==1) {
            /* two-block-ish random */
            for (int i=0;i<N;i++){ rng=rng*1664525u+1013904223u; ql[i]=rng&1; fl[i]=rng%3; }
            for (int p=0;p<np;p++){
                int same = (pairs[p][0]<N/2)==(pairs[p][1]<N/2);
                qp[p]=same; fp[p]=same?2:1;
            }
            for (int t=0;t<nt;t++){
                rng=rng*1664525u+1013904223u; qt[t]=rng&1; ft[t]=rng%3;
            }
        } else {
            for (int i=0;i<N;i++){ rng=rng*1664525u+1013904223u; ql[i]=rng&1; rng=rng*1664525u+1013904223u; fl[i]=rng%3; }
            for (int p=0;p<np;p++){ rng=rng*1664525u+1013904223u; qp[p]=rng&1; fp[p]=rng%3; }
            for (int t=0;t<nt;t++){ rng=rng*1664525u+1013904223u; qt[t]=rng&1; ft[t]=rng%3; }
        }
        /* sampled zero count */
        int z=0; uint32_t first=0;
        uint32_t lim = (N<=20) ? (1u<<N) : 0; /* full only if small */
        if (N<=20) {
            for (uint32_t m=1;m<lim;m++) {
                if (cubic_eval_q(N,m,ql,qp,qt,np,nt,trips,pairs)==0 &&
                    cubic_eval_f(N,m,fl,fp,ft,np,nt,trips,pairs)==0) { z++; first=m; }
            }
        } else {
            /* structured sample: all weights <=3, plus 200k random, plus all-but-one, plus blocks */
            for (int i=0;i<N;i++) {
                uint32_t m=1u<<i;
                if (cubic_eval_q(N,m,ql,qp,qt,np,nt,trips,pairs)==0 &&
                    cubic_eval_f(N,m,fl,fp,ft,np,nt,trips,pairs)==0) { z++; if(!first) first=m; }
            }
            for (int s=0;s<200000;s++) {
                rng=rng*1664525u+1013904223u;
                uint32_t m=rng & ((N==32)?0xffffffffu:((1u<<N)-1));
                if (N>16) { rng=rng*1664525u+1013904223u; m ^= (rng & ((1u<<N)-1)); }
                if (!m) continue;
                if (cubic_eval_q(N,m,ql,qp,qt,np,nt,trips,pairs)==0 &&
                    cubic_eval_f(N,m,fl,fp,ft,np,nt,trips,pairs)==0) { z++; if(!first) first=m; }
            }
            /* full set */
            uint32_t full=(1u<<N)-1;
            if (cubic_eval_q(N,full,ql,qp,qt,np,nt,trips,pairs)==0 &&
                cubic_eval_f(N,full,fl,fp,ft,np,nt,trips,pairs)==0) { z++; if(!first) first=full; }
        }
        if (z<best) { best=z; printf("d3sample N=%d trial=%d sample_zeros=%d first=%u\n", N,trial,z,first); fflush(stdout);}        
        if (z==0) {
            uint32_t wit=0;
            printf("sample clean, full check N=%d trial=%d\n", N, trial);
            if (N<=28 && full_cubic_weak(N,ql,qp,qt,fl,fp,ft,np,nt,trips,pairs,&wit)) {
                printf("D3_CAPTURE N=%d trial=%d\n", N, trial);
                return;
            } else {
                printf("full check failed wit=%u\n", wit);
            }
        }
        double sec=(double)(clock()-t0)/CLOCKS_PER_SEC;
        if (sec>160) { printf("D3_SAMPLE_TIMEOUT best=%d\n", best); return; }
    }
    printf("D3_SAMPLE_BEST N=%d zeros=%d\n", N, best);
}

int main(int argc, char **argv) {
    const char *mode = argc>1 ? argv[1] : "all";
    build_ty();
    printf("threeblock types=%d\n", nty);
    if (!strcmp(mode,"d2") || !strcmp(mode,"all")) {
        d2_local(11, 80, 800);
        d2_local(12, 30, 400);
    }
    if (!strcmp(mode,"three") || !strcmp(mode,"all")) {
        /* small third block exhaustive-ish: qlimit 0 means all 2^19=524288 */
        int profiles[][3]={{1,1,26},{1,2,25},{1,3,24},{1,4,23},{1,5,22},{1,6,21},
                           {1,7,20},{1,8,19},{1,9,18},{1,13,14},{2,2,24},{2,3,23},
                           {2,13,13},{3,3,22},{4,4,20},{7,7,14},{9,9,10}};
        int np=sizeof(profiles)/sizeof(profiles[0]);
        int hits=0, unsat=0, to=0;
        for (int i=0;i<np;i++) {
            int r=try_three(profiles[i][0],profiles[i][1],profiles[i][2], 0, 8.0);
            if (r>0) hits++; else if (r<0) to++; else unsat++;
            fflush(stdout);
            if (hits) break;
        }
        printf("THREE_D3_N28 hits=%d unsat=%d timeouts=%d\n", hits,unsat,to);
    }
    if (!strcmp(mode,"sample") || !strcmp(mode,"all")) {
        d3_sample(28, 30);
    }
    (void)circ_cubic_eval_q;
    return 0;
}
