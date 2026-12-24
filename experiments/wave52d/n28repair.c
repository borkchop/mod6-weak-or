/* Attempt to repair the symmetric degree-3 pair at N=28.
 *
 * The symmetric pair covers the 27-cube and fails only at the all-ones point
 * of the 28-cube. Coefficient flips are applied incrementally. A change is
 * kept when the number of common zeros does not increase.
 *
 * usage: n28repair seed millis
 */
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define N 28
#define P (1u << N)

static uint8_t *H, *F;
static int lin2[N], quad2[N][N], cub2[N][N][N];
static int lin3[N], quad3[N][N], cub3[N][N][N];
static uint64_t rngs;
static uint64_t rnd(void){ rngs^=rngs<<13; rngs^=rngs>>7; rngs^=rngs<<17; return rngs; }
static double now_ms(void){ struct timespec ts; clock_gettime(CLOCK_MONOTONIC,&ts); return ts.tv_sec*1000.0+ts.tv_nsec/1e6; }

static int C2(int n,int k){ return (k & ~n)==0; }
static int C3(int n,int k){ long long C=1; if(k<0||k>n) return 0; if(k>n-k) k=n-k; for(int i=1;i<=k;i++) C=C*(n-k+i)/i; return (int)(C%3); }

static void load_symmetric(void){
    memset(lin2,0,sizeof lin2); memset(quad2,0,sizeof quad2); memset(cub2,0,sizeof cub2);
    memset(lin3,0,sizeof lin3); memset(quad3,0,sizeof quad3); memset(cub3,0,sizeof cub3);
    for(int i=0;i<N;i++) lin2[i]=1;
    for(int i=0;i<N;i++) for(int j=0;j<i;j++) quad2[i][j]=1;
    for(int i=0;i<N;i++) for(int j=0;j<i;j++) for(int k=0;k<j;k++) cub2[i][j][k]=1;
    for(int i=0;i<N;i++) for(int j=0;j<i;j++) quad3[i][j]=1;
    for(int i=0;i<N;i++) for(int j=0;j<i;j++) for(int k=0;k<j;k++) cub3[i][j][k]=2;
    for(unsigned x=0;x<P;x++){
        int w=__builtin_popcount(x);
        int g=1; for(int k=1;k<=3;k++) g^=C2(w,k);
        H[x]=(uint8_t)(g^1); /* h = 1+g, so h=0 exactly when g=1 */
        F[x]=(uint8_t)((C3(w,2)+2*C3(w,3))%3);
    }
}

static long long escapes(void){
    long long e=0;
    for(unsigned x=1;x<P;x++) if(F[x]==0 && H[x]==0) e++;
    return e;
}

static void flip_binary(unsigned mask){
    unsigned comp=(P-1)^mask;
    unsigned sub=comp;
    while(1){
        unsigned x=mask|sub;
        H[x]^=1;
        if(!sub) break;
        sub=(sub-1)&comp;
    }
}
static void add_ternary(unsigned mask, int delta){
    unsigned comp=(P-1)^mask;
    unsigned sub=comp;
    while(1){
        unsigned x=mask|sub;
        F[x]=(uint8_t)((F[x]+delta)%3);
        if(!sub) break;
        sub=(sub-1)&comp;
    }
}

int main(int argc, char **argv){
    int seed=argc>1?atoi(argv[1]):1;
    double budget=argc>2?atof(argv[2]):30000;
    rngs=(uint64_t)seed*0xD1B54A32D192ED03ULL+1;
    H=malloc(P); F=malloc(P);
    if(!H||!F) return 2;
    load_symmetric();
    long long cur=escapes(), best=cur;
    printf("START escapes %lld\n", cur); fflush(stdout);
    double deadline=now_ms()+budget;
    int steps=0;
    while(now_ms()<deadline && cur>0){
        steps++;
        int side=(int)(rnd()%2);
        int kind=(int)(rnd()%3);
        int i=(int)(rnd()%N), j=(int)(rnd()%N), k=(int)(rnd()%N);
        unsigned mask=0;
        if(kind==0) mask=1u<<i;
        else if(kind==1){
            if(i==j) continue;
            mask=(1u<<i)|(1u<<j);
        } else {
            if(i==j||j==k||i==k) continue;
            mask=(1u<<i)|(1u<<j)|(1u<<k);
        }
        int delta=1;
        if(side==0){
            flip_binary(mask);
            if(kind==0) lin2[i]^=1;
            else if(kind==1){ int a=i<j?i:j, b=i<j?j:i; quad2[b][a]^=1; }
            else { int a=i,b=j,c=k; if(a<b){int t=a;a=b;b=t;} if(b<c){int t=b;b=c;c=t;} if(a<b){int t=a;a=b;b=t;} cub2[a][b][c]^=1; }
        } else {
            delta=1+(int)(rnd()%2);
            add_ternary(mask, delta);
            if(kind==0) lin3[i]=(lin3[i]+delta)%3;
            else if(kind==1){ int a=i<j?i:j, b=i<j?j:i; quad3[b][a]=(quad3[b][a]+delta)%3; }
            else { int a=i,b=j,c=k; if(a<b){int t=a;a=b;b=t;} if(b<c){int t=b;b=c;c=t;} if(a<b){int t=a;a=b;b=t;} cub3[a][b][c]=(cub3[a][b][c]+delta)%3; }
        }
        long long nxt=escapes();
        if(nxt<=cur){ cur=nxt; if(cur<best) best=cur; }
        else {
            if(side==0) flip_binary(mask);
            else add_ternary(mask, (3-delta)%3);
            /* coefficient arrays are only diagnostic; values are authoritative */
        }
        if((steps%10)==0) fprintf(stderr,"steps %d cur %lld best %lld\n", steps, cur, best);
    }
    printf("END best %lld cur %lld steps %d\n", best, cur, steps);
    if(cur==0){
        long long conf=escapes();
        printf("CONFIRM %lld\n", conf);
        /* Write tables for an external check. */
        FILE *fh=fopen("/tmp/wave52d_n28_h.bin","wb"); fwrite(H,1,P,fh); fclose(fh);
        FILE *ff=fopen("/tmp/wave52d_n28_f.bin","wb"); fwrite(F,1,P,ff); fclose(ff);
    }
    return cur==0?0:1;
}
