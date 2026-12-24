/* Local search for two-block weak-OR pairs of equal degree.
 * A found pair yields a Boolean separator Q = 1 - F^2 of degree <= 2d.
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

enum { MAXD = 12, MAXM = 128 };

static int D, NA, NB, N;
static int b2[256][MAXD+1], b3[256][MAXD+1];
static int HM, FM;
static int hmon[MAXM][2], fmon[MAXM][2];
static uint8_t hc[MAXM], fc[MAXM];

static uint64_t rng = 88172645463325252ULL;
static uint64_t rnd(void){ rng ^= rng<<7; rng ^= rng>>9; return rng; }

static void binoms(void){
    memset(b2,0,sizeof b2); memset(b3,0,sizeof b3);
    for(int w=0; w<256; w++){
        b2[w][0]=1; b3[w][0]=1;
        for(int j=1;j<=MAXD && j<=w;j++){
            /* Pascal from previous weight via recurrence C(w,j)=C(w-1,j)+C(w-1,j-1) */
        }
    }
    static int p2[MAXD+1], p3[MAXD+1];
    memset(p2,0,sizeof p2); memset(p3,0,sizeof p3);
    p2[0]=1; p3[0]=1;
    for(int w=0; w<256; w++){
        for(int j=0;j<=MAXD && j<=w;j++){ b2[w][j]=p2[j]; b3[w][j]=p3[j]; }
        for(int j=(w+1<MAXD?w+1:MAXD); j>=1; j--){
            p2[j]=(p2[j]+p2[j-1])&1;
            p3[j]=(p3[j]+p3[j-1])%3;
        }
    }
}

static int heval(int wa,int wb){
    int v=0;
    for(int i=0;i<HM;i++) if(hc[i])
        v ^= (b2[wa][hmon[i][0]] & b2[wb][hmon[i][1]]);
    return v;
}
static int feval(int wa,int wb){
    int v=0;
    for(int i=0;i<FM;i++) if(fc[i])
        v += fc[i] * ((b3[wa][fmon[i][0]] * b3[wb][fmon[i][1]]) % 3);
    return v%3;
}
static int escapes(void){
    int e=0;
    for(int wa=0; wa<=NA; wa++) for(int wb=0; wb<=NB; wb++){
        if(!wa && !wb) continue;
        if(heval(wa,wb)==0 && feval(wa,wb)==0) e++;
    }
    return e;
}

static void build_mons(void){
    HM=FM=0;
    for(int i=0;i<=D;i++) for(int j=0;j<=D;j++) if(i+j>=1 && i+j<=D){
        if(i<=NA && j<=NB){ hmon[HM][0]=i; hmon[HM][1]=j; HM++; }
    }
    for(int i=0;i<=D;i++) for(int j=0;j<=D;j++) if(i+j>=1 && i+j<=D){
        if(i<=NA && j<=NB){ fmon[FM][0]=i; fmon[FM][1]=j; FM++; }
    }
}

int main(int argc,char**argv){
    if(argc<5){ fprintf(stderr,"usage: twoblock_search d NA NB steps\n"); return 2; }
    D=atoi(argv[1]); NA=atoi(argv[2]); NB=atoi(argv[3]);
    long steps=atol(argv[4]);
    N=NA+NB;
    binoms(); build_mons();
    int best=1<<30, best_seed_e=1<<30;
    uint8_t bh[MAXM], bf[MAXM];
    /* seed: copy a crude symmetric pattern on the larger block if possible */
    for(int restart=0; restart<40; restart++){
        for(int i=0;i<HM;i++) hc[i]=(uint8_t)(rnd()&1);
        for(int i=0;i<FM;i++) fc[i]=(uint8_t)(rnd()%3);
        /* force some low terms nonzero occasionally */
        if(restart%2==0){
            for(int i=0;i<HM;i++) if(hmon[i][0]+hmon[i][1]<=D) hc[i]=1;
        }
        int cur=escapes();
        for(long s=0;s<steps;s++){
            int side = rnd()&1;
            int idx, old, neu;
            if(side==0){
                idx=(int)(rnd()%HM); old=hc[idx]; neu=old^1; hc[idx]=(uint8_t)neu;
            } else {
                idx=(int)(rnd()%FM); old=fc[idx]; neu=(old+1+(int)(rnd()%2))%3; fc[idx]=(uint8_t)neu;
            }
            int nxt=escapes();
            if(nxt<=cur || (rnd()%1000)<20) cur=nxt;
            else {
                if(side==0) hc[idx]=(uint8_t)old; else fc[idx]=(uint8_t)old;
            }
            if(cur<best){
                best=cur; memcpy(bh,hc,HM); memcpy(bf,fc,FM);
                printf("BEST d=%d N=%d blocks=%d,%d escapes=%d restart=%d step=%ld\n",
                       D,N,NA,NB,best,restart,s);
                fflush(stdout);
                if(best==0) goto done;
            }
        }
        (void)best_seed_e;
    }
done:
    printf("FINAL d=%d N=%d blocks=%d,%d escapes=%d HM=%d FM=%d\n", D,N,NA,NB,best,HM,FM);
    if(best==0){
        printf("H");
        for(int i=0;i<HM;i++) if(bh[i]) printf(" %d,%d", hmon[i][0], hmon[i][1]);
        printf("\nF");
        for(int i=0;i<FM;i++) if(bf[i]) printf(" %d,%d:%d", fmon[i][0], fmon[i][1], bf[i]);
        printf("\n");
    }
    return best==0 ? 0 : 1;
}
