#include <stdio.h>
#include <stdlib.h>
#include <string.h>
enum { WMAX=360, JMAX=36 };
static int b2[WMAX+1][JMAX+1], b3[WMAX+1][JMAX+1];
static void init(void){
    static int p2[JMAX+1], p3[JMAX+1];
    memset(p2,0,sizeof p2); memset(p3,0,sizeof p3);
    p2[0]=1; p3[0]=1;
    for(int w=0;w<=WMAX;w++){
        for(int j=0;j<=JMAX && j<=w;j++){ b2[w][j]=p2[j]; b3[w][j]=p3[j]; }
        for(int j=(w+1<JMAX?w+1:JMAX); j>=1; j--){
            p2[j]=(p2[j]+p2[j-1])&1;
            p3[j]=(p3[j]+p3[j-1])%3;
        }
    }
}
static int qval(int mask,int d,int w){
    int v=0; for(int j=1;j<=d;j++) if((mask>>(j-1))&1) v^=b2[w][j]; return v;
}
/* Q(w)=1+sum_{j=1}^K c_j C(w,j) mod 3. Return 1 if Boolean separator. */
static int check(int mask,int d,int N,int K,const int *c){
    for(int w=0;w<=N;w++){
        int val=1;
        for(int j=1;j<=K;j++) val += c[j]*b3[w][j];
        val%=3;
        if(val==2) return 0;
        if(w>0 && qval(mask,d,w)==0 && val!=0) return 0;
    }
    return 1;
}
int main(int argc,char**argv){
    init();
    int d=atoi(argv[1]), K=2*d, cap=atoi(argv[2]);
    int best=0, bmask=0, bc[JMAX+1];
    int c[JMAX+1]; memset(c,0,sizeof c);
    long long total=1; for(int j=0;j<K;j++) total*=3;
    for(int N=1;N<=cap;N++){
        int found=0;
        for(int mask=1; mask<(1<<d) && !found; mask++){
            for(long long code=0; code<total; code++){
                long long t=code;
                for(int j=1;j<=K;j++){ c[j]=(int)(t%3); t/=3; }
                if(check(mask,d,N,K,c)){
                    found=1; best=N; bmask=mask; memcpy(bc,c,sizeof bc);
                    break;
                }
            }
        }
        if(!found){
            printf("FAIL_AT %d\n", N);
            break;
        } else if(N==best){
            printf("OK N=%d mask=%d Q=", N, bmask);
            for(int j=1;j<=K;j++) printf("%d", bc[j]);
            printf("\n");
        }
    }
    printf("FINAL d=%d bestN=%d mask=%d\n", d, best, bmask);
    return 0;
}
