// Finite checks in extension27.md. Build with assertions enabled.
#include <cassert>
#include <iostream>
#include <vector>
using namespace std;
static int wt(int x) { return __builtin_popcount(x); }
static int choose(int n,int k) {
    int v=1;
    for(int i=1;i<=k;i++) v=v*(n+1-i)/i;
    return v;
}
static void base() {
    for(int i=0;i<=27;i++) {
        int q=(i+choose(i,2)+choose(i,3))%2;
        int f=(choose(i,2)+2*choose(i,3))%3;
        assert((q || f)==(i!=0));
        assert(q==(i%4!=0));
    }
    cout<<"base weights 0..27 OK\n";
}
static void local() {
    // Every 8-subset of ten has e2 zero only for support <=1.
    for(int a=0;a<=10;a++) for(int b=0;b<=10-a;b++) {
        bool zero=true;
        for(int i=0;i<=a;i++) for(int j=0;j<=b;j++)
            if(0<=8-i-j && 8-i-j<=10-a-b)
                zero &= (choose(i,2)+choose(j,2)-i*j)%3==0;
        assert(zero==(a+b<=1));
    }
    for(int n=19;n<=27;n++) for(int t=1;t<=16;t++)
        assert(n-t+(t-1)/2>=10);
    // A split ternary color must occur at only two antipodes.
    // Translate these to 0 and 31. Subtract the color, normalize F(1)=1.
    vector<int> small;
    for(int i=1;i<32;i++) if(wt(i)<=2) small.push_back(i);
    int hits=0, survivors=0;
    for(int code=0;code<(1<<14);code++) {
        int f[32]={};
        for(int j=0;j<15;j++) f[small[j]]=1+((code*2>>j)&1);
        bool ok=true;
        for(int m=1;m<=31;m++) if(wt(m)>2) {
            int value=0;
            for(int a:small) if((a&m)==a)
                value+=f[a]*(wt(a)==1?2-wt(m):1);
            f[m]=(value%3+3)%3;
            if((f[m]==0)!=(m==31)) { ok=false; break; }
        }
        if(!ok) continue;
        hits++;
        for(int bit=0;bit<2;bit++) {
            int q[32]={};
            for(int i=1;i<31;i++) q[i]=f[i]==1;
            q[0]=bit;
            q[31]=1-bit;
            for(int i=1;i<32;i*=2) for(int j=0;j<32;j++)
                if(i&j) q[j]^=q[j^i];
            bool quadratic=true;
            for(int m=0;m<32;m++) if(wt(m)>2 && q[m]) quadratic=false;
            survivors+=quadratic;
        }
    }
    cout<<"antipodal ternary patterns "<<hits<<", binary survivors "<<survivors<<"\n";
    assert(hits==57 && !survivors);
}
static void interpolation() {
    for(int r=0;r<4;r++) for(int j=0;j<=6;j++) {
        int k=6-j, rank=0, b[7][7]={};
        for(int w=0;w<=27-2*j;w++) if((w+j)%4==r) {
            int v[7]={};
            for(int i=0;i<=k;i++) v[i]=choose(w,i)%3;
            for(int i=0;i<=k;i++) if(v[i]) {
                int c=v[i];
                if(!b[i][i]) {
                    for(int a=i;a<=k;a++) b[i][a]=(v[a]*c)%3;
                    rank++; break;
                }
                for(int a=i;a<=k;a++) v[a]=(v[a]+6-c*b[i][a])%3;
            }
        }
        assert(rank==k+1);
    }
    cout<<"all 28 interpolation matrices full column rank\n";
}
int main() {
    base();
    local();
    interpolation();
}
