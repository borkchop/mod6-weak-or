// c++ -O3 -std=c++17 -pthread experiments/punctured_gram.cpp -o gram
// ./gram [number of dense seeds=10] [workers=4]
#include <algorithm>
#include <atomic>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <random>
#include <sstream>
#include <thread>
#include <vector>
using namespace std;
using U = uint64_t;
using V = vector<int>;
static int wt(int x) {return __builtin_popcount(x);}
static int md(int x) {return (x%3+3)%3;}
static void had(V &a) {
    int n=a.size();
    for(int s=1;s<n;s*=2) for(int i=0;i<n;i+=2*s)
        for(int j=i;j<i+s;j++) {
            int v=a[j],w=a[j+s];
            a[j]=v+w; a[j+s]=v-w;
        }
}
struct Word {
    U p=0,n=0;
    int get(int j) const {return ((p>>(j&63))&1)+2*((n>>(j&63))&1);}
    void set(int j,int c) {
        if(c) (c==1?p:n)|=U(1)<<(j&63);
    }
};
using Row=vector<Word>;
static void addrow(Word * __restrict a,const Word * __restrict b,int len,bool minus) {
    for(int i=0;i<len;i++) {
        U p=a[i].p,n=a[i].n,r=minus?b[i].n:b[i].p,s=minus?b[i].p:b[i].n;
        U z=~(p|n),w=~(r|s);
        a[i]={(p&w)|(r&z)|(n&s),(n&w)|(s&z)|(p&r)};
    }
}
static int dot(const Row &a,const Row &b,int start=0) {
    int v=0;
    for(int i=start;i<int(a.size());i++) {
        v+=__builtin_popcountll((a[i].p&b[i].p)|(a[i].n&b[i].n));
        v-=__builtin_popcountll((a[i].p&b[i].n)|(a[i].n&b[i].p));
    }
    return md(v);
}
// Forward elimination over the complete Gram matrix. A free column
// yields a right-kernel vector by back-substitution.
static int gram(const V &cols,V mask,vector<Row> *kernel=nullptr) {
    had(mask);
    for(int &x:mask) x=md(x);
    int m=cols.size(),w=(m+63)/64;
    vector<Row> a(m,Row(w));
    for(int i=0;i<m;i++) for(int j=0;j<m;j++)
        a[i][j/64].set(j,mask[cols[i]^cols[j]]);
    V piv,free;
    for(int j=0;j<m;j++) {
        int r=piv.size(),s=j/64,t=r;
        while(t<m && !a[t][s].get(j)) t++;
        if(t==m) {free.push_back(j);continue;}
        swap(a[t],a[r]);
        if(a[r][s].get(j)==2) for(auto &b:a[r]) swap(b.p,b.n);
        for(int i=r+1;i<m;i++) {
            int v=a[i][s].get(j);
            if(v) addrow(a[i].data()+s,a[r].data()+s,w-s,v==1);
        }
        piv.push_back(j);
    }
    if(kernel) for(int j:free) {
        Row x(w);
        x[j/64].set(j,1);
        for(int i=int(piv.size())-1;i>=0;i--) {
            int k=piv[i];
            x[k/64].set(k,md(-dot(a[i],x,k/64)));
        }
        kernel->push_back(std::move(x));
    }
    return piv.size();
}
struct Eval { V flips; bool separator=false; };
// ker E is contained in ker G. Evaluate a basis of ker G on EVERY
// punctured zero and the origin via FWHT. Eliminate the resulting
// columns, carrying the origin entry along. Independent pivot rows
// specify a diagonal correction and count rank(E)-rank(G).
static Eval evaluate(const V &cols,const V &mask,const vector<Row> &nulls) {
    Eval e;
    vector<vector<int8_t>> basis;
    for(auto &x:nulls) {
        V a(mask.size());
        for(int j=0;j<int(cols.size());j++) a[cols[j]]=x[j/64].get(j);
        had(a);
        vector<int8_t> v(a.size());
        for(size_t j=0;j<a.size();j++) v[j]=(mask[j] || !j)?md(a[j]):0;
        for(size_t k=0;k<basis.size();k++) {
            int c=v[e.flips[k]];
            if(c) for(size_t j=0;j<v.size();j++) v[j]=md(v[j]-c*basis[k][j]);
        }
        size_t t=1;
        while(t<v.size() && !v[t]) t++;
        if(t==v.size()) {e.separator|=v[0]!=0;continue;}
        if(v[t]==2) for(auto &y:v) y=md(-y);
        e.flips.push_back(t);
        basis.push_back(std::move(v));
    }
    return e;
}
static void anf(V &a) {
    for(int i=1;i<int(a.size());i*=2)
        for(int j=0;j<int(a.size());j++) if(j&i) a[j]^=a[j^i];
}
static int mul(int x,int y,int mod,int size) {
    int a=0;
    while(y) {
        if(y&1) a^=x;
        y>>=1; x<<=1;
        if(x&size) x^=mod;
    }
    return a;
}
static V trace(int n,int d,int &mod) {
    // Find a polynomial for which X visits every nonzero element.
    // This test certifies primitivity, including at n=17.
    int size=1<<n;
    V logs(size,-1),powers(size-1);
    for(mod=n==17?0b100000000000001001:size+3;mod<2*size;mod+=2) {
        fill(logs.begin(),logs.end(),-1);
        int x=1,k=0;
        while(x && logs[x]<0) {
            powers[k]=x; logs[x]=k++;
            x<<=1; if(x&size) x^=mod;
        }
        if(k==size-1 && x==1) break;
    }
    assert(mod<2*size && (n!=17 || mod==0x20009));
    int tr=0;
    for(int i=0;i<n;i++) {
        int x=1<<i,s=0;
        for(int j=0;j<n;j++) {s^=x;x=mul(x,x,mod,size);}
        assert(s==0 || s==1);
        tr|=s<<i;
    }
    V q(size);
    for(int i=0;i<size-1;i++) q[powers[i]]=__builtin_parity(tr & powers[(i*((1<<d)-1))%(size-1)]);
    return q;
}
struct Job {int n,d; string family; int seed;};
static V makeq(const Job &t,int &mod) {
    int n=t.n,d=t.d;
    mt19937 rng(t.seed);
    if(t.family=="trace") return trace(n,d,mod);
    V q(1<<n);
    if(t.family=="dense") {
        for(int i=1;i<(1<<n);i++) if(wt(i)<=d) q[i]=rng()&1;
        anf(q);
    } else if(t.family=="bent" || t.family=="semibent") {
        // x dot pi(y) + h(y), triangular permutation with nonlinear
        // terms on earlier bits. An odd leftover bit is linear.
        int m=n/2,z=1<<m;
        V pi(z),h(z);
        for(int i=0;i<z;i++) {
            if(wt(i)==1) pi[i]=i;
            if(wt(i)==d-1) for(int j=0;j<m;j++)
                if(i<(1<<j) && (rng()&1)) pi[i]|=1<<j;
            if(wt(i)==d) h[i]=rng()&1;
        }
        pi[(1<<(d-1))-1]|=1<<(d-1);
        anf(pi); anf(h);
        V seen(z);
        for(auto x:pi) {assert(!seen[x]);seen[x]++;}
        for(int i=0;i<(1<<n);i++) {
            int y=i&(z-1);
            q[i]=__builtin_parity((i>>m)&pi[y])^h[y]^(i>>(2*m));
        }
    } else {
        for(int i=0;i<(1<<n);i++)
            q[i]=t.family=="symmetric"?(wt(i)%4!=0):((i&1)&(wt(i>>1)>>1));
    }
    return q;
}
// Average 2^(-rank) of the d-linear polar form contracted in d-2
// directions. This estimates its bias. The final two directions are
// integrated exactly by binary elimination.
static double polar(const V &q,int n,int d) {
    mt19937 rnd(1776+n);
    double sum=0;
    for(int rep=0;rep<1024;rep++) {
        int a=rnd()&((1<<n)-1),b=d==4?int(rnd()&((1<<n)-1)):0;
        auto h=[&](int x) {return q[x]^q[x^a]^(d==4?(q[x^b]^q[x^a^b]):0);};
        int piv[20]={},rank=0;
        for(int i=0;i<n;i++) {
            unsigned row=0;
            for(int j=0;j<n;j++)
                row|=(h(0)^h(1<<i)^h(1<<j)^h((1<<i)^(1<<j)))<<j;
            while(row) {
                int k=__builtin_ctz(row);
                if(piv[k]) row^=piv[k];
                else {piv[k]=row;rank++;break;}
            }
        }
        sum+=ldexp(1.,-rank);
    }
    return -log2(sum/1024);
}
static string run(Job t) {
    int n=t.n,d=t.d,mod=0;
    V q=makeq(t,mod),a=q;
    anf(a);
    int deg=0;
    for(int i=0;i<(1<<n);i++) if(a[i]) deg=max(deg,wt(i));
    assert(deg==d && !q[0]);
    V mask(1<<n);
    int zeros=0;
    for(int i=1;i<(1<<n);i++) zeros+=(mask[i]=1-q[i]);
    double ar=polar(q,n,d);
    ostringstream out;
    for(int k=d;k<=d+1;k++) {
        V cols;
        for(int i=0;i<(1<<n);i++) if(wt(i)<=k) cols.push_back(i);
        int m=cols.size();
        if(m>5000) continue;
        vector<Row> nulls;
        int r=gram(cols,mask,&nulls);
        auto e=evaluate(cols,mask,nulls);
        int defect=e.flips.size(),re=r+defect;
        assert(re<=m && (!e.separator || re<m));
        ostringstream shifts,fix;
        if(defect && t.family=="dense") {
            for(int j=0;j<n;j++) {
                V signedmask=mask;
                for(int i=1;i<(1<<n);i++) if(q[i^(1<<j)]) signedmask[i]*=-1;
                int rw=gram(cols,signedmask);
                assert(rw<=re);
                if(j) shifts<<",";
                shifts<<rw;
                if(rw==re) break;
            }
        }
        int corrected=r;
        if(defect) {
            V signedmask=mask;
            for(int i:e.flips) {
                if(i!=e.flips.front()) fix<<",";
                fix<<i;
                signedmask[i]=-1;
            }
            corrected=gram(cols,signedmask);
            assert(corrected==re);
        }
        out<<t.family<<'\t'<<n<<'\t'<<d<<'\t'<<k<<'\t'<<t.seed<<'\t'<<mod<<'\t'<<zeros
           <<'\t'<<m<<'\t'<<re<<'\t'<<r<<'\t'<<defect<<'\t'<<e.separator
           <<'\t'<<abs(2*(zeros+1)-(1<<n))<<'\t'<<ar
           <<'\t'<<(shifts.str().empty()?"-":shifts.str())<<'\t'<<corrected
           <<'\t'<<(fix.str().empty()?"-":fix.str())<<'\n';
    }
    return out.str();
}
int main(int argc,char **argv) {
    int samples=argc>1?stoi(argv[1]):10,workers=argc>2?stoi(argv[2]):4;
    vector<Job> jobs;
    for(int n=16;n<=20;n++) for(int d=3;d<=4;d++) {
        if(d==4 && n>18) continue;
        for(int i=0;i<samples;i++) jobs.push_back({n,d,"dense",n*10000+d*100+i});
        jobs.push_back({n,d,"trace",0});
        jobs.push_back({n,d,n%2?"semibent":"bent",n*10000+d*100+99});
    }
    jobs.push_back({16,3,"symmetric",0});
    jobs.push_back({16,3,"x0e2",0});
    cout<<"family\tn\td\tk\tseed\tmodulus\trows\tm\trank_E\trank_G\tdefect\tseparator\tabs_bias_numerator\tpolar_est_bits\tshift_ranks\tcorrected_rank\tflip_masks"<<endl;
    atomic<int> next{0};
    vector<string> results(jobs.size());
    vector<thread> pool;
    for(int i=0;i<workers;i++) pool.emplace_back([&] {
        for(int j=next++;j<int(jobs.size());j=next++) results[j]=run(jobs[j]);
    });
    for(auto &w:pool) w.join();
    for(const auto &s:results) cout<<s;
    return 0;
}
