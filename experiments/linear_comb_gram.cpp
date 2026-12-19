// c++ -std=c++17 -O3 -pthread experiments/linear_comb_gram.cpp -o linear
#define SHIFTED_GRAM_LIBRARY
#include "shifted_gram.cpp"

// Each term is coefficient * chi_mask or coefficient * f(x xor mask).
// Record the first nonsingular member of each pencil, not a minimum.
using Terms=vector<pair<int,int>>;
static string show(const Terms &v) {
    string s;
    for(auto [c,i]:v) s+=(s.empty()?"":",")+to_string(c)+"@"+to_string(i);
    return s.empty()?"-":s;
}
static vector<Terms> quadratics() {
    vector<Terms> tests;
    for(int i:{1,2,3,5,6,9,10,12}) tests.push_back({{1,i}});
    // Signs 1+L^2. For K>=4 weights with zeros are impossible.
    for(int n=2;n<=5;n++) for(int c:{0,1,2}) for(int t=0;t<4;t++) {
        V w(1<<n);
        for(int x=0;x<(1<<n);x++) {
            int s=c+n-2*wt(x^t);
            w[x]=1+s*s%3;
        }
        had(w);
        Terms v;
        for(int i=0;i<(1<<n);i++) {
            int a=md(w[i]*(1<<n));
            if(a) {assert(wt(i)<=2);v.emplace_back(a,i);}
        }
        tests.push_back(v);
    }
    return tests;
}
static vector<Terms> shifts() {
    vector<Terms> tests;
    // Try the two generators 0 and e0 before enlarging the pencil.
    for(int j=0;j<4;j++) {
        tests.push_back({{1,1<<j}});
        for(int c:{1,2}) tests.push_back({{1,0},{c,1<<j}});
        for(int i=0;i<j;i++) for(int c:{1,2}) {
            tests.push_back({{1,1<<i},{c,1<<j}});
            for(int d:{1,2}) tests.push_back({{1,0},{c,1<<i},{d,1<<j}});
        }
    }
    for(int i=1;i<16;i++) if(wt(i)==2) tests.push_back({{1,i}});
    return tests;
}
static string run_case(Job t,int k) {
    int n=t.n,mod=0;
    V q=family(t,mod),a=q,cols=columns(n,k);
    int m=cols.size(),size=q.size();
    assert(m<=5000 && !q[0]);
    anf(a);
    int d=0;
    for(int i=0;i<size;i++) if(a[i]) d=max(d,wt(i));
    assert(d==t.d);
    double ar=t.family=="cyclic" && d==3?exact_cyclic(t,q):polar(q,n,d);
    auto measure=[&](const Terms &v,bool shift) {
        V w(size);
        for(auto [c,i]:v) for(int x=1;x<size;x++) if(!q[x])
            w[x]+=c*(1-2*(shift?q[x^i]:__builtin_parity(x&i)));
        return gram(cols,w);
    };
    int base=measure({{1,0}},false);
    ostringstream s;
    s<<t.family<<'\t'<<n<<'\t'<<d<<'\t'<<k<<'\t'<<t.seed<<'\t'<<m<<'\t'<<ar<<'\t'<<base;
    for(bool shift:{false,true}) {
        int r=base,tries=0;
        Terms hit={{1,0}};
        if(r!=m) {
            hit.clear();
            for(const auto &v:shift?shifts():quadratics()) {
                tries++;
                r=measure(v,shift);
                if(r==m) {hit=v;break;}
            }
        }
        s<<'\t'<<show(hit)<<'\t'<<r<<'\t'<<tries;
        if(shift) {
            Terms tiny=hit;
            if(hit.size()==3) {
                tiny.clear();
                for(int j=1;j<=6 && tiny.empty();j++) {
                    int u=1|(1<<j);
                    for(const Terms &v:vector<Terms>{{{1,1},{1,1<<j}},{{1,1},{2,1<<j}},
                                                   {{1,u}},{{1,0},{1,u}},{{1,0},{2,u}},
                                                   {{1,1},{1,u}},{{1,1},{2,u}}}) {
                        if(measure(v,true)==m) {tiny=v;break;}
                    }
                }
            }
            s<<'\t'<<show(tiny);
        }
    }
    s<<'\n';
    return s.str();
}
static void tail() {
    V h(1<<18),w(h.size());
    for(int x=0;x<int(h.size());x++) {
        int y=x>>9,p=mul(y,mul(y,y,0x211,512),0x211,512);
        h[x]=1-2*__builtin_parity(x&p);
    }
    // The tail-top blocks vanish unless there is a zero active shift.
    for(int j=0;j<18;j++) for(int c:{1,2}) {
        for(int x=0;x<int(h.size());x++) w[x]=1+c*h[x]*h[x^(1<<j)];
        int r=puncture(w,w[0]);
        cerr<<"tail base + "<<c<<" shift bit "<<j<<" rank "<<r<<"\n";
        if(r==2626) return;
    }
    for(int i=0;i<4;i++) for(int j=i+1;j<6;j++) for(int c:{1,2}) for(int e:{1,2}) {
        for(int x=0;x<int(h.size());x++)
            w[x]=1+h[x]*(c*h[x^(1<<i)]+e*h[x^(1<<j)]);
        int r=puncture(w,w[0]);
        if(r==2626) {
            cerr<<"tail hit 1@0,"<<c<<"@"<<(1<<i)<<","<<e<<"@"<<(1<<j)<<" rank "<<r<<"\n";
            return;
        }
    }
    cerr<<"tail sparse probe exhausted\n";
}
// The shift in the first x block by mask 6 selects a ten-site
// multiplier. Each compressed matrix has at most 386 columns.
static void quartic_certificate() {
    V w(1024),seen(1024);
    int x=1;
    for(int j=0;j<1023;j++) {
        assert(x && !seen[x]);
        seen[x]=1;
        x=mul(x,2,1033,1024);
    }
    assert(x==1);
    for(int y=0;y<1024;y++) {
        int p=1;
        for(int i=0;i<7;i++) p=mul(p,y,1033,1024);
        w[y]=2*__builtin_parity(6&p);
    }
    assert(w[0]==0);
    V ranks;
    for(int k=0;k<=4;k++) {
        V cols=columns(10,k);
        int r=gram(cols,w);
        assert(r==int(cols.size()));
        ranks.push_back(r);
    }
    cerr<<"quartic base - shift mask 6, block ranks "<<csv(ranks)<<"\n";
}
int main() {
    vector<pair<Job,int>> jobs;
    for(int s:{1503,1604,1700,1701,1901})
        jobs.push_back({{s/100,3,"cyclic",s},s==1901?3:4});
    for(int n:{15,16}) for(int d:{3,4}) {
        for(int j=0;j<5;j++)
            jobs.push_back({{n,d,"cyclic",1000*n+100*d+j},d});
        jobs.push_back({{n,d,"trace",0},d});
    }
    for(int j=0;j<4;j++) jobs.push_back({{13,4,"cyclic",13400+j},5});
    cout<<"family\tn\td\tk\tseed\tm\tpolar_bits\tbase\tW\tW_rank\tW_tries\tshifts\tshift_rank\tshift_tries\ttwo_or_fewer\n";
    vector<string> out(jobs.size());
    vector<thread> pool;
    atomic<int> next{0};
    for(int i=0;i<4;i++) pool.emplace_back([&] {
        for(int j=next++;j<int(jobs.size());j=next++)
            out[j]=run_case(jobs[j].first,jobs[j].second);
    });
    quartic_certificate();
    tail();
    for(auto &w:pool) w.join();
    for(auto &s:out) cout<<s;
}
