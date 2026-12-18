// Exact ternary elimination.  Expensive iff a degree-three separator
// exists on Z(Q) for M = 8, 9, 10.  No floating point rank tests.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <random>
#include <vector>
#include <set>
#include <sstream>
#include <unordered_map>
#include <unordered_set>
using namespace std;
using U=uint64_t;
int wt(int x){return __builtin_popcount(x);}
int parity(int x){return wt(x)&1;}
struct Row{
    U a[4]={},b[4]={};
    void eliminate(const Row& v,int w,bool flip){
        for(int j=0;j<=w;++j){
            U x=a[j],y=b[j],r=flip?v.b[j]:v.a[j],s=flip?v.a[j]:v.b[j];
            U z=~(x|y),t=~(r|s);
            a[j]=(x&t)|(z&r)|(y&s);
            b[j]=(y&t)|(z&s)|(x&r);
        }
    }
};
struct Test{
    int m,k,w;
    vector<Row> rows,base;
    vector<int> order,seen;
    int stamp=0;
    Test(int m,int k):m(m),k(k),rows(1<<m){
        int idx=0;
        for(int d=0;d<=m;++d)for(int t=0;t<(1<<m);++t)if(wt(t)==d){
            if(t)order.push_back(t);
            if(d<=k){
                assert(idx<256);
                for(int x=t;x<(1<<m);x=(x+1)|t)rows[x].a[idx/64]|=U(1)<<(idx%64);
                ++idx;
            }
        }
        w=(idx-1)/64;
        base.resize(idx);
        seen.resize(idx);
    }
    template<class Q> bool sep(Q q){
        ++stamp;
        for(int x:order)if(!q(x)){
            Row r=rows[x];
            for(int j=w;j>=0;){
                U v=r.a[j]|r.b[j];
                if(!v){--j;continue;}
                int i=63-__builtin_clzll(v),p=64*j+i;
                if(!p)return false;
                bool neg=(r.b[j]>>i)&1;
                if(seen[p]!=stamp){
                    seen[p]=stamp;
                    if(!neg)swap(r.a,r.b);
                    base[p]=r;
                    break;
                }
                r.eliminate(base[p],j,neg);
            }
        }
        return true;
    }
};
// Binary ANFs, first the linear part, then the edges in colex order.
struct Eval {
    int m,bits;
    vector<U> mon;
    Eval(int m):m(m),bits(m*(m+1)/2),mon(1<<m){
        for(int x=0;x<(1<<m);x++){
            mon[x]=x;
            int t=m;
            for(int i=1;i<m;i++)for(int j=0;j<i;j++,t++)
                if((x>>i&1)&&(x>>j&1))mon[x]|=U(1)<<t;
        }
    }
    int value(U q,int x) const {return __builtin_parityll(mon[x]&q);}
};
mt19937_64 rng(0xC0B1C);
void stress(int m,int trials,bool coord){
    int n=m-2;
    Eval e(n);
    Test full(m,3),shorter(m-1,2);
    int hits[4]={},first=0,evals=0;
    vector<int> z(1<<m);
    vector<U> start;
    for(int r=0;r<64;++r){
        U A=rng()&((U(1)<<e.bits)-1);
        start.push_back(A);
    }
    for(int it=0;it<trials;++it){
        int a=1,b=2;
        iota(z.begin(),z.end(),0);
        if(!coord){
            // Apply invertible shears to both directions and the input
            // coordinates. The substitution is done before measuring degree.
            for(int j=0;j<m+3;++j){
                int i=rng()%m,h=(i+1+rng()%(m-1))%m;
                for(auto &v:z)v^=((v>>i)&1)<<h;
            }
            a=find(z.begin(),z.end(),1)-z.begin();
            b=find(z.begin(),z.end(),2)-z.begin();
            if(wt(a)==1&&wt(b)==1){--it;continue;}
        }
        int ell=rng()%(1<<(n+1));
        U A=start[rng()%start.size()],B=rng()&((U(1)<<e.bits)-1);
        if(it%3==0) A=rng()&((U(1)<<e.bits)-1);
        else A^=U(1)<<(rng()%e.bits);
        auto val=[&](int i,int x){
            int y=z[x],u=y>>2,l=parity(ell&u),h=l^(ell>>n);
            int v=e.value(A,u)^((y>>1&1)&h),w=e.value(B,u)^((y&1)&h);
            return i==0?v:i==1?w:(v^w^l);
        };
        int c=0;
        for(int i=0;i<3;++i){
            ++evals;
            bool ok=coord&&i<2 ? shorter.sep([&](int x){
                return val(i,i==0?2*x:((x&1)|((x>>1)<<2)));}):
                full.sep([&](int x){return val(i,x);});
            if(!ok)break;
            ++c;
            if(!i && start.size()<2000)start.push_back(A);
        }
        if(c>0)++first;
        ++hits[c];
        if(c==3){
            cout<<"HIT "<<m<<" "<<a<<" "<<b<<" "<<A<<" "<<B<<" "<<ell;
            for(int i=0;i<m;i++)cout<<" "<<z[1<<i];
            cout<<endl;
        }
    }
    cout<<(coord?"coordinate":"shear")<<" "<<m<<" "<<trials<<" "<<evals<<" "<<first<<" "<<hits[2]+hits[3]<<" "<<hits[3]<<endl;
}
// Canonical unlabelled simple graphs by equitably refining a vertex partition.
// Individualize a member of the first nonsingleton cell; recurse on all
// choices except interchangeable twins. The encoding itself is a labelled graph.
struct Graph{
    int n,adj[11]={};
    Graph(int n,U code):n(n){
        for(int i=0,t=0;i<n;i++)for(int j=0;j<i;++j,++t)
            if(code>>t&1){adj[i]|=1<<j;adj[j]|=1<<i;}
    }
    U canonical(vector<int> p){
        for(;;){
            bool split=false;
            for(int cell:p){
                vector<int> u;
                for(int group:p){
                    int c[12]={};
                    for(int v=group;v;v&=v-1){
                        int i=__builtin_ctz(v);
                        c[wt(adj[i]&cell)]|=1<<i;
                    }
                    for(int x:c)if(x)u.push_back(x);
                }
                if(u.size()>p.size()){p=u;split=true;break;}
            }
            if(!split)break;
        }
        if(int(p.size())==n){
            U code=0;
            for(int i=0,t=0;i<n;i++)for(int j=0;j<i;++j,++t)
                if(adj[__builtin_ctz(p[i])]&p[j])code|=U(1)<<t;
            return code;
        }
        int j=0;
        while(wt(p[j])==1)j++;
        U best=~U(0);
        for(int v=p[j];v;v&=v-1){
            int i=__builtin_ctz(v);
            bool twin=false;
            for(int s=p[j]&((1<<i)-1);s;s&=s-1){
                int h=__builtin_ctz(s);
                if(!((adj[i]^adj[h])&~((1<<i)|(1<<h))))twin=true;
            }
            if(twin)continue;
            auto q=p;
            q[j]^=1<<i;
            q.insert(q.begin()+j,1<<i);
            best=min(best,canonical(q));
        }
        return best;
    }
};
set<U> graphs(int m){
    set<U> g{0};
    for(int i=2;i<=m;i++){
        set<U> h;
        for(auto x:g)for(int s=0;s<(1<<(i-1));s++){
            Graph a(i,x|(U(s)<<((i-1)*(i-2)/2)));
            h.insert(a.canonical({(1<<i)-1}));
        }
        g.swap(h);
        cerr<<"graphs "<<i<<" "<<g.size()<<endl;
    }
    return g;
}
void catalog(int m,int k,bool all=false){
    auto g=graphs(m);
    Eval e(m);
    Test t(m,k);
    int total=0,success=0,marked=0;
    for(U r:g){
        Graph graph(m,r);
        vector<int> rad;
        for(int v=1;v<(1<<m);++v){
            int y=0;
            for(int i=v;i;i&=i-1)y^=graph.adj[__builtin_ctz(i)];
            if(!y)rad.push_back(v);
        }
        if(!all&&rad.empty()&&k==3)continue;
        for(int x=0;x<(1<<m);x++){
            U q=(r<<m)|x;
            if(!all&&k==3&&none_of(rad.begin(),rad.end(),[&](int a){return !e.value(q,a);}))continue;
            ++total;
            if(!t.sep([&](int y){return e.value(q,y);}))continue;
            ++success;
            cout<<q;
            for(int v:rad)if(!e.value(q,v)){cout<<" "<<v;++marked;}
            cout<<"\n";
        }
    }
    cerr<<"catalog "<<m<<" "<<k<<" "<<total<<" "<<success<<" "<<marked<<endl;
}
// Every zero-coordinate restriction inherits any origin separator.
// Extend one representative of each surviving shorter polynomial. Group
// by the linear-term color before canonically labelling the edge graph.
void extend_catalog(int m,int k){
    Eval e(m);
    Test t(m,k);
    unordered_set<U> seen;
    long long count=0,hits=0,stationary=0;
    string line;
    while(getline(cin,line)){
        U head=stoull(line);
        for(int tail=0;tail<(1<<m);++tail){
            int mask=(1<<(m-1))-1;
            int linear=(head&mask)|(tail&(1<<(m-1)));
            U edges=(head>>(m-1))|(U(tail&mask)<<((m-1)*(m-2)/2));
            ++count;
            Graph g(m,edges);
            vector<int> p;
            if(linear!=(1<<m)-1)p.push_back(((1<<m)-1)^linear);
            if(linear)p.push_back(linear);
            U norm=(g.canonical(p)<<m)|(((U(1)<<wt(linear))-1)<<(m-wt(linear)));
            if(!seen.insert(norm).second)continue;
            if(!t.sep([&](int i){return e.value(norm,i);}))continue;
            ++hits;
            cout<<norm;
            Graph h(m,norm>>m);
            for(int x=1;x<(1<<m);++x)if(!e.value(norm,x)){
                int b=0;
                for(int i=x;i;i&=i-1)b^=h.adj[__builtin_ctz(i)];
                if(!b){cout<<" "<<x;++stationary;}
            }
            cout<<'\n';
        }
    }
    cerr<<"extend "<<m<<" "<<k<<" "<<count<<" "<<seen.size()<<" "<<hits<<" "<<stationary<<endl;
}

// For Q = D_a and R = D_b the common contraction is B_Q(b,.) = B_R(a,.).
// All constraints below are necessary regardless of the choice of basis.
void join_catalog(int m){
    vector<pair<U,vector<int>>> reps;
    string s;
    while(getline(cin,s)){
        istringstream in(s);
        U q;in>>q;
        vector<int> v;
        int z;
        while(in>>z)v.push_back(z);
        if(!v.empty())reps.push_back({q,v});
    }
    vector<int> p(m);
    iota(p.begin(),p.end(),0);
    unordered_map<U,vector<int>> all;
    Eval e(m);
    do{
        vector<int> pi(1<<m);
        for(int x=1;x<(1<<m);x++)pi[x]=pi[x&(x-1)]|(1<<p[__builtin_ctz(x)]);
        U lut[64]={};
        for(int x=1;x<(1<<m);x++)if(wt(x)<=2)
            lut[63-__builtin_clzll(e.mon[x])]=U(1)<<(63-__builtin_clzll(e.mon[pi[x]]));
        for(const auto& r:reps){
            U b=0;
            for(U x=r.first;x;x&=x-1)b|=lut[__builtin_ctzll(x)];
            auto& v=all[b];
            if(!v.empty())continue;
            for(int a:r.second)v.push_back(pi[a]);
        }
    }while(next_permutation(p.begin(),p.end()));
    cerr<<"labeled "<<all.size()<<endl;
    auto polar=[](const Graph& g,int x){
        int y=0;
        for(;x;x&=x-1)y^=g.adj[__builtin_ctz(x)];
        return y;
    };
    long long count=0,pairs=0,lines=0,planes=0,checks=0;
    int maxPartners=0,numMarked=0,coords=0;
    long long coordPairs=0;
    using Hit=pair<U,int>;
    for(const auto& r:reps){
        U q=r.first;
        Graph g(m,q>>m);
        int L[2048],v[2048];
        for(int i=0;i<(1<<m);++i){L[i]=polar(g,i);v[i]=e.value(q,i);}
        map<int,vector<Hit>> hits;
        for(const auto& h:all){
            U y=h.first;
            Graph f(m,y>>m);
            for(int a:r.second){
                int l=polar(f,a),w=e.value(y,a);
                for(int b:h.second){
                    ++count;
                    if(a==b||l!=L[b]||v[b]!=w)continue;
                    ++pairs;
                    if(wt(a)==1&&wt(b)==1)++coordPairs;
                    U z=q^y^l;
                    if(!all.count(z))continue;
                    ++lines;
                    if(wt(a)==1&&wt(b)==1)++coords;
                    hits[a].emplace_back(y,b);
                }
            }
        }
        for(auto& [a,partners]:hits){
            ++numMarked;
            set<int> dirs;
            for(auto [y,b]:partners)dirs.insert(b);
            maxPartners=max(maxPartners,int(dirs.size()));
            sort(partners.begin(),partners.end());
            for(auto [y,b]:partners)for(auto [z,c]:partners){
                if(c==b||c==(a^b))continue;
                ++checks;
                int h=polar(Graph(m,y>>m),c);
                if(h!=polar(Graph(m,z>>m),b)||e.value(y,c)!=e.value(z,b))continue;
                if(!all.count(y^z^h)||!all.count(q^y^z^h^L[b]^L[c]))continue;
                if(planes++<3)cout<<"plane "<<q<<" "<<y<<" "<<z<<" "<<a<<" "<<b<<" "<<c<<endl;
            }
        }
    }
    cout<<"coordinates "<<coordPairs<<" "<<coords<<endl;
    cout<<"fano "<<numMarked<<" "<<maxPartners<<" "<<checks<<" "<<planes<<endl;
    cout<<"join "<<m<<" "<<all.size()<<" "<<count<<" "<<pairs<<" "<<lines<<endl;
}
int main(int argc,char**argv){
    // Bounds on the sizes of the fixed row and ANF representations.
    if(argc>=3 && (atoi(argv[2])>11 || atoi(argv[2])<0))return 1;
    if(argc==4&&string(argv[1])=="extend"){extend_catalog(atoi(argv[2]),atoi(argv[3]));return 0;}
    if(argc==4&&string(argv[1])=="all"&&atoi(argv[2])<=8){catalog(atoi(argv[2]),atoi(argv[3]),true);return 0;}
    if(argc==3&&string(argv[1])=="join"&&atoi(argv[2])<=9){join_catalog(atoi(argv[2]));return 0;}
    if(argc==3 && atoi(argv[1])>=1 && atoi(argv[1])<=8){catalog(atoi(argv[1]),atoi(argv[2]));return 0;}
    int t=argc>1?atoi(argv[1]):20000;
    for(int m=8;m<=10;m++)for(bool c:{true,false})stress(m,t,c);
}
