// From the repo root, compile and run both searches and check their LRAT traces.
// mkdir -p .lake/work/orbit28
// c++ -std=c++17 -O3 -pthread experiments/orbit28.cpp -o .lake/work/orbit28/run
// .lake/work/orbit28/run "$(lean --print-prefix)/bin/cadical" .lake/work/orbit28
// python3 -B experiments/check_orbit28.py .lake/work/orbit28
// The checked-in subset proofs alone need just python3 -B experiments/check_orbit28.py
// For the wider actions see odd28.py. Pass "-" instead of the solver to regenerate CNFs.
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <map>
#include <stdexcept>
#include <random>
#include <limits>
#include <set>
#include <sstream>
#include <string>
#include <thread>
#include <tuple>
#include <unordered_map>
#include <vector>
#include <sys/wait.h>

using namespace std;
using Mask = uint32_t;
using Bits = __uint128_t;
static int pop(Bits z){ return __builtin_popcountll(z)+__builtin_popcountll(z>>64); }
static int pivot(Bits z){ return uint64_t(z)?__builtin_ctzll(z):64+__builtin_ctzll(z>>64); }
static string hexvec(Bits z) {
    string s;
    do {s="0123456789abcdef"[z&15]+s;z>>=4;} while(z);
    return "0x"+s;
}
using Perm = array<int,28>;
using Clock = chrono::steady_clock;
constexpr Mask full = (1u<<28)-1;
static int wt(Mask m) { return __builtin_popcount(m); }
static int bit(Mask m) { return __builtin_ctz(m); }
static Mask image(const Perm &p, Mask m) {
    Mask t=0;
    for (; m; m&=m-1) t |= 1u<<p[bit(m)];
    return t;
}
static int mul64(int a, int b) {
    int t=0;
    while (b) {
        if (b&1) t^=a;
        b>>=1;
        a<<=1;
        if (a&64) a^=0x43; // x^6+x+1
    }
    return t;
}
static int frob(int a) {
    for (int k=0;k<3;k++) a=mul64(a,a);
    return a;
}

// PGL(2,8)=PSL(2,8) on conjugate pairs over GF(8) in GF(64).
// PGL(2,7) on two-element subsets of its projective line.
static vector<Perm> group(bool psl) {
    int sz=psl ? 64 : 7, inf=sz;
    auto add=[=](int a,int b){return psl ? a^b : (a+b)%7;};
    auto mul=[=](int a,int b){return psl ? mul64(a,b) : a*b%7;};
    vector<int> base, inv(sz);
    vector<pair<int,int>> points;
    for (int a=0;a<sz;a++) {
        for (int b=0;b<sz;b++) if (mul(a,b)==1) inv[a]=b;
        assert(!a || inv[a]);
        if (!psl || a==frob(a)) base.push_back(a);
        if (psl && a<frob(a)) points.emplace_back(a,frob(a));
        if (!psl) for(int b=a+1;b<=inf;b++) points.emplace_back(a,b);
    }
    assert(points.size()==28 && base.size()==(psl?8:7));
    set<Perm> all;
    for(int a:base) for(int b:base) for(int c:base) for(int d:base) {
        if(mul(a,d)==mul(b,c) || (a?a:b)!=1) continue;
        auto mobius=[&](int x) {
            int num=x==inf ? a : add(mul(a,x),b);
            int den=x==inf ? c : add(mul(c,x),d);
            return den ? mul(num,inv[den]) : inf;
        };
        Perm p{};
        int i=0;
        for(auto xy:points) {
            int u=mobius(xy.first), v=mobius(xy.second);
            if(u>v) swap(u,v);
            p[i]=int(find(points.begin(),points.end(),make_pair(u,v))-points.begin());
            assert(p[i]<28);
            ++i;
        }
        assert(image(p,full)==full);
        all.insert(p);
    }
    assert(all.size()==(psl?504:336));
    return {all.begin(),all.end()};
}

template<class F> static void monomials(Mask m, F visit) {
    for(Mask a=m;a;a&=a-1) {
        Mask u=a&-a;
        visit(u);
        for(Mask b=a^u;b;b&=b-1) {
            Mask v=b&-b;
            visit(u|v);
            for(Mask c=b^v;c;c&=c-1) visit(u|v|(c&-c));
        }
    }
}

struct Profile {
    Bits q=0, pos=0, neg=0;
    bool operator<(const Profile &v) const {
        return tie(q,pos,neg)<tie(v.q,v.pos,v.neg);
    }
};

struct Search {
    string label;
    vector<Perm> G;
    unordered_map<Mask,int> id;
    vector<Mask> reps;
    int n=0;
    map<Profile,Mask> rows;
    vector<pair<Bits,int>> implied;
    vector<Mask> front;
    bool rigid=false;
    int odd=0;
    short idx[28][29][29]{};
    Search(string name,const string &out) : label(name) {
        if(name=="psl" || name=="pgl") G=group(name=="psl");
        else {
            ifstream input(out+"/"+name+".perm");
            for(Perm p;input>>p[0];) {
                for(int i=1;i<28;i++) if(!(input>>p[i])) throw runtime_error("truncated action");
                for(int i:p) assert(0<=i && i<28);
                assert(image(p,full)==full);
                G.push_back(p);
            }
            if(G.empty()) throw runtime_error("missing permutations for "+name);
        }
        vector<Mask> mons;
        monomials(full,[&](Mask t){mons.push_back(t);});
        sort(mons.begin(),mons.end(),[](Mask a,Mask b){
            return make_pair(wt(a),a)<make_pair(wt(b),b);
        });
        array<int,4> counts{1};
        for(Mask m:mons) if (!id.count(m)) {
            reps.push_back(m);
            int before=int(id.size());
            for(auto &p:G) id[image(p,m)]=n;
            odd+=(int(id.size())-before)%2;
            counts[wt(m)]++;
            n++;
        }
        cout<<label<<" order="<<G.size()<<" orbits=";
        for(int c:counts) cout<<c<<" ";
        cout<<"n="<<n<<" odd="<<odd<<endl;
        assert(id.size()==3682);
        for(auto [key,j]:id) {
            Mask m=key;
            int a=bit(m);m&=m-1;
            int b=m?bit(m):28;m&=m-1;
            int c=m?bit(m):28;
            idx[a][b][c]=j;
        }
    }
    Mask canonical(Mask m) const {
        Mask r=m;
        for(auto &p:G) r=min(r,image(p,m));
        return r;
    }
    Profile profile(Mask m) const {
        assert(n<=100);
        int a[100]{};
        for(Mask r=m;r;r&=r-1) {
            int i=bit(r);
            a[idx[i][28][28]]++;
            for(Mask t=r&(r-1);t;t&=t-1) {
                int j=bit(t);
                a[idx[i][j][28]]++;
                for(Mask v=t&(t-1);v;v&=v-1) a[idx[i][j][bit(v)]]++;
            }
        }
        Profile p;
        for(int i=0;i<n;i++) {
            p.q |= Bits(a[i]&1)<<i;
            if(a[i]%3==1) p.pos |= Bits(1)<<i;
            if(a[i]%3==2) p.neg |= Bits(1)<<i;
        }
        if(p.neg<p.pos) swap(p.pos,p.neg); // scale the F form by -1
        return p;
    }
    bool add(Mask m) {
        assert(m && m<=full);
        return rows.emplace(profile(m),m).second;
    }
    void seed() {
        mt19937 rng(0x28c3);
        for(int k=1;k<=28;k++) {
            set<Mask> pool;
            if(k<=4 || k>=24) {
                if(k==28) pool.insert(full);
                else {
                    int w=min(k,28-k);
                    for(Mask t=(1u<<w)-1;t<=full;) {
                        pool.insert(canonical(k<=4?t:full^t));
                        Mask v=t&-t,r=t+v;
                        t=r|(((t^r)>>2)/v);
                    }
                }
            } else {
                for(int j=0;j<128;j++) {
                    Mask m=0;
                    while(wt(m)<k) m|=1u<<(rng()%28);
                    pool.insert(canonical(m));
                }
            }
            for(Mask m:pool) add(m);
            cout<<" "<<k<<"="<<pool.size();
        }
        cout<<endl;
        stats();
    }
    void stats() const {
        int a=0,b=0,c=0;
        set<Bits> uq;
        set<pair<Bits,Bits>> uf;
        for(auto &[p,m]:rows) {
            a+=!p.q;
            b+=!(p.pos|p.neg);
            c+=!(p.pos|p.neg|p.q);
            uq.insert(p.q); uf.emplace(p.pos,p.neg);
        }
        cout<<label<<" constraints="<<rows.size()<<" distinct-q="<<uq.size()
            <<" distinct-F="<<uf.size()<<" q-zero="<<a<<" F-zero="<<b<<" both-zero="<<c<<endl;
    }
};

// A targeted middle-weight seed. Visit orbits once, select rows on which
// one of the two evaluation forms is identically zero.
template<class F> void orbit_profiles(const Search &s,F pick) {
    using Table = array<array<Mask,128>,4>;
    vector<Table> tables;
    for(auto &p:s.G) {
        Table t;
        for(int k=0;k<4;k++) for(int j=0;j<128;j++) t[k][j]=image(p,j<<(k*7));
        tables.push_back(t);
    }
    vector<uint64_t> seen(1u<<22);
    int count=0;
    for(Mask m=1;m<=full;m++) {
        if(seen[m>>6]>>(m&63)&1) continue;
        int a=m&127,b=(m>>7)&127,c=(m>>14)&127,d=m>>21;
        for(auto &p:tables) {
            Mask r=p[0][a]|p[1][b]|p[2][c]|p[3][d];
            seen[r>>6]|=uint64_t(1)<<(r&63);
        }
        auto v=s.profile(m);
        count++;
        pick(m,v);
    }
    cout<<s.label<<" nonempty subset orbits="<<count<<endl;
}

// A ternary form is packed as disjoint masks of coefficients +1 and -1.
struct T {
    Bits p=0,n=0;
    bool operator<(T b) const {return tie(n,p)<tie(b.n,b.p);}
    bool operator==(T b) const {return p==b.p && n==b.n;}
    explicit operator bool() const {return p|n;}
};
static T pack(Bits p,Bits n) {return {p,n};}
static T flip(T x) {return {x.n,x.p};}
static T canon(T x) {return min(x,flip(x));}
static Bits support(T x) {return x.p|x.n;}
static T plus3(T x,T y) {
    Bits a=~support(x),b=~support(y);
    return {(x.p&b)|(y.p&a)|(x.n&y.n),(x.n&b)|(y.n&a)|(x.p&y.p)};
}
static T vec3(Profile v) {return pack(v.pos,v.neg);}
static T unit(int i) {return {Bits(1)<<i,0};}
static T project(T v,T z,int i) {
    if(!(support(v)>>i&1)) return v;
    return plus3(v,((v.p^z.p)>>i&1) ? z : flip(z));
}
using Forms = vector<pair<T,Mask>>;

// Select an UNSAT core for the SAT variable ordering only. Three nonzero
// values u,v,u+v in F3 imply u=v, so quotient the forms by u-v.
// No inferred equation or contradiction is injected into the CNF.
static vector<Mask> triangles(Forms f) {
    set<Mask> used;
    while(!f.empty()) {
        map<T,Mask> lookup;
        for(auto &[v,m]:f) {
            if(!v) {
                used.insert(m);
                return {used.begin(),used.end()};
            }
            v=canon(v);
            lookup.emplace(v,m);
        }
        T z{};
        for(int i=0;i<int(f.size()) && !z;i++) {
            auto [a,m]=f[i];
            for(int j=0;j<i && !z;j++) {
                auto [b,n]=f[j];
                if(a==b) continue;
                for(T u:{b,flip(b)}) {
                    auto pos=lookup.find(canon(plus3(a,u)));
                    if(pos==lookup.end()) continue;
                    used.insert({m,n,pos->second});
                    z=plus3(a,flip(u));
                    break;
                }
            }
        }
        if(!z) return {};
        int i=pivot(support(z));
        for(auto &r:f) r.first=project(r.first,z,i);
    }
    return {};
}

static vector<Mask> select_core(const Search &s) {
    Forms all;
    for(auto &[p,m]:s.rows) if(!p.q) all.emplace_back(vec3(p),m);
    sort(all.begin(),all.end(),[](auto a,auto b){
        return make_pair(pop(support(a.first)),a.second)<make_pair(pop(support(b.first)),b.second);
    });
    auto core=triangles(all);
    for(int i=int(core.size())-1;i>=0;i--) {
        if(i>=int(core.size())) continue;
        Forms remaining;
        for(auto &e:all)
            if(e.second!=core[i] && binary_search(core.begin(),core.end(),e.second))
                remaining.push_back(e);
        auto t=triangles(remaining);
        if(!t.empty()) core=t;
    }
    return core;
}

// Invertible F3 change of coordinates. The first independent forms from
// the core become SAT variables, followed by a completion with unit rows.
struct Basis {
    T row[100]{}, expr[100]{};
    int dim=0;
    pair<T,T> reduce(T v) const {
        T w{};
        for(int i=0;i<100;i++) if(row[i] && (support(v)>>i&1)) {
            w=plus3(w,(v.p>>i&1)?expr[i]:flip(expr[i]));
            v=project(v,row[i],i);
        }
        return {v,w};
    }
    void insert(T v) {
        auto [z,w]=reduce(v);
        if(!z) return;
        T a=plus3(unit(dim++),flip(w));
        int j=pivot(support(z));
        if(!(z.p>>j&1)) {z=flip(z);a=flip(a);}
        row[j]=z;
        expr[j]=a;
    }
    T encode(T v) const {
        auto [z,w]=reduce(v);
        assert(!z);
        return w;
    }
};

// An invertible binary reparameterization. Start the basis with the q
// evaluations whose corresponding F form is zero, so SAT sees them as
// unit constraints. No inference or additional clause is required.
struct BinaryBasis {
    Bits row[100]{}, expr[100]{};
    int dim=0;
    pair<Bits,Bits> reduce(Bits x) const {
        Bits y=0;
        while(x) {
            int i=pivot(x);
            if(!row[i]) break;
            x^=row[i];
            y^=expr[i];
        }
        return {x,y};
    }
    void insert(Bits x) {
        auto [r,y]=reduce(x);
        if(!r) return;
        row[pivot(r)]=r;
        expr[pivot(r)]=y^(Bits(1)<<dim++);
    }
    Bits encode(Bits x) const {
        auto [r,y]=reduce(x);
        assert(!r);
        return y;
    }
};

using Tr = array<int,3>;
struct Model {Bits q;T f;};
static int eval3(T v,T x) {
    return (pop(v.p&x.p)+pop(v.n&x.n)+102-pop(v.p&x.n)-pop(v.n&x.p))%3;
}
static bool hit(Profile p,Model x) {
    return !(pop(p.q&x.q)&1) && eval3(vec3(p),x.f)==0;
}
struct CNF {
    BinaryBasis qb;
    int vars=0, one=0, cutoff=0;
    vector<vector<int>> clauses;
    map<Bits,int> bin;
    map<T,Tr> tern;
    Tr digit() {
        int a=++vars,b=++vars,c=++vars;
        clauses.insert(clauses.end(),{{a,b,c},{-a,-b},{-b,-c},{-a,-c}});
        return {a,b,c};
    }
    explicit CNF(int n) {
        one=++vars;
        clauses.push_back({one});
        bin[0]=-one;
        tern[T{}]={one,-one,-one};
        for(int i=0;i<n;i++) bin[Bits(1)<<i]=++vars;
        for(int i=0;i<n;i++) tern[unit(i)]=digit();
    }
    int binary(Bits v) {
        auto it=bin.find(v);
        if(it!=bin.end()) return it->second;
        Bits t=v&-v;
        int a=binary(t),b=binary(t^v),c=++vars;
        clauses.insert(clauses.end(),{{a,b,-c},{a,-b,c},{-a,b,c},{-a,-b,-c}});
        bin[v]=c;
        return c;
    }
    Tr value(T v) {
        bool neg=flip(v)<v;
        T t=canon(v);
        auto it=tern.find(t);
        Tr out;
        if(it!=tern.end()) out=it->second;
        else {
            T lo{t.p&-t.p,0};
            Tr a=value(lo), b=value(T{t.p^lo.p,t.n});
            out=digit();
            for(int i=0;i<3;i++) for(int j=0;j<3;j++)
                clauses.push_back({-a[i],-b[j],out[(i+j)%3]});
            tern[t]=out;
        }
        if(neg) swap(out[1],out[2]);
        return out;
    }
    int rename(int lit) const {
        int i=abs(lit);
        return (lit<0?-1:1)*(i<=cutoff?vars-cutoff+i:i-cutoff);
    }
    // For an involution identify the ends of each transposition. With the
    // fixed coordinates y held constant, q(z,y)=b(y)+L(y).z, L affine in y.
    // Let A_T(y) be the unnormalized ternary character sum of 1-F(z,y)^2.
    // It vanishes above weight 6 and is constant in y at weight 6.
    // A_T(y)+(-1)^b(y) A_{T xor L(y)}(y) = 2 [y=0].
    // Hence t=13 requires all L_i(0)=1 (otherwise two distances >=7
    // are possible), then every weight-6 A_T is 2. For y!=0 any nonzero
    // L(y) sends some weight-6 set to weight >=7, so L(y)=0.
    // For t=14 we only use the case of one pair orbit, giving simultaneous
    // contradictions for either parity at T of weight 7.
    void reflection(const Search &s) {
        for(const auto &g:s.G) {
            vector<Mask> pairs,fixed;
            bool invol=true;
            for(int i=0;i<28;i++) {
                invol&=g[g[i]]==i;
                if(g[i]>i) pairs.push_back((1u<<i)|(1u<<g[i]));
                if(g[i]==i) fixed.push_back(1u<<i);
            }
            if(!invol || pairs.size()<13) continue;
            if(pairs.size()==14) {
                int j=s.id.at(pairs[0]);
                if(!all_of(pairs.begin(),pairs.end(),[&](Mask m){return s.id.at(m)==j;})) continue;
                int v=binary(Bits(1)<<j);
                clauses.push_back({v});
                clauses.push_back({-v});
                cout<<"single orbit of 14 exchanged pairs: both parity choices excluded"<<endl;
                return;
            }
            assert(fixed.size()==2);
            for(Mask p:pairs) for(int y=0;y<4;y++) {
                Bits L=Bits(1)<<s.id.at(p);
                for(int j=0;j<2;j++) if(y>>j&1) L^=Bits(1)<<s.id.at(p|fixed[j]);
                int v=binary(L);
                clauses.push_back({y==0?v:-v});
            }
            cout<<"13 exchanged pairs: 52 parity implications"<<endl;
            return;
        }
    }
    void write(const Search &s,const Basis &b,const vector<Mask> &core,const string &base) {
        // All original seed constraints, with the core first for the branching order.
        bool odd=s.G.size()%2==1;
        ofstream why;
        if(odd) {
            why.open(base+".rows");
            for(auto &[p,m]:s.rows) if(!(p.pos|p.neg)) qb.insert(p.q);
            cout<<"forced binary rank="<<qb.dim<<endl;
            for(auto [r,v]:s.implied) qb.insert(r);
            if(s.label=="o1323grid")
                for(auto m:s.front) qb.insert(s.profile(m).q);
            for(auto [r,v]:s.implied) {
                int lit=binary(qb.encode(r));
                clauses.push_back({v?lit:-lit});
            }
            if(!s.implied.empty()) cout<<"after projection rank="<<qb.dim<<endl;
        }
        if(s.rigid) {
            // F=0 rows force q=e1+e2+e3 off the fixed coordinate.
            Bits expected=0;
            for(int j=0;j<s.n;j++) if(!(s.reps[j]&(1u<<27))) {
                expected|=Bits(1)<<j;
                assert(qb.reduce(Bits(1)<<j).first==0);
            }
            for(auto &[p,m]:s.rows) if(!vec3(p)) assert(pop(p.q&expected)%2==1);
            // See parallel_lines28.py. Interpolation on the 0 mod 4
            // layers forces F|_{s=0} proportional to e3-e2.
            // Only apply this to F on 27 sites. Leave the extension free.
            int e3=-1;
            for(int j=0;j<s.n;j++) if(!(s.reps[j]&(1u<<27)) && wt(s.reps[j])==3)
                e3=j;
            assert(e3>=0);
            for(int j=0;j<s.n;j++) if(!(s.reps[j]&(1u<<27)) && j!=e3) {
                T eq=unit(j);
                if(wt(s.reps[j])==2) eq=plus3(eq,unit(e3));
                if(wt(s.reps[j])==3) eq=plus3(eq,flip(unit(e3)));
                clauses.push_back({value(b.encode(eq))[0]});
            }
            cout<<"interpolated F on the 27-point orbit"<<endl;
        }
        for(int j=0;j<s.n;j++) qb.insert(Bits(1)<<j);
        assert(qb.dim==s.n);
        set<Profile> done;
        auto emit=[&](Profile p) {
            if(!done.insert(p).second) return;
            int x=binary(qb.encode(p.q));
            int y=value(b.encode(vec3(p)))[0];
            clauses.push_back({x,-y});
            if(odd) why<<clauses.size()<<" "<<s.rows.at(p)<<"\n";
        };
        for(Mask m:core) emit(s.profile(m));
        for(Mask m:s.front) emit(s.profile(m));
        cutoff=vars;
        for(auto &[p,m]:s.rows) emit(p);
        assert(done.size()==s.rows.size());
        // If all previous original F coefficients vanish, this one cannot be 2.
        vector<int> earlier;
        for(int j=0;j<s.n;j++) {
            auto a=value(b.encode(unit(j)));
            earlier.push_back(-a[2]);
            clauses.push_back(earlier);
            earlier.back()=-a[0];
        }
        // These three runs used the extra character equations. Keep the
        // other searches purely on the subset constraints, even when a
        // reflection would suffice independently.
        if(s.label=="d27" || s.label=="d7c4" || s.label=="d7odd") reflection(s);
        ofstream out(base+".cnf");
        out<<"p cnf "<<vars<<" "<<clauses.size()<<"\n";
        for(const auto &c:clauses) {
            for(int l:c) out<<rename(l)<<" ";
            out<<"0\n";
        }
        assert(out.good());
        cout<<"cnf vars="<<vars<<" clauses="<<clauses.size()<<endl;
    }
    Model decode(const Search &s,const Basis &b,const string &base) {
        ifstream f(base+".sat");
        string line;vector<bool> val(vars+1);
        while(getline(f,line)) if(line.size() && line[0]=='v') {
            istringstream in(line.substr(1));
            int l;while(in>>l) if(l>0) val[l]=true;
        }
        Model x{};
        T y{};
        Bits binaryValues=0;
        for(int j=0;j<s.n;j++) {
            if(val[rename(bin.at(Bits(1)<<j))]) binaryValues|=Bits(1)<<j;
            Tr a=tern.at(unit(j));
            if(val[rename(a[1])]) y.p|=Bits(1)<<j;
            if(val[rename(a[2])]) y.n|=Bits(1)<<j;
        }
        for(int j=0;j<s.n;j++) {
            if(pop(qb.encode(Bits(1)<<j)&binaryValues)&1) x.q|=Bits(1)<<j;
            int w=eval3(b.encode(unit(j)),y);
            if(w) (w==1?x.f.p:x.f.n)|=Bits(1)<<j;
        }
        for(auto &[p,m]:s.rows) assert(!hit(p,x));
        return x;
    }
};

static void check_core(const Search &s,const Basis &b,const vector<Mask> &core) {
    if(core.empty()) return;
    vector<T> vs;
    for(auto m:core) {
        auto p=s.profile(m);
        assert(!p.q);
        vs.push_back(b.encode(vec3(p)));
    }
    // All basis vectors are among the required nonzero forms.
    if(b.dim>24) return;
    Mask all=(1u<<b.dim)-1;
    int alive=0;
    for(Mask u=0;u<=all;u++) {
        T y=pack(u,all^u);
        if(all_of(vs.begin(),vs.end(),[&](T v){return eval3(v,y)!=0;})) alive++;
    }
    cout<<"core rows="<<core.size()<<" rank="<<b.dim<<" sign assignments="<<all+1
        <<" surviving="<<alive<<endl;
    assert(!alive);
}

static vector<Mask> verify(const Search &,Model);
static bool run(const string &name,const string &solver,const string &out) {
    auto start=Clock::now();
    auto seconds=[&](){return chrono::duration<double>(Clock::now()-start).count();};
    Search s(name,out);
    int cap=(name=="psl" || name=="pgl")?900:300;
    if(s.n>((name=="d27" || s.G.size()%2==1)?100:80)) {
        cout<<name<<" OVER LIMIT"<<endl;
        return false;
    }
    string base=out+"/"+s.label;
    s.rigid=name=="o243a" || name=="o243b" || name=="o81shear" || name=="o81fast";
    s.seed();
    int force=0,zero3=0;
    Bits w2=0,w3=0;
    for(int i=0;i<s.n;i++) {
        if(wt(s.reps[i])==2) w2|=Bits(1)<<i;
        if(wt(s.reps[i])==3) w3|=Bits(1)<<i;
    }
    bool escape=true;
    orbit_profiles(s,[&](Mask m,Profile p){
        if(!p.q) {
            force++;
            if(eval3(vec3(p),{w3,w2})==0) escape=false;
        }
        zero3+=!(p.pos|p.neg);
        if(!p.q || !(p.pos|p.neg) || (name=="fano" &&
            (pop(p.q)<=2 || pop(p.pos|p.neg)<=2))) s.rows.emplace(p,m);
    });
    cout<<"forced subsets q="<<force<<" F="<<zero3<<" e3-e2 escapes="<<escape<<endl;
    s.stats();
    if(s.G.size()%2==1) {
        assert(s.odd==s.n && escape);
        for(const auto &g:s.G) {
            bool identity=true,invol=true;
            for(int i=0;i<28;i++) {
                identity&=(i==g[i]);
                invol&=(i==g[g[i]]);
            }
            assert(identity || !invol);
        }
        cout<<"odd group passed both prefilters"<<endl;
    }
    if(name=="o1323grid") {
        // Seven singleton sites, then seven columns of three pairs
        // with the same midpoint. Permuting half-differences cycles
        // the three sites of every column. Seed ordinary subset rows.
        Mask col[7]{};
        int t=7;
        for(int i=0;i<7;i++) for(int j=i+1;j<7;j++)
            col[4*(i+j)%7]|=1u<<t++;
        map<Profile,Mask> grid;
        for(Mask b=0;b<128;b++) {
            Mask high=0;
            for(int j=0;j<7;j++) if(b>>j&1) high|=col[j];
            for(Mask a=0;a<128;a++) if(high|a)
                grid.emplace(s.profile(high|a),high|a);
        }
        for(auto [p,m]:grid) {
            s.rows[p]=m;
            s.front.push_back(m);
        }
        cout<<"midpoint seed profiles="<<grid.size()<<endl;
    }
    if(name=="o81cyc") {
        // See cyclic28.py for the checked elimination deriving these
        // equations from the full and partial unions of triples.
        ifstream proj(base+".projection");
        int rank,count;
        if(!(proj>>rank>>count)) throw runtime_error("missing cyclic projection");
        for(int i=0;i<rank;i++) {
            uint64_t r; int v;
            if(!(proj>>r>>v)) throw runtime_error("truncated projection");
            s.implied.emplace_back(r,v);
        }
        for(int i=0;i<count;i++) {
            Mask m;
            if(!(proj>>m)) throw runtime_error("truncated subsets");
            s.add(m);
            s.front.push_back(m);
        }
        s.stats();
    }
    auto core=escape?vector<Mask>{}:select_core(s);
    Basis b;
    for(auto m:core) b.insert(vec3(s.profile(m)));
    check_core(s,b,core);
    ofstream cert(base+".core");
    for(auto m:core) cert<<m<<"\n";
    cert.close();
    if(name=="o1323grid")
        for(auto m:s.front) b.insert(vec3(s.profile(m)));
    if(name=="fano") {
        for(auto &[p,m]:s.rows) if(!p.q) b.insert(vec3(p));
        for(auto &[p,m]:s.rows) if(pop(p.q)<=1) b.insert(vec3(p));
    }
    for(int j=0;j<s.n;j++) b.insert(unit(j));
    assert(b.dim==s.n);
    for(int round=1;seconds()<cap;round++) {
        string name=base+"."+to_string(round);
        cout<<s.label<<" round="<<round<<" elapsed="<<seconds()<<endl;
        CNF cnf(s.n);
        cnf.write(s,b,core,name);
        if(solver=="-") return false;
        int remain=int(cap-seconds());
        if(remain<1) break;
        // For the interpolation cases check LRAT externally. Eager internal
        // checking of the many root-level consequences dominates parsing.
        string check=s.rigid?"":" --check";
        string cmd="\""+solver+"\" --plain"+check+" --lrat --no-binary -t "+to_string(remain)
            +" \""+name+".cnf\" \""+name+".lrat\" >\""+name+".sat\" 2>&1";
        int rc=system(cmd.c_str());
        if(rc<0 || !WIFEXITED(rc)) throw runtime_error("CaDiCaL did not exit normally");
        int code=WEXITSTATUS(rc);
        if(code==20) {
            cout<<s.label<<" UNSAT rounds="<<round<<" candidate scans="<<round-1
                <<" elapsed="<<seconds()<<"s"<<endl;
            return false;
        }
        if(code==0) break;
        if(code!=10) throw runtime_error("CaDiCaL exit "+to_string(code));
        auto x=cnf.decode(s,b,name);
        cout<<"q="<<hexvec(x.q)<<" F+="<<hexvec(x.f.p)<<" F-="<<hexvec(x.f.n)<<endl;
        auto bad=verify(s,x);
        if(bad.empty()) {
            cout<<s.label<<" PASS rounds="<<round<<" elapsed="<<seconds()<<endl;
            return true;
        }
        auto before=s.rows.size();
        for(auto m:bad) {
            assert(hit(s.profile(m),x));
            s.add(m);
        }
        assert(s.rows.size()>before);
        cout<<"counterexample="<<bad[0]<<" new profiles="<<s.rows.size()-before<<endl;
    }
    cout<<s.label<<" TIMEOUT elapsed="<<seconds()<<endl;
    return false;
}

// Gray-code enumeration on the high 16 coordinates, in parallel chunks.
// Each lane in a 64-bit word evaluates a different low assignment.
struct Block {
    uint64_t q=0,p=0,n=0;
    void add(const Block &v,bool minus=false) {
        uint64_t a=minus?v.n:v.p,b=minus?v.p:v.n;
        uint64_t z=~(p|n),w=~(a|b);
        uint64_t u=(z&a)|(w&p)|(n&b);
        n=(z&b)|(w&n)|(p&a);
        p=u; q^=v.q;
    }
};
using Tile=array<Block,64>;
static vector<Mask> verify(const Search &s,Model model) {
    array<Tile,256> planes{};
    vector<Block> upper(1<<16);
    // Split each mixed monomial into a high mask and a low mask.
    // At most two high variables occur with nonempty low part.
    map<Mask,vector<pair<Mask,int>>> mixed;
    for(auto [m,j]:s.id) {
        Mask low=m&4095,hi=m>>12;
        if(low) mixed[hi].emplace_back(low,j);
        else upper[hi]=Block{0uLL-uint64_t((model.q>>j)&1),0uLL-uint64_t((model.f.p>>j)&1),
                              0uLL-uint64_t((model.f.n>>j)&1)};
    }
    for(int i=1;i<(1<<16);i<<=1) for(int m=0;m<(1<<16);m++) if(m&i)
        upper[m].add(upper[m^i]);
    auto plane=[](Mask h) {
        assert(h && wt(h)<=2);
        int i=bit(h);
        h&=h-1;
        return i*16+(h?bit(h):i);
    };
    // Diagonal (15,15) needs its own slot, so store the constant separately.
    Tile constant{};
    for(auto &[h,terms]:mixed) {
        Tile &tile=h?planes[plane(h)]:constant;
        for(int m=0;m<4096;m++) {
            int q=0,f=0;
            for(auto [t,j]:terms) if((m&t)==t) {
                q^=model.q>>j&1;
                f+=((model.f.p>>j)&1)+2*((model.f.n>>j)&1);
            }
            auto &w=tile[m>>6];
            uint64_t u=uint64_t(1)<<(m&63);
            if(q) w.q|=u;
            if(f%3==1) w.p|=u;
            if(f%3==2) w.n|=u;
        }
    }
    constexpr int workers=8;
    array<vector<Mask>,workers> results;
    array<thread,workers> pool;
    for(int k=0;k<workers;k++) pool[k]=thread([&,k] {
        auto &hits=results[k];
        Tile acc=constant;
        Mask h=0;
        auto toggle=[&](Mask u) {
            bool minus=h&u;
            auto update=[&](Mask term) {
                const auto &t=planes[plane(term)];
                for(int b=0;b<64;b++) acc[b].add(t[b],minus);
            };
            update(u);
            for(Mask z=h&~u;z;z&=z-1) update(u|(z&-z));
            h^=u;
        };
        int first=k*(65536/workers),end=first+65536/workers;
        for(Mask v=first^(first>>1);v;v&=v-1) toggle(v&-v);
        for(int t=first;t<end;t++) {
            if(t!=first) toggle(t&-t);
            for(int b=0;b<64;b++) {
                Block v=acc[b];
                v.add(upper[h]);
                uint64_t m=~(v.q|v.p|v.n);
                if(!h && !b) m&=~uint64_t(1);
                for(;m && hits.size()<128;m&=m-1)
                    hits.push_back((h<<12)|(b<<6)|__builtin_ctzll(m));
            }
        }
    });
    for(auto &t:pool) t.join();
    vector<Mask> bad;
    for(auto &v:results) bad.insert(bad.end(),v.begin(),v.end());
    return bad;
}

int main(int argc,char **argv) {
    if(argc<3 || argc>4) return 2;
    string mode=argc==4?argv[3]:"both";
    if(mode=="both") {
        if(!run("psl",argv[1],argv[2])) run("pgl",argv[1],argv[2]);
    } else run(mode,argv[1],argv[2]);
    return 0;
}
