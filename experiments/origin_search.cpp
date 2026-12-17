// Exact origin-degree census in mixed block-symmetric binary ANFs.
// Compile with c++ -O3 -std=c++17. Arguments are block sizes, optionally
// followed by --sample COUNT for a deterministic search rather than a census.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <random>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
using Mask = uint64_t;
using Index = vector<int>;
int weight(const Index& a) { return accumulate(a.begin(), a.end(), 0); }
int choose3(int n, int k) {
    int v = 1;
    while (k) {
        if (n%3 < k%3) return 0;
        if (n%3 == 2 && k%3 == 1) v = 3-v;
        n /= 3;
        k /= 3;
    }
    return v;
}

struct Plane {
    Mask a = 0, b = 0;
    void add(Plane y) {
        Mask z = ~(a | b), w = ~(y.a | y.b);
        Mask first = (a&w) | (y.a&z) | (b&y.b);
        b = (b&w) | (y.b&z) | (a&y.a);
        a = first;
    }
};

struct Search {
    Index sizes;
    bool strict;
    vector<Index> grid;
    vector<vector<Mask>> swapTests;
    vector<int> deg;
    int n, words;
    vector<Mask> binary;
    vector<Plane> rows, base, tmp;
    vector<int> active;
    int run = 0;
    void generate(Index& a, size_t i) {
        if (i == sizes.size()) { grid.push_back(a); return; }
        for (a[i]=0; a[i]<=sizes[i]; ++a[i]) generate(a,i+1);
    }
    explicit Search(Index sizes, bool strict=false, int bound=4): sizes(sizes), strict(strict) {
        for (int b: sizes) for (int j=0;j<=b;++j)
            if (!choose3(b,j)) throw invalid_argument("nonunit layer size");
        Index a(sizes.size());
        generate(a,0);
        sort(grid.begin(),grid.end(),[](const Index& a, const Index& b){
            return weight(a)==weight(b) ? a<b : weight(a)<weight(b);
        });
        for (auto& x: grid) deg.push_back(weight(x));
        if (count_if(deg.begin(),deg.end(),[bound](int d){return d<=bound;})>64)
            throw invalid_argument("too many binary coefficients");
        // A failed difference on a single coefficient witnesses that
        // the two declared classes cannot be merged by a transposition.
        if(strict) for(size_t i=0;i<sizes.size();++i) for(size_t j=0;j<i;++j){
            vector<Mask> tests;
            for(int c=1;c<int(grid.size()) && deg[c]<=bound;++c){
                auto b=grid[c];
                if(!b[i] || b[j]==sizes[j]) continue;
                --b[i]; ++b[j];
                int z=find(grid.begin(),grid.end(),b)-grid.begin();
                tests.push_back((Mask(1)<<(c-1))|(Mask(1)<<(z-1)));
            }
            swapTests.push_back(tests);
        }
        n = grid.size();
        words = (n+63)/64;
        rows.resize(words*n);
        binary.resize(n);
        base.resize(words*n);
        tmp.resize(words);
        active.resize(n);
        for(int i=0;i<n;++i) for(int j=0;j<=i;++j) {
            int v=1;
            bool odd=true;
            for(size_t b=0;b<sizes.size();++b){
                int x=grid[i][b], y=grid[j][b];
                odd &= ((x&y)==y);
                v=v*choose3(x,y)%3;
            }
            if(j && deg[j]<=bound && odd) binary[i] |= Mask(1)<<(j-1);
            auto& z=rows[i*words+j/64];
            if(v==1) z.a |= Mask(1)<<(j%64);
            if(v==2) z.b |= Mask(1)<<(j%64);
        }
    }
    // Rank of non-origin rows first. The leading pivot of the residual
    // origin row is the first column at which that row is independent.
    int solve(Mask q) {
        ++run;
        for(int i=n-1;i>=0;--i) {
            if (__builtin_parityll(binary[i]&q)) continue;
            copy_n(rows.data()+i*words,words,tmp.data());
            for(int k=0;k<words;) {
                Mask nz=tmp[k].a|tmp[k].b;
                if(!nz){++k; continue;}
                int bit=__builtin_ctzll(nz), j=k*64+bit;
                bool neg=(tmp[k].b>>bit)&1;
                Plane* row=base.data()+j*words;
                if(active[j]!=run){
                    if(i==0) return deg[j];
                    active[j]=run;
                    for(int z=k;z<words;++z){
                        auto x=tmp[z];
                        row[z]=neg ? x : Plane{x.b,x.a};
                    }
                    break;
                }
                for(int z=k;z<words;++z){
                    auto x=row[z];
                    tmp[z].add(neg ? Plane{x.b,x.a} : x);
                }
            }
        }
        throw logic_error("origin missing");
    }
    // Reject symmetric ANFs and XORs of polynomials on disjoint blocks.
    bool mixed(Mask q, int d) const {
        int layer[5]={-1,-1,-1,-1,-1};
        bool sym=true;
        vector<int> comp(sizes.size());
        iota(comp.begin(),comp.end(),0);
        for(int j=1;j<n && deg[j]<=d;++j){
            int x=(q>>(j-1))&1;
            int& prev=layer[deg[j]];
            if(prev>=0 && prev!=x) sym=false;
            prev=x;
            if(!x) continue;
            int root=-1;
            for(size_t i=0;i<sizes.size();++i) if(grid[j][i]){
                if(root<0) root=comp[i];
                int old=comp[i];
                for(int& z: comp) if(z==old) z=root;
            }
        }
        if(strict) {
            for(const auto& tests:swapTests)
                if(none_of(tests.begin(),tests.end(),[q](Mask x){return __builtin_parityll(q&x);}))
                    return false;
            // Each coordinate is one in at least one zero.
            for(size_t j=0;j<sizes.size();++j){
                int i=n-1;
                while(i && (!grid[i][j] || __builtin_parityll(q&binary[i]))) --i;
                if(!i) return false;
            }
        }
        return !sym && *min_element(comp.begin(),comp.end())==*max_element(comp.begin(),comp.end());
    }
    // With one singleton bit z, q=q0+z q1. Restriction z=0 gives
    // o(q0) <= o(q) <= o(q0)+1. Skip a whole branch only when its
    // certified lower bound cannot improve the incumbent.
    void lift(int d) {
        Index smaller=sizes;
        if(smaller.back()!=1) throw invalid_argument("last block must be a singleton");
        smaller.pop_back();
        Search face(smaller,false,d);
        vector<Mask> outer, inner;
        Mask top=0;
        for(int j=1;j<n && deg[j]<=d;++j) {
            Mask b=Mask(1)<<(j-1);
            (grid[j].back()?inner:outer).push_back(b);
            if(deg[j]==d) top |= b;
        }
        auto expand=[](Mask q, const vector<Mask>& list) {
            Mask a=0;
            for(unsigned i=0;i<list.size();++i) if((q>>i)&1) a|=list[i];
            return a;
        };
        if(outer.size()+inner.size()>30) throw invalid_argument("large lift");
        vector<pair<int,Mask>> branches;
        for(Mask i=0;i<(Mask(1)<<outer.size());++i)
            branches.emplace_back(face.solve(i),expand(i,outer));
        sort(branches.begin(),branches.end());
        int best=n, tested=0;
        Mask winner=0;
        for(auto [lower,head]:branches) {
            if(lower>=best) break;
            for(Mask j=0;j<(Mask(1)<<inner.size()) && lower<best;++j) {
                Mask q=head|expand(j,inner);
                if(!(q&top) || !mixed(q,d)) continue;
                int k=solve(q);
                if(k<lower || k>lower+1) throw logic_error("restriction inequality");
                ++tested;
                if(k<best){best=k; winner=q;}
            }
        }
        cout << weight(sizes) << '\t';
        for(size_t i=0;i<sizes.size();++i) cout << (i?",":"") << sizes[i];
        cout << '\t' << d << "\tlift\t" << tested << '\t' << best << '\t'
             << winner << "\tbase=" << branches.front().first << ",prefixes=" << branches.size() << endl;
    }

    void census(int d, int sample) {
        int lo=lower_bound(deg.begin(),deg.end(),d)-deg.begin()-1;
        int hi=upper_bound(deg.begin(),deg.end(),d)-deg.begin()-1;
        if(hi==lo) return;
        Mask start=Mask(1)<<lo, end=Mask(1)<<hi;
        if(!sample && hi>23) throw invalid_argument("use --sample");
        map<int,int> hist;
        int best=n, count=0;
        Mask winner=0;
        mt19937_64 gen(20261217+d);
        for(Mask it=0;it<(sample ? Mask(sample) : end-start);++it){
            Mask q=sample ? start+gen()%(end-start) : start+it;
            if(!mixed(q,d)) continue;
            int k=solve(q);
            ++count;
            ++hist[k];
            if(k<best) {best=k;winner=q;}
        }
        if(!count) return;
        cout << weight(sizes) << '\t';
        for(size_t i=0;i<sizes.size();++i) cout << (i?",":"") << sizes[i];
        cout << '\t' << d << '\t' << sample << '\t' << count << '\t' << best
             << '\t' << winner << '\t';
        for(auto [k,c]:hist) cout << k << "=" << c << ",";
        cout << endl;
    }
};
int main(int argc, char** argv) {
    Index sizes;
    int sample=0, only=0;
    bool lift=false, strict=false;
    for(int i=1;i<argc;++i) {
        if(string(argv[i])=="--sample" && i+1<argc) sample=stoi(argv[++i]);
        else if(string(argv[i])=="--strict") strict=true;
        else if(string(argv[i])=="--lift") lift=true;
        else if(string(argv[i])=="--degree" && i+1<argc) only=stoi(argv[++i]);
        else sizes.push_back(stoi(argv[i]));
    }
    if(sizes.empty() || sample<0 || (only && (only<2 || only>4))) return 1;
    if(*min_element(sizes.begin(),sizes.end())<=0) return 1;
    Search search(sizes,strict,only?only:4);
    for(int d=2;d<=4;++d) {
        if(only && only!=d) continue;
        if(lift) search.lift(d); else search.census(d,sample);
    }
}
