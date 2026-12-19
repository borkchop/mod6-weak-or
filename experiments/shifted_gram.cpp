// Build with c++ -O3 -std=c++17 -pthread shifted_gram.cpp -o shifted
// Reuse 9f81cdf's exact packed elimination, evaluation and FWHT.
#define main punctured_baseline_main
#include "punctured_gram.cpp"
#undef main

static V field(int n,int exponent,int &mod) {
    // Use precisely the baseline's field basis and check the exponent map.
    V ref=trace(n,3,mod);
    int size=1<<n;
    V power(size-1);
    int x=1;
    for(int &v:power) {v=x;x=mul(x,2,mod,size);}
    assert(x==1);
    int tr=0;
    for(int i=0;i<n;i++) {
        int s=0;
        x=1<<i;
        for(int j=0;j<n;j++) {s^=x;x=mul(x,x,mod,size);}
        assert(s==0 || s==1);
        tr|=s<<i;
    }
    V q(size);
    for(int j=0;j<size-1;j++) {
        auto val=[&](int e){return __builtin_parity(tr&power[(1LL*j*e)%(size-1)]);};
        assert(val(7)==ref[power[j]]);
        q[power[j]]=exponent?val(exponent):(val(7)^val(3));
    }
    return q;
}
static V family(const Job &t,int &mod) {
    int n=t.n,d=t.d;
    if(t.family=="dense" || t.family=="trace") return makeq(t,mod);
    if(t.family=="gold") return field(n,3,mod);
    if(t.family=="kasami") return field(n,13,mod);
    if(t.family=="mixed") return field(n,0,mod);
    V a(1<<n);
    if(t.family=="cyclic") {
        mt19937 rng(t.seed);
        V seen(1<<n);
        for(int i=1;i<(1<<n);i++) if(!seen[i] && wt(i)<=d) {
            int j=i,b=rng()&1;
            do {seen[j]=1;a[j]=b;j=((j<<1)&((1<<n)-1))|(j>>(n-1));} while(j!=i);
        }
    } else {
        assert(t.family=="blocks" && n%d==0);
        for(int j=0;j<n;j+=d) a[((1<<d)-1)<<j]=1;
    }
    anf(a);
    return a;
}
static V columns(int n,int k) {
    V v;
    for(int i=0;i<(1<<n);i++) if(wt(i)<=k) v.push_back(i);
    return v;
}
static string csv(const V &v) {
    string s;
    for(int x:v) s+=(s.empty()?"":",")+to_string(x);
    return s.empty()?"-":s;
}
// Sum the bias exactly over all first contractions of a cyclic cubic.
// Rotations preserve rank. Record a histogram including direction zero.
static double exact_cyclic(const Job &t,const V &q) {
    int n=t.n,size=1<<n;
    V singles(n);
    vector<V> forms(n,V(n));
    for(int i=0;i<n;i++) singles[i]=1<<i;
    for(int i:singles) for(int j:singles) for(int k:singles) {
        int b=q[0]^q[i]^q[j]^q[k]^q[i^j]^q[i^k]^q[j^k]^q[i^j^k];
        forms[__builtin_ctz(i)][__builtin_ctz(j)]|=b*k;
    }
    V seen(size),hist(n+1);
    U total=0;
    for(int a=0;a<size;a++) if(!seen[a]) {
        int x=a,mult=0;
        do {
            seen[x]=1;mult++;
            int y=((x<<1)&(size-1))|(x>>(n-1));
            assert(q[x]==q[y]);
            x=y;
        } while(x!=a);
        V rows(n),piv(n);
        int r=0;
        for(int j:singles) if(a&j)
            for(int i=0;i<n;i++) rows[i]^=forms[__builtin_ctz(j)][i];
        for(int v:rows) while(v) {
            int i=__builtin_ctz(v);
            if(piv[i]) v^=piv[i];
            else {piv[i]=v;r++;break;}
        }
        hist[r]+=mult;
        total+=U(mult)<<(n-r);
    }
    if(t.seed==2000 || t.seed==2003) {
        ostringstream detail;
        detail<<"cyclic "<<t.seed<<" rank histogram (0..20) "<<csv(hist)
              <<" bias "<<total<<"/2^"<<2*n<<"\n";
        cerr<<detail.str();
    }
    return 2*n-log2(double(total));
}

// Evaluate the 25-variable witness without allocating any 2^25 table.
// For shift b on the 18 active sites the unpunctured Gram splits by
// parity-tail frequency. Each block is 64 times the smaller weighted
// Gram on those sites. Subtract the origin as one rank-one update.
static int puncture(const V &sign,int sign0) {
    int rank=0,m=0,quad=0;
    bool outside=false;
    for(int r=0;r<=3;r++) {
        int copies=V{1,7,21,35}[r];
        V cols=columns(18,3-r);
        // Append an extra point mass at zero to the unpunctured block.
        // If 1 is outside its image the rank increases by one. Otherwise
        // rank drops for exactly the scalar -1/(1^T B^- 1), if nonzero.
        int base=gram(cols,sign);
        rank+=copies*base;
        m+=copies*int(cols.size());
        for(int c:{1,2}) {
            V w=sign;
            w[0]+=c;
            int k=gram(cols,w);
            if(k>base) outside=true;
            if(k<base) quad-=copies*c;
        }
    }
    assert(m==2626);
    return outside?rank+1:rank-(md(1-sign0*quad)==0);
}
#ifndef SHIFTED_GRAM_LIBRARY
static void engineered() {
    // Walsh basis on the first five x sites, indexed by little-endian mask.
    const V terms={0,1,4,5,6,8,16,18,20,24},values={1,1,1,1,2,1,2,1,1,1};
    V w(32);
    for(size_t j=0;j<terms.size();j++) w[terms[j]]=values[j];
    had(w);
    assert(!md(w[0]));
    V small;
    for(int r=0;r<=3;r++) {
        V cols=columns(5,r);
        int k=gram(cols,w);
        assert(k==int(cols.size()));
        small.push_back(k);
    }
    // Binary extension field with u^9=u^4+1. Verify its generator.
    int size=512,poly=0x211;
    V pi(size),seen(size),h(size*size);
    int y=1;
    for(int j=0;j<size-1;j++) {
        assert(y && !seen[y]);
        seen[y]=1;
        pi[y]=mul(y,mul(y,y,poly,size),poly,size);
        y=mul(y,2,poly,size);
    }
    assert(y==1);
    V sorted=pi;
    sort(sorted.begin(),sorted.end());
    for(int j=0;j<size;j++) assert(sorted[j]==j);
    for(int i=0;i<size*size;i++)
        h[i]=1-2*__builtin_parity((i&511)&pi[i>>9]);
    V spectrum=h;
    had(spectrum);
    for(int x:spectrum) assert(abs(x)==512);
    V signs(h.size(),1);
    int base=puncture(signs,1);
    assert(base==2625);
    V shifts;
    for(int j=0;j<18;j++) {
        int b=1<<j,sum=0;
        for(int i=0;i<int(signs.size());i++) sum+=(signs[i]=h[i]*h[i^b]);
        assert(!sum);
        int rank=puncture(signs,h[b]);
        assert(rank<=2626-34);
        shifts.push_back(rank);
    }
    shifts.resize(25,base);
    cerr<<"engineered N=25 K=3 M=2626 base "<<base<<" units "<<csv(shifts)
        <<"\nquadratic weight ranks on five sites "<<csv(small)<<"\n";
}

static string experiment(const Job &t) {
    int n=t.n,d=t.d,mod=0,size=1<<n;
    V q=family(t,mod),a=q;
    anf(a);
    int degree=0;
    for(int i=0;i<size;i++) if(a[i]) degree=max(degree,wt(i));
    assert(!q[0] && degree==d);
    V z(size),f(size);
    for(int i=0;i<size;i++) {z[i]=(i && !q[i]); f[i]=1-2*q[i];}
    had(f);
    int s=0,minwt=n,maxabs=0;
    for(int i=0;i<size;i++) {
        maxabs=max(maxabs,abs(f[i]));
        if(md(f[i])) {s++;minwt=min(minwt,wt(i));}
    }
    double ar=d==2?2*(n-log2(maxabs)):
              t.family=="cyclic"?exact_cyclic(t,q):polar(q,n,d);
    ostringstream out;
    for(int k=d;k<=d+1;k++) {
        V cols=columns(n,k);
        int m=cols.size();
        if(m>5000) continue;
        vector<Row> nulls;
        int r=gram(cols,z,&nulls);
        Eval e=evaluate(cols,z,nulls);
        int re=r+int(e.flips.size());
        V shifts;
        // Dense calibration includes nonsingular bases. For structured
        // cases only a singular base can fail the joint test.
        if(r<m || t.family=="dense") for(int j=0;j<n;j++) {
            int b=1<<j;
            V w(size),g(size);
            for(int i=0;i<size;i++) {
                w[i]=z[i]*(1-2*q[i^b]);
                g[i]=1-2*(q[i]^q[i^b]);
            }
            int rw=gram(cols,w);
            assert(rw<=re);
            shifts.push_back(rw);
            had(w); had(g);
            for(int i=0;i<size;i++) {
                int sign=i&b?-1:1;
                assert(2*(w[i]+1-2*q[b])==sign*f[i]+g[i]);
            }
        }
        if(t.family=="cyclic" && !shifts.empty())
            assert(count(shifts.begin(),shifts.end(),shifts[0])==n);
        int first=-1,mix=-1,rankmix=-1,chi=-1;
        if(t.family=="cyclic" && t.seed==2000) {
            // Can any nonzero quadratic W have all low modes of fW zero?
            V low=columns(n,2);
            vector<V> basis(low.size());
            size_t rank=0;
            for(int i=0;i<size && rank<low.size();i++) if(wt(i)<=2*k) {
                V v;
                for(int j:low) v.push_back(md(f[i^j]));
                for(size_t j=0;j<v.size();j++) if(v[j]) {
                    int c=v[j];
                    if(basis[j].empty()) {
                        for(int &b:v) b=md(c*b);
                        basis[j]=v;rank++;break;
                    }
                    for(size_t l=j;l<v.size();l++) v[l]=md(v[l]-c*basis[j][l]);
                }
            }
            cerr<<"cyclic 2000 quadratic low-mode system rank "<<rank<<"/"<<low.size()<<"\n";
        }
        if(r<m && *max_element(shifts.begin(),shifts.end())<m) {
            // Cyclic and block actions are transitive on sites.
            for(int j=0;j<n && chi<0;j++) {
                V w=z;
                for(int x=1;x<size;x++) if(x&(1<<j)) w[x]*=-1;
                if(gram(cols,w)==m) chi=j;
                if(t.family=="cyclic" || t.family=="blocks") break;
            }
            // Probe the next shift shell, and combinations of the
            // base with one shifted weight. Stop on the first success.
            for(int i=1;i<size && first<0;i++) if(wt(i)==2) {
                V w=z;
                for(int x=1;x<size;x++) if(q[x^i]) w[x]*=-1;
                if(gram(cols,w)==m) first=i;
            }
            for(int j=0;j<n && mix<0;j++) for(int c:{1,2}) {
                V w=z;
                for(int x=1;x<size;x++) w[x]*=1+c*(1-2*q[x^(1<<j)]);
                rankmix=gram(cols,w);
                if(rankmix==m) {mix=2*j+c;break;}
            }
        }
        out<<t.family<<'\t'<<n<<'\t'<<d<<'\t'<<k<<'\t'<<t.seed<<'\t'<<mod
           <<'\t'<<m<<'\t'<<re<<'\t'<<e.separator<<'\t'<<r<<'\t'<<csv(shifts)
           <<'\t'<<first<<'\t'<<mix<<'\t'<<rankmix<<'\t'<<abs(f[0])<<'\t'<<maxabs
           <<'\t'<<ar<<'\t'<<s<<'\t'<<minwt<<'\t'<<chi<<'\n';
    }
    return out.str();
}
int main() {
    vector<Job> jobs;
    for(int n:{13,15,16,17,18,19,20}) {
        for(string name:{"trace","gold","kasami","mixed"})
            jobs.push_back({n,name=="gold"?2:3,name,0});
    }
    for(int n:{12,15,18}) jobs.push_back({n,3,"blocks",0});
    for(int n:{12,16}) jobs.push_back({n,4,"blocks",0});
    for(int n:{15,16,17,19,20}) for(int i=0;i<5;i++)
        jobs.push_back({n,3,"cyclic",n*100+i});
    for(int i=0;i<40;i++) jobs.push_back({14,3,"dense",140300+i});
    vector<string> results(jobs.size());
    atomic<int> next{0};
    vector<thread> pool;
    cout<<"family\tn\td\tk\tseed\tmodulus\tm\trank_E\tseparator\trank_G\tunit_ranks\tpair_mask\tmix_code\tmix_rank\tabs_bias_num\tmax_walsh\tpolar_bits\tmod3_support\tmin_wt\tunit_character\n";
    for(int i=0;i<4;i++) pool.emplace_back([&]{
        for(int j=next++;j<int(jobs.size());j=next++) results[j]=experiment(jobs[j]);
    });
    for(auto &w:pool) w.join();
    for(auto &s:results) cout<<s;
    engineered();
}
#endif
