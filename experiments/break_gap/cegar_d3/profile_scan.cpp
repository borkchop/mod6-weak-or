// Exhaustive, ordered extension of the two field polynomials. A table row
// is a triple of core coefficients on one assignment of the special bits.
// This checker does not call the SAT master or use the seed bounds.
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

using Clock = std::chrono::steady_clock;
using Row = std::array<int, 3>;
constexpr int c2(int n) { return n*(n-1)/2; }
constexpr int c3(int n) { return n*(n-1)*(n-2)/6; }
int code(Row t) { return 36*t[0]+6*t[1]+t[2]; }

struct Search {
    int c, s, degree3;
    Clock::time_point deadline;
    std::vector<Row> table, terms;
    std::array<bool,216> legal{};
    std::array<std::vector<Row>,6> pairs;
    std::array<std::vector<Row>,36> triples;
    std::vector<std::vector<int>> proper;
    uint64_t nodes = 0;

    Search(int core, int g, Clock::time_point end)
        : c(core), s(28-core), degree3(g), deadline(end),
          terms(1<<s), proper(1<<s) {
        for (int a=0; a<6; ++a) for (int b=0; b<6; ++b) for (int h=0; h<6; ++h) {
            Row t = {a,b,h};
            if (passes(t, 0)) {
                table.push_back(t);
                legal[code(t)] = true;
                pairs[h].push_back(t);
                triples[b*6+h].push_back(t);
            }
        }
        for (int m=1; m<(1<<s); ++m) {
            // List only degree <= 3 submonomials, including the empty one.
            proper[m].push_back(0);
            for (int i=m; i; i&=i-1) {
                int a = i & -i;
                if (a!=m) proper[m].push_back(a);
                for (int j=i-a; j; j&=j-1) {
                    int b = j & -j;
                    if (a+b!=m) proper[m].push_back(a+b);
                    for (int k=j-b; k; k&=k-1) {
                        int z = a+b+(k & -k);
                        if (z!=m) proper[m].push_back(z);
                    }
                }
            }
        }
    }

    bool passes(Row t, int first) const {
        for (int w=first; w<=c; ++w)
            if ((t[0]+w*t[1]+c2(w)*t[2]+c3(w)*degree3)%6 == 0) return false;
        return true;
    }

    // U=(1+q_const)*q_linear has degree <= 5 and U(0)=1 when
    // root[1] is odd. Test whether U=1 outside zero forces the
    // core-pair coefficient H to differ from H(0) in a fixed residue.
    // See CORE.md for the zero-sum restriction and rank proof.
    bool unit_obstruction(Row root) const {
        if (s<=5 || !(root[1]&1)) return false;
        int residues=0;
        bool opposite=true;
        for (auto p : table) if (!(p[0]&1) && (p[1]&1)) {
            residues |= 1 << ((6+p[2]-root[2])%3);
            if ((p[2]-root[2])%2==0) opposite=false;
        }
        if (!residues || (opposite && s>6)) return true;
        if (s<12 || !(residues==2 || residues==4)) return false;
        for (int d=0; d<=5; ++d) for (int r=1; r<=2; ++r)
            for (int j=0; j<=d; ++j) {
                int basis[6]={}, rank=0;
                for (int w=0; w<=2*d+2-2*j; ++w) {
                    if (!w && !j) continue;
                    if ((w+j)%3 == r) continue;
                    int v=0;
                    for (int i=0; i<=d-j; ++i)
                        if ((w & i)==i) v |= 1<<i; // Lucas, mod 2
                    while (v) {
                        int t=__builtin_ctz(v);
                        if (basis[t]) v ^= basis[t];
                        else { basis[t]=v; ++rank; break; }
                    }
                }
                if (rank!=d-j+1) return false;
            }
        return true;
    }

    bool step(int m, int first, bool tied=false) {
        for (; m<(1<<s); ++m) {
            if ((++nodes & 65535) == 0 && Clock::now() >= deadline)
                throw std::runtime_error("TIMEOUT");
            int a=0,b=0,h=0;
            for (int z : proper[m]) {
                a+=terms[z][0]; b+=terms[z][1]; h+=terms[z][2];
            }
            a%=6; b%=6; h%=6;
            int size=__builtin_popcount(m);
            if (size>=4) {
                if (!legal[code({a,b,h})]) return false;
                continue;
            }
            // Degree in the specials is at most 3, 2, 1 respectively.
            auto &options = size==1 ? table : (size==2 ? pairs[h] : triples[b*6+h]);
            for (int j=(size==1 ? first : 0); j<int(options.size()); ++j) {
                auto v = options[j];
                terms[m] = {(v[0]+6-a)%6, (v[1]+6-b)%6, (v[2]+6-h)%6};
                bool next_tie = false;
                if (c<=13) {
                    // Greedily order extensions to previous sites, using
                    // interaction coefficients to break singleton ties.
                    if (size==1) next_tie = m>1 && j==first;
                    else if (tied) {
                        int top = 1 << (31-__builtin_clz(m));
                        if (!(m & (top>>1))) {
                            int old = m-(top>>1);
                            if (terms[m] < terms[old]) continue;
                            next_tie = terms[m] == terms[old];
                        }
                    }
                }
                if (step(m+1, size==1 ? j : first, next_tie)) return true;
            }
            return false;
        }
        return true;
    }
};

int main(int argc, char** argv) {
    if (argc!=2) return 2;
    int c = std::stoi(argv[1]);
    if (c<10 || c>21) return 2;
    const auto start = Clock::now();
    uint64_t total=0;
    int roots=0;
    std::string result="UNSAT";
    try {
        // Negating both CRT residues preserves the zero set.
        for (int g=0; g<(c<=13 ? 4 : 6); ++g) {
            Search dfs(c,g,start+std::chrono::seconds(180));
            for (int b=0; b<6; ++b) for (int h=0; h<6; ++h) {
                Row root={0,b,h};
                if (!dfs.passes(root, 1)) continue;
                ++roots;
                dfs.terms[0]=root;
                dfs.nodes=0;
                bool pruned=dfs.unit_obstruction(root);
                if (!pruned && dfs.step(1,0)) {
                    // Machine-readable coefficients of 1,e1,e2 by special support.
                    std::cout<<"candidate "<<c<<" "<<g<<"\n";
                    for (int i=0;i<int(dfs.terms.size());++i) if (__builtin_popcount(i)<=3) {
                        auto x=dfs.terms[i];
                        std::cout<<i<<" "<<x[0]<<" "<<x[1]<<" "<<x[2]<<"\n";
                    }
                    return 10;
                }
                total+=dfs.nodes;
                std::cout<<"root "<<b<<h<<g<<" profiles="<<dfs.table.size()
                         <<" nodes="<<dfs.nodes<<(pruned?" unit":"")<<std::endl;
            }
        }
    } catch (const std::runtime_error& e) {
        result=e.what();
    }
    double wall=std::chrono::duration<double>(Clock::now()-start).count();
    std::cout<<"scan "<<c<<"+"<<28-c<<" "<<result<<" roots="<<roots
             <<" completed_nodes="<<total<<" wall="<<wall<<std::endl;
}
