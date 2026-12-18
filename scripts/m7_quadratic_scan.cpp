// M=7: min o_F3 over quadratics with h(0)=1.
// If the quadratic graph has an independent set of size 3, o>=3.
// Otherwise solve o<=2 exactly.
#include <bits/stdc++.h>
using namespace std;
int main(int argc, char** argv) {
    const int M=7;
    const int NQ=21;
    int pairIdx[7][7];
    int id=0;
    for(int i=0;i<M;i++) for(int j=i+1;j<M;j++) pairIdx[i][j]=id++;
    uint64_t start = argc>1 ? strtoull(argv[1],0,10) : 0;
    uint64_t end = argc>2 ? strtoull(argv[2],0,10) : (1ull<<(M+NQ));
    uint64_t total_end = 1ull<<(M+NQ);
    if (end>total_end) end=total_end;
    const int N=1<<M;
    vector<uint32_t> feat(N);
    for(int p=0;p<N;p++){
        uint32_t f=0;
        for(int i=0;i<M;i++) if((p>>i)&1)
            for(int j=i+1;j<M;j++) if((p>>j)&1)
                f |= 1u<<pairIdx[i][j];
        feat[p]=f;
    }
    // monomials deg<=2 except const: 7+21=28
    vector<uint32_t> mons;
    for(int i=0;i<M;i++) mons.push_back(1u<<i);
    for(int i=0;i<M;i++) for(int j=i+1;j<M;j++) mons.push_back((1u<<i)|(1u<<j));
    int nvar=mons.size();
    auto o_le2 = [&](const uint16_t* nz, int nnz)->bool{
        // incremental GE, early abort
        vector<array<uint8_t,29>> rows;
        vector<int> piv;
        rows.reserve(29);
        for(int t=0;t<nnz;t++){
            uint16_t p=nz[t];
            uint8_t row[29];
            for(int j=0;j<nvar;j++){
                uint32_t mon=mons[j];
                row[j]=((p&mon)==mon);
            }
            row[nvar]=2;
            for(int r=0;r<(int)piv.size();r++){
                int pc=piv[r];
                int f=row[pc];
                if(!f) continue;
                for(int j=pc;j<=nvar;j++){
                    int v=(int)row[j] - f*(int)rows[r][j];
                    v%=3; if(v<0) v+=3;
                    row[j]=(uint8_t)v;
                }
            }
            int pc=-1;
            for(int j=0;j<nvar;j++) if(row[j]){pc=j;break;}
            if(pc<0){ if(row[nvar]) return false; continue; }
            if(row[pc]==2) for(int j=pc;j<=nvar;j++) row[j]=(uint8_t)((row[j]*2)%3);
            array<uint8_t,29> a{};
            for(int j=0;j<=nvar;j++) a[j]=row[j];
            rows.push_back(a);
            piv.push_back(pc);
        }
        return true;
    };
    uint64_t n_dense=0, n_ole2=0, n_o1=0;
    int best=3;
    uint64_t best_mask=0; int best_wt=0;
    auto t0=chrono::steady_clock::now();
    for(uint64_t mask=start; mask<end; ++mask){
        uint32_t lin = mask & 127u;
        uint32_t quad = (uint32_t)(mask >> M);
        // independence number of graph: vertices without loops, edges from quad
        // vertices with lin bit are looped, forbidden in independent set
        // check every triple of loopless vertices for a missing edge
        int alive[7], na=0;
        for(int i=0;i<M;i++) if(((lin>>i)&1)==0) alive[na++]=i;
        bool alpha_ge3=false;
        for(int a=0;a<na && !alpha_ge3;a++)
        for(int b=a+1;b<na && !alpha_ge3;b++)
        for(int c=b+1;c<na && !alpha_ge3;c++){
            int i=alive[a], j=alive[b], k=alive[c];
            auto edge=[&](int x,int y){
                if(x>y) swap(x,y);
                return (quad>>pairIdx[x][y])&1;
            };
            if(!edge(i,j) && !edge(i,k) && !edge(j,k)) alpha_ge3=true;
        }
        if(alpha_ge3) continue;
        n_dense++;
        // build nonzero support
        uint16_t nz[128]; int nnz=0; int wt=1; uint32_t active=0;
        for(int p=1;p<N;p++){
            int s = 1 ^ (__builtin_popcount(lin & (uint32_t)p)&1) ^ (__builtin_popcount(quad & feat[p])&1);
            if(s){ nz[nnz++]=(uint16_t)p; wt++; active|=p; }
        }
        if(o_le2(nz,nnz)){
            n_ole2++;
            best=2;
            // check o<=1: only linear mons
            // quick: reuse by zeroing quad columns? separate
            bool o1=true;
            {
                vector<array<uint8_t,8>> rows;
                vector<int> piv;
                for(int t=0;t<nnz && o1;t++){
                    uint16_t p=nz[t];
                    uint8_t row[8];
                    for(int j=0;j<7;j++) row[j]=(p>>j)&1;
                    row[7]=2;
                    for(int r=0;r<(int)piv.size();r++){
                        int pc=piv[r]; int f=row[pc]; if(!f) continue;
                        for(int j=pc;j<=7;j++){
                            int v=(int)row[j]-f*(int)rows[r][j]; v%=3; if(v<0)v+=3; row[j]=(uint8_t)v;
                        }
                    }
                    int pc=-1; for(int j=0;j<7;j++) if(row[j]){pc=j;break;}
                    if(pc<0){ if(row[7]) {o1=false; break;} continue; }
                    if(row[pc]==2) for(int j=pc;j<=7;j++) row[j]=(uint8_t)((row[j]*2)%3);
                    array<uint8_t,8> a{}; for(int j=0;j<=7;j++) a[j]=row[j];
                    rows.push_back(a); piv.push_back(pc);
                }
            }
            cout<<"HIT "<<mask<<" wt "<<wt<<" o1 "<<(o1?1:0)<<"\n";
            if(o1){ n_o1++; best=1; best_mask=mask; best_wt=wt; }
            else if(best_mask==0){ best_mask=mask; best_wt=wt; }
        }
        if(((mask-start)&0x3fffff)==0){
            double sec=chrono::duration<double>(chrono::steady_clock::now()-t0).count();
            cerr<<"chunk "<<start<<" at "<<mask<<" dense "<<n_dense<<" ole2 "<<n_ole2<<" o1 "<<n_o1<<" sec "<<sec<<"\n";
        }
    }
    cout<<"range "<<start<<" "<<end<<" dense "<<n_dense<<" o<=2 "<<n_ole2<<" o<=1 "<<n_o1
        <<" best "<<best<<" ex_mask "<<best_mask<<" ex_wt "<<best_wt<<"\n";
}
