import itertools, sys
def maxN_blocks(M, nb, Nmax):
    # nb blocks; params: per-block a, within-block w, cross w between blocks
    best=0; wit=None
    pairs=[(u,v) for u in range(nb) for v in range(u+1,nb)]
    for N in range(1,Nmax+1):
        found=None
        for sizes in itertools.combinations_with_replacement(range(0,N+1),nb):
            if sum(sizes)!=N: continue
            grids=list(itertools.product(*[range(s+1) for s in sizes]))[1:]
            for prm in itertools.product(range(M),repeat=2*nb+len(pairs)):
                a=prm[:nb]; win=prm[nb:2*nb]; cr=prm[2*nb:]
                ok=True
                for g in grids:
                    c=0
                    for u in range(nb):
                        c+=a[u]*g[u]+win[u]*g[u]*(sizes[u]-g[u])
                    for idx,(u,v) in enumerate(pairs):
                        c+=cr[idx]*(g[u]*(sizes[v]-g[v])+g[v]*(sizes[u]-g[u]))
                    if c%M==0: ok=False;break
                if ok: found=(sizes,prm);break
            if found: break
        if found: best=N; wit=found
        else: break
    return best,wit
M=int(sys.argv[1]); nb=int(sys.argv[2]); Nmax=int(sys.argv[3])
print(M,nb,maxN_blocks(M,nb,Nmax))
