import sys, random, glob, numpy as np
sys.path.insert(0,'.')
from oisd import nullspace3, rref_perm
from qgen import tt_from_monos, bent
def pool_isd(N, qtt, Sigma, iters, seed=1, verbose=False):
    random.seed(seed); n=1<<N
    pc=np.array([bin(i).count('1')&1 for i in range(n)])
    Zp=[x for x in range(1,n) if qtt[x]==0]
    Sig=np.array(Sigma)
    AZ=np.where(pc[np.bitwise_and.outer(np.array(Zp),Sig)]==0,1,2).astype(np.int64)
    a0=np.ones(len(Sigma),dtype=np.int64)
    G=nullspace3(AZ)
    if G.shape[0]==0: return (10**9,None),0
    best=(10**9,None)
    for it in range(iters):
        order=list(range(len(Sigma))); random.shuffle(order)
        R=rref_perm(G,order)
        cands=[R]
        for i in range(R.shape[0]):
            cands.append((R[i]+R)%3); cands.append((R[i]-R)%3)
        C=np.vstack(cands); ok=(C@a0)%3!=0
        if not ok.any(): continue
        W=(C!=0).sum(1); W[~ok]=10**9; j=int(np.argmin(W))
        if W[j]<best[0]: best=(int(W[j]),C[j].copy())
    return best,G.shape[0]
if __name__=="__main__":
    N=10; K=int(sys.argv[1]); seed=int(sys.argv[2])
    qtt=[int(ch) for ch in tt_from_monos(N,bent(N))]
    files=sorted(glob.glob('w8/*.txt')); random.seed(seed); random.shuffle(files)
    S8=set()
    for f in files[:K]:
        c=open(f).read().split()[1]; S8|={T for T in range(256) if c[T]!='0'}
    Sigma=sorted(T|(V<<8) for T in S8 for V in range(4))
    best,dim=pool_isd(N,qtt,Sigma,60,seed)
    print("K",K,"|S8|",len(S8),"|Sigma|",len(Sigma),"shortened dim",dim,"best",best[0],flush=True)
    if best[1] is not None:
        full=['0']*1024
        for k,T in enumerate(Sigma): full[T]=str(int(best[1][k]))
        open("w_bent10_pool_K%d_s%d.txt"%(K,seed),"w").write("%d\n%s\n"%(best[0],''.join(full)))
