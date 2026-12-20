# F3 origin degree of Z(q): least K s.t. exists p, deg p<=K, p(0)=1, p=0 on Z(q)\{0}.
import numpy as np, itertools, random, sys
def zeros_of(qmons,N):
    pts=np.arange(1<<N,dtype=np.int64)
    val=np.zeros(1<<N,dtype=np.int64)
    for T in qmons:
        mask=sum(1<<i for i in T)
        val ^= ((pts & mask)==mask).astype(np.int64)
    return pts[val==0]
def rank3(A):
    A=A.copy()%3; r=0; R,C=A.shape
    for c in range(C):
        piv=np.nonzero(A[r:,c])[0]
        if len(piv)==0: continue
        p=r+piv[0]; A[[r,p]]=A[[p,r]]
        if A[r,c]==2: A[r]=(2*A[r])%3
        nz=np.nonzero(A[:,c])[0]; nz=nz[nz!=r]
        A[nz]=(A[nz]-np.outer(A[nz,c],A[r]))%3
        r+=1
        if r==R: break
    return r
def origin_degree(Z,N,Kmax=None):
    Z=np.array(Z,dtype=np.int64)   # includes 0
    Kmax=Kmax or N
    for K in range(0,Kmax+1):
        mons=[sum(1<<i for i in T) for k in range(0,K+1) for T in itertools.combinations(range(N),k)]
        E=np.array([((Z & m)==m).astype(np.int64) for m in mons]).T  # rows points, cols monomials
        # delta_0 in column space?  rank(E) == rank([E | delta])
        d=(Z==0).astype(np.int64).reshape(-1,1)
        if rank3(E)==rank3(np.hstack([E,d])): return K
    return None
if __name__=="__main__":
    N=int(sys.argv[1])
    fams={}
    fams['e2']=[T for T in itertools.combinations(range(N),2)]
    fams['e1+e2']=fams['e2']+[(i,) for i in range(N)]
    fams['bent']=[(2*i,2*i+1) for i in range(N//2)]
    h=N//2; A=range(h); B=range(h,N)
    fams['OR(parA,parB)']=[(i,) for i in range(N)]+[(i,j) for i in A for j in B]
    tri=[(3*t,3*t+1,3*t+2) for t in range(N//3)]
    fams['sum e2(tri)']=[p for t in tri for p in itertools.combinations(t,2)]
    random.seed(1)
    for name,qm in fams.items():
        Z=zeros_of(qm,N); print(name, "|Z|=",len(Z),"origin degree",origin_degree(Z,N,6),flush=True)
    for s in range(3):
        qm=[T for k in (1,2) for T in itertools.combinations(range(N),k) if random.random()<0.5]
        Z=zeros_of(qm,N); print("random",s,"|Z|=",len(Z),"origin degree",origin_degree(Z,N,7),flush=True)
