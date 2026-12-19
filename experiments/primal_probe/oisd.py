# weighted Lee-Brickell ISD on a G-invariant orbit code for mu_3(abar)
import sys, random, numpy as np
def orbits(n, gens):
    seen=[-1]*n; orbs=[]
    for z in range(n):
        if seen[z]>=0: continue
        orb=[z]; seen[z]=len(orbs); i=0
        while i<len(orb):
            for g in gens:
                w=g(orb[i])
                if seen[w]<0: seen[w]=len(orbs); orb.append(w)
            i+=1
        orbs.append(orb)
    return orbs
def build(N, qtt, ptgens, chgens):
    n=1<<N
    PO=orbits(n,ptgens); TO=orbits(n,chgens)
    Z=[o for o in PO if qtt[o[0]]==0 and o[0]!=0]
    pc=[bin(i).count('1')&1 for i in range(n)]
    AZ=np.array([[sum(1 if pc[o[0]&T]==0 else 2 for T in to)%3 for to in TO] for o in Z],dtype=np.int64)
    a0=np.array([len(to)%3 for to in TO],dtype=np.int64)
    return PO,TO,AZ,a0
def nullspace3(A):
    # returns basis of {c : A c = 0} over F3, as rows; generator matrix of the code
    M=A.copy()%3; rows,cols=M.shape; piv=[]; r=0
    for c in range(cols):
        p=None
        for i in range(r,rows):
            if M[i,c]: p=i;break
        if p is None: continue
        M[[r,p]]=M[[p,r]]
        if M[r,c]==2: M[r]=(2*M[r])%3
        nz=np.nonzero(M[:,c])[0]
        for i in nz:
            if i!=r: M[i]=(M[i]-M[i,c]*M[r])%3
        piv.append(c); r+=1
        if r==rows: break
    free=[c for c in range(cols) if c not in set(piv)]
    B=np.zeros((len(free),cols),dtype=np.int64)
    for k,f in enumerate(free):
        B[k,f]=1
        for i,pc in enumerate(piv): B[k,pc]=(-M[i,f])%3
    return B
def rref_perm(G, order):
    M=G[:,order].copy(); rows,cols=M.shape; r=0
    for c in range(cols):
        p=None
        for i in range(r,rows):
            if M[i,c]: p=i;break
        if p is None: continue
        M[[r,p]]=M[[p,r]]
        if M[r,c]==2: M[r]=(2*M[r])%3
        nz=np.nonzero(M[:,c])[0]
        for i in nz:
            if i!=r: M[i]=(M[i]-M[i,c]*M[r])%3
        r+=1
        if r==rows: break
    out=np.zeros_like(M); out[:,order]=M
    return out[:r]
def run(N,qtt,ptgens,chgens,iters,seed=1,verbose=True):
    random.seed(seed)
    PO,TO,AZ,a0=build(N,qtt,ptgens,chgens)
    sz=np.array([len(t) for t in TO])
    G=nullspace3(AZ)
    if verbose: print("N",N,"#Torb",len(TO),"#Zorb",AZ.shape[0],"code dim",G.shape[0],flush=True)
    best=(10**9,None)
    for it in range(iters):
        order=sorted(range(len(TO)),key=lambda i: random.random()*sz[i]**0.5)
        R=rref_perm(G,order)
        # weights
        cands=[R]
        k=R.shape[0]
        for i in range(k):
            S=(R[i]+R)%3; D=(R[i]-R)%3
            cands.append(S); cands.append(D)
        C=np.vstack(cands)
        ok=(C@a0)%3!=0
        if not ok.any(): continue
        W=(C!=0)@sz
        W[~ok]=10**9
        j=int(np.argmin(W))
        if W[j]<best[0]:
            best=(int(W[j]),C[j].copy())
            if verbose: print(" it",it,"best",best[0],flush=True)
    return best,PO,TO
def expand(N,TO,c):
    n=1<<N; full=[0]*n
    for k,to in enumerate(TO):
        for T in to: full[T]=int(c[k])
    return full
