# For Z = {x in F2^N : 2^a | |x|} (zero set of the symmetric q with q=0 iff 2^a | weight),
# find the least K such that there is NO weight-only F3 dual measure m on Z with m(0)!=0
# orthogonal to all monomials of degree <= K.  Existence of such a dual at K certifies
# origin degree of Z > K, hence (K >= 2d) no b of degree d (any b, not just symmetric)
# can be nonzero on Z\{0}: else 1-b^2 (deg 2d) would equal delta_0 on Z.
import sys
from math import comb
def nullspace_mod3(rows, n):
    # returns basis of {m in F3^n : rows . m = 0}
    R=[r[:] for r in rows]; piv=[]; r=0
    for c in range(n):
        p=None
        for i in range(r,len(R)):
            if R[i][c]%3: p=i;break
        if p is None: continue
        R[r],R[p]=R[p],R[r]; inv=1 if R[r][c]%3==1 else 2
        R[r]=[(v*inv)%3 for v in R[r]]
        for i in range(len(R)):
            if i!=r and R[i][c]%3:
                f=R[i][c]; R[i]=[(R[i][j]-f*R[r][j])%3 for j in range(n)]
        piv.append(c); r+=1
    free=[c for c in range(n) if c not in piv]; basis=[]
    for f in free:
        v=[0]*n; v[f]=1
        for i,c in enumerate(piv): v[c]=(-R[i][f])%3
        basis.append(v)
    return basis
def dual_exists(N,a,K):
    W=[w for w in range(0,N+1) if w%(2**a)==0]
    rows=[[comb(N-t,w-t)%3 if w>=t else 0 for w in W] for t in range(K+1)]
    B=nullspace_mod3(rows,len(W))
    return any(v[0]%3 for v in B)
a=int(sys.argv[1]); d=int(sys.argv[2])
for N in range(4,int(sys.argv[3])+1):
    print(N, "dual (no deg-%d b for this q)"%d if dual_exists(N,a,2*d) else "-")
