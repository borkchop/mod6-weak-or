import numpy as np
def rank3(M):
    M=np.array(M,dtype=np.int64)%3; r=0; rows,cols=M.shape
    for c in range(cols):
        piv=None
        for i in range(r,rows):
            if M[i,c]: piv=i;break
        if piv is None: continue
        M[[r,piv]]=M[[piv,r]]
        if M[r,c]==2: M[r]=(2*M[r])%3
        for i in range(rows):
            if i!=r and M[i,c]: M[i]=(M[i]-M[i,c]*M[r])%3
        r+=1
        if r==rows: break
    return r
def feasible(AZ,a0,U):
    # exists c on U: AZ[:,U]c=0, a0[U].c != 0  <=> a0[U] not in rowspace(AZ[:,U])
    if len(U)==0: return False
    sub=AZ[:,U]; r1=rank3(sub); r2=rank3(np.vstack([sub,a0[U]]))
    return r2>r1
def solve_c(AZ,a0,U):
    # find c on U (nullspace of AZ[:,U]) with a0.c!=0, brute via nullspace basis
    sub=np.array(AZ[:,U]%3,dtype=np.int64); rows,cols=sub.shape
    M=sub.copy(); piv=[]; r=0
    for c in range(cols):
        p=None
        for i in range(r,rows):
            if M[i,c]: p=i;break
        if p is None: continue
        M[[r,p]]=M[[p,r]]
        if M[r,c]==2: M[r]=(2*M[r])%3
        for i in range(rows):
            if i!=r and M[i,c]: M[i]=(M[i]-M[i,c]*M[r])%3
        piv.append(c); r+=1
    free=[c for c in range(cols) if c not in piv]
    basis=[]
    for f in free:
        v=np.zeros(cols,dtype=np.int64); v[f]=1
        for i,pc in enumerate(piv): v[pc]=(-M[i,f])%3
        basis.append(v)
    for v in basis:
        if int(a0[U]@v)%3: return v
    return None
