# Classify zero sets Z(G) ⊆ F3^m (m <= 3) of quadratics G with G(0) = 0, modulo GL(m, F3).
# Validity of b = G(Hx) depends only on Z(G).  For each class record the least rank r of the quadratic part
# over all G with that zero set, and m_eff = least rank of [S; a] (number of F3 linear forms needed).
# Translation-invariant zero sets are dropped (they come from a smaller m).
import itertools, numpy as np, sys
def rank3(M):
    M=[list(r) for r in M]; r=0; rows=len(M); cols=len(M[0]) if rows else 0
    for c in range(cols):
        p=next((i for i in range(r,rows) if M[i][c]%3),None)
        if p is None: continue
        M[r],M[p]=M[p],M[r]; inv=M[r][c]%3  # inverse of 1 is 1, of 2 is 2
        M[r]=[(v*inv)%3 for v in M[r]]
        for i in range(rows):
            if i!=r and M[i][c]%3:
                f=M[i][c]; M[i]=[(M[i][k]-f*M[r][k])%3 for k in range(cols)]
        r+=1
    return r
def classify(m):
    pts=list(itertools.product(range(3),repeat=m))  # tuple t, index sum t[k]3^k
    idx=lambda t: sum(t[k]*3**k for k in range(m))
    pts=sorted(pts,key=idx); P=len(pts)
    mons=[(i,) for i in range(m)]+[(i,j) for i in range(m) for j in range(i,m)]
    info={}
    for coef in itertools.product(range(3),repeat=len(mons)):
        a=[0]*m; S=[[0]*m for _ in range(m)]
        for c,mo in zip(coef,mons):
            if len(mo)==1: a[mo[0]]=c
            elif mo[0]==mo[1]: S[mo[0]][mo[0]]=c
            else: S[mo[0]][mo[1]]=S[mo[1]][mo[0]]=(2*c)%3
        mask=0
        for t in pts:
            v=sum(a[i]*t[i] for i in range(m))+sum(S[i][j]*t[i]*t[j] for i in range(m) for j in range(m))
            if v%3==0: mask|=1<<idx(t)
        r=rank3(S); me=rank3(S+[a])
        if mask not in info or (r,me)<info[mask]: info[mask]=(r,me)
    # GL(m,3) as point permutations
    gl=[]
    for ent in itertools.product(range(3),repeat=m*m):
        A=[ent[i*m:(i+1)*m] for i in range(m)]
        if rank3(A)<m: continue
        gl.append([idx(tuple(sum(A[i][k]*t[k] for k in range(m))%3 for i in range(m))) for t in pts])
    gl=np.array(gl)  # gl[g][p] = image of point p
    pw=(np.int64(1)<<np.arange(P,dtype=np.int64))
    trans=np.array([[idx(tuple((pts[p][k]+pts[v][k])%3 for k in range(m))) for p in range(P)] for v in range(P)])
    classes={}
    for mask,(r,me) in info.items():
        z=np.array([(mask>>p)&1 for p in range(P)])
        # translation-invariant?
        if (z[trans[1:]]==z[None,:]).all(axis=1).any(): continue
        imgs=np.zeros((len(gl),P),dtype=np.int64); imgs[np.arange(len(gl))[:,None],gl]=z[None,:]
        canon=int((imgs*pw[None,:]).sum(axis=1).min())
        c=classes.setdefault(canon,[canon,r,me,bin(mask).count('1')])
        if (r,me)<(c[1],c[2]): c[1],c[2]=r,me
    return sorted(classes.values(),key=lambda c:(c[1],c[2],c[3]))
if __name__=='__main__':
    for m in map(int,sys.argv[1:]):
        for canon,r,me,sz in classify(m):
            print(m, format(canon,'x'), r, me, sz)
