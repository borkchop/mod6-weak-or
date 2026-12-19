# SAT: does a binary [N+t, N] code exist with no nonzero codeword weight divisible by M?
# WLOG generator = [I_N | T^t], T rows = extra columns T_1..T_t in F_2^N.
# Condition: for every x != 0, |x| + #{i : T_i . x = 1} not in M*Z.
import sys, time, itertools
from pysat.solvers import Cadical153
from pysat.formula import IDPool
def solve(M,N,t,timeout=None,lex=True,allowed=None):
    if allowed is None: allowed=set(range(1,M))
    pool=IDPool(); cl=[]
    T=[[pool.id(('T',i,j)) for j in range(N)] for i in range(t)]
    y={}
    for i in range(t):
        for x in range(1,1<<N):
            low=(x&-x).bit_length()-1; rest=x&(x-1)
            if rest==0: y[i,x]=T[i][low]; continue
            a=y[i,rest]; b=T[i][low]; v=pool.id(('y',i,x)); y[i,x]=v
            cl+=[[-v,a,b],[-v,-a,-b],[v,-a,b],[v,a,-b]]
    for x in range(1,1<<N):
        w=bin(x).count('1')
        bad=[k for k in range(0,t+1) if (w+k)%M not in allowed]
        if not bad: continue
        kmax=max(bad)+1
        # c[i][k] <-> at least k of y[0..i-1]
        prev={0:True}
        for k in range(1,kmax+1): prev[k]=False
        for i in range(t):
            cur={0:True}
            yi=y[i,x]
            for k in range(1,kmax+1):
                pk=prev[k]; pk1=prev[k-1]
                if pk is True or (pk1 is True and False): cur[k]=True; continue
                v=pool.id(('c',x,i,k)); cur[k]=v
                # v <-> pk or (pk1 and yi)
                if pk is not False: cl.append([-pk,v])
                if pk1 is True: cl.append([-yi,v])
                elif pk1 is not False: cl.append([-pk1,-yi,v])
                # v -> pk or pk1 ; v -> pk or yi
                c1=[-v]+([pk] if pk is not False else [])+([pk1] if pk1 not in (False,True) else [])
                if pk1 is not True: cl.append(c1)
                cl.append([-v]+([pk] if pk is not False else [])+[yi])
            prev=cur
        for k in bad:
            a=prev[k]; b=prev[k+1]
            # forbid count==k : not(a and not b)
            if a is True and b is False: return ('UNSAT-trivial',None)
            c=[]
            if a is not True: c.append(-a)
            if b is not False: c.append(b)
            cl.append(c)
    if lex:  # rows nondecreasing as integers (MSB = bit N-1)
        for i in range(t-1):
            # eq[j]: rows i,i+1 equal on bits > j
            eqv=None
            for j in reversed(range(N)):
                a=T[i][j]; b=T[i+1][j]
                pre=[] if eqv is None else [-eqv]
                cl.append(pre+[-a,b])   # if equal above, a<=b
                if j>0:
                    e=pool.id(('eq',i,j))
                    # e -> eqv and (a<->b)   (only need e implied by equal: e <- eqv & a==b)
                    cl.append(pre+[-a,-b,e] if True else []); cl.append(pre+[a,b,e])
                    eqv=e
    s=Cadical153(bootstrap_with=cl)
    r=s.solve()
    model=s.get_model() if r else None
    s.delete()
    if not r: return ('UNSAT',None)
    cols=[sum((1<<j) for j in range(N) if model[T[i][j]-1]>0) for i in range(t)]
    return ('SAT',cols)
def verify(M,N,cols,allowed=None):
    if allowed is None: allowed=set(range(1,M))
    for x in range(1,1<<N):
        w=bin(x).count('1')+sum(bin(x&c).count('1')&1 for c in cols)
        if w%M not in allowed: return False
    return True
if __name__=="__main__":
    M=int(sys.argv[1]); N=int(sys.argv[2]); t0=int(sys.argv[3]); t1=int(sys.argv[4])
    # optional 5th arg: allowed residues mod M, e.g. "1-4" or "4,8"
    allowed=None
    if len(sys.argv)>5:
        allowed=set()
        for part in sys.argv[5].split(','):
            if '-' in part: lo,hi=map(int,part.split('-')); allowed|=set(range(lo,hi+1))
            else: allowed.add(int(part))
    for t in range(t0,t1+1):
        st=time.time(); r,cols=solve(M,N,t,allowed=allowed)
        msg="M=%d N=%d t=%d (length %d): %s  %.1fs"%(M,N,t,N+t,r,time.time()-st)
        if cols: msg+="  verified=%s cols=%s"%(verify(M,N,cols,allowed),cols)
        print(msg,flush=True)
        if r=='SAT': break
