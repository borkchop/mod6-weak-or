"""Exact minimum-weight odd circuit for inconsistent (q,b) at deg q <= d:
minimise |S|, S subset of Z(b)\\{0}, |S| odd, sum_{x in S} x^m = 0 over F2 for every monomial m, 1<=deg m<=d.
(Equivalently C = S u {0} is a minimum-weight codeword of RM(N-d-1,N) through 0 inside Z(b) u {0}.)
Reads coupled.c output (lines '  b:' followed by '  INCONSISTENT'), classifies the optimum with classify_cert."""
import sys, itertools, collections
from ortools.sat.python import cp_model
from classify_cert import decompose
def zeros(N,bterms):
    Z=[]
    for x in range(1,1<<N):
        v=sum(c for m,c in bterms if x&m==m)%3
        if v==0: Z.append(x)
    return Z
def mincert(N,d,Z,exclude=()):
    mons=[m for k in range(1,d+1) for m in (sum(1<<i for i in c) for c in itertools.combinations(range(N),k))]
    md=cp_model.CpModel(); s=[md.NewBoolVar(f"s{i}") for i in range(len(Z))]
    k=md.NewIntVar(0,len(Z),"k"); md.Add(sum(s)==2*k+1)
    for m in mons:
        idx=[i for i,z in enumerate(Z) if z&m==m]
        if idx: t=md.NewIntVar(0,len(idx),""); md.Add(sum(s[i] for i in idx)==2*t)
    for E in exclude: md.Add(sum(s[i] for i,z in enumerate(Z) if z in E)<=len(E)-1)
    md.Minimize(sum(s)); sol=cp_model.CpSolver(); sol.parameters.max_time_in_seconds=300; sol.parameters.num_workers=4
    r=sol.Solve(md)
    if r not in (cp_model.OPTIMAL,cp_model.FEASIBLE): return None,None
    return [Z[i] for i in range(len(Z)) if sol.Value(s[i])], r==cp_model.OPTIMAL
if __name__=="__main__":
    d=2
    for fn in sys.argv[1:]:
        N=int(fn.split('_N')[1].split('.')[0]); L=open(fn).read().split('\n'); stats=collections.Counter()
        for i,l in enumerate(L):
            if l.startswith('  b:') and i+1<len(L) and L[i+1].startswith('  INCONSISTENT'):
                bt=[(int(t.split(':')[0],16),int(t.split(':')[1])) for t in l.split()[1:]]
                Z=zeros(N,bt); S,opt=mincert(N,d,Z)
                k,Fs=decompose(set(S)|{0}) if len(S)+1<=16 else (None,[])
                meet=None
                if k==2: meet=len(Fs[0]&Fs[1])
                if k==3: meet=tuple(sorted(len(a&b) for a,b in itertools.combinations(Fs,2)))
                stats[(len(S)+1,k,meet,opt)]+=1
                print(f'    inst {i}: min|C|={len(S)+1} flats={k} meets={meet} opt={opt} S={" ".join(hex(x)[2:] for x in S)}',flush=True)
        print(fn)
        for key,c in sorted(stats.items(),key=str): print(f"  min |C|={key[0]} #3-flats={key[1]} meets={key[2]} optimal={key[3]}: {c}")
