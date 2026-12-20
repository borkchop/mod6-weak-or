"""Exact minimum odd circuit, by increasing weight: for w = 12, 14, 16, ... (|C| = |S u {0}|) decide whether
some S subset Z(b)\\{0} with |S| = w-1 has sum_{x in S} x^m = 0 for all monomials 1 <= deg m <= d.
For subspace-free b weight 8 is impossible and RM(N-3,N) has no weights 10 (and none in (8,16) except 12, 14),
so the first feasible w is the minimum.  Optimality is certified by INFEASIBLE at every smaller even w."""
import sys, itertools, collections
from ortools.sat.python import cp_model
from mincert import zeros
from classify_cert import decompose
def feasible(N,d,Z,w,tl=600):
    mons=[sum(1<<i for i in c) for k in range(1,d+1) for c in itertools.combinations(range(N),k)]
    md=cp_model.CpModel(); s=[md.NewBoolVar("") for _ in Z]; md.Add(sum(s)==w-1)
    for m in mons:
        idx=[i for i,z in enumerate(Z) if z&m==m]
        if idx: t=md.NewIntVar(0,len(idx),""); md.Add(sum(s[i] for i in idx)==2*t)
    md.AddHint(s[0],1)
    sol=cp_model.CpSolver(); sol.parameters.max_time_in_seconds=tl; sol.parameters.num_workers=4
    r=sol.Solve(md)
    if r in (cp_model.OPTIMAL,cp_model.FEASIBLE): return [Z[i] for i in range(len(Z)) if sol.Value(s[i])]
    return None if r==cp_model.INFEASIBLE else 'TIMEOUT'
def run(fn,d=2,only=None):
    N=int(fn.split('_N')[1].split('.')[0].split('_')[0]); L=open(fn).read().split('\n'); stats=collections.Counter(); out=[]
    for i,l in enumerate(L):
        if not(l.startswith('  b:') and i+1<len(L) and L[i+1].startswith('  INCONSISTENT')): continue
        if only is not None and i not in only: continue
        bt=[(int(t.split(':')[0],16),int(t.split(':')[1])) for t in l.split()[1:]]; Z=zeros(N,bt)
        w=12; S=None; note=''
        while w<=2*len(Z):
            S=feasible(N,d,Z,w)
            if S=='TIMEOUT': note='timeout@%d'%w; S=None; break
            if S: break
            w+=2
        if S is None: print(f"inst {i}: {note}",flush=True); stats[('?',note)]+=1; continue
        k,Fs=decompose(set(S)|{0}) if w<=16 else (None,[])
        meet=None
        if k==2: meet=len(Fs[0]&Fs[1])
        if k==3: meet=tuple(sorted(len(a&b) for a,b in itertools.combinations(Fs,2)))
        stats[(w,k,meet)]+=1
        print(f"inst {i}: min|C|={w} (certified) |Z\\0|={len(Z)} flats={k} meets={meet} S={' '.join(hex(x)[2:] for x in S)}",flush=True)
        out.append((i,N,bt,Z,S))
    print(fn)
    for key,c in sorted(stats.items(),key=str): print(f"  {key}: {c}")
    return out
if __name__=="__main__":
    for fn in sys.argv[1:]: run(fn)
