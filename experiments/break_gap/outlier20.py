"""Inspect the weight-20 minimum certificate at N=7 (runs/coupled_rand_N7.txt, instance line 11)."""
import itertools
from ortools.sat.python import cp_model
from mincert import zeros
N=7
L=open('runs/coupled_rand_N7.txt').read().split('\n')
bt=[(int(t.split(':')[0],16),int(t.split(':')[1])) for t in L[11].split()[1:]]
Z=set(zeros(N,bt))
S=[int(t,16) for t in "1 5 7 d 13 16 1f 2b 2d 2f 3d 45 56 5b 5c 63 6a 6b 76".split()]
C=set(S)|{0}; assert set(S)<=Z and len(C)==20
print("b =", ' + '.join(f"{c}*x{''.join(str(i+1) for i in range(N) if m>>i&1)}" for m,c in bt))
print("|Z(b)\\0| =",len(Z))
# ANF degree of indicator of C (C in RM(4,7) iff deg <= 4; in RM(3,7) iff deg <= 3)
f=[1 if x in C else 0 for x in range(1<<N)]
a=f[:]
for i in range(N):
    for x in range(1<<N):
        if x>>i&1: a[x]^=a[x^(1<<i)]
deg=max(bin(m).count('1') for m in range(1<<N) if a[m]); print("ANF degree of 1_C =",deg)
for k in (2,3):
    ok=all(sum(1 for x in C if x&m==m)%2==0 for kk in range(k+1) for m in (sum(1<<i for i in c) for c in itertools.combinations(range(N),kk)))
    print(f"C orthogonal to RM({k},7): {ok}")
# affine rank
def rank(vs):
    B=[]
    for v in vs:
        for u in B: v=min(v,v^u)
        if v: B.append(v)
    return len(B)
print("linear rank of C:",rank(list(C)),"affine dim:",rank([x^S[0] for x in C]))
print("weights of S:",sorted(bin(x).count('1') for x in S))
# all 3-flats of F2^7
subs=set()
for u,v,w in itertools.combinations(range(1,1<<N),3):
    sp={0}
    for g in (u,v,w):
        if g in sp: break
        sp|={s^g for s in sp}
    if len(sp)==8: subs.add(frozenset(sp))
flats=set()
for V in subs:
    for t in range(1<<N): flats.add(frozenset(t^x for x in V))
flats=list(flats); print("3-flats in F2^7:",len(flats))
# 4-flat Delta 3-flat?
subs4=set()
found=None
for V in subs:
    for g in range(1,1<<N):
        if g in V: continue
        W=frozenset(V|{x^g for x in V}); subs4.add(W)
for W in subs4:
    for t in range(1<<N):
        F4=frozenset(t^x for x in W); R=F4^C
        if len(R)==8 and R in set(flats[:0]) : pass
        if len(R)==8:
            r=list(R); bb=r[0]; T={x^bb for x in r}
            if all((x^y) in T for x in T for y in T): found=(F4,R); break
    if found: break
print("C = 4-flat Delta 3-flat:", "yes, |F4 n F3| = %d"%len(found[0]&found[1]) if found else "no")
# Minimum number of 3-flats: see outlier20_decomp.py (3 impossible, 4 achieved).
