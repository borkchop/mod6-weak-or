"""Weight-20 minimum certificate at N=7: fewest 3-flats whose symmetric difference is C.
3 flats is impossible: if C = F1^F2^F3 with |C| = 20 then 24 - 2P + 4T = 20 (P = sum of pairwise
intersections, T = triple), and |Fi n C| = 8 - (|Fi n Fj| + |Fi n Fk|) + 2T >= 6 + T >= 6, so every Fi is
spanned by 4 affinely independent points of C -- the candidate list below is exhaustive.  4 flats: found."""
import itertools
from classify_cert import flat
S=[int(t,16) for t in "1 5 7 d 13 16 1f 2b 2d 2f 3d 45 56 5b 5c 63 6a 6b 76".split()]
C=frozenset(S)|{0}
cand={}
for q in itertools.combinations(sorted(C),4):
    F=flat(list(q))
    if F is not None: cand[F]=len(F&C)
fl=list(cand); print("candidate 3-flats (>=4 aff-indep pts of C):",len(fl), "max |F n C|:",max(cand.values()))
def isflat(R):
    if len(R)!=8: return False
    r=list(R); b=r[0]; T={x^b for x in r}; return all((x^y) in T for x in T for y in T)
hits3=[]
for F1,F2 in itertools.combinations(fl,2):
    R=C^F1^F2
    if isflat(R): hits3.append((F1,F2,R))
print("3-flat decompositions found:",len(hits3))
# 4 flats: C ^ F1 ^ F2 must be a weight-<=16 Delta of two 3-flats; check via weight-12/14/16 pair test
if not hits3:
    allfl=set()
    # all 3-flats of F2^7
    subs=set()
    for u,v,w in itertools.combinations(range(1,128),3):
        sp={0}
        for g in (u,v,w):
            if g in sp: break
            sp|={s^g for s in sp}
        if len(sp)==8: subs.add(frozenset(sp))
    for V in subs:
        for t in range(128): allfl.add(frozenset(t^x for x in V))
    allfl=list(allfl); idx={F:i for i,F in enumerate(allfl)}
    # pair sums of two flats with given intersection give R; store R->pair for |R| in 12,14,16
    import collections
    n4=0; ex=None
    for F1,F2 in itertools.combinations(fl,2):
        R=C^F1^F2
        if len(R) not in (12,14,16): continue
        # R = F3 ^ F4 ? choose 4 pts of R generating F3 with |F3 n R|>=4
        Rs=sorted(R)
        for q in itertools.combinations(Rs,4):
            F3=flat(list(q))
            if F3 is None: continue
            if isflat(R^F3): ex=(F1,F2,F3,R^F3); break
        if ex: break
    print("4-flat decomposition:", "found" if ex else "none among candidate pairs")
    if ex:
        print(" sizes |F n C|:",[len(F&C) for F in ex]," pairwise meets:",[len(A&B) for A,B in itertools.combinations(ex,2)])
