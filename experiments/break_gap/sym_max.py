# Exact maximum N for SYMMETRIC weak-OR pairs at degree d.
# q = sum_{j=1..d} a_j C(w,j) mod 2, b = sum_{j=1..d} c_j C(w,j) mod 3.
# Pair valid on N points iff for every w in 1..N: q(w)=0 => b(w)!=0.
import itertools, sys
from math import comb
def best(d, Nmax=400):
    qs=[]
    for a in itertools.product([0,1],repeat=d):
        if not any(a): continue
        qs.append(a)
    bs=[c for c in itertools.product([0,1,2],repeat=d)]
    Q=[[sum(a[j-1]*comb(w,j) for j in range(1,d+1))%2 for w in range(Nmax+2)] for a in qs]
    B=[[sum(c[j-1]*comb(w,j) for j in range(1,d+1))%3 for w in range(Nmax+2)] for c in bs]
    bestN=0;arg=None
    for qi,qv in enumerate(Q):
        for bi,bv in enumerate(B):
            w=1
            while w<=Nmax and (qv[w]!=0 or bv[w]!=0): w+=1
            if w-1>bestN: bestN=w-1; arg=(qs[qi],bs[bi])
    return bestN,arg
for d in range(1,int(sys.argv[1])+1):
    print(d, best(d), "2d(d+1)-1 =",2*d*(d+1)-1, flush=True)
