# Independent check of a d = 2 pair for given b (c, m strings as in rd_highrank): solve q over F2 by
# Gaussian elimination (numpy-free), then brute-force Z(q) ∩ Z(b) = {0} on all 2^N points.
import sys, itertools
N=int(sys.argv[1]); cs=sys.argv[2]; ms=sys.argv[3]
c=[int(ch) for ch in cs]; pairs=[(i,j) for i in range(N) for j in range(i+1,N)]; m=dict(zip(pairs,map(int,ms)))
def b(x): return (sum(c[i] for i in range(N) if x>>i&1)+sum(v for (i,j),v in m.items() if x>>i&1 and x>>j&1))%3
mons=[(i,) for i in range(N)]+pairs
def row(x): return sum(1<<k for k,mo in enumerate(mons) if all(x>>i&1 for i in mo))
Z=[x for x in range(1,1<<N) if b(x)==0]
piv={}  # pivot bit -> (row, rhs)
for x in Z:
    r,rhs=row(x),1
    while r:
        p=r.bit_length()-1
        if p not in piv: piv[p]=(r,rhs); break
        r^=piv[p][0]; rhs^=piv[p][1]
    if r==0 and rhs: print("INCONSISTENT"); sys.exit(1)
q=[0]*len(mons)
for p in sorted(piv):  # back-substitute from low pivots up (row's other bits are below its pivot)
    r,rhs=piv[p]; v=rhs
    for k in range(p):
        if r>>k&1: v^=q[k]
    q[p]=v
qx=lambda x: sum(q[k] for k,mo in enumerate(mons) if all(x>>i&1 for i in mo))&1
bad=[x for x in range(1,1<<N) if qx(x)==0 and b(x)==0]
print(f"N={N} |Z(b)\\0|={len(Z)} q monomials={sum(q)} violations={len(bad)}")
