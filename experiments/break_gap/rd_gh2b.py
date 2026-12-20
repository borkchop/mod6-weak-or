# Convert DUMPed column multisets (from rd_lowrank) of b = G(Hx) into multilinear coefficients "c m" for rd_highrank stdin.
# c_i = G(h_i), m_ij = G(h_i + h_j) - G(h_i) - G(h_j).  G is given by its zero mask only, so we take as G the
# representative found by brute force (or G=digits as 3rd argument): any quadratic with G(0)=0 and that zero set (validity depends on Z only;
# ranks of b may depend on the representative, so all representatives are tried and the least rmin is kept downstream).
import sys, itertools
m=int(sys.argv[1]); mask=int(sys.argv[2],16); P=3**m
pts=sorted(itertools.product(range(3),repeat=m),key=lambda t:sum(t[k]*3**k for k in range(m)))
mons=[(i,) for i in range(m)]+[(i,j) for i in range(m) for j in range(i,m)]
reps=[]
def poly(coef): return lambda t:sum(c*(t[mo[0]] if len(mo)==1 else t[mo[0]]*t[mo[1]]) for c,mo in zip(coef,mons))%3
if len(sys.argv)>3 and sys.argv[3].startswith('G='):   # G given directly: digits a_i then q_ij (i <= j), as rd_m4classes
    reps=[poly([int(ch) for ch in sys.argv[3][2:]])]
    assert sum(1<<i for i,t in enumerate(pts) if reps[0](t)==0)==mask, 'G does not have the given zero set'
for coef in (itertools.product(range(3),repeat=len(mons)) if not reps else []):
    f=lambda t:sum(c*(t[mo[0]] if len(mo)==1 else t[mo[0]]*t[mo[1]]) for c,mo in zip(coef,mons))%3
    if sum(1<<i for i,t in enumerate(pts) if f(t)==0)==mask: reps.append(f)
    if len(reps)>=int(sys.argv[3]) if len(sys.argv)>3 else 0: break
for line in sys.stdin:
    if not line[0].isdigit() or 'm=' in line: continue
    cols=[pts[int(v)] for v in line.split()]; N=len(cols)
    add=lambda a,b:tuple((x+y)%3 for x,y in zip(a,b))
    for G in reps:
        c=''.join(str(G(h)) for h in cols)
        mm=''.join(str((G(add(cols[i],cols[j]))-G(cols[i])-G(cols[j]))%3) for i in range(N) for j in range(i+1,N))
        print(c,mm)
