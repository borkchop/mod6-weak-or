# G-invariant witness search for q = Tr(xy) on GF(2^m)^2
import sys, itertools, numpy as np
from f3lin import feasible, solve_c
m=int(sys.argv[1]); frob=int(sys.argv[2]) if len(sys.argv)>2 else 1
polys={2:0b111,3:0b1011,4:0b10011,5:0b100101,6:0b1000011,7:0b10000011}
P=polys[m]; F=1<<m
def mul(a,b):
    r=0
    while b:
        if b&1: r^=a
        b>>=1; a<<=1
        if a&F: a^=P
    return r
MT=[[mul(a,b) for b in range(F)] for a in range(F)]
tr=[0]*F
for a in range(F):
    t=a; s=0
    for _ in range(m): s^=t; t=MT[t][t]
    tr[a]=s
assert all(t in (0,1) for t in tr)
inv=[0]*F
for a in range(1,F):
    for b in range(1,F):
        if MT[a][b]==1: inv[a]=b
g=next(a for a in range(2,F) if len({pow_ for pow_ in [None]})>=0 and all(True for _ in [0]) and (lambda a: len(set(( lambda : [0])()))>0)(a))
# find primitive element
def order(a):
    k=1;t=a
    while t!=1: t=MT[t][a]; k+=1
    return k
g=next(a for a in range(2,F) if order(a)==F-1) if F>2 else 1
n=F*F
pts=[(x,y) for x in range(F) for y in range(F)]
enc=lambda x,y: x|(y<<m)
def act_pt(z,a,fr):
    x,y=z&(F-1),z>>m
    x,y=MT[a][x],MT[inv[a]][y]
    for _ in range(fr): x,y=MT[x][x],MT[y][y]
    return enc(x,y)
def act_ch(z,a,fr):
    u,v=z&(F-1),z>>m
    u,v=MT[inv[a]][u],MT[a][v]
    for _ in range(fr): u,v=MT[u][u],MT[v][v]
    return enc(u,v)
gens=[(g,0)]+([(1,1)] if frob else [])
def orbits(act):
    seen=[-1]*n; orbs=[]
    for z in range(n):
        if seen[z]>=0: continue
        orb=[z]; seen[z]=len(orbs); i=0
        while i<len(orb):
            for (a,fr) in gens:
                w=act(orb[i],a,fr)
                if seen[w]<0: seen[w]=len(orbs); orb.append(w)
            i+=1
        orbs.append(orb)
    return orbs
PO=orbits(act_pt); TO=orbits(act_ch)
q=lambda z: tr[MT[z&(F-1)][z>>m]]
chi=lambda T,z: 1 if tr[MT[T&(F-1)][z&(F-1)]^MT[T>>m][z>>m]]==0 else 2
Zorbs=[o for o in PO if q(o[0])==0 and o[0]!=0]
AZ=np.array([[sum(chi(T,o[0]) for T in to)%3 for to in TO] for o in Zorbs],dtype=np.int64)
a0=np.array([len(to)%3 for to in TO],dtype=np.int64)
sizes=[len(to) for to in TO]
print("m",m,"N",2*m,"#pt orbits",len(PO),"#Z orbits",len(Zorbs),"#T orbits",len(TO),"sizes",sorted(sizes))
best=None
idx=sorted(range(len(TO)),key=lambda i:sizes[i])
K=len(TO)
if K<=24:
    for mask in range(1,1<<K):
        U=[i for i in range(K) if mask>>i&1]; w=sum(sizes[i] for i in U)
        if best and w>=best[0]: continue
        if feasible(AZ,a0,U): best=(w,U)
else:
    import random
    random.seed(1)
    for trial in range(int(sys.argv[3]) if len(sys.argv)>3 else 200):
        U=list(range(K)); random.shuffle(U)
        for i in list(U):
            V=[j for j in U if j!=i]
            if feasible(AZ,a0,V): U=V
        w=sum(sizes[i] for i in U)
        if not best or w<best[0]: best=(w,U); print("trial",trial,"wt",w,flush=True)
print("BEST invariant witness weight",best[0],"orbit sizes",[sizes[i] for i in best[1]])
