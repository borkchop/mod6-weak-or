"""CEGAR SAT: does a symmetric M in F3^{NxN} exist with NO three disjoint nonempty A,B,C whose Gram
matrix [1_X^T M 1_Y] vanishes?  (b(x)=x^T M x is the general quadratic F3 polynomial with b(0)=0, and a
zero-Gram triple is a 3-dim block cube in Z(b) u {0}, which kills every q of degree <= 2.)
UNSAT for N  =>  every weak-OR pair with deg q, deg b <= 2 has N' < N variables.
usage: python3 bcsat.py N [initial max block size] [triples added per round]"""
import sys, itertools, subprocess, random, time
from pysat.solvers import Cadical153
N=int(sys.argv[1]); S0=int(sys.argv[2]) if len(sys.argv)>2 else 1; K=int(sys.argv[3]) if len(sys.argv)>3 else 300
random.seed(1)
nv=[0]
def new(): nv[0]+=1; return nv[0]
ent={}
for i in range(N):
    for j in range(i,N): ent[(i,j)]=[new() for _ in range(3)]
cl=[]
for e,v in ent.items():
    cl.append(v[:]); 
    for a,b in itertools.combinations(v,2): cl.append([-a,-b])
def E(i,j): return ent[(min(i,j),max(i,j))]
formcache={}
def nonzero_lit(terms):  # terms: list of (entry, coef); returns literal y with y -> sum != 0 (mod 3)
    key=tuple(sorted(terms))
    if key in formcache: return formcache[key]
    s=[new() for _ in range(3)]; # prefix state after first term
    (e0,c0)=key[0]
    for b in range(3): cl.append([-ent[e0][b], s[(c0*b)%3]])
    for (e,c) in key[1:]:
        t=[new() for _ in range(3)]
        for a in range(3):
            for b in range(3): cl.append([-s[a],-ent[e][b],t[(a+c*b)%3]])
        s=t
    y=new(); cl.append([-y,-s[0]]); formcache[key]=y; return y
def gram_terms(X,Y):
    T={}
    if X is Y:
        for i in X: T[(i,i)]=T.get((i,i),0)+1
        for i,j in itertools.combinations(sorted(X),2): T[(i,j)]=T.get((i,j),0)+2
    else:
        for i in X:
            for j in Y: e=(min(i,j),max(i,j)); T[e]=T.get(e,0)+1
    return [(e,c%3) for e,c in T.items() if c%3]
def add_triple(A,B,C):
    ys=[]
    for X,Y in [(A,A),(B,B),(C,C),(A,B),(A,C),(B,C)]:
        t=gram_terms(X,Y if Y is not X else X) if X is not Y else gram_terms(X,X)
        if not t: continue  # form identically zero -> cannot help
        ys.append(nonzero_lit(t))
    cl.append(ys)
def bits(m): return [i for i in range(N) if m>>i&1]
# initial: all triples with block sizes <= S0
sets=[c for k in range(1,S0+1) for c in itertools.combinations(range(N),k)]
n0=0
for A,B,C in itertools.combinations(sets,3):
    if set(A)&set(B) or set(A)&set(C) or set(B)&set(C): continue
    add_triple(list(A),list(B),list(C)); n0+=1
print(f"N={N}: initial triples (sizes<={S0}) {n0}",flush=True)
sol=Cadical153(bootstrap_with=cl); added=len(cl); rnd=0; t0=time.time()
while True:
    rnd+=1
    if not sol.solve(): print(f"UNSAT after {rnd} rounds, {len(formcache)} forms, {time.time()-t0:.0f}s"); break
    m=set(sol.get_model())
    M=[[0]*N for _ in range(N)]
    for (i,j),v in ent.items():
        for b in range(3):
            if v[b] in m: M[i][j]=M[j][i]=b
    inp=''.join(str(M[i][j]) for i in range(N) for j in range(N))
    out=subprocess.run(['./bcube'],input=inp,env={'FIND':f'{N} 200000'},capture_output=True,text=True).stdout.split('\n')
    T=[tuple(map(int,l.split()[1:])) for l in out if l.startswith('T ')]
    cnt=int([l for l in out if l.startswith('COUNT')][0].split()[1])
    if rnd%10==1 or cnt==0: print(f"round {rnd}: model has {cnt} zero-Gram triples; clauses {len(cl)}; {time.time()-t0:.0f}s",flush=True)
    if cnt==0:
        print("SAT: block-cube-free M found:"); print(' '.join(''.join(map(str,row)) for row in M)); break
    # prefer small triples
    T.sort(key=lambda t: sum(bin(x).count('1') for x in t)+random.random())
    pick=T[:K//2]+random.sample(T,min(K//2,len(T)))
    for a,b,c in pick: add_triple(bits(a),bits(b),bits(c))
    for c_ in cl[added:]: sol.add_clause(c_)
    added=len(cl)
