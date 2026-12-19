import sys, random, numpy as np
sys.path.insert(0,'.')
from pool import pool_isd
N=int(sys.argv[1]); tt=open(sys.argv[2]).read().strip(); qtt=[int(ch) for ch in tt]
start=open(sys.argv[3]).read().split()[1]; r=int(sys.argv[4]); rounds=int(sys.argv[5]); seed=int(sys.argv[6]); out=sys.argv[7]
n=1<<N; random.seed(seed)
cur=[T for T in range(n) if start[T]!='0']; curw=len(cur); curc={T:int(start[T]) for T in cur}
print("start",curw,flush=True)
for rd in range(rounds):
    R=random.sample([T for T in range(n) if T not in curc], r)
    Sigma=sorted(set(cur)|set(R))
    best,dim=pool_isd(N,qtt,Sigma,25,seed*1000+rd)
    if best[1] is not None and best[0]<curw:
        cur=[Sigma[k] for k in range(len(Sigma)) if best[1][k]]; curw=best[0]
        curc={Sigma[k]:int(best[1][k]) for k in range(len(Sigma)) if best[1][k]}
        print("round",rd,"improved",curw,"(pool",len(Sigma),"dim",dim,")",flush=True)
        full=['0']*n
        for T,v in curc.items(): full[T]=str(v)
        open(out,"w").write("%d\n%s\n"%(curw,''.join(full)))
print("final",curw)
