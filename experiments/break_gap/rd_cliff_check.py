# Independent spot check of rd_cliff's weight-8 claim: for random extensions b' = b + x10*l of an N = 9 parent,
# find by brute force a 3-dim linear subspace V of F2^10 with V\0 inside Z(b') and V not inside {x10 = 0}.
# usage: python3 rd_cliff_check.py parents_file parent_index n_samples seed
import sys, random
L=open(sys.argv[1]).read().split('\n')[int(sys.argv[2])-1].split(); cs,ms=L[0],L[1]
N=9; c=[int(x) for x in cs]; pr=[(i,j) for i in range(N) for j in range(i+1,N)]; m=dict(zip(pr,map(int,ms)))
b=[(sum(c[i] for i in range(N) if x>>i&1)+sum(v for (i,j),v in m.items() if x>>i&1 and x>>j&1))%3 for x in range(1<<N)]
rng=random.Random(int(sys.argv[4]))
for s in range(int(sys.argv[3])):
    l=[rng.randrange(3) for _ in range(N+1)]  # l[0] constant, l[1..9] coefficients
    Z=set(x for x in range(1,1<<N) if b[x]==0)|set(x|(1<<N) for x in range(1<<N) if (b[x]+l[0]+sum(l[1+i] for i in range(N) if x>>i&1))%3==0)
    hit=None
    for w in (z for z in Z if z>>N&1):                # V = span(u, v, w), w uses x10
        for u in Z:
            if u>>N&1 or u^w not in Z: continue
            for v in Z:
                if v>>N&1 or v<=u: continue
                if all(t in Z for t in (v^w,u^v,u^v^w)): hit=(u,v,w); break
            if hit: break
        if hit: break
    print(f"l={l}: 3-subspace through x10 inside Z(b'): {'span(%x,%x,%x)'%hit if hit else 'NONE'}")
