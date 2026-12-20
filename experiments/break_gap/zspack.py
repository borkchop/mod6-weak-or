# Disjoint zero-sum packing certificates for ternary H (columns in F_3^m).
# k pairwise-disjoint nonempty S_1..S_k with H*1_{S_i} = 0  =>  all 2^k-1 unions lie in Z(N_m(Hx)) \ 0
# (Z closed under disjoint union), a k-dim coordinate block cube; for k = dq+1 no q of degree dq exists
# (sum of q over the cube must vanish, but q=1 on the 2^k-1 nonzero points).
import itertools, random, sys
def vsum(cols,S,m): return tuple(sum(cols[i][r] for i in S)%3 for r in range(m))
def min_zero_sum(cols,avail,m,rng):
    # BFS/DP: minimal nonempty subset of avail with zero sum (random tie-breaking)
    order=list(avail); rng.shuffle(order)
    best={}  # sum -> minimal subset (tuple)
    for i in order:
        new={}
        cand=[((),)]
        for s,S in list(best.items())+[((0,)*m,())]:
            t=tuple((s[r]+cols[i][r])%3 for r in range(m)); T=S+(i,)
            if t not in best or len(T)<len(best[t]):
                if t not in new or len(T)<len(new[t]): new[t]=T
        for t,T in new.items():
            if t not in best or len(T)<len(best[t]): best[t]=T
    return best.get((0,)*m)
def pack(cols,m,k,tries=2000,seed=1):
    rng=random.Random(seed); N=len(cols); bestp=[]
    for _ in range(tries):
        avail=set(range(N)); P=[]
        while True:
            S=min_zero_sum(cols,avail,m,rng)
            if not S: break
            P.append(sorted(S)); avail-=set(S)
            if len(P)>=k: return P
        if len(P)>len(bestp): bestp=P
    return bestp
def check(cols,m,P):
    allc=set()
    for S in P:
        assert vsum(cols,S,m)==(0,)*m and S
        assert not (allc & set(S)); allc|=set(S)
    return True
def show(name,cols,m,k):
    P=pack(cols,m,k)
    ok=len(P)>=k and check(cols,m,P[:k])
    print("%-40s N=%d m=%d: %s"%(name,len(cols),m,("KILLED by %d disjoint zero-sum sets, sizes %s: %s"%(k,[len(S) for S in P[:k]],P[:k])) if ok else "no %d-packing found (best %d)"%(k,len(P))))
    return ok
if __name__=="__main__":
    E=lambda m,i:tuple(1 if r==i else 0 for r in range(m))
    # d=3 tests at N=28
    show("d=3 (a) blocks (9,9,10)", [E(3,0)]*9+[E(3,1)]*9+[E(3,2)]*10, 3, 4)
    pts=[v for v in itertools.product(range(3),repeat=3) if any(v)]
    proj=[v for v in pts if v[next(i for i in range(3) if v[i])]==1]     # 13 projective points
    cols=(proj*3)[:28]; show("d=3 (b) 13 projective pts cyclically",cols,3,4)
    rng=random.Random(7)
    for t in range(5):
        cols=[tuple(rng.randrange(3) for _ in range(3)) for _ in range(28)]
        show("d=3 (b) random ternary H #%d"%t,cols,3,4)
    # 'code-like': columns = all 26 nonzero vectors + 2 more (max diversity)
    show("d=3 (b) all 26 nonzero cols + 2",pts+[pts[0],pts[5]],3,4)
