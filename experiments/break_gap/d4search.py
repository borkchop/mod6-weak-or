# local search for long sequences in F_3^m with no k pairwise-disjoint zero-sum subsequences (exact packing test)
import itertools, random, sys
m,k,N,iters=map(int,sys.argv[1:5])
V=[v for v in itertools.product(range(3),repeat=m)]
def maxpack(cols,need):
    n=len(cols); zs=[]
    sums={}
    for mask in range(1,1<<n):
        low=(mask&-mask).bit_length()-1; prev=mask&(mask-1)
        s=tuple((sums.get(prev,(0,)*m)[r]+cols[low][r])%3 for r in range(m)); sums[mask]=s
        if not any(s): zs.append(mask)
    # keep minimal zero-sum masks only
    zs.sort(key=lambda x:bin(x).count('1'))
    mins=[]
    for z in zs:
        if not any((z&w)==w for w in mins): mins.append(z)
    def rec(need,used,start):
        if need==0: return True
        for i in range(start,len(mins)):
            if not mins[i]&used and rec(need-1,used|mins[i],i+1): return True
        return False
    return rec(need,0,0)
rng=random.Random(int(sys.argv[5]) if len(sys.argv)>5 else 1); found=0
for t in range(iters):
    cols=[rng.choice(V) for _ in range(N)]
    if not maxpack(cols,k): print("FOUND sequence with no %d disjoint zero-sums:"%k,cols); found+=1; break
print("m=%d k=%d N=%d: %d random sequences tried, found=%d"%(m,k,N,t+1,found))
