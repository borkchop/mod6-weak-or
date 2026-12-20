# b = N_2(Q1(x),Q2(x)) = Q1^2 + Q2^2 over F_3 (anisotropic, degree 4), Z(b) = {Q1 = Q2 = 0}.
# Search for k pairwise-disjoint blocks S_1..S_k with Q_j(S_i) = 0 and B_j(S_i,S_l) = 0 (j = 1,2), where
# Q(S u T) = Q(S) + Q(T) + B(S,T) for disjoint S,T.  Then every union of blocks is a zero of b:
# a k-dim coordinate block cube in Z(b); k = 5 kills every degree-4 q.  Certificate re-verified by
# direct evaluation of b on all 2^k - 1 unions.
import random, itertools, sys
N=37; k=5
def legendre(a,p):
    a%=p
    if a==0: return 0
    return 1 if pow(a,(p-1)//2,p)==1 else -1
def Qval(Q,S):
    a,c=Q; return (sum(a[i] for i in S)+sum(c[i][j] for i,j in itertools.combinations(sorted(S),2)))%3
def Bval(Q,S,T):
    return sum(Q[1][i][j] for i in S for j in T)%3
def randQ(rng):
    a=[rng.randrange(3) for _ in range(N)]; c=[[0]*N for _ in range(N)]
    for i,j in itertools.combinations(range(N),2): c[i][j]=c[j][i]=rng.randrange(3)
    return (a,c)
def search(Qs,rng,maxsize=7,tries=400000):
    blocks=[]; used=set()
    for t in range(k):
        free=[i for i in range(N) if i not in used]; ok=None
        for _ in range(tries):
            s=rng.randint(1,maxsize); S=rng.sample(free,s)
            if all(Qval(Q,S)==0 for Q in Qs) and all(Bval(Q,S,T)==0 for Q in Qs for T in blocks): ok=S;break
        if ok is None: return blocks
        blocks.append(sorted(ok)); used|=set(ok)
    return blocks
def verify(Qs,blocks):
    for r in range(1,len(blocks)+1):
        for comb in itertools.combinations(blocks,r):
            U=[i for B in comb for i in B]
            if any(Qval(Q,U) for Q in Qs): return False
    return True
if __name__=="__main__":
    rng=random.Random(5)
    fams=[]
    for t in range(4): fams.append(("random Q1,Q2 #%d"%t,[randQ(rng),randQ(rng)]))
    # Paley-type: c_ij = legendre(i-j,37) mapped to F_3 (37 = 1 mod 4 so symmetric)
    cP=[[ (legendre(i-j,37))%3 if i!=j else 0 for j in range(N)] for i in range(N)]
    fams.append(("Q1=Paley(37) pairs, Q2=e1+e2",[([0]*N,cP),([1]*N,[[1 if i!=j else 0 for j in range(N)] for i in range(N)])]))
    cP2=[[ (legendre(i-j,37)*legendre(i+j+1,37))%3 if i!=j else 0 for j in range(N)] for i in range(N)]
    fams.append(("Q1=Paley, Q2=twisted Paley, a=1",[([1]*N,cP),([1]*N,cP2)]))
    for name,Qs in fams:
        bl=search(Qs,rng)
        v=len(bl)==k and verify(Qs,bl)
        print("%-34s N=%d: %s"%(name,N,("KILLED: 5-dim block cube in Z(b), block sizes %s (all 31 unions re-verified): %s"%([len(B) for B in bl],bl)) if v else "only %d blocks found"%len(bl)),flush=True)
    
