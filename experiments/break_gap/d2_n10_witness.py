# d=2, N=10 weak-OR pair beating the symmetric maximum 8.
# q = OR(parity(A), parity(B)) = pA + pB + pA*pB over F2 (degree 2), A={0..4}, B={5..9}.
# b: 2-block symmetric F3 quadratic found by exhaustive search over its 5 coefficients;
# verified by direct multilinear evaluation on all 2^10 points.
import itertools
from math import comb
A=range(5);B=range(5,10);N=10
mons=[(1,0),(0,1),(2,0),(1,1),(0,2)]
def qv(x):
    a=sum(x>>i&1 for i in A)%2; b=sum(x>>i&1 for i in B)%2
    return (a+b+a*b)%2
def bv_block(c,x):
    wa=sum(x>>i&1 for i in A); wb=sum(x>>i&1 for i in B)
    return sum(cc*comb(wa,i)*comb(wb,j) for cc,(i,j) in zip(c,mons))%3
sols=[c for c in itertools.product(range(3),repeat=5) if any(c) and all(qv(x) or bv_block(c,x) for x in range(1,1<<N))]
print("2-block b solutions:",len(sols)); c=sols[0]; print("coefficients on C(wA,i)C(wB,j) for",mons,":",c)
# expand to explicit multilinear monomials and re-verify independently
terms={}
for cc,(i,j) in zip(c,mons):
    for S in itertools.combinations(A,i):
        for T in itertools.combinations(B,j):
            terms[S+T]=(terms.get(S+T,0)+cc)%3
qterms=[(i,) for i in range(N)]+[(i,j) for i in A for j in B]   # pA+pB+pA*pB multilinear over F2
bad=0
for x in range(1,1<<N):
    q=sum(all(x>>i&1 for i in T) for T in qterms)%2
    b=sum(cc for T,cc in terms.items() if all(x>>i&1 for i in T))%3
    if q==0 and b==0: bad+=1
print("degrees: q",max(map(len,qterms)),"b",max(len(T) for T in terms if terms[T]),"| violations on all 1023 nonzero points:",bad)
