import sys, itertools
N=int(sys.argv[1]); lines=open(sys.argv[2]).read().split(); c=[int(ch) for ch in lines[1]]; n=1<<N
S=[T for T in range(n) if c[T]]
fmt=lambda T: format(T,'0%db'%N)[::-1]
def rank2(vecs):
    basis=[]; 
    for v in vecs:
        for b in basis: v=min(v,v^b)
        if v: basis.append(v)
    return len(basis)
print("wt",len(S),"linear rank",rank2(S),"affine rank",rank2([T^S[0] for T in S]))
for T in S: print(fmt(T), c[T])
b=[sum(c[T]*(1 if bin(x&T).count('1')%2==0 else 2) for T in S)%3 for x in range(n)]
supp=[x for x in range(n) if b[x]]
print("supp b size",len(supp),"rank",rank2(supp), "vals", [b[x] for x in supp][:40])
