import sys,random,subprocess
# brute-force count of V with wt(V)=0 mod M for random circulant code; compare with circ DP via a tiny harness
N,L,W,M=int(sys.argv[1]),int(sys.argv[2]),4,24
random.seed(int(sys.argv[3]))
pats=[u for u in range(1,1<<L) if u&1 and bin(u).count('1')<=W]
a={p:random.randrange(M) for p in pats}
cols=[]
for i in range(N):
    for p,c in a.items():
        T=0
        for j in range(L):
            if p>>j&1: T|=1<<((i+j)%N)
        cols.append((T,c))
cnt=0
for V in range(1<<N):
    w=sum(c for T,c in cols if bin(T&V).count('1')&1)
    if w%M==0: cnt+=1
print("brute count0",cnt, "coefs"," ".join("%x:%d"%(p,c) for p,c in a.items()))
