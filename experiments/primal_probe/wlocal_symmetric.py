import itertools,sys
from math import comb
def best(M,w,Nmax):
    bestN=0;arg=None
    for N in range(Nmax,0,-1):
        odd=[[sum(comb(t,i)*comb(N-t,j-i) for i in range(1,j+1,2)) for j in range(1,w+1)] for t in range(N+1)]
        for co in itertools.product(range(M),repeat=w):
            if all(sum(co[j]*odd[t][j] for j in range(w))%M for t in range(1,N+1)):
                return N,co
    return 0,None
w=int(sys.argv[1])
for M in map(int,sys.argv[2:]): print(w,M,best(M,w,4*M))
