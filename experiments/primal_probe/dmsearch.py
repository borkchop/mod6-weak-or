# greedy random search: max dim binary [s,k] code with no nonzero codeword weight = 0 mod M
import sys, numpy as np, random
def popcnt(a):
    a=a-((a>>1)&0x5555555555555555); a=(a&0x3333333333333333)+((a>>2)&0x3333333333333333)
    a=(a+(a>>4))&0x0F0F0F0F0F0F0F0F; return (a*0x0101010101010101)>>56
def search(s,M,tries,seed):
    rng=np.random.default_rng(seed); bestk=0
    for t in range(tries):
        C=np.zeros(1,dtype=np.uint64); k=0; fails=0
        while fails<300:
            g=np.uint64(int(rng.integers(1,1<<s)))
            new=C^g; w=popcnt(new)
            if np.any(w%M==0): fails+=1; continue
            C=np.concatenate([C,new]); k+=1; fails=0
        bestk=max(bestk,k)
    return bestk
M=int(sys.argv[1])
for s in range(int(sys.argv[2]),int(sys.argv[3])+1):
    print("M",M,"s",s,"best dim found",search(s,M,int(sys.argv[4]),s),flush=True)
