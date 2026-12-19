import sys
sys.path.insert(0,'.')
from oisd import *
from qgen import tt_from_monos, bent
N=int(sys.argv[1]); m=N//2; iters=int(sys.argv[2]); mode=sys.argv[3] if len(sys.argv)>3 else "cyc"
qtt=[int(ch) for ch in tt_from_monos(N,bent(N))]
def blockperm(z,perm):
    out=0
    for i in range(m):
        out|=((z>>(2*i))&3)<<(2*perm[i])
    return out
cyc=[(i+1)%m for i in range(m)]
def swapall(z):
    return ((z&0x5555555555)<<1)|((z>>1)&0x5555555555)
gens=[lambda z: blockperm(z,cyc)]
if mode=="cycswap": gens.append(swapall)
# the dual action of a permutation matrix is the same permutation
best,PO,TO=run(N,qtt,gens,gens,iters)
full=expand(N,TO,best[1])
open("w_bentcyc%d.txt"%N,"w").write("%d\n%s\n"%(best[0],''.join(map(str,full))))
open("bent%d.tt"%N,"w").write(''.join(map(str,qtt)))
