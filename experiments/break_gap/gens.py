# gens.py N "c1 c2 ..." : one generator = product of cycles over consecutive point ranges of given lengths
# (lengths 1 = fixed points). Diagonal action: all cycles advanced simultaneously.
import sys
N=int(sys.argv[1]); lens=list(map(int,sys.argv[2].split()))
assert sum(lens)==N
img=[];s=0
for L in lens:
    img+= [s+((i+1)%L) for i in range(L)]; s+=L
print(",".join(map(str,img)))
