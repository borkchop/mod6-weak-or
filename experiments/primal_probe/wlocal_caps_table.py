from math import comb
def S(w,t):  # sum over Sigma subset range t of (w-|S|)_+
    return sum(comb(t,j)*(w-j) for j in range(min(w,t+1)))
def degA(w,k,t): return sum(comb(t,j)*(2**(k-j)-1) for j in range(min(w,t+1)) if j<=k)
def degB(w,r,t): return S(w,t)*(3**r-1)
def capA(w,k,r):
    m=w*(3**r-1)+1; return sum(degA(w,k,t)+1 for t in range(m))-1
def capB(w,k,r):
    m=2**k; return sum(degB(w,r,t)+1 for t in range(m))-1
def capk1(w,r): return 2*w*(3**r-1)+1
for w in (2,3,4):
  print("w=",w)
  for M,k,r in [(6,1,1),(12,2,1),(18,1,2),(24,3,1),(36,2,2),(48,4,1),(54,1,3),(72,3,2),(96,5,1)]:
    c=[capA(w,k,r),capB(w,k,r)]+([capk1(w,r)] if k==1 else [])
    print(" M=%d A=%d B=%d best=%d  w^w*M^((w+1)/2)=%.0f sym3=%d"%(M,c[0],c[1],min(c),w**w*M**((w+1)/2),3*M-2**(k+1)-1))
