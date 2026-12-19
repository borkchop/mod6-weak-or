import sys
from collections import Counter
N=int(sys.argv[1]); tt=open(sys.argv[2]).read().strip(); lines=open(sys.argv[3]).read().split(); c=[int(ch) for ch in lines[1]]; n=1<<N
S=[T for T in range(n) if c[T]]
cnt=Counter()
for x in range(n):
    w1=sum(1 for T in S if c[T]==1 and bin(x&T).count('1')%2)
    w2=sum(1 for T in S if c[T]==2 and bin(x&T).count('1')%2)
    cnt[(tt[x], w1, w2)]+=1
for k in sorted(cnt): print("q=%s w1=%d w2=%d count=%d"%(k[0],k[1],k[2],cnt[k]))
print("C=",sum(c[T] for T in S)%3, "c0=",c[0])
