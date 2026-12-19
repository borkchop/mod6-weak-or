import sys
N=int(sys.argv[1]); tt=open(sys.argv[2]).read().strip(); lines=open(sys.argv[3]).read().split()
w=int(lines[0]); c=[int(ch) for ch in lines[1]]; n=1<<N
assert sum(1 for v in c if v)==w
b=[]
for x in range(n):
    s=sum(c[T]*(1 if bin(x&T).count('1')%2==0 else 2) for T in range(n) if c[T])%3
    b.append(s)  # = 2^N * b(x)
assert b[0]!=0, "b(0)=0"
bad=[x for x in range(1,n) if tt[x]=='0' and b[x]!=0]
assert not bad, bad[:5]
supp=[x for x in range(n) if b[x]]
print("VERIFIED wt",w,"|supp b|",len(supp),"#1,#2 in chat:",c.count(1),c.count(2))
