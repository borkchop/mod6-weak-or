# Norm forms N_d of F_{3^d}/F_3: N(v) = det(multiplication-by-(sum v_i t^i) matrix) mod 3.
# Verifies: N_d is a homogeneous degree-d polynomial on F_3^d with N(v)=0 <=> v=0.
import itertools, sys
def irreducible(d):
    for co in itertools.product(range(3),repeat=d):
        p=list(co)+[1]                       # monic, coefficients low->high
        if p[0]==0: continue
        # no roots in F_{3^k} for k<=d/2: brute check by trial division over all monic polys deg<=d/2
        ok=True
        for k in range(1,d//2+1):
            for c in itertools.product(range(3),repeat=k):
                g=list(c)+[1]; r=p[:]
                while len(r)>=len(g):
                    f=r[-1]; s=len(r)-len(g)
                    for i in range(len(g)): r[s+i]=(r[s+i]-f*g[i])%3
                    r.pop()
                    while r and r[-1]==0: r.pop()
                if not r: ok=False;break
            if not ok:break
        if ok: return p
def mulmat(p,d):
    # matrix of multiplication by t^j, as function v -> matrix of mult by v
    def mul_t(vec):  # vec * t mod p
        r=[0]+vec[:-1]; top=vec[-1]
        return [(r[i]-top*p[i])%3 for i in range(d)]
    basis=[[1 if i==j else 0 for i in range(d)] for j in range(d)]
    Tpow=[]; cur=basis
    for j in range(d):
        Tpow.append(cur); cur=[mul_t(c) for c in cur]
    return Tpow  # Tpow[j][k] = t^j * e_k
def det3(M):
    M=[r[:] for r in M]; n=len(M); det=1
    for c in range(n):
        p=next((r for r in range(c,n) if M[r][c]%3),None)
        if p is None: return 0
        if p!=c: M[c],M[p]=M[p],M[c]; det=-det
        det=det*M[c][c]%3; inv=1 if M[c][c]==1 else 2
        for r in range(c+1,n):
            f=M[r][c]*inv%3
            M[r]=[(M[r][k]-f*M[c][k])%3 for k in range(n)]
    return det%3
def norm(v,Tpow,d):
    # columns: v * e_k = sum_j v_j t^j e_k
    cols=[[sum(v[j]*Tpow[j][k][i] for j in range(d))%3 for i in range(d)] for k in range(d)]
    return det3([[cols[k][i] for k in range(d)] for i in range(d)])
for d in [2,3,4]:
    p=irreducible(d); T=mulmat(p,d)
    zeros=[v for v in itertools.product(range(3),repeat=d) if norm(v,T,d)==0]
    # homogeneity of degree d: N(c v) = c^d N(v)
    hom=all(norm([2*x%3 for x in v],T,d)==(pow(2,d,3)*norm(v,T,d))%3 for v in itertools.product(range(3),repeat=d))
    print("d=%d p(t)=%s  zeros of N_d on F_3^%d: %s  homogeneous deg d: %s"%(d,p,d,zeros,hom))
