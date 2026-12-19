# Brute-force check of the code-weight construction (Theorem A) on given codes.
import sys, itertools, random
from math import comb
def anf_degree(f, N):
    a=f[:]
    for i in range(N):
        for x in range(1<<N):
            if x>>i&1: a[x]^=a[x^(1<<i)]
    return max((bin(x).count('1') for x in range(1<<N) if a[x]), default=-1)
def esym_mod(y, t, p):
    # e_t(y) mod p for 0/1 vector y = binom(|y|, t) mod p
    return comb(sum(y), t) % p
def check(cols, N, k, r, linear_rho=None):
    n=1<<N; M=(2**k)*(3**r)
    L=lambda x: [bin(x&T).count('1')&1 for T in cols]
    w=[sum(L(x)) for x in range(n)]
    assert all(w[x]%M for x in range(1,n)), "code has a nonzero weight divisible by M"
    q=[0]*n; b=[0]*n
    for x in range(n):
        y=L(x)
        prod=1
        for j in range(k): prod*=(1-esym_mod(y,2**j,2))
        q[x]=(1-prod)%2
        pb=1
        for j in range(r): pb*= (1-esym_mod(y,3**j,3)**2)
        b[x]=pb%3 if linear_rho is None else (w[x]-linear_rho)%3
        assert q[x]==(1 if w[x]%(2**k) else 0)
        if linear_rho is None: assert b[x]==(1 if w[x]%(3**r)==0 else 0)
    # vanishing
    assert b[0]!=0 and all(b[x]==0 for x in range(1,n) if q[x]==0)
    dq=anf_degree(q,N)
    # F3 Walsh sparsity (up to the nonzero normalisation 2^N)
    spars=0
    for T in range(n):
        s=sum(b[x]*(1 if bin(x&T).count('1')%2==0 else 2) for x in range(n))%3
        spars+= (s!=0)
    s=len(cols)
    bound= s+1 if linear_rho is not None else sum(comb(s,j) for j in range(3**r))
    assert spars<=bound
    return dq, spars, bound
# 1. BBR: identity code, N=11 < 12 (k=2,r=1)
N=11; print("BBR identity N=11 k=2 r=1:", check([1<<i for i in range(N)],N,2,1))
# 2. the [8,6] code: Y = {|y| even, |y & u| even}, |u|=3 ; columns = basis-dual description
#    realise Y as image of F_2^6: pick generator matrix
import numpy as np
gens=[]
cands=[v for v in range(256) if bin(v).count('1')%2==0 and bin(v&0b111).count('1')%2==0]
# choose 6 independent
basis=[]
def red(v,B):
    for bb in B: v=min(v,v^bb)
    return v
for v in cands:
    if red(v,basis): basis.append(red(v,basis)) if False else None
    if red(v,[g for g in gens]) : 
        gens.append(v)
    if len(gens)==6: break
# columns T_i: coordinate i of codeword sum_j x_j gens[j]
cols=[sum(((gens[j]>>i)&1)<<j for j in range(6)) for i in range(8)]
print("[8,6] code, k=2, linear b = w - 1 (rho=1):", check(cols,6,2,1,linear_rho=1))
