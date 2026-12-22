"""s = 2: o2(Z(F)) versus the largest zero cube (best product dual) and the F_3-rank of the quadratic part.
F = random linear part + sum_{k<r} c_k l_k(x)^2 (multilinearised), l_k random 0/1/2 linear forms;  r = N gives a
generic quadratic.  Max zero cube = max clique among zero blocks S (F(S) = 0) that are pairwise disjoint with
F(S u S') = F(S) + F(S')."""
import sys, json
import numpy as np
from f3lib import *

def rank3(M):
    M = [list(r) for r in M]; n = len(M); r = 0
    for c in range(n):
        p = next((i for i in range(r, n) if M[i][c] % 3), None)
        if p is None: continue
        M[r], M[p] = M[p], M[r]; inv = M[r][c] % 3
        M[r] = [(v * inv) % 3 for v in M[r]]
        for i in range(n):
            if i != r and M[i][c] % 3:
                f = M[i][c]; M[i] = [(x - f * y) % 3 for x, y in zip(M[i], M[r])]
        r += 1
    return r

def make(N, r, rng):
    c = np.zeros(1 << N, dtype=np.int64)
    for i in range(N): c[1 << i] = rng.integers(0, 3)
    for _ in range(r):
        l = rng.integers(0, 3, size=N); ck = rng.integers(1, 3)
        for i in range(N):
            c[1 << i] += ck * l[i] * l[i]
            for j in range(i + 1, N): c[(1 << i) | (1 << j)] += 2 * ck * l[i] * l[j]
    return c % 3

def max_zero_cube(N, vals):
    cand = [S for S in range(1, 1 << N) if vals[S] == 0]
    idx = {S: k for k, S in enumerate(cand)}
    nb = [0] * len(cand)
    for a, S in enumerate(cand):
        for b in range(a + 1, len(cand)):
            T = cand[b]
            if S & T == 0 and vals[S | T] == 0: nb[a] |= 1 << b; nb[b] |= 1 << a
    best = [0]
    def rec(P, size):
        if size > best[0]: best[0] = size
        while P:
            if size + bin(P).count('1') <= best[0]: return
            a = P.bit_length() - 1; P &= ~(1 << a)
            rec(P & nb[a], size + 1)
    rec((1 << len(cand)) - 1, 0)
    return best[0]

N = int(sys.argv[1]); reps = int(sys.argv[2]); rng = np.random.default_rng(11)
for r in list(range(0, N + 1, 2)) + ([N] if N % 2 else []):
    rows = []
    for _ in range(reps):
        c = make(N, r, rng); v = zeta3(c, N)
        Q = [[int(c[(1 << i) | (1 << j)]) if i != j else 0 for j in range(N)] for i in range(N)]
        rows.append((rank3(Q), o2(N, v == 0), max_zero_cube(N, v)))  # rank: off-diagonal part only (diagonal is free on the cube)
    print(json.dumps(dict(N=N, planted_r=r, rank=[x[0] for x in rows], o2=[x[1] for x in rows], cube=[x[2] for x in rows])), flush=True)
