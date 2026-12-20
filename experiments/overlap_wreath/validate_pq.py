"""Exhaustive check of pq_cnf on small genuinely-overlapping cell matrices: enumerate ALL (q, b)
coefficient pairs, evaluate on ALL nonzero Boolean inputs, compare feasibility with the CNF."""
import itertools
from math import comb

import numpy as np

from pq_cnf import monos, solve

st = {}
mism = n = 0
for d in (1, 2):
    for p, m in ((2, 2), (2, 3), (3, 2)):
        for flat in itertools.product(range(3), repeat=p * m):
            M = [list(flat[i * m:(i + 1) * m]) for i in range(p)]
            P = [sum(r) for r in M]; Qp = [sum(M[i][j] for i in range(p)) for j in range(m)]
            if 0 in P or 0 in Qp or sum(P) > 9:
                continue
            mq, mb = monos(P, d), monos(Qp, d)
            if 2 ** len(mq) * 3 ** len(mb) > 2e6:
                continue
            rowof = [i for i in range(p) for j in range(m) for _ in range(M[i][j])]
            colof = [j for i in range(p) for j in range(m) for _ in range(M[i][j])]
            N = len(rowof)
            X = ((np.arange(1, 2 ** N)[:, None] >> np.arange(N)) & 1)
            R = np.stack([X[:, [t for t in range(N) if rowof[t] == i]].sum(1) for i in range(p)], 1)
            C = np.stack([X[:, [t for t in range(N) if colof[t] == j]].sum(1) for j in range(m)], 1)
            E2 = np.array([[np.prod([comb(int(v), ai) for v, ai in zip(r, a)]) % 2 for a in mq] for r in R])
            E3 = np.array([[np.prod([comb(int(v), ai) for v, ai in zip(c, a)]) % 3 for a in mb] for c in C])
            QZ = (E2 @ np.array(list(itertools.product(range(2), repeat=len(mq)))).T % 2 == 0)
            BZ = (E3 @ np.array(list(itertools.product(range(3), repeat=len(mb)))).T % 3 == 0)
            brute = bool(((QZ.T.astype(np.int32) @ BZ.astype(np.int32)) == 0).any())
            enc = solve(M, d)[0] == "SAT"
            n += 1; st[brute] = st.get(brute, 0) + 1
            if brute != enc:
                mism += 1; print("MISMATCH", d, M, brute, enc)
print(f"{n} overlapping cell matrices (feasible/infeasible {st.get(True,0)}/{st.get(False,0)}), mismatches {mism}")
