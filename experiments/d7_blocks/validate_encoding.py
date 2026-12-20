"""Check res_cnf (CaDiCaL via PySAT and CryptoMiniSat XOR mode) against exhaustive enumeration of
ALL (q, b) coefficient pairs on small (d, profile) cases."""
import itertools
from math import comb

import numpy as np
import pycryptosat
from pysat.solvers import Solver

import res_cnf


def brute(prof, d):
    mons = res_cnf.monomials(prof, d)
    W = [w for w in itertools.product(*(range(n + 1) for n in prof)) if any(w)]
    def ev(p):
        return np.array([[int(np.prod([comb(wi, ai) for wi, ai in zip(w, a)])) % p for a in mons] for w in W])
    E2, E3 = ev(2), ev(3)
    Q = np.array(list(itertools.product(range(2), repeat=len(mons))))
    B = np.array(list(itertools.product(range(3), repeat=len(mons))))
    return bool(((E2 @ Q.T % 2 == 0).T.astype(int) @ (E3 @ B.T % 3 == 0).astype(int) == 0).any())


def enc(prof, d, xor):
    e, mons, X, Y, cl = res_cnf.build(prof, d, xor_native=xor)
    if not xor:
        with Solver(name="cadical195", bootstrap_with=e.cl + list(cl())) as s:
            return s.solve()
    s = pycryptosat.Solver()
    for c in e.cl + list(cl()):
        s.add_clause(c)
    for l, r in e.xors:
        s.add_xor_clause(l, r)
    return s.solve()[0]


n = mism = 0
st = {}
for d in (1, 2, 3):
    for k in (1, 2, 3):
        for prof in itertools.combinations_with_replacement(range(1, 14 if k == 1 else (9 if k == 2 else 5)), k):
            if 6 ** len(res_cnf.monomials(prof, d)) > 3e6:
                continue
            b = brute(prof, d)
            r1, r2 = enc(prof, d, False), enc(prof, d, True)
            n += 1
            st[b] = st.get(b, 0) + 1
            if not (b == r1 == r2):
                mism += 1
                print("MISMATCH", d, prof, b, r1, r2)
print(f"{n} cases (feasible/infeasible {st.get(True, 0)}/{st.get(False, 0)}), mismatches {mism}")
