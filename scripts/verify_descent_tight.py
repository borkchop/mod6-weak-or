#!/usr/bin/env python3
"""Independent check of a Tardos-Barrington-tight descent instance (no code shared with o3.c).

For a permutation-symmetric binary q on N bits with claimed o3(Z(q)) = K:
  1. certify K exactly (separator of degree K + dual certificate of degree K-1);
  2. for each weight w (shift a = first w bits; exact by symmetry), decide whether some
     degree-K separator P has P(a) != 0 (a "reducing shift"), by solving the separator
     system with the extra row P(a) = 1, resp. P(a) = 2;
  3. for every reducing shift, certify o3(Z(Q_a)) = 2K+1 exactly, Q_a(x) = q(x+a)+q(x)+q(a).
VERIFIED iff all reducing shifts have derivative origin degree exactly 2K+1 (descent tight).
TAMPER: the same pipeline on a claim of 2K for the derivative must fail its upper bound.

usage: verify_descent_tight.py N K DEGREES      e.g.  11 2 1,2,3   (q = e1+e2+e3)
"""
import sys
import numpy as np
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from verify_origin_degree import truth_table, monomials, solve_mod3, certify

N, K = int(sys.argv[1]), int(sys.argv[2])
degs = [int(t) for t in sys.argv[3].split(',')]
monos = [m for m in range(1, 1 << N) if bin(m).count('1') in degs]
up, lo, sep, dual, Z = certify(N, K, monos)
print(f'q = sum e_j, j in {degs}, N={N}: o3(Z(q))={K} upper={up} lower={lo}')
ok = up and lo
t = truth_table(N, monos)
mons = monomials(N, K)
Zn = [int(z) for z in Z if z]
base = np.array([[1 if (x & m) == m else 0 for m in mons] for x in [0] + Zn], dtype=np.int64)
rhs0 = np.zeros(len(base), dtype=np.int64); rhs0[0] = 1
reducing = []
for w in range(1, N + 1):
    a = (1 << w) - 1
    if not t[a]:
        continue
    row = np.array([[1 if (a & m) == m else 0 for m in mons]], dtype=np.int64)
    red = any(solve_mod3(np.vstack([base, row]), np.append(rhs0, v)) is not None for v in (1, 2))
    if red:
        reducing.append(a)
print(f'reducing shift weights: {[bin(a).count("1") for a in reducing]}')
tamper_ok = True
xs = np.arange(1 << N)
for a in reducing:
    dq = t[xs ^ a] ^ t ^ t[a]
    # ANF of Q_a: Moebius transform of its truth table
    anf = dq.copy()
    for i in range(N):
        b = 1 << i
        anf[xs & b != 0] ^= anf[(xs & b != 0).nonzero()[0] ^ b]
    dmonos = [int(m) for m in np.nonzero(anf)[0]]
    u2, l2, s2, d2, _ = certify(N, 2 * K + 1, dmonos)
    u3, _, _, _, _ = certify(N, 2 * K, dmonos)  # tamper: claim 2K must fail
    print(f'  shift weight {bin(a).count("1")}: o3(Z(Q_a))=2K+1={2*K+1} upper={u2} lower={l2}; claim 2K rejected={not u3}')
    ok &= u2 and l2
    tamper_ok &= not u3
print('VERIFIED' if ok and reducing else 'NOT_VERIFIED', 'TAMPER_REJECTED' if tamper_ok else 'TAMPER_SURVIVOR')
sys.exit(0 if ok and tamper_ok and reducing else 1)
