"""Step 0a: exact symmetric d=6 maximum by exhausting all 2^6 * 3^6 pairs.

q(w) = sum_j c_j C(w, j) mod 2, b(w) = sum_j c'_j C(w, j) mod 3, j = 1..6.
N_sym(6) = max over pairs of (least positive common zero) - 1.
"""
from math import comb
import itertools

d = 6
W = range(1, 200)
C2 = {w: [comb(w, j) % 2 for j in range(1, d + 1)] for w in W}
C3 = {w: [comb(w, j) % 3 for j in range(1, d + 1)] for w in W}
best, wits = 0, []
for qc in itertools.product(range(2), repeat=d):
    zq = [w for w in W if sum(a * b for a, b in zip(qc, C2[w])) % 2 == 0]
    for bc in itertools.product(range(3), repeat=d):
        first = next(w for w in zq if sum(a * b for a, b in zip(bc, C3[w])) % 3 == 0)
        N = first - 1
        if N > best:
            best, wits = N, []
        if N == best:
            wits.append((qc, bc))
print("N_sym(6) =", best, " #witness pairs:", len(wits))
print("example q coeffs (C(w,1..6)) =", wits[0][0], " b coeffs =", wits[0][1])
print("=> N=62 SAT, N=63 UNSAT (exhaustive over all 46656 pairs)" if best == 62 else "MISMATCH")
