"""Dual-certificate no-go for q = q0 = e1+e2+e3+e4 at N = 37 (b-only problem over F3).

A weak-OR b (deg <= 4, b(0) = 0, b != 0 on Z = {x : Q(|x|) = 0}) satisfies 1 - b^2 = delta_0 on
{0} u Z, and 1 - b^2 has degree <= 8.  A linear F3 certificate is mu supported on {0} u Z that
annihilates every multilinear polynomial of degree <= 8 and has mu(0) != 0; it would give
mu(0) = sum mu (1 - b^2) = 0, a contradiction.  No such mu exists: the symmetric polynomial
P(x) = sum_j p_j e_j(x) (j <= 8) below equals [9 | |x|], so P(0) = 1 and P = 0 on all 17 layers,
hence mu(0) = sum_x mu(x) P(x) = 0 for every annihilating mu.  (This is the F3 relaxation that
kills d = 3 via block cubes; at d = 4 it is simply satisfiable.)
Also checks that b0 = e2+e3+e4 is nonzero on every layer except 37, so any certificate of any
kind (a point set on which no valid b exists) must contain the point 1^37.
"""
from math import comb
from itertools import product
N = 37
Q = lambda w: sum(comb(w, j) for j in range(1, 5)) % 2
layers = [w for w in range(1, N + 1) if Q(w) == 0]
# solve sum_j p_j C(w, j) = [9 | w] mod 3 for w = 0..8 (triangular, unit diagonal)
target = lambda w: int(w % 9 == 0)
p = []
for w in range(9):
    s = sum(p[j] * comb(w, j) for j in range(w)) % 3
    p.append((target(w) - s) % 3)
ok = all(sum(p[j] * comb(w, j) for j in range(9)) % 3 == target(w) for w in range(200))
print("layers:", layers)
print("P = sum_j p_j e_j with p =", p, "; equals [9 | w] for w <= 199:", ok)
print("P(0) =", target(0), "; P on layers:", sorted({sum(p[j]*comb(w, j) for j in range(9)) % 3 for w in layers}))
print("weights mod 9 of the layers:", sorted({w % 9 for w in layers}))
B0 = lambda w: (comb(w, 2) + comb(w, 3) + comb(w, 4)) % 3
print("b0 zero layers:", [w for w in layers if B0(w) == 0])
