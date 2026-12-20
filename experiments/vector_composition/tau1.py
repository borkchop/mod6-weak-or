"""Per-block test behind the tight case of Lemma 3 (tau_i = 1).

Is there, on n bits, a binary linear form l, a binary quadratic Q (zero constants) and a ternary
quadratic w with w(0) = 0 and w(y) = 2 for EVERY nonzero y with l(y) = Q(y) = 0?
(Equivalently o_F3(Z(l,Q)) <= 2 with the delta equal to 1 + w.)  Optionally several binary
coordinates: utags lists their tags.  UNSAT is certified with CaDiCaL + drat-trim."""
import sys
from cnf import CNF
from vc import Master  # reuse the subset-recurrence evaluators
from certify import certify


def build(n, utags):
    M = Master.__new__(Master)
    M.cnf = c = CNF()
    uval = []
    for tag in utags:
        lin = [c.var() for _ in range(n)]
        quad = {(p, q): c.var() for p in range(n) for q in range(p + 1, n)} if tag >= 2 else {}
        uval.append(M._eval_all_f2(n, lin, quad))
    lin = [c.trit_var() for _ in range(n)]
    quad = {(p, q): c.trit_var() for p in range(n) for q in range(p + 1, n)}
    wval = M._eval_all_f3(n, lin, quad)
    for y in range(1, 1 << n):
        # (all u_k(y) = 0) -> w(y) = 2
        c.add([uval[k][y] for k in range(len(utags))] + [wval[y][2]])
    return c


if __name__ == '__main__':
    utags = [int(t) for t in sys.argv[1]]
    for n in map(int, sys.argv[2:]):
        c = build(n, utags)
        res = certify(c, f"out/tau1_{sys.argv[1]}_n{n}", time_limit=3000)
        print(f"utags={utags} n={n}: {res[0]} solve {res[1]:.1f}s check {res[2]}", flush=True)
