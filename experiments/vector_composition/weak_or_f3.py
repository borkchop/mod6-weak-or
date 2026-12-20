"""W3(r): largest n with a ternary polynomial P of degree <= r, P(0)=0, P(x) != 0 on every
nonzero x in {0,1}^n.  Exact SAT with optional DRAT certificate for the UNSAT side."""
import itertools, sys
from pysat.solvers import Solver
from cnf import CNF


def build(n, r):
    c = CNF()
    mons = [S for k in range(1, r + 1) for S in itertools.combinations(range(n), k)]
    coef = {S: c.trit_var() for S in mons}
    # symmetry break: coefficient of each singleton is 1 or 0 can be fixed? keep it plain.
    for mask in range(1, 1 << n):
        xs = [i for i in range(n) if mask >> i & 1]
        val = c.trit_sum([coef[S] for k in range(1, r + 1) for S in itertools.combinations(xs, k)])
        lit = val[0]
        if lit is True:
            c.add([])
        elif lit is not False:
            c.add([-lit])
    return c


if __name__ == '__main__':
    for r in range(1, 5):
        for n in range(2 * r, 0, -1):
            c = build(n, r)
            with Solver('cadical195', bootstrap_with=c.clauses) as s:
                res = s.solve()
            print(f"r={r} n={n} {'SAT' if res else 'UNSAT'} vars={c.nv} clauses={len(c.clauses)}", flush=True)
            if res:
                break
