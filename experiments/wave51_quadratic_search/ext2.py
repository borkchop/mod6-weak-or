"""Extension test from a JSON witness (Wave 48 format): fix g on monomials avoiding the new top variable N0
(= witness N), leave F and g's monomials containing x_{N0} free; SAT at N0 + 1."""
import sys, os, json, time
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, '..', 'wave48_interior'))
from cell_sat import build
from pysat.solvers import Solver
w = json.load(open(sys.argv[1])); N0, d = w['N'], w['d']; N = N0 + 1
g = {tuple(sorted(m)) for m in w['g']}
t0 = time.time(); pool, cl, c, cq, a = build(N, d, 2)
for m, v in a.items():
    if N0 not in m: cl.append([v] if m in g else [-v])
S = Solver(name='cadical195', bootstrap_with=cl); r = S.solve()
print(json.dumps(dict(base=sys.argv[1], N0=N0, d=d, extends_to=N, result='SAT' if r else 'UNSAT', secs=round(time.time() - t0, 1))))
