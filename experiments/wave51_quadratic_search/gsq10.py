"""Derive a binary g for the N=10 squares witness F = (x0+..+x7)^2 + (x8+x9)^2 by SAT with F fixed (writes g_sq10.txt)."""
import sys, os
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(HERE, '..', 'wave48_interior'))
from cell_sat import build
from pysat.solvers import Solver
N = 10; pool, cl, c, cq, a = build(N, 2, 2)
for i in range(N): cl.append([c[i][1]])
for (i, j), v in cq.items(): cl.append([v[2 if (i < 8) == (j < 8) else 0]])
S = Solver(name='cadical195', bootstrap_with=cl); assert S.solve()
ms = set(l for l in S.get_model() if l > 0)
open(os.path.join(HERE, 'g_sq10.txt'), 'w').write(' '.join(str(sum(1 << i for i in m)) for m in a if a[m] in ms) + '\n')
print('wrote g_sq10.txt')
