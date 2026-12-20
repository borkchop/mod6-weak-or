import json, sys, time
from vc import Master
from digits import digit_block
import itertools
from certify import certify
prof = tuple(map(int, sys.argv[1:])) or (7, 71)
d = 7
blocks = [digit_block(n, d) for n in prof]
M = Master(blocks, d, d)
for t in itertools.product(*[[0] + sorted(B.fixed_images) for B in blocks]):
    if any(t):
        M.add_tuple(t)
res = certify(M.cnf, f"out/digits_d7_{'_'.join(map(str,prof))}", time_limit=7200)
print(prof, 'tuples', M.n_ce, 'vars', M.cnf.nv, 'clauses', len(M.cnf.clauses), res, flush=True)
