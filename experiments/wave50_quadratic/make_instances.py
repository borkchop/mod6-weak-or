"""Write a few quadratic instances with their claimed o2 / hitting threshold for independent re-checking."""
import json
import numpy as np
from f3lib import *
from rankstudy import sq_blocks, planted
rng = np.random.default_rng(2024); out = []
def add(name, N, lin, Q):
    v = zeta3(quad_coeffs(N, lin, Q), N); Z = v == 0
    out.append(dict(name=name, N=N, lin=[int(x) % 3 for x in lin], Q=[[i, j, int(c) % 3] for (i, j), c in Q.items() if c % 3],
                    o2=o2(N, Z), hit=hit(N, Z), rank=brank(N, Q)))
for t in range(2): add(f'generic N=10 #{t}', 10, *random_quad(10, rng))
add('generic N=12', 12, *random_quad(12, rng))
add('norm family (10,1)', 11, *sq_blocks(11, (10, 1), (1, 1)))
add('matching N=10', 10, [0] * 10, {(i, i + 5): 1 for i in range(5)})
add('planted rank 1 N=11', 11, *planted(11, 1, rng))
json.dump(out, open('instances.json', 'w'), indent=1)
for x in out: print(x['name'], 'o2', x['o2'], 'hit', x['hit'], 'rank', x['rank'])
