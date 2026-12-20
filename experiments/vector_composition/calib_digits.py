"""Calibration: the VC engine with digit gadgets must reproduce known block-symmetric results."""
import json, sys, time
from vc import cegar, export_witness
from digits import digit_block

CASES = [  # (d, profile, expected)
    (6, (62,), 'SAT'), (6, (63,), 'UNSAT'), (6, (4, 62), 'SAT'), (6, (4, 63), 'UNSAT'),
    (7, (71,), 'SAT'), (7, (72,), 'UNSAT-trivial'), (7, (6, 71), 'SAT'), (7, (7, 71), 'UNSAT'),
]
rows = []
for d, prof, exp in CASES:
    blocks = [digit_block(n, d) for n in prof]
    t = time.time()
    res, M, sol = cegar(blocks, d, d, time_limit=1800, log=lambda s: None)
    ok = res == exp
    row = dict(d=d, profile=prof, N=sum(prof), result=res, expected=exp, match=ok,
               tuples=M.n_ce, seconds=round(time.time() - t, 2))
    print(row, flush=True)
    if res == 'SAT':
        path = f"witnesses/digits_d{d}_{'_'.join(map(str, prof))}.json"
        export_witness(path, blocks, d, d, M, sol, meta={'family': 'digit gadgets (block-symmetric)'})
    rows.append(row)
with open('results/calib_digits.jsonl', 'w') as f:
    for r in rows:
        f.write(json.dumps(r) + '\n')
assert all(r['match'] for r in rows)
print('all calibration cases match')
