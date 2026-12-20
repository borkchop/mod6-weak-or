"""Outer-only CEGAR on identical fixed gadgets (restricted class: the stated gadget only).
usage: fixed_run.py NAME d r n utags vtags m seed [vzero] [uzero] [tau1]"""
import json, sys, time
from find_gadget import find, fixed_block
from vc import cegar, export_witness
from certify import certify

name, d, r, n, ut, vt, m, seed = sys.argv[1:9]
d, r, n, m, seed = int(d), int(r), int(n), int(m), int(seed)
ut, vt = [int(x) for x in ut], [int(x) for x in vt]
flags = set(sys.argv[9:])
t0 = time.time()
polys = find(n, ut, vt, vzero='vzero' in flags, uzero='uzero' in flags, tau1='tau1' in flags, seed=seed)
if polys is None:
    print(json.dumps(dict(name=name, result='NO-GADGET')), flush=True); sys.exit()
B0 = fixed_block(n, ut, vt, polys)
blocks = [B0] + [fixed_block(n, ut, vt, polys) for _ in range(m - 1)]
print(f"gadget found in {time.time()-t0:.1f}s, |image| = {len(B0.fixed_images)}", flush=True)
res, M, sol = cegar(blocks, d, r, time_limit=1800, log=lambda s: print(s, flush=True), verbose=False)
row = dict(name=name, d=d, r=r, n=n, m=m, N=n * m, utags=ut, vtags=vt, flags=sorted(flags), seed=seed,
           image=len(B0.fixed_images), result=res, tuples=M.n_ce, seconds=round(time.time() - t0, 1),
           class_='identical fixed gadget (restricted)')
row['gadget'] = {'u': [sorted(map(list, P)) for P in polys[0]], 'v': [sorted([list(k), c] for k, c in P.items()) for P in polys[1]]}
if res == 'SAT':
    export_witness(f"witnesses/{name}.json", blocks, d, r, M, sol, meta={k: v for k, v in row.items() if k != 'gadget'})
if res == 'UNSAT':
    row['drat'] = certify(M.cnf, f"out/{name}", time_limit=1800)[0]
print(json.dumps(row), flush=True)
open('results/fixed.jsonl', 'a').write(json.dumps(row) + '\n')
