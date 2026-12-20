"""Run the joint free-gadget CEGAR on a list of VC classes; export + log every result.
usage: python3 sweep.py NAME d r time_limit SPEC...   SPEC = n:utags:vtags  e.g. 10:22:22 (tags digits)"""
import json, sys, time
from vc import Block, cegar, export_witness
from certify import certify

name, d, r, tl = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
specs = [a for a in sys.argv[5:] if not a.startswith('--')]
tau_one = '--tau1' in sys.argv
blocks = []
for s in specs:
    n, ut, vt = s.split(':')
    blocks.append(Block(int(n), [int(c) for c in ut], [int(c) for c in vt]))
N = sum(B.n for B in blocks)
t = time.time()
res, M, sol = cegar(blocks, d, r, time_limit=tl, log=lambda s: print(s, flush=True), tau_one=tau_one)
row = dict(tau1=tau_one, name=name, d=d, r=r, blocks=specs, N=N, result=res, tuples=M.n_ce,
           Qmon=len(M.qm), Bmon=len(M.bm), seconds=round(time.time() - t, 1))
if res == 'SAT':
    w = export_witness(f"witnesses/{name}.json", blocks, d, r, M, sol, meta=row)
if res == 'UNSAT':
    cres = certify(M.cnf, f"out/{name}", time_limit=tl)
    row['drat'] = cres[0]
print(json.dumps(row), flush=True)
with open('results/sweep.jsonl', 'a') as f:
    f.write(json.dumps(row) + '\n')
