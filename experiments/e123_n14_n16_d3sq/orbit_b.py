"""Block-invariant degree-<=2 b with b(0) = 0 and b != 0 on Z minus 0 (exhaustive over orbit coefficients).
usage: orbit_b.py N n1,n2[,n3] ...   [alarm 180]. Hits are exported as full ANF for verify.py bgen."""
import itertools, json, signal, sys
from math import comb
import numpy as np
signal.alarm(180)
N = int(sys.argv[1])
for spec in sys.argv[2:]:
    ns = [int(v) for v in spec.split(',')]
    orbs = [I for I in itertools.product(*[range(min(n, 2) + 1) for n in ns]) if 1 <= sum(I) <= 2]
    pts = [W for W in itertools.product(*[range(n + 1) for n in ns]) if sum(W) % 4 == 0 and sum(W) > 0]
    val = np.array([[np.prod([comb(w, i) for w, i in zip(W, I)]) % 3 for I in orbs] for W in pts], dtype=np.int64)
    found = None
    for c in itertools.product(range(3), repeat=len(orbs)):
        if np.all((val @ np.array(c)) % 3):
            found = c; break
    row = dict(N=N, blocks=ns, orbits=len(orbs), found=found is not None)
    if found:
        offs = np.cumsum([0] + ns); mons, coef = [], []
        for I, ci in zip(orbs, found):
            if not ci: continue
            for parts in itertools.product(*[itertools.combinations(range(offs[j], offs[j] + ns[j]), I[j]) for j in range(len(ns))]):
                mons.append(sum(1 << i for p in parts for i in p)); coef.append(int(ci))
        path = f'out/orbitb_N{N}_{"-".join(map(str, ns))}.npz'
        np.savez_compressed(path, mons=np.array(mons), coef=np.array(coef)); row['witness'] = path
    print(json.dumps(row), flush=True); open('orbit_b_results.jsonl', 'a').write(json.dumps(row) + '\n')
