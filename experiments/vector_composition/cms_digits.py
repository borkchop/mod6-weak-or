"""Full-encoding digit-gadget instance solved by CryptoMiniSat with native XOR for Q(t).
Same class and tuple set as calib_7_71.py; Q(t) = 1 is a native XOR constraint on an aux var."""
import itertools, sys, time
import pycryptosat
from vc import outer_monomials
from digits import digit_block
from cnf import CNF

prof = tuple(map(int, sys.argv[1:])) or (7, 71)
d = 7
blocks = [digit_block(n, d) for n in prof]
qm, bm = outer_monomials(blocks, d, d)
c = CNF()
qc = [c.var() for _ in qm]
bc = [c.trit_var() for _ in bm]
c.add([-bc[0][2]])  # sign symmetry b -> 2b: normalise one coefficient (sound)
xors = []
for t in itertools.product(*[[0] + sorted(B.fixed_images) for B in blocks]):
    if not any(t):
        continue
    gam = [B.gamma_of(g) for B, g in zip(blocks, t)]
    qv = [qc[n] for n, M in enumerate(qm) if all(gam[i][0][k] for i, k in M)]
    trits = []
    for n, M in enumerate(bm):
        p = 1
        for i, k, e in M:
            p = p * pow(gam[i][1][k], e, 3) % 3
        if p:
            trits.append(CNF.trit_scale(bc[n], p))
    bs = c.trit_sum(trits)
    z = c.var()
    xors.append((qv + [z], False))  # z = XOR(qv)
    if bs[0] is True:        # B(t) = 0 identically: Q(t) must be 1
        c.add([z])
    elif bs[0] is not False:
        c.add([z, -bs[0]])
s = pycryptosat.Solver(threads=1)
for cl in c.clauses:
    s.add_clause(cl)
for vs, rhs in xors:
    s.add_xor_clause(vs, rhs)
t = time.time()
sat, _ = s.solve()
if sat:  # export for the independent verifier
    import json
    from digits_to_orbit import convert
    m = _
    qcv = [int(bool(m[v])) for v in qc]
    bcv = [next(k for k in range(3) if (bt[k] is True) or (bt[k] is not False and m[bt[k]])) for bt in bc]
    w = {'N': sum(prof), 'd': d, 'blocks': [{'n': B.n, 'utags': B.utags, 'vtags': B.vtags} for B in blocks],
         'Q': [[list(map(list, M)), 1] for M, x in zip(qm, qcv) if x],
         'B': [[list(map(list, M)), x] for M, x in zip(bm, bcv) if x]}
    json.dump(convert(w), open(f"out/cms_{'_'.join(map(str, prof))}.orbit.json", 'w'))
print(prof, 'SAT' if sat else 'UNSAT', f'{time.time()-t:.1f}s', 'vars', c.nv, 'clauses', len(c.clauses), 'xors', len(xors), flush=True)
