"""Existence of single-block gadgets meeting the lemma's necessary conditions (exact SAT + DRAT)."""
import sys, time
from find_gadget import find
from cnf import CNF
import find_gadget
from certify import certify

# reuse find()'s encoding but certify UNSAT: monkeypatch the Solver path by rebuilding
def build(n, ut, vt, vzero, uzero, tau1):
    from vc import Master
    M = Master.__new__(Master); M.cnf = c = CNF()
    uval, vval = [], []
    for tag in ut:
        lin = [c.var() for _ in range(n)]
        quad = {(p, q): c.var() for p in range(n) for q in range(p + 1, n)} if tag >= 2 else {}
        uval.append(M._eval_all_f2(n, lin, quad))
    for tag in vt:
        lin = [c.trit_var() for _ in range(n)]
        quad = {(p, q): c.trit_var() for p in range(n) for q in range(p + 1, n)} if tag >= 2 else {}
        vval.append(M._eval_all_f3(n, lin, quad))
    cv = [c.trit_var() for _ in vt] if tau1 else None
    for y in range(1, 1 << n):
        uz = [uval[k][y] for k in range(len(ut))]; vz = [-vval[k][y][0] for k in range(len(vt))]
        c.add(uz + vz)
        if vzero: c.add(vz)
        if uzero: c.add(uz)
        if tau1:
            w = c.trit_sum([M._tmul(cv[k], vval[k][y]) for k in range(len(vt))])
            c.add(uz + [w[2]])
    return c

n, ut, vt = int(sys.argv[1]), [int(x) for x in sys.argv[2]], [int(x) for x in sys.argv[3]]
flags = set(sys.argv[4:])
c = build(n, ut, vt, 'vzero' in flags, 'uzero' in flags, 'tau1' in flags)
res = certify(c, f"out/gadget_{n}_{sys.argv[2]}_{sys.argv[3]}_{'_'.join(sorted(flags))}", time_limit=3000)
print(f"n={n} utags={ut} vtags={vt} {sorted(flags)}: {res[0]} ({res[1]:.1f}s, check {res[2]})", flush=True)
