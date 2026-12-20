"""Find concrete gadgets meeting the lemma's necessary conditions for identical-gadget classes.

Conditions (per block of n bits): u, v coordinates with the given tags, zero constants,
 * vzero:  Z(v) = {0}            (needed when more than r identical blocks would lie in A)
 * uzero:  Z(u) = {0}            (needed when more than 2r identical blocks would lie in C)
 * tau1:   some ternary linear form c of v equals 2 on Z(u) minus 0   (tight Lemma 3)
 * origin separation always.
Random phases give different solutions; returns explicit polynomials."""
import random
from pysat.solvers import Solver
from cnf import CNF
from vc import Master, Block, gadget_images


def find(n, utags, vtags, vzero=False, uzero=False, tau1=False, seed=0, avoid=()):
    M = Master.__new__(Master)
    M.cnf = c = CNF()
    uco, vco, uval, vval = [], [], [], []
    for tag in utags:
        lin = [c.var() for _ in range(n)]
        quad = {(p, q): c.var() for p in range(n) for q in range(p + 1, n)} if tag >= 2 else {}
        uco.append((lin, quad)); uval.append(M._eval_all_f2(n, lin, quad))
    for tag in vtags:
        lin = [c.trit_var() for _ in range(n)]
        quad = {(p, q): c.trit_var() for p in range(n) for q in range(p + 1, n)} if tag >= 2 else {}
        vco.append((lin, quad)); vval.append(M._eval_all_f3(n, lin, quad))
    cv = [c.trit_var() for _ in vtags] if tau1 else None
    for y in range(1, 1 << n):
        uz = [uval[k][y] for k in range(len(utags))]
        vz = [-vval[k][y][0] for k in range(len(vtags))]
        c.add(uz + vz)
        if vzero: c.add(vz)
        if uzero: c.add(uz)
        if tau1:
            w = c.trit_sum([M._tmul(cv[k], vval[k][y]) for k in range(len(vtags))])
            c.add(uz + [w[2]])
    rng = random.Random(seed)
    with Solver('cadical195', bootstrap_with=c.clauses) as s:
        s.set_phases([v if rng.random() < 0.5 else -v for v in range(1, c.nv + 1)])
        if not s.solve():
            return None
        m = set(x for x in s.get_model() if x > 0)
    tv = lambda t: next(k for k in range(3) if t[k] is True or (t[k] is not False and t[k] in m))
    up = [{(j,) for j in range(n) if lin[j] in m} | {pq for pq, l in quad.items() if l in m} for lin, quad in uco]
    vp = []
    for lin, quad in vco:
        P = {(j,): tv(lin[j]) for j in range(n) if tv(lin[j])}
        P.update({pq: tv(t) for pq, t in quad.items() if tv(t)})
        vp.append(P)
    return up, vp


def fixed_block(n, utags, vtags, polys):
    B = Block(n, utags, vtags)
    cnt, z = gadget_images(B, *polys)
    assert z == 0 and 0 not in cnt
    B.fixed_images = sorted(cnt)
    B.polys = polys
    return B
