"""Hand-style blocks for I_a (+) C:  C = S_K minus a column set P  (mode 'del')  or
S_K plus a column set Q (mode 'add'), with every nonzero weight of C in [lo, hi].
SAT (pysat) with cardinality constraints; scans |P| downward / |Q| upward.
Usage: python3 simplex_adjust.py del|add K lo hi size_start size_end"""
import sys
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
mode, K, lo, hi, s0, s1 = sys.argv[1], *map(int, sys.argv[2:])
cs = list(range(1, 1 << K)); base = 1 << (K - 1)
def run(size):
    pool = IDPool(); z = {c: pool.id(c) for c in cs}; cl = []
    def card(lits, bound, kind):
        f = (CardEnc.atleast if kind == 'ge' else CardEnc.atmost)(
            lits=lits, bound=bound, vpool=pool, encoding=EncType.seqcounter)
        cl.extend(f.clauses)
    for x in cs:
        lits = [z[c] for c in cs if bin(x & c).count('1') & 1]
        # weight = base - m (del) or base + m (add), m = #chosen columns with c.x = 1
        mlo, mhi = (base - hi, base - lo) if mode == 'del' else (lo - base, hi - base)
        if mhi < 0: return None
        if mlo > 0: card(lits, mlo, 'ge')
        card(lits, mhi, 'le')
    card(list(z.values()), size, 'ge'); card(list(z.values()), size, 'le')
    s = Cadical153(bootstrap_with=cl)
    if not s.solve(): return None
    m = set(s.get_model()); return [c for c in cs if z[c] in m]
rng = range(s0, s1 - 1, -1) if mode == 'del' else range(s0, s1 + 1)
for size in rng:
    P = run(size)
    if P is None: print(f"{mode} K={K} [{lo},{hi}] size={size}: UNSAT", flush=True); continue
    cols = [c for c in cs if c not in P] if mode == 'del' else cs + P
    w = [sum(bin(x & c).count('1') & 1 for c in cols) for x in cs]
    print(f"{mode} K={K} [{lo},{hi}] size={size}: SAT |C|={len(cols)} weights=[{min(w)},{max(w)}] set={P}", flush=True)
    break
