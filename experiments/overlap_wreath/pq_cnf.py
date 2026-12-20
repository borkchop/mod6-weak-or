"""Overlapping-partition family: q (F_2) block-symmetric on partition P, b (F_3) block-symmetric
on a different partition Q of the same N points.  Cells C_ij = P_i ∩ Q_j with sizes M[i][j].

For an input x, let c_ij = |x ∩ C_ij|.  Then q(x) = Qpoly(row sums of c), b(x) = Bpoly(col sums of c),
with Qpoly = sum_a x_a prod_i C(r_i, a_i) (|a| <= d), Bpoly likewise on columns.  Exact constraint
set: for every nonzero cell-count matrix 0 <= c_ij <= M_ij, NOT(q = 0 and b = 0).
Residues (d <= 7): q depends on (row sums mod 8), b on (col sums mod 9); duplicate clauses removed.
Note: the family is contained in the shared-block family on the cell profile (common refinement).
"""
import itertools
from math import comb

from res_cnf import Enc, suffixes


def poly_nodes(e, profile, d, mod, coef):
    res = [range(min(n, 7 if mod == 2 else 8) + 1) for n in profile]
    k = len(profile)
    combine = (lambda t: e.xor([n for c, n in t])) if mod == 2 else (lambda t: e.tsum(t))
    prev = {(): {s: coef.get(s) for s in suffixes(profile, 0, d)}}
    for l in range(k):
        cur = {}
        for pre, tab in prev.items():
            for r in res[l]:
                out = {}
                for s in suffixes(profile, l + 1, d):
                    terms = []
                    for a in range(min(d, profile[l]) + 1):
                        if a + sum(s) > d:
                            break
                        c = comb(r, a) % mod
                        if c:
                            terms.append((c, tab.get((a,) + s)))
                    out[s] = combine(terms)
                cur[pre + (r,)] = out
        prev = cur
    return {pre: tab[()] for pre, tab in prev.items()}


def monos(profile, d):
    return [a for a in itertools.product(*(range(min(d, n) + 1) for n in profile)) if 1 <= sum(a) <= d]


def build(M, d, xor_native=False):
    P = [sum(r) for r in M]
    Qp = [sum(M[i][j] for i in range(len(M))) for j in range(len(M[0]))]
    assert d <= 7 and max(P + Qp) < 72
    e = Enc(xor_native)
    mq, mb = monos(P, d), monos(Qp, d)
    X = {a: e.new() for a in mq}
    Y = {a: e.tri() for a in mb}
    QN = poly_nodes(e, P, d, 2, X)
    BN = poly_nodes(e, Qp, d, 3, Y)
    cells = [(i, j) for i in range(len(M)) for j in range(len(M[0])) if M[i][j] > 0]
    pairs = set()
    for c in itertools.product(*(range(M[i][j] + 1) for i, j in cells)):
        if not any(c):
            continue
        r = [0] * len(P)
        s = [0] * len(Qp)
        for (i, j), v in zip(cells, c):
            r[i] += v
            s[j] += v
        pairs.add((tuple(x % 8 for x in r), tuple(x % 9 for x in s)))
    cl = []
    for r8, s9 in pairs:
        qn, bn = QN[r8], BN[s9]
        if bn is None:
            cl.append([qn] if qn is not None else [])
        else:
            cl.append([-bn[0]] if qn is None else [qn, -bn[0]])
    return e, cl, (P, Qp, mq, mb, X, Y), len(pairs)


def solve(M, d, timeout=None, want_model=True):
    from pysat.solvers import Solver
    import threading
    e, cl, meta, npairs = build(M, d)
    if any(len(c) == 0 for c in cl):
        return "UNSAT", None, meta
    with Solver(name="cadical195", bootstrap_with=e.cl + cl) as s:
        if timeout:
            t = threading.Timer(timeout, s.interrupt); t.start()
            r = s.solve_limited(expect_interrupt=True); t.cancel()
        else:
            r = s.solve()
        model = set(l for l in s.get_model() if l > 0) if r else None
    st = {True: "SAT", False: "UNSAT", None: "UNKNOWN"}[r]
    if r:
        P, Qp, mq, mb, X, Y = meta
        q = {a: 1 for a in mq if X[a] in model}
        b = {a: v for a in mb for v in (1, 2) if Y[a][v] in model}
        return st, (q, b), meta
    return st, None, meta
