#!/usr/bin/env python3
"""Exact SAT decision for block-symmetric weak-OR pairs on a fixed shape.

usage: mb_sat.py d n_1 ... n_k [--dq DQ] [--df DF]
Prints SAT (with a self-checked witness) or UNSAT.

Same reduction as mb_anneal.cpp: q depends on block weights mod P2, F on
block weights mod P3 (Lucas). One clause per occurring pair
(q-class, F-residue) of a nonzero box point:  Q_c  or  F(r) != 0.
"""

import os
import sys
from itertools import product
from math import comb

from pysat.solvers import Solver


def mons(k, d):
    return [e for e in product(range(d + 1), repeat=k) if 1 <= sum(e) <= d]


def main():
    args = sys.argv[1:]
    dq = df = None
    out = None
    rest = []
    i = 0
    while i < len(args):
        if args[i] == "--dq":
            dq = int(args[i + 1]); i += 2
        elif args[i] == "--df":
            df = int(args[i + 1]); i += 2
        elif args[i] == "--out":
            out = args[i + 1]; i += 2
        else:
            rest.append(int(args[i])); i += 1
    d, blocks = rest[0], rest[1:]
    dq = d if dq is None else dq
    df = d if df is None else df
    k = len(blocks)
    P2 = 1
    while P2 <= dq:
        P2 *= 2
    P3 = 1
    while P3 <= df:
        P3 *= 3
    MQ, MF = mons(k, dq), mons(k, df)

    pairs = set()
    for a in product(*(range(n + 1) for n in blocks)):
        if any(a):
            pairs.add((tuple(x % P2 for x in a), tuple(x % P3 for x in a)))
    qcls = sorted({c for c, _ in pairs})
    fres = sorted({r for _, r in pairs})

    nv = [0]

    def new():
        nv[0] += 1
        return nv[0]

    cls = []
    xq = [new() for _ in MQ]
    fv = [[new() for _ in range(3)] for _ in MF]  # one-hot value 0,1,2
    for t in fv:
        cls.append(t[:])
        for u in range(3):
            for w in range(u + 1, 3):
                cls.append([-t[u], -t[w]])

    def bprod(res, e, p):
        v = 1
        for x, y in zip(res, e):
            v = v * (comb(x, y) % p) % p
        return v

    # Q_c = XOR of xq[m] over row(c)
    Qv = {}
    TRUE = new()
    cls.append([TRUE])
    for c in qcls:
        acc = -TRUE  # false
        for m, e in enumerate(MQ):
            if bprod(c, e, 2):
                y = new()
                a, b = acc, xq[m]
                cls += [[-y, a, b], [-y, -a, -b], [y, -a, b], [y, a, -b]]
                acc = y
        Qv[c] = acc
    # Z_r <-> F(r) == 0, via one-hot mod-3 accumulator
    Zv = {}
    for r in fres:
        st = [TRUE, -TRUE, -TRUE]  # state literals for value 0,1,2
        for m, e in enumerate(MF):
            v = bprod(r, e, 3)
            if not v:
                continue
            ns = [new() for _ in range(3)]
            # ns[s'] <-> OR_{s, val} st[s] & fv[m][val], s' = s + v*val
            for s in range(3):
                for val in range(3):
                    t = (s + v * val) % 3
                    cls.append([-st[s], -fv[m][val], ns[t]])
            for t in range(3):
                # ns[t] -> some (s,val) mapping to t
                terms = []
                for s in range(3):
                    for val in range(3):
                        if (s + v * val) % 3 == t:
                            g = new()
                            cls += [[-g, st[s]], [-g, fv[m][val]]]
                            terms.append(g)
                cls.append([-ns[t]] + terms)
            st = ns
        Zv[r] = st[0]
    for c, r in pairs:
        cls.append([Qv[c], -Zv[r]])

    with Solver(name=os.environ.get("MB_SOLVER", "cadical195"), bootstrap_with=cls) as s:
        ok = s.solve()
        if not ok:
            print(f"UNSAT d={d} dq={dq} dF={df} blocks={blocks} N={sum(blocks)} vars={nv[0]} clauses={len(cls)}")
            return 1
        model = set(l for l in s.get_model() if l > 0)
    q = [1 if x in model else 0 for x in xq]
    F = [next(u for u in range(3) if fv[m][u] in model) for m in range(len(MF))]
    for a in product(*(range(n + 1) for n in blocks)):
        if not any(a):
            continue
        qa = sum(q[m] * bprod(a, e, 2) for m, e in enumerate(MQ)) % 2
        fa = sum(F[m] * bprod(a, e, 3) for m, e in enumerate(MF)) % 3
        assert qa or fa, f"bad witness at {a}"
    print(f"SAT d={d} blocks={blocks} N={sum(blocks)} selfcheck=ok")
    if out:
        import json
        with open(out, "w") as fh:
            json.dump({"degree": d, "dq": dq, "dF": df, "blocks": blocks, "N": sum(blocks),
                       "q_monomials": [list(e) for e in MQ], "q": q,
                       "F_monomials": [list(e) for e in MF], "F": F}, fh)
            fh.write("\n")
    return 0


if __name__ == "__main__":
    sys.exit(main())
