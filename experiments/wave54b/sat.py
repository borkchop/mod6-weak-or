#!/usr/bin/env python3
"""Exact SAT decision for support-restricted block-weight weak-OR pairs.

q depends on block weights mod P2 and F on block weights mod P3 (Lucas).
One clause per occurring (q-class, F-residue) pair of a nonzero box point.
"""

from __future__ import annotations

import argparse
import json
import os
import sys
from itertools import product
from math import comb

from pysat.solvers import Solver


def periods(dq: int, df: int) -> tuple[int, int]:
    p2 = 1
    while p2 <= dq:
        p2 *= 2
    p3 = 1
    while p3 <= df:
        p3 *= 3
    return p2, p3


def support_ok(e, supports) -> bool:
    if supports is None:
        return True
    supp = [i for i, x in enumerate(e) if x]
    for S in supports:
        if all(i in S for i in supp):
            return True
    return False


def monomials(k: int, d: int, supports):
    out = []
    for e in product(range(d + 1), repeat=k):
        s = sum(e)
        if 1 <= s <= d and support_ok(e, supports):
            out.append(e)
    return out


def bprod(res, e, p):
    v = 1
    for x, y in zip(res, e):
        v = v * (comb(x, y) % p) % p
    return v


def parse_supports(text: str | None, k: int, family: str):
    if family == "complete":
        return None
    if family == "uni":
        return [{i} for i in range(k)]
    supports = []
    if text:
        for part in text.split(";"):
            part = part.strip()
            if part:
                supports.append({int(x) for x in part.split(",")})
    for i in range(k):
        supports.append({i})
    return supports


def decide(d, blocks, family="complete", supports_text=None, dq=None, df=None,
           timeout_s=None, out=None, solver_name=None):
    dq = d if dq is None else dq
    df = d if df is None else df
    k = len(blocks)
    supports = parse_supports(supports_text, k, family)
    P2, P3 = periods(dq, df)
    MQ = monomials(k, dq, supports)
    MF = monomials(k, df, supports)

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
    fv = [[new() for _ in range(3)] for _ in MF]
    for t in fv:
        cls.append(t[:])
        for u in range(3):
            for w in range(u + 1, 3):
                cls.append([-t[u], -t[w]])

    Qv = {}
    TRUE = new()
    cls.append([TRUE])
    for c in qcls:
        acc = -TRUE
        for m, e in enumerate(MQ):
            if bprod(c, e, 2):
                y = new()
                a, b = acc, xq[m]
                cls += [[-y, a, b], [-y, -a, -b], [y, -a, b], [y, a, -b]]
                acc = y
        Qv[c] = acc

    Zv = {}
    for r in fres:
        st = [TRUE, -TRUE, -TRUE]
        for m, e in enumerate(MF):
            v = bprod(r, e, 3)
            if not v:
                continue
            ns = [new() for _ in range(3)]
            for s in range(3):
                for val in range(3):
                    t = (s + v * val) % 3
                    cls.append([-st[s], -fv[m][val], ns[t]])
            for t in range(3):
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

    name = solver_name or os.environ.get("MB_SOLVER", "cadical195")
    with Solver(name=name, bootstrap_with=cls) as s:
        if timeout_s is not None:
            # pysat Cadical supports interrupt via timer in recent versions;
            # fall back to untimed solve if unavailable.
            try:
                s.conf_budget(max(1000, int(timeout_s * 20000)))
                ok = s.solve_limited()
            except Exception:
                ok = s.solve()
        else:
            ok = s.solve()
        if ok is None:
            return {"status": "UNKNOWN", "d": d, "blocks": blocks, "N": sum(blocks),
                    "vars": nv[0], "clauses": len(cls), "MQ": len(MQ), "MF": len(MF)}
        if not ok:
            return {"status": "UNSAT", "d": d, "blocks": blocks, "N": sum(blocks),
                    "vars": nv[0], "clauses": len(cls), "MQ": len(MQ), "MF": len(MF)}
        model = set(l for l in s.get_model() if l > 0)
    q = [1 if x in model else 0 for x in xq]
    F = [next(u for u in range(3) if fv[m][u] in model) for m in range(len(MF))]
    for a in product(*(range(n + 1) for n in blocks)):
        if not any(a):
            continue
        qa = sum(q[m] * bprod(a, e, 2) for m, e in enumerate(MQ)) % 2
        fa = sum(F[m] * bprod(a, e, 3) for m, e in enumerate(MF)) % 3
        if not (qa or fa):
            raise AssertionError(f"bad witness at {a}")
    rec = {
        "status": "SAT",
        "degree": d,
        "dq": dq,
        "dF": df,
        "blocks": list(blocks),
        "N": sum(blocks),
        "family": family,
        "q_monomials": [list(e) for e in MQ],
        "q": q,
        "F_monomials": [list(e) for e in MF],
        "F": F,
        "vars": nv[0],
        "clauses": len(cls),
    }
    if out:
        with open(out, "w") as fh:
            json.dump({k: rec[k] for k in (
                "degree", "dq", "dF", "blocks", "N", "q_monomials", "q",
                "F_monomials", "F")}, fh)
            fh.write("\n")
    return rec


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--d", type=int, required=True)
    ap.add_argument("--blocks", required=True)
    ap.add_argument("--family", default="complete")
    ap.add_argument("--supports", default=None)
    ap.add_argument("--dq", type=int, default=None)
    ap.add_argument("--df", type=int, default=None)
    ap.add_argument("--out", default=None)
    ap.add_argument("--timeout", type=float, default=None)
    args = ap.parse_args()
    blocks = [int(x) for x in args.blocks.split(",")]
    rec = decide(args.d, blocks, args.family, args.supports, args.dq, args.df,
                 args.timeout, args.out)
    print(f"{rec['status']} d={args.d} blocks={blocks} N={sum(blocks)} "
          f"MQ={rec.get('MQ', len(rec.get('q_monomials', [])))} "
          f"MF={rec.get('MF', len(rec.get('F_monomials', [])))} "
          f"vars={rec.get('vars')} clauses={rec.get('clauses')}")
    return 0 if rec["status"] == "SAT" else 1


if __name__ == "__main__":
    sys.exit(main())
