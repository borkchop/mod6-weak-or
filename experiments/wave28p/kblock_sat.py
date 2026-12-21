#!/usr/bin/env python3
"""k-block SAT search for mod-6 weak-OR pairs.

Polynomials are constant on S_{n1} x ... x S_{nk}: coefficients depend
only on the type (r1,...,rk) with 1 <= sum ri <= d.  Evaluation depends
only on the block weights.  Direct Z/6Z coefficients are recovered as
H = 3q + 2F (mod 6).
"""
from __future__ import annotations

import argparse
import itertools
import json
import sys
import time
from typing import Dict, Iterable, List, Sequence, Tuple

from pysat.card import CardEnc, EncType
from pysat.formula import CNF, IDPool
from pysat.solvers import Cadical153

Type = Tuple[int, ...]


def binom_mod(n: int, k: int, m: int) -> int:
    if k < 0 or k > n:
        return 0
    v = 1
    for i in range(1, k + 1):
        v = v * (n - k + i) // i
    return v % m


def types_k(sizes: Sequence[int], d: int) -> List[Type]:
    ranges = [range(s + 1) for s in sizes]
    out: List[Type] = []
    for t in itertools.product(*ranges):
        sm = sum(t)
        if 1 <= sm <= d:
            out.append(t)
    return out


def weight_tuples(sizes: Sequence[int]) -> Iterable[Tuple[int, ...]]:
    ranges = [range(s + 1) for s in sizes]
    for w in itertools.product(*ranges):
        if any(w):
            yield w


def eval_pair(types: Sequence[Type], q: Sequence[int], f: Sequence[int],
              w: Sequence[int]) -> Tuple[int, int]:
    qv = 0
    fv = 0
    for t, qc, fc in zip(types, q, f):
        b2 = 1
        b3 = 1
        for wi, ti in zip(w, t):
            b2 = (b2 * binom_mod(wi, ti, 2)) % 2
            b3 = (b3 * binom_mod(wi, ti, 3)) % 3
        qv ^= qc * b2
        fv = (fv + fc * b3) % 3
    return qv, fv


def bad_count(sizes: Sequence[int], types: Sequence[Type], q: Sequence[int],
              f: Sequence[int]) -> int:
    bad = 0
    for w in weight_tuples(sizes):
        qv, fv = eval_pair(types, q, f, w)
        if qv == 0 and fv == 0:
            bad += 1
    return bad


def add_xor_eq(cnf: CNF, lits: List[int], rhs: int, pool: IDPool) -> int:
    """Return a literal equivalent to XOR(lits) == 1.  Empty XOR is 0."""
    if not lits:
        z = pool.id(("xor0", rhs, len(cnf.clauses)))
        cnf.append([-z] if rhs == 1 else [z])
        # force z = 0
        cnf.append([-z])
        return z
    acc = lits[0]
    for i, lit in enumerate(lits[1:], start=1):
        nxt = pool.id(("xor", id(lits), i, acc, lit))
        # nxt <=> acc XOR lit
        cnf.append([-nxt, acc, lit])
        cnf.append([-nxt, -acc, -lit])
        cnf.append([nxt, -acc, lit])
        cnf.append([nxt, acc, -lit])
        acc = nxt
    if rhs == 1:
        return acc
    # rhs 0: return a literal for NOT acc, encoded as a fresh var
    nacc = pool.id(("nxor", acc))
    cnf.append([-nacc, -acc])
    cnf.append([nacc, acc])
    return nacc


def add_mod3_sum(cnf: CNF, contribs: List[Tuple[int, int, int]], pool: IDPool,
                 tag: Tuple) -> Tuple[int, int]:
    """contribs: list of (is0, is1, is2) one-hot literals for a term in {0,1,2}.

    Returns one-hot (s0, s1, s2) for the sum mod 3.
    """
    s0 = pool.id(("s0", tag, 0))
    s1 = pool.id(("s1", tag, 0))
    s2 = pool.id(("s2", tag, 0))
    # start at 0
    cnf.append([s0])
    cnf.append([-s1])
    cnf.append([-s2])
    for idx, (c0, c1, c2) in enumerate(contribs, start=1):
        n0 = pool.id(("s0", tag, idx))
        n1 = pool.id(("s1", tag, idx))
        n2 = pool.id(("s2", tag, idx))
        # n0 <=> (s0 & c0) | (s1 & c2) | (s2 & c1)
        # Encode with implications both ways via the 9 combinations.
        for a, ca, na_true in (
            (s0, c0, True),
        ):
            pass
        # Forward: each combination that yields residue r forces nr.
        combos = [
            (s0, c0, n0),
            (s0, c1, n1),
            (s0, c2, n2),
            (s1, c0, n1),
            (s1, c1, n2),
            (s1, c2, n0),
            (s2, c0, n2),
            (s2, c1, n0),
            (s2, c2, n1),
        ]
        for x, y, z in combos:
            cnf.append([-x, -y, z])
        # one-hot n
        cnf.append([n0, n1, n2])
        cnf.append([-n0, -n1])
        cnf.append([-n0, -n2])
        cnf.append([-n1, -n2])
        s0, s1, s2 = n0, n1, n2
    return s0, s1, s2


def solve_kblock(sizes: Sequence[int], d: int, timeout_s: float = 60.0):
    t0 = time.time()
    types = types_k(sizes, d)
    pool = IDPool()
    cnf = CNF()
    qv = [pool.id(("q", t)) for t in types]
    # F one-hot
    f0, f1, f2 = [], [], []
    for t in types:
        a = pool.id(("f0", t))
        b = pool.id(("f1", t))
        c = pool.id(("f2", t))
        f0.append(a)
        f1.append(b)
        f2.append(c)
        cnf.append([a, b, c])
        cnf.append([-a, -b])
        cnf.append([-a, -c])
        cnf.append([-b, -c])

    for w in weight_tuples(sizes):
        # q XOR of active types
        xlits = []
        contribs = []
        for i, t in enumerate(types):
            b2 = 1
            b3 = 1
            for wi, ti in zip(w, t):
                b2 = (b2 * binom_mod(wi, ti, 2)) % 2
                b3 = (b3 * binom_mod(wi, ti, 3)) % 3
            if b2:
                xlits.append(qv[i])
            # contrib = fc * b3 mod 3, one-hot
            # b3==0: contrib 0
            # b3==1: contrib = fc
            # b3==2: contrib = 0,2,1 for fc=0,1,2
            c0 = pool.id(("c0", w, t))
            c1 = pool.id(("c1", w, t))
            c2 = pool.id(("c2", w, t))
            if b3 == 0:
                cnf.append([c0])
                cnf.append([-c1])
                cnf.append([-c2])
            elif b3 == 1:
                cnf.append([-c0, f0[i]])
                cnf.append([-f0[i], c0])
                cnf.append([-c1, f1[i]])
                cnf.append([-f1[i], c1])
                cnf.append([-c2, f2[i]])
                cnf.append([-f2[i], c2])
            else:
                # fc 0 -> 0; fc 1 -> 2; fc 2 -> 1
                cnf.append([-c0, f0[i]])
                cnf.append([-f0[i], c0])
                cnf.append([-c2, f1[i]])
                cnf.append([-f1[i], c2])
                cnf.append([-c1, f2[i]])
                cnf.append([-f2[i], c1])
            cnf.append([c0, c1, c2])
            cnf.append([-c0, -c1])
            cnf.append([-c0, -c2])
            cnf.append([-c1, -c2])
            contribs.append((c0, c1, c2))
        q_is_1 = add_xor_eq(cnf, xlits, 1, pool)
        s0, s1, s2 = add_mod3_sum(cnf, contribs, pool, w)
        # q=1 OR F!=0  <=>  q_is_1 OR s1 OR s2
        cnf.append([q_is_1, s1, s2])
        if time.time() - t0 > timeout_s:
            return {"status": "TIMEOUT_ENCODE", "sizes": list(sizes), "d": d}

    solver = Cadical153(bootstrap_with=cnf.clauses)
    remain = max(1.0, timeout_s - (time.time() - t0))
    # Cadical153 in pysat has no interrupt in older APIs; solve blocking.
    sat = solver.solve()
    model = solver.get_model() if sat else None
    solver.delete()
    elapsed = time.time() - t0
    if not sat:
        return {
            "status": "UNSAT",
            "sizes": list(sizes),
            "d": d,
            "ntypes": len(types),
            "elapsed": elapsed,
        }
    assign = set(x for x in model if x > 0)
    q = [1 if qv[i] in assign else 0 for i in range(len(types))]
    f = []
    for i in range(len(types)):
        if f1[i] in assign:
            f.append(1)
        elif f2[i] in assign:
            f.append(2)
        else:
            f.append(0)
    bad = bad_count(sizes, types, q, f)
    H = [(3 * qi + 2 * fi) % 6 for qi, fi in zip(q, f)]
    return {
        "status": "SAT",
        "sizes": list(sizes),
        "d": d,
        "N": sum(sizes),
        "ntypes": len(types),
        "types": [list(t) for t in types],
        "q": q,
        "F": f,
        "H": H,
        "bad": bad,
        "elapsed": elapsed,
    }


def splits(N: int, k: int, min_size: int = 1) -> List[Tuple[int, ...]]:
    out = []
    def rec(remain, left, acc):
        if left == 1:
            if remain >= min_size and (not acc or remain >= acc[-1]):
                out.append(tuple(acc + [remain]))
            return
        start = min_size if not acc else acc[-1]
        for s in range(start, remain - min_size * (left - 1) + 1):
            rec(remain - s, left - 1, acc + [s])
    rec(N, k, [])
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--d", type=int, required=True)
    ap.add_argument("--N", type=int, required=True)
    ap.add_argument("--k", type=int, default=2)
    ap.add_argument("--timeout", type=float, default=150.0)
    ap.add_argument("--min-size", type=int, default=1)
    ap.add_argument("--out", default="")
    args = ap.parse_args()
    deadline = time.time() + args.timeout
    hits = []
    reports = []
    for sizes in splits(args.N, args.k, args.min_size):
        remain = deadline - time.time()
        if remain <= 1:
            reports.append({"status": "TIMEOUT", "sizes": list(sizes)})
            break
        rec = solve_kblock(sizes, args.d, timeout_s=remain)
        reports.append({k: rec[k] for k in rec if k not in ("q", "F", "H", "types")})
        print(json.dumps(reports[-1]), flush=True)
        if rec.get("status") == "SAT" and rec.get("bad") == 0:
            hits.append(rec)
            print("HIT", json.dumps(rec), flush=True)
            break
    summary = {
        "d": args.d,
        "N": args.N,
        "k": args.k,
        "hits": len(hits),
        "reports": reports,
        "witness": hits[0] if hits else None,
    }
    print("SUMMARY", json.dumps({k: summary[k] for k in summary if k != "witness"}))
    if args.out:
        with open(args.out, "w") as fh:
            json.dump(summary, fh, indent=2)
    return 0 if not hits else 0


if __name__ == "__main__":
    sys.exit(main())
