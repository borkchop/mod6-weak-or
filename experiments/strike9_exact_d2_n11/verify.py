#!/usr/bin/env python3
"""Independent verifier for origin-degree duals and weak-OR witnesses.

Does not import search or solver code. Every claimed dual or pair is
recomputed from the quadratic coefficients. Tamper tests must reject.
"""
from __future__ import annotations

import argparse
import json
import signal
from itertools import combinations
from pathlib import Path


def alarm_handler(signum, frame):
    raise TimeoutError("alarm(180) expired")


def monomials(n, k):
    out = [0]
    for d in range(1, k + 1):
        for comb in combinations(range(n), d):
            m = 0
            for i in comb:
                m |= 1 << i
            out.append(m)
    return out


def eval_q(n, code, lin, x):
    v = (lin & x).bit_count() & 1
    k = 0
    for j in range(n):
        for i in range(j):
            if (code >> k) & 1 and ((x >> i) & 1) and ((x >> j) & 1):
                v ^= 1
            k += 1
    return v


def zeros(n, code, lin):
    return [x for x in range(1 << n) if eval_q(n, code, lin, x) == 0]


def check_dual(n, k, code, lin, g):
    zset = set(zeros(n, code, lin))
    if 0 not in zset:
        raise ValueError("origin missing from Z(q)")
    if g.get(0, 0) % 3 == 0:
        raise ValueError("g(0) must be nonzero")
    for x, gx in g.items():
        if gx % 3 == 0:
            continue
        if x not in zset:
            raise ValueError(f"support outside Z(q): {x}")
        if not 0 <= x < (1 << n):
            raise ValueError(f"point out of range: {x}")
    moments = []
    for m in monomials(n, k):
        s = 0
        for x, gx in g.items():
            if (x & m) == m:
                s += gx
        moments.append(s % 3)
        if s % 3:
            raise ValueError(f"nonzero moment mask={m} value={s % 3}")
    support = sum(1 for v in g.values() if v % 3)
    return {
        "N": n,
        "K": k,
        "code": code,
        "linear": lin,
        "support": support,
        "g0": g[0] % 3,
        "moments": len(moments),
        "Z": len(zset),
    }


def parse_g(raw):
    return {int(k): int(v) % 3 for k, v in raw.items() if int(v) % 3}


def tamper_dual(n, k, code, lin, g):
    reports = []
    bad = dict(g)
    bad[0] = 0
    try:
        check_dual(n, k, code, lin, bad)
    except ValueError as exc:
        reports.append({"tamper": "g0=0", "rejected": True, "reason": str(exc)})
    else:
        raise SystemExit("tampered dual accepted: g(0)=0")
    victim = next(x for x in sorted(g) if x != 0)
    moved = dict(g)
    moved[victim ^ 1] = moved.pop(victim)
    try:
        check_dual(n, k, code, lin, moved)
    except ValueError as exc:
        reports.append({"tamper": "move_support", "rejected": True, "reason": str(exc)})
    else:
        broken = dict(g)
        broken[victim] = (broken[victim] + 1) % 3
        try:
            check_dual(n, k, code, lin, broken)
        except ValueError as exc:
            reports.append({"tamper": "moment_break", "rejected": True, "reason": str(exc)})
        else:
            raise SystemExit("tampered dual accepted")
    return reports


def check_pair(n, d, q_terms, b_terms):
    def value(poly, p, x):
        s = 0
        for mask, c in poly.items():
            if x & mask == mask:
                s += c
        return s % p

    def read(rows, p):
        terms = {}
        for coeff, indices in rows:
            if not 0 < coeff < p:
                raise ValueError("noncanonical coefficient")
            if not 1 <= len(indices) <= d:
                raise ValueError("constant or excessive degree")
            mask = sum(1 << i for i in indices)
            terms[mask] = coeff
        return terms

    q = read(q_terms, 2)
    b = read(b_terms, 3)
    if value(q, 2, 0) or value(b, 3, 0):
        raise ValueError("nonzero at origin")
    bad = sum(value(q, 2, x) == 0 and value(b, 3, x) == 0 for x in range(1, 1 << n))
    if bad:
        raise ValueError(f"common zeros: {bad}")
    return {"N": n, "d": d, "violations": 0, "checked": (1 << n) - 1}


def main():
    signal.signal(signal.SIGALRM, alarm_handler)
    signal.alarm(180)
    p = argparse.ArgumentParser()
    p.add_argument("--dual", type=Path)
    p.add_argument("--pair", type=Path)
    p.add_argument("--n", type=int, default=11)
    p.add_argument("--k", type=int, default=4)
    p.add_argument("--d", type=int, default=2)
    p.add_argument("--tamper", action="store_true")
    args = p.parse_args()
    if args.dual:
        raw = json.loads(args.dual.read_text())
        rows = raw if isinstance(raw, list) else raw["certificates"]
        out = []
        for row in rows:
            g = parse_g(row["g"])
            report = check_dual(args.n, args.k, int(row["code"]), int(row["linear"]), g)
            report["status"] = "DUAL_ACCEPT"
            if args.tamper:
                report["tamper"] = tamper_dual(
                    args.n, args.k, int(row["code"]), int(row["linear"]), g
                )
            out.append(report)
            print(json.dumps(report))
        print(json.dumps({"accepted": len(out), "all": True}))
    if args.pair:
        data = json.loads(args.pair.read_text())
        report = check_pair(args.n, args.d, data["q"], data["b"])
        report["status"] = "PAIR_ACCEPT"
        print(json.dumps(report))
        if args.tamper:
            bad = json.loads(args.pair.read_text())
            if bad["b"]:
                bad["b"][0][0] = (bad["b"][0][0] % 2) + 1
            try:
                check_pair(args.n, args.d, bad["q"], bad["b"])
            except ValueError as exc:
                print(json.dumps({"status": "TAMPER_REJECT_OK", "reason": str(exc)}))
            else:
                raise SystemExit("tampered pair accepted")
    signal.alarm(0)


if __name__ == "__main__":
    main()
