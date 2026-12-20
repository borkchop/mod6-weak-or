#!/usr/bin/env python3
"""Independent check of an F3 dual certificate against degree-<=K separators."""
from __future__ import annotations

import argparse
import json
import signal
from itertools import combinations
from pathlib import Path


def alarm_handler(signum, frame):
    raise TimeoutError("alarm(180) expired")


def monomials(N, K):
    out = [0]
    for d in range(1, K + 1):
        for comb in combinations(range(N), d):
            m = 0
            for i in comb:
                m |= 1 << i
            out.append(m)
    return out


def check(g, N, K, zero_set):
    zset = set(zero_set)
    if 0 not in g or g[0] % 3 == 0:
        raise ValueError("g(0) must be nonzero")
    for x in g:
        if x not in zset:
            raise ValueError(f"support outside zero set: {x}")
    moments = []
    for m in monomials(N, K):
        s = 0
        for x, gx in g.items():
            if (x & m) == m:
                s += gx
        moments.append(s % 3)
        if s % 3:
            raise ValueError(f"nonzero moment mask={m} value={s%3}")
    return {"N": N, "K": K, "support": len(g), "g0": g[0] % 3, "moments": len(moments)}


def e2_zeros(N):
    Z = []
    for x in range(1 << N):
        w = x.bit_count()
        if ((w * (w - 1) // 2) & 1) == 0:
            Z.append(x)
    return Z


def main():
    signal.signal(signal.SIGALRM, alarm_handler)
    signal.alarm(180)
    parser = argparse.ArgumentParser()
    parser.add_argument("dual", type=Path)
    parser.add_argument("--N", type=int, required=True)
    parser.add_argument("--K", type=int, default=4)
    parser.add_argument("--tamper", action="store_true")
    args = parser.parse_args()
    raw = json.loads(args.dual.read_text())
    g = {int(k): int(v) for k, v in raw[str(args.N)].items()}
    Z = e2_zeros(args.N)
    report = check(g, args.N, args.K, Z)
    print(json.dumps({"status": "DUAL_ACCEPT", **report}))
    if args.tamper:
        # Flip the origin weight and require rejection.
        bad = dict(g)
        bad[0] = 0
        try:
            check(bad, args.N, args.K, Z)
        except ValueError as exc:
            print(json.dumps({"status": "TAMPER_REJECT_OK", "reason": str(exc)}))
        else:
            raise SystemExit("tampered dual accepted")
        # Move a supported nonzero point off the zero set if possible.
        moved = dict(g)
        victim = next(x for x in moved if x != 0)
        moved[victim ^ 1] = moved.pop(victim)  # nearby point may leave Z(e2)
        try:
            check(moved, args.N, args.K, Z)
        except ValueError as exc:
            print(json.dumps({"status": "TAMPER_REJECT_OK", "reason": str(exc)}))
        else:
            # If the nearby point stayed in Z and moments survived, force a moment break.
            broken = dict(g)
            broken[victim] = (broken[victim] + 1) % 3
            try:
                check(broken, args.N, args.K, Z)
            except ValueError as exc:
                print(json.dumps({"status": "TAMPER_REJECT_OK", "reason": str(exc)}))
            else:
                raise SystemExit("tampered dual accepted")
    signal.alarm(0)


if __name__ == "__main__":
    main()
