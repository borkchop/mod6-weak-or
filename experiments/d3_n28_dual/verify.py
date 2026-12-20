"""Independent exact verifier for d=3 N=28 dual certificates and separators.

Checks ALL monomials of degree <= 6 (499178 of them), rejects a tampered
witness, and never treats a missing sparse dual as an anomaly.

Run: python3 -B experiments/d3_n28_dual/verify.py <cubic.q> <dual.dual>
     python3 -B experiments/d3_n28_dual/verify.py --self-test
"""
from __future__ import annotations

import argparse
import sys
from itertools import combinations
from math import comb
from pathlib import Path

N_EXPECT = 28
K_EXPECT = 6
MOMENT_COUNT = sum(comb(N_EXPECT, j) for j in range(K_EXPECT + 1))


def require(cond, msg):
    if not cond:
        raise AssertionError(msg)


def load_cubic(path):
    n = None
    lin, quad, cub = set(), set(), set()
    for raw in Path(path).read_text().splitlines():
        line = raw.strip()
        if not line or line.startswith("#"):
            continue
        parts = line.split()
        if parts[0] == "N":
            n = int(parts[1])
        elif parts[0] == "L":
            lin.add(int(parts[1]))
        elif parts[0] == "Q":
            i, j = int(parts[1]), int(parts[2])
            quad.add((min(i, j), max(i, j)))
        elif parts[0] == "C":
            a, b, c = sorted((int(parts[1]), int(parts[2]), int(parts[3])))
            cub.add((a, b, c))
        else:
            raise AssertionError(f"bad cubic line: {line}")
    require(n is not None, "missing N")
    return n, lin, quad, cub


def eval_q(n, lin, quad, cub, x):
    bits = [i for i in range(n) if x >> i & 1]
    s = 0
    for i in bits:
        if i in lin:
            s ^= 1
    for i, j in combinations(bits, 2):
        if (i, j) in quad:
            s ^= 1
    for t in combinations(bits, 3):
        if t in cub:
            s ^= 1
    return s


def load_dual(path):
    rows = Path(path).read_text().splitlines()
    require(rows and rows[0].startswith("DUAL "), "missing DUAL header")
    ns = int(rows[0].split()[1])
    supp = []
    for line in rows[1:]:
        if not line.strip():
            continue
        x, w = line.split()
        supp.append((int(x), int(w)))
    require(len(supp) == ns, "support length mismatch")
    return supp


def monomials(n, k):
    yield 0
    for d in range(1, k + 1):
        for combn in combinations(range(n), d):
            m = 0
            for i in combn:
                m |= 1 << i
            yield m


def check_dual(n, lin, quad, cub, supp, k=K_EXPECT):
    require(eval_q(n, lin, quad, cub, 0) == 0, "q(0) != 0")
    seen = {}
    origin = 0
    for x, w in supp:
        require(0 <= x < (1 << n), f"mask out of range: {x}")
        require(w in (1, 2), f"weight not in {{1,2}}: {w}")
        require(eval_q(n, lin, quad, cub, x) == 0, f"support point not a zero: {x}")
        require(x not in seen, f"duplicate support point {x}")
        seen[x] = w
        if x == 0:
            origin = w
    require(origin != 0, "origin weight is zero")

    moments = {}
    for x, w in seen.items():
        bits = [i for i in range(n) if x >> i & 1]
        moments[0] = (moments.get(0, 0) + w) % 3
        upto = min(k, len(bits))
        for d in range(1, upto + 1):
            for combn in combinations(bits, d):
                m = 0
                for i in combn:
                    m |= 1 << i
                moments[m] = (moments.get(m, 0) + w) % 3

    tested = 0
    for m in monomials(n, k):
        require(moments.get(m, 0) % 3 == 0, f"moment nonzero at monomial {m}")
        tested += 1
    expect = sum(comb(n, j) for j in range(k + 1))
    require(tested == expect, f"tested {tested} != {expect}")
    return tested, origin, len(seen)


def tamper(supp):
    out = list(supp)
    # Flip the first nonzero weight, or plant a fake origin if needed.
    for i, (x, w) in enumerate(out):
        out[i] = (x, 1 if w == 2 else 2)
        return out
    return [(0, 1)]


def self_test():
    # Alternating weights on the coordinate 7-flat of a zero cubic.
    n = 8
    lin, quad, cub = set(), set(), set()
    supp = []
    for s in range(128):
        wt = s.bit_count()
        supp.append((s, 2 if wt & 1 else 1))
    tested, origin, ns = check_dual(n, lin, quad, cub, supp, k=6)
    require(tested == sum(comb(8, j) for j in range(7)), "self-test moment count")
    bad = tamper(supp)
    rejected = False
    try:
        check_dual(n, lin, quad, cub, bad, k=6)
    except AssertionError:
        rejected = True
    require(rejected, "tampered 7-flat witness was accepted")
    print(f"SELFTEST ok moments={tested} origin={origin} support={ns} tamper_rejected=1")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("cubic", nargs="?")
    ap.add_argument("dual", nargs="?")
    ap.add_argument("--self-test", action="store_true")
    args = ap.parse_args()
    if args.self_test:
        self_test()
        return
    require(args.cubic and args.dual, "need cubic and dual paths")
    n, lin, quad, cub = load_cubic(args.cubic)
    supp = load_dual(args.dual)
    tested, origin, ns = check_dual(n, lin, quad, cub, supp)
    bad = tamper(supp)
    rejected = False
    try:
        check_dual(n, lin, quad, cub, bad)
    except AssertionError:
        rejected = True
    require(rejected, "tampered witness was accepted")
    print(
        f"VERIFY ok n={n} support={ns} origin={origin} moments={tested} "
        f"tamper_rejected=1"
    )


if __name__ == "__main__":
    try:
        main()
    except AssertionError as e:
        print(f"VERIFY FAIL: {e}", file=sys.stderr)
        sys.exit(1)
