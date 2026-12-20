"""Independent verifier for a degree-<=6 F3 separator on a small cube.

A separator is an ANF over F3 of degree <= 6 with P(0) != 0 and P(x) = 0
at every nonzero zero of q. This is the only admissible anomaly witness.

Usage:
  python3 -B verify_sep.py <n> <cubic.q> <sep.anf>
"""
from __future__ import annotations

import sys
from itertools import combinations
from math import comb
from pathlib import Path

from verify import eval_q, load_cubic, require


def load_sep(path, n):
    anf = [0] * (1 << n)
    for raw in Path(path).read_text().splitlines():
        line = raw.strip()
        if not line or line.startswith("#") or line.startswith("ANF"):
            continue
        mask, coeff = line.split()
        anf[int(mask)] = int(coeff) % 3
    return anf


def eval_sep(anf, x):
    s = 0
    sub = x
    while True:
        s += anf[sub]
        if sub == 0:
            break
        sub = (sub - 1) & x
    return s % 3


def degree_of(anf, n):
    d = -1
    for m, c in enumerate(anf):
        if c % 3:
            d = max(d, m.bit_count())
    return d


def check_separator(n, lin, quad, cub, anf, k=6):
    require(eval_q(n, lin, quad, cub, 0) == 0, "q(0) != 0")
    require(degree_of(anf, n) <= k, "separator degree exceeds 6")
    require(eval_sep(anf, 0) != 0, "separator vanishes at origin")
    zeros = 0
    viol = 0
    for x in range(1 << n):
        if eval_q(n, lin, quad, cub, x) == 0:
            zeros += 1
            if x != 0 and eval_sep(anf, x) != 0:
                viol += 1
    require(viol == 0, f"{viol} separator violations on Z(q)")
    return zeros, viol


def tamper_sep(anf):
    out = list(anf)
    # Force a nonzero constant perturbation if possible, else flip a coefficient.
    out[0] = (out[0] + 1) % 3
    return out


def main():
    n = int(sys.argv[1])
    cubic = sys.argv[2]
    sep_path = sys.argv[3]
    nn, lin, quad, cub = load_cubic(cubic)
    require(nn == n, "N mismatch")
    anf = load_sep(sep_path, n)
    zeros, viol = check_separator(n, lin, quad, cub, anf)
    bad = tamper_sep(anf)
    rejected = False
    try:
        check_separator(n, lin, quad, cub, bad)
    except AssertionError:
        rejected = True
    require(rejected, "tampered separator was accepted")
    print(
        f"SEPVERIFY ok n={n} zeros={zeros} violations={viol} "
        f"degree={degree_of(anf, n)} tamper_rejected=1 "
        f"monomials_le_6={sum(comb(n, j) for j in range(7))}"
    )


if __name__ == "__main__":
    try:
        main()
    except AssertionError as e:
        print(f"SEPVERIFY FAIL: {e}", file=sys.stderr)
        sys.exit(1)
