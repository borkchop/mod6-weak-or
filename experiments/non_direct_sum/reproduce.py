#!/usr/bin/env python3
"""Reproduce the verified headline codes in experiments/dec19_non_direct_sum_modM.md."""
from __future__ import annotations

import os
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

from classical import cyclic_generator_matrix_cols
from construct import direct_sum, identity, macdonald, rank, simplex_cols
from shorten import puncture, shorten, verify

MODM = os.path.join(HERE, "modm")


def ensure_modm():
    src = os.path.join(HERE, "modm.c")
    if not os.path.exists(MODM) or os.path.getmtime(MODM) < os.path.getmtime(src):
        subprocess.check_call(["gcc", "-O3", "-march=native", "-o", MODM, src])


def check(name, M, N, cols):
    ok, line = verify(M, N, cols)
    r = rank(cols, N)
    print(f"{name}: rank={r} {line} ok={ok}")
    if not (ok and r == N):
        raise SystemExit(f"FAILED {name}")


def main():
    ensure_modm()

    # M=6
    N, cols = cyclic_generator_matrix_cols(30, 0x551141)
    check("M6 N8 cyclic[30,8]", 6, N, cols)
    N, cols = puncture(N, cols, 0)
    N, cols = puncture(N, cols, 0)
    check("M6 N8 punctured[28,8]", 6, N, cols)
    N9, cols9 = direct_sum([(1, identity(1)), (N, cols)])
    check("M6 N9 I1+punct[28,8]", 6, N9, cols9)

    N, cols = direct_sum([(5, simplex_cols(5)), (5, simplex_cols(5))])
    check("M6 N10 S5+S5", 6, N, cols)
    N, cols = puncture(N, cols, 0)
    check("M6 N10 S5+S5 punctured", 6, N, cols)

    # M=12
    N, cols = direct_sum([(7, identity(7)), (5, simplex_cols(5, drop=(1, 2, 3, 8)))])
    check("M12 N12 baseline 34", 12, N, cols)
    c = macdonald(5, 2)
    N, cols = direct_sum([(3, identity(3)), (5, c), (5, c)])
    check("M12 N13 I3+MacD(5,2)x2", 12, N, cols)

    # M=18 cyclic family
    N, cols = cyclic_generator_matrix_cols(42, 0x7776C7)
    check("M18 N20 cyclic[42,20]", 18, N, cols)
    N, cols = puncture(N, cols, 0)
    check("M18 N20 punctured[41,20]", 18, N, cols)
    N, cols = shorten(N, cols, 0)
    check("M18 N19 shorten[40,19]", 18, N, cols)
    N, cols = shorten(N, cols, 0)
    check("M18 N18 shorten[39,18]", 18, N, cols)

    N, cols = cyclic_generator_matrix_cols(46, 0x1104155)
    check("M18 N22 cyclic[46,22]", 18, N, cols)
    N, cols = puncture(N, cols, 0)
    check("M18 N22 punctured[45,22]", 18, N, cols)
    N, cols = shorten(N, cols, 0)
    check("M18 N21 shorten[44,21]", 18, N, cols)

    # M=24
    N, cols = direct_sum([
        (6, identity(6)),
        (9, macdonald(9, 2)),
        (9, macdonald(9, 3)),
    ])
    check("M24 N24 I6+MacD(9,2)+MacD(9,3)", 24, N, cols)

    # doubling the M=12 length-34 code gives an M=24 code of dim 12
    N, cols = direct_sum([(7, identity(7)), (5, simplex_cols(5, drop=(1, 2, 3, 8)))])
    cols2 = []
    for c in cols:
        cols2.extend([c, c])
    check("M24 N12 doubled 34-code", 24, N, cols2)

    print("ALL REPRODUCE CHECKS PASSED")


if __name__ == "__main__":
    main()
