#!/usr/bin/env python3
"""Dissect the PR #151 degree-6 two-block witness.

Prints slice tables that show the F-padding mechanism: the a = 0 face is a
symmetric length-62 cover, and F never vanishes once the small block is occupied.
"""

from __future__ import annotations

import json
from math import comb
from pathlib import Path

WIT = Path(__file__).resolve().parent / "witnesses" / "wave33b_twoblock_d6.json"


def ev(mon, coeffs, a, b, p):
    total = 0
    for (i, j), c in zip(mon, coeffs):
        total += c * (comb(a, i) % p) * (comb(b, j) % p)
    return total % p


def main() -> None:
    data = json.loads(WIT.read_text())
    mon = [tuple(x) for x in data["monomials"]]
    q, f = data["q"], data["F"]
    n1, n2 = data["blocks"]
    print(f"WITNESS d={data['degree']} blocks=({n1},{n2}) N={data['N']}")
    print("SLICE a=0 is the symmetric face; mixed cover length 62.")
    q0 = "".join(str(ev(mon, q, 0, b, 2)) for b in range(n2 + 1))
    f0 = "".join(str(ev(mon, f, 0, b, 3)) for b in range(n2 + 1))
    print("q(0,b)=" + q0)
    print("F(0,b)=" + f0)
    q_first = next(b for b in range(1, n2 + 2) if ev(mon, q, 0, b, 2) == 0)
    f_first = next(b for b in range(1, n2 + 2) if ev(mon, f, 0, b, 3) == 0)
    print(f"q(0,.) first zero {q_first}; F(0,.) first zero {f_first}")
    common = [
        b
        for b in range(1, n2 + 1)
        if ev(mon, q, 0, b, 2) == 0 and ev(mon, f, 0, b, 3) == 0
    ]
    print(f"a=0 common zeros on [1,{n2}]: {common}")
    print("PAD: F zeros for a=1..n1")
    for a in range(1, n1 + 1):
        zf = [b for b in range(n2 + 1) if ev(mon, f, a, b, 3) == 0]
        print(f"  a={a} Fzeros={zf}")
    print(
        "MECHANISM: F is a ternary detector of the small block. "
        "When a>=1, F(a,b) != 0 for every b in [0,62], so the padded "
        "rectangle is covered by F alone. The +4 variables are exactly "
        "the largest small-block width for which this detector stays "
        "nonzero at degree 6."
    )
    # Sharpness of this particular F: a=5 already has zeros.
    z5 = [b for b in range(n2 + 1) if ev(mon, f, 5, b, 3) == 0]
    print(f"SAME F at a=5 zeros (outside the witness block): {z5[:12]}")


if __name__ == "__main__":
    main()
