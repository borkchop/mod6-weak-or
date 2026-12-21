#!/usr/bin/env python3
"""Independent checker for a symmetric Z/6 covering pair and its lambda.

Input JSON: {"d2", "d3", "W", "g2": [c_1..c_d2] over F_2, "g3": [c_1..c_d3] over F_3}
meaning g_p(s) = sum_e c_e * binom(s, e) mod p (zero constant term by
construction). The checker evaluates binom with math.comb directly (no Lucas,
no periodicity shortcut) on every s in [1, W] and confirms:
  * coefficient vectors have the stated degree bounds and alphabets;
  * no s in [1, W] has g2(s) = 0 and g3(s) = 0;
  * lambda = (W + 1) / ((d2 + 1)(d3 + 1)) as an exact fraction.
It reports GT2 when lambda > 2, and EXTENDS if s = W + 1 is also covered.
Tamper test: every single-coefficient change of g2 and of g3 is tried; it
requires at least one change on each side that the cover check rejects.

usage: verify_lambda_pair.py FILE [FILE ...]      (no args: built-in control)
"""

import json
import sys
from fractions import Fraction
from math import comb


def ev(c, s, p):
    return sum(ci * comb(s, e) for e, ci in enumerate(c, start=1)) % p


def covers(g2, g3, W):
    return all(ev(g2, s, 2) or ev(g3, s, 3) for s in range(1, W + 1))


def check(d):
    d2, d3, W, g2, g3 = d["d2"], d["d3"], d["W"], d["g2"], d["g3"]
    assert len(g2) <= d2 and len(g3) <= d3, "degree bound"
    assert all(x in (0, 1) for x in g2) and all(x in (0, 1, 2) for x in g3), "alphabet"
    if not covers(g2, g3, W):
        return None
    lam = Fraction(W + 1, (d2 + 1) * (d3 + 1))
    rej2 = sum(not covers(g2[:i] + [1 - g2[i]] + g2[i + 1:], g3, W) for i in range(len(g2)))
    rej3 = sum(not covers(g2, g3[:i] + [(g3[i] + t) % 3] + g3[i + 1:], W)
               for i in range(len(g3)) for t in (1, 2))
    ext = covers(g2, g3, W + 1)
    return lam, rej2, rej3, ext


def main():
    files = sys.argv[1:]
    if files:
        items = [(f, json.load(open(f))) for f in files]
    else:  # control: alternating degree-9 F_3 seed, lambda = 19/10
        items = [("control-seed-d3-9", {"d2": 0, "d3": 9, "W": 18, "g2": [],
                                       "g3": [1 if k % 2 else 2 for k in range(1, 10)]})]
    ok = True
    for name, d in items:
        r = check(d)
        if r is None:
            print(f"FAIL {name}: common zero in [1, {d['W']}]")
            ok = False
            continue
        lam, rej2, rej3, ext = r
        tamper = rej3 > 0 and (rej2 > 0 or d["d2"] == 0)
        print(f"{name}: d2={d['d2']} d3={d['d3']} W={d['W']} lambda={lam} = {float(lam):.6f}"
              f" {'GT2' if lam > 2 else 'LE2'}{' EXTENDS' if ext else ''}"
              f" tamper q:{rej2} F:{rej3}")
        print("VERIFIED")
        print("TAMPER_REJECTED" if tamper else "TAMPER_ACCEPTED")
        ok &= tamper
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
