#!/usr/bin/env python3
"""Symmetric square-form partner for e1+e2+e3 up to N = 28.

b(x) = sum_{j=1}^D c_j C(|x|, j) (mod 3) must be nonzero at every weight
w = 4, 8, ..., <= N (Z(e123) = weights = 0 mod 4).  Exhaustive over c in F3^D;
reports the minimal symmetric D (an upper bound on d_3^sq) with a witness, the
witness re-evaluated on the full cube for N <= 16 (verify_sq), and
ceil(o/2) where o(Z(e123)) is certified (trace_cubic_gate/origin.tsv, N <= 16).
"""
import csv
import itertools
import signal
import sys
from math import comb
from pathlib import Path

from verify_sq import check_with_tamper

HERE = Path(__file__).resolve().parent


def main():
    signal.alarm(180)
    o = {}
    for r in csv.DictReader(open(HERE.parent / "trace_cubic_gate" / "origin.tsv"), delimiter="\t"):
        if r["name"].startswith("e123_N"):
            o[int(r["N"])] = int(r["o"])
    print("N\td_sym\tcoeffs\to(Z)\tceil(o/2)\tfull_cube_check")
    for n in range(4, 29):
        ws = list(range(4, n + 1, 4))
        for D in range(1, 10):
            hit = None
            for c in itertools.product(range(3), repeat=D):
                if all(sum(cj * comb(w, j + 1) for j, cj in enumerate(c)) % 3 for w in ws):
                    hit = c
                    break
            if hit:
                break
        chk = "-"
        if n <= 16:
            q = [0 if bin(x).count("1") % 4 == 0 else 1 for x in range(1 << n)]
            b = [sum(cj * comb(bin(x).count("1"), j + 1) for j, cj in enumerate(hit)) % 3
                 for x in range(1 << n)]
            chk = f"deg={check_with_tamper(q, n, D, b)} ok+tamper"
        oo = o.get(n, "")
        print(f"{n}\t{D}\t{hit}\t{oo}\t{-(-oo // 2) if oo != '' else ''}\t{chk}", flush=True)


if __name__ == "__main__":
    sys.exit(main())
