#!/usr/bin/env python3
"""Exact table of (o(Z), d_3^sq(q), 2 d_3^sq - o) with certificates.

o(Z): separator of degree o (trace_cubic_gate/origin_f3.cpp) and dual measure of
degree o-1 (dual_f3.c), both checked by trace_cubic_gate/verify.py with tamper.
d_3^sq: since o <= 2 d_3^sq, ceil(o/2) is a certified lower bound; a SAT witness
b at D = ceil(o/2) (checked by verify_sq.py, with tamper) closes it.  If SAT says
UNSAT at D, the gap is real and D is raised (UNSAT is re-confirmed with a second
solver, glucose4, on the same CNF).
"""
from __future__ import annotations

import argparse
import random
import signal
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "trace_cubic_gate"))
from gf2 import anf_degree, e123, random_cubic, trace_monomial  # noqa: E402
from run_gate import build, dual_measure, origin_sep  # noqa: E402
from verify import check_dual_with_tamper, check_separator  # noqa: E402


def anf_to_table(n, monos):
    a = [0] * (1 << n)
    for m in monos:
        a[m] ^= 1
    for i in range(n):
        for x in range(1 << n):
            if x >> i & 1:
                a[x] ^= a[x ^ (1 << i)]
    return a

from sq_sat import rot, solve  # noqa: E402
from verify_sq import check_with_tamper  # noqa: E402

SEED = 20261222


def sym(n, f):
    return [f(bin(x).count("1")) for x in range(1 << n)]


def instances(which, ns):
    rng = random.Random(SEED)
    for n in ns:
        if which == "e123":
            yield f"e123_N{n}", n, e123(n), True
        elif which == "bbr":
            yield f"bbr_mod2_N{n}", n, sym(n, lambda w: int(w % 2 != 0)), True      # d=1
            yield f"e2_N{n}", n, sym(n, lambda w: (w * (w - 1) // 2) % 2), True      # d=2
            yield f"e1+e2_N{n}", n, sym(n, lambda w: (w + w * (w - 1) // 2) % 2), True  # d=2
            yield f"e1..e4_N{n}", n, sym(n, lambda w: sum(__import__('math').comb(w, j) for j in range(1, 5)) % 2), True  # d=4
            yield f"bbr_mod8_N{n}", n, sym(n, lambda w: int(w % 8 != 0)), True     # d=7
        elif which == "cubic":
            yield f"tr_x7_m{n}", n, trace_monomial(n, 7), False
            for i in range(2):
                yield f"rand_cubic_N{n}_s{i}", n, random_cubic(n, rng), False
            ms = rng.sample([sum(1 << i for i in c) for c in __import__('itertools').combinations(range(n), 3)], 4)
            yield f"sparse4_cubic_N{n}", n, anf_to_table(n, ms), False
        elif which == "quad":
            for i in range(2):
                ms = [m for m in range(1, 1 << n) if bin(m).count("1") <= 2 and rng.random() < 0.5]
                yield f"rand_quad_N{n}_s{i}", n, anf_to_table(n, ms), False


def run(name, n, q, shift_inv, tmo):
    t0 = time.time()
    P_o, P = origin_sep(q)
    o = P_o
    check_separator(q, P, expect_deg=o)
    supp = dual_measure(q, o - 1) if o >= 1 else []
    if o >= 1:
        check_dual_with_tamper(q, supp, o - 1)
    D = max(1, -(-o // 2))
    status = []
    while True:
        r, b = (None, None)
        if shift_inv:
            r, b = solve(q, n, D, timeout=tmo / 2, cyclic=True)
            if r is False:
                r = None
        if r is not True:
            r, b = solve(q, n, D, timeout=tmo)
        if r is True:
            d = check_with_tamper(q, n, D, b)
            exact = (D == max(1, -(-o // 2))) or "unsat-below"
            return [name, n, anf_degree(q), o, D, 2 * D - o, "EXACT" if exact is True else exact,
                    d, ";".join(status) or "-", f"{time.time() - t0:.1f}"]
        if r is None:
            return [name, n, anf_degree(q), o, f">={D}" if not status else f">={D}", "?", "TIMEOUT",
                    "-", ";".join(status) or "-", f"{time.time() - t0:.1f}"]
        r2, _ = solve(q, n, D, timeout=tmo, name="minisat22")
        status.append(f"UNSAT@{D}(glucose{',minisat' if r2 is False else ',minisat?'})")
        D += 1


def main():
    signal.alarm(180)
    ap = argparse.ArgumentParser()
    ap.add_argument("--set", required=True)
    ap.add_argument("--ns", required=True)
    ap.add_argument("--tmo", type=float, default=30)
    a = ap.parse_args()
    build()
    print("name\tN\tdegF2\to(Z)\td3sq\t2d3sq-o\tstatus\tdeg(b)\tunsat_log\tsecs", flush=True)
    for name, n, q, si in instances(a.set, [int(x) for x in a.ns.split(",")]):
        if q[0] != 0 or all(q[1:]):
            continue  # need q(0)=0 and Z\{0} nonempty
        print("\t".join(map(str, run(name, n, q, si, a.tmo))), flush=True)


if __name__ == "__main__":
    sys.exit(main())
