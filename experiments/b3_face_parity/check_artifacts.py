#!/usr/bin/env python3
"""Recheck every saved witness pair (N <= 12) with the independent verifier."""
import gzip
import re
import signal
import sys
from pathlib import Path

from common import bbr_mod, e123, random_cubics, trace_monomial
from verify_b3 import verify_pair


def rebuild(name):
    n = int(re.search(r"(?:_N|_m)(\d+)", name).group(1))
    if name.startswith("e123"):
        return n, e123(n)
    if name.startswith("bbr_mod8"):
        return n, bbr_mod(n, 3)
    if name.startswith("tr_x7"):
        return n, trace_monomial(n, 7)
    s = int(name.rsplit("_s", 1)[1])
    return n, random_cubics(n, 5)[s]


def main():
    signal.alarm(300)
    ok = 0
    for p in sorted((Path(__file__).parent / "artifacts").glob("*.txt.gz")):
        name = p.name[:-7]
        lines = gzip.open(p, "rt").read().splitlines()
        K = int(lines[0].split("K=")[1])
        v = {int(a): int(b) for t, a, b in (l.split() for l in lines if l[:2] == "v ")}
        w = {int(a): int(b) for t, a, b in (l.split() for l in lines if l[:2] == "w ")}
        n, q = rebuild(name)
        r = verify_pair(q, n, K, v, w)
        assert r["primal_tamper_rejected"] and r["dual_tamper_rejected"]
        ok += 1
        print(f"{name}\tK={K}\tOK\t{r}")
    print(f"{ok} witness pairs verified")


if __name__ == "__main__":
    sys.exit(main())
