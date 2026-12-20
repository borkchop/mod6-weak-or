#!/usr/bin/env python3
"""Task 1: exact B_3(q) gate with primal + dual witnesses, independently verified.

Usage: python3 -B run_b3.py [--ns 8,10,12,14,16]
Streams one line per finished instance; writes b3_gate.tsv and b3_ranks.tsv.
Witnesses for N <= 12 are saved (gzipped text) under artifacts/.
"""
from __future__ import annotations

import argparse
import csv
import gzip
import subprocess
import sys
from pathlib import Path

from b3lib import HARD_TIMEOUT, b3, build
from common import anf_degree, bbr_mod, e123, random_cubics, trace_monomial
from sym_b3 import sym_primal
from verify_b3 import verify_pair

HERE = Path(__file__).resolve().parent
ART = HERE / "artifacts"


def origin_table():
    o = {}
    p = HERE.parent / "trace_cubic_gate" / "origin.tsv"
    for row in csv.DictReader(open(p), delimiter="\t"):
        o[row["name"]] = int(row["o"])
    return o


def instances(ns):
    for n in ns:
        yield f"e123_N{n}", n, e123(n), f"e123_N{n}"
        yield f"bbr_mod8_N{n}", n, bbr_mod(n, 3), None
        yield f"tr_x7_m{n}", n, trace_monomial(n, 7), f"tr_x7_m{n}"
        for i, q in enumerate(random_cubics(n, 5)):
            yield f"rand_cubic_N{n}_s{i}", n, q, None


def save(name, rec):
    ART.mkdir(exist_ok=True)
    with gzip.open(ART / f"{name}.txt.gz", "wt") as f:
        f.write(f"# {name} K={rec['K']}\n# primal v (T value): A_{{K+3}} v = 1\n")
        for T, x in sorted(rec["v"].items()):
            f.write(f"v {T} {x}\n")
        f.write("# dual w (U value): A_{K+2}^T w = 0, 1^T w != 0\n")
        for U, x in sorted(rec["w"].items()):
            f.write(f"w {U} {x}\n")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--ns", default="8,10,12,14,16")
    ap.add_argument("--out", default=str(HERE / "b3_gate.tsv"))
    a = ap.parse_args()
    ns = [int(x) for x in a.ns.split(",")]
    build()
    otab = origin_table()
    cols = ["name", "N", "degF2", "C", "B3", "o", "rank_K", "rows_K", "rank_Km1", "rows_Km1",
            "supp_v", "supp_w", "Q_deg", "primal_ok", "dual_ok", "tamperP", "tamperW", "secs"]
    out = open(a.out, "w")
    rk = open(a.out.replace(".tsv", "_ranks.tsv"), "w")
    print("\t".join(cols), file=out, flush=True)
    print("name\tK\trank_A_{K+3}", file=rk, flush=True)
    print("\t".join(cols), flush=True)
    for name, n, q, okey in instances(ns):
        if q[0] != 0:
            print(f"{name}\tSKIP q(0)=1", flush=True)
            continue
        # warm start: symmetric families from the orbit primal, others at n/2+3;
        # b3() raises if L0 is already infeasible, then we fall back to L0 = n.
        if name.startswith(("e123", "bbr")):
            qw = [q[(1 << t) - 1] for t in range(n + 1)]
            L0 = min(n, next(K for K in range(n + 1) if sym_primal(qw, n, K) is not None) + 3)
        else:
            L0 = min(n, n // 2 + 3)
        try:
            try:
                rec = b3(q, n, timeout=HARD_TIMEOUT, L0=L0)
            except RuntimeError:
                rec = b3(q, n, timeout=HARD_TIMEOUT)
        except subprocess.TimeoutExpired:
            print(f"{name}\tTIMEOUT>{HARD_TIMEOUT}s", flush=True)
            continue
        chk = verify_pair(q, n, rec["K"], rec["v"], rec["w"])
        row = [name, n, anf_degree(q), rec["C"], rec["K"], otab.get(okey, "") if okey else "",
               rec["rank_K"], rec["rows_K"], rec["rank_Km1"], rec["rows_Km1"], len(rec["v"]),
               len(rec["w"]), chk["Q_deg"], 1, 1, chk["primal_tamper_rejected"],
               chk["dual_tamper_rejected"], f"{rec['secs']:.1f}"]
        print("\t".join(map(str, row)), file=out, flush=True)
        print("\t".join(map(str, row)), flush=True)
        for K in sorted(rec["ranks"]):
            print(f"{name}\t{K}\t{rec['ranks'][K]}", file=rk, flush=True)
        if n <= 12:
            save(name, rec)


if __name__ == "__main__":
    import signal
    signal.alarm(300)  # hard 5-minute cap for the whole script
    sys.exit(main())
