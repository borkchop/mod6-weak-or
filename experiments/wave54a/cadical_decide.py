#!/usr/bin/env python3
"""Decide whether a larger matching-vector family exists, using CaDiCaL."""

from __future__ import annotations

import argparse
import subprocess
import tempfile
import time
from pathlib import Path

from pysat.card import CardEnc, EncType
from pysat.formula import CNF

from sat_exact import bipartite_instance, symmetric_instance


def decide(adj, k: int, timeout: int) -> tuple[str, float]:
    nv = int(adj.shape[0])
    cnf = CNF()
    for i in range(nv):
        row = adj[i]
        for j in range(i + 1, nv):
            if not row[j]:
                cnf.append([-(i + 1), -(j + 1)])
    card = CardEnc.atleast(lits=list(range(1, nv + 1)), bound=k, encoding=EncType.seqcounter)
    cnf.extend(card.clauses)
    with tempfile.TemporaryDirectory() as td:
        path = Path(td) / "in.cnf"
        cnf.to_file(str(path))
        t0 = time.time()
        proc = subprocess.run(
            ["cadical", "-t", str(timeout), str(path)],
            capture_output=True,
            text=True,
        )
        elapsed = time.time() - t0
    out = proc.stdout + proc.stderr
    if "s UNSATISFIABLE" in out:
        return "UNSAT", elapsed
    if "s SATISFIABLE" in out:
        return "SAT", elapsed
    return "TIMEOUT", elapsed


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("kind", choices=["sym", "bip"])
    ap.add_argument("n", type=int)
    ap.add_argument("k", type=int)
    ap.add_argument("--S", default="1,2,3,4,5")
    ap.add_argument("--timeout", type=int, default=120)
    args = ap.parse_args()
    S = {int(x) for x in args.S.split(",") if x}
    if args.kind == "sym":
        iso, adj, _ = symmetric_instance(args.n, S)
        print(f"SYM n={args.n} iso={len(iso)} decide>={args.k}", flush=True)
    else:
        pairs, adj, _ = bipartite_instance(args.n, S)
        print(f"BIP n={args.n} pairs={len(pairs)} decide>={args.k}", flush=True)
    verdict, elapsed = decide(adj, args.k, args.timeout)
    print(f"CADICAL {args.kind} n={args.n} k={args.k} {verdict} elapsed={elapsed:.1f}", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
