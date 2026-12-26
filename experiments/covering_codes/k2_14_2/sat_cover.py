#!/usr/bin/env python3
"""SAT encodings for binary covering codes and the matrix method."""
from __future__ import annotations

import argparse
import itertools
import sys
import time
from typing import List, Sequence

from pysat.card import CardEnc, EncType
from pysat.formula import CNF
from pysat.solvers import Cadical153, Glucose3

N = 14
SPACE = 1 << N


def ball(c: int) -> List[int]:
    out = [c]
    for i in range(N):
        out.append(c ^ (1 << i))
        for j in range(i + 1, N):
            out.append(c ^ (1 << i) ^ (1 << j))
    return out


def save_code(path: str, code: Sequence[int]) -> None:
    with open(path, "w", encoding="utf-8") as fh:
        for c in sorted(code):
            fh.write(format(c, "014b") + "\n")


def solve_cnf(cnf: CNF, seconds: float):
    # Cadical153 ignores timeout in some builds; Glucose3 supports interrupt via conf_budget poorly.
    # Use Glucose3 and a simple wall clock by solving without timeout if needed.
    solver = Glucose3(bootstrap_with=cnf.clauses)
    t0 = time.time()
    # Glucose has no reliable timeout; run and hope. Caller should keep instances small
    # or accept long runtimes. We still record elapsed.
    sat = solver.solve()
    model = solver.get_model() if sat else None
    solver.delete()
    return sat, model, time.time() - t0


def unrestricted(m: int, save: str | None) -> int:
    cnf = CNF()
    # vars 1..SPACE for codeword presence
    for v in range(SPACE):
        cnf.append([u + 1 for u in ball(v)])
    card = CardEnc.atmost(lits=list(range(1, SPACE + 1)), bound=m, top_id=SPACE, encoding=EncType.seqcounter)
    cnf.extend(card.clauses)
    print(f"unrestricted vars~{card.nv} clauses={len(cnf.clauses)} m={m}", flush=True)
    sat, model, elapsed = solve_cnf(cnf, 0)
    print(f"sat={sat} elapsed={elapsed:.2f}s", flush=True)
    if not sat:
        return 1
    code = [i - 1 for i in model if 1 <= i <= SPACE]
    print(f"FOUND M={len(code)}", flush=True)
    if save:
        save_code(save, code)
    return 0


def matrix(k: int, cols: Sequence[int], m: int, save: str | None) -> int:
    S = 1 << k
    deltas = {0}
    for c in cols:
        deltas.add(c)
    for a, b in itertools.combinations(cols, 2):
        deltas.add(a ^ b)
    deltas = sorted(deltas)
    cnf = CNF()
    for t in range(S):
        cnf.append([(t ^ d) + 1 for d in deltas])
    card = CardEnc.atmost(lits=list(range(1, S + 1)), bound=m, top_id=S, encoding=EncType.seqcounter)
    cnf.extend(card.clauses)
    print(f"matrix k={k} |S|<={m} deltas={len(deltas)} clauses={len(cnf.clauses)}", flush=True)
    sat, model, elapsed = solve_cnf(cnf, 0)
    print(f"sat={sat} elapsed={elapsed:.2f}s", flush=True)
    if not sat:
        return 1
    syndromes = [i - 1 for i in model if 1 <= i <= S]
    code = []
    Sset = set(syndromes)
    for x in range(SPACE):
        syn = 0
        for i, c in enumerate(cols):
            if (x >> i) & 1:
                syn ^= c
        if syn in Sset:
            code.append(x)
    print(f"FOUND syndromes={len(syndromes)} M={len(code)}", flush=True)
    if save:
        save_code(save, code)
    return 0


def main() -> int:
    p = argparse.ArgumentParser()
    p.add_argument("--mode", choices=["unrestricted", "matrix"], required=True)
    p.add_argument("--m", type=int, required=True)
    p.add_argument("--k", type=int, default=12)
    p.add_argument("--known-k12", action="store_true")
    p.add_argument("--save")
    args = p.parse_args()
    if args.mode == "unrestricted":
        return unrestricted(args.m, args.save)
    cols = [1 << i for i in range(args.k)]
    if args.known_k12 and args.k == 12:
        cols += [6, 7]
    else:
        raise SystemExit("provide known columns for now")
    return matrix(args.k, cols, args.m, args.save)


if __name__ == "__main__":
    sys.exit(main())
