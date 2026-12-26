#!/usr/bin/env python3
"""Extend a matching-vector family by one coordinate and refill by insertion."""

from __future__ import annotations

import argparse
import random
import subprocess
from pathlib import Path


def load(path: Path):
    lines = path.read_text().strip().splitlines()
    n, M = map(int, lines[0].split())
    U = [list(map(int, lines[1 + i].split())) for i in range(M)]
    V = [list(map(int, lines[1 + M + i].split())) for i in range(M)]
    return n, U, V


def save(path: Path, U, V):
    n = len(U[0])
    with path.open("w") as fh:
        fh.write(f"{n} {len(U)}\n")
        for row in U:
            fh.write(" ".join(map(str, row)) + "\n")
        for row in V:
            fh.write(" ".join(map(str, row)) + "\n")


def ip(u, v):
    return sum(a * b for a, b in zip(u, v)) % 6


def try_extend(U, V, rng: random.Random):
    n = len(U[0])
    M = len(U)
    # Candidate extra coordinates with product 0 mod 6, so the diagonal stays 0.
    cands = [(x, y) for x in range(6) for y in range(6) if (x * y) % 6 == 0]
    order = list(range(M))
    rng.shuffle(order)
    used_u = set()
    used_v = set()
    kept_U, kept_V = [], []
    for i in order:
        rng.shuffle(cands)
        for x, y in cands:
            u = U[i] + [x]
            v = V[i] + [y]
            tu, tv = tuple(u), tuple(v)
            if tu in used_u or tv in used_v:
                continue
            if ip(u, v) != 0:
                continue
            ok = True
            for uu, vv in zip(kept_U, kept_V):
                if ip(u, vv) == 0 or ip(uu, v) == 0:
                    ok = False
                    break
            if not ok:
                continue
            kept_U.append(u)
            kept_V.append(v)
            used_u.add(tu)
            used_v.add(tv)
            break
    return kept_U, kept_V


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("infile")
    ap.add_argument("outfile")
    ap.add_argument("--tries", type=int, default=40)
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--engine", default="experiments/wave55_mv_asymmetric/engine")
    args = ap.parse_args()
    n, U, V = load(Path(args.infile))
    rng = random.Random(args.seed)
    best = None
    tmp_in = Path("/tmp/wave55_extend_in.txt")
    tmp_out = Path("/tmp/wave55_extend_out.txt")
    for t in range(args.tries):
        EU, EV = try_extend(U, V, rng)
        if not EU:
            continue
        save(tmp_in, EU, EV)
        subprocess.check_call(
            [args.engine, "insert", str(n + 1), "62", str(tmp_in), str(tmp_out)],
            stdout=subprocess.DEVNULL,
        )
        _, IU, IV = load(tmp_out)
        if best is None or len(IU) > len(best[0]):
            best = (IU, IV)
            print(f"try {t} extended_keep={len(EU)} after_insert={len(IU)}", flush=True)
    if best is None:
        raise SystemExit("no extension")
    save(Path(args.outfile), best[0], best[1])
    print(f"BEST n={n+1} M={len(best[0])}")


if __name__ == "__main__":
    main()
