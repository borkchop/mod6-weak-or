#!/usr/bin/env python3
"""Anneal quadratics at N=11 toward the zero-subspace floor, then test an s=2 cover."""

from __future__ import annotations

import json
import random
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(HERE))

from common import anf_table, cover_decision, exact_zdim, f3_table


def main() -> None:
    rng = random.Random(11)
    n = 11
    mons = [m for m in range(1, 1 << n) if m.bit_count() <= 2]
    best = 99
    best_mons = []
    hits = []
    cur = set(m for m in mons if rng.random() < 0.5)
    h = anf_table(n, sorted(cur))
    cur_dim, exact, _ = exact_zdim(h, n, timeout_ms=5000)
    for step in range(400):
        m = mons[rng.randrange(len(mons))]
        if m in cur:
            cur.remove(m)
        else:
            cur.add(m)
        h = anf_table(n, sorted(cur))
        dim, exact, basis = exact_zdim(h, n, timeout_ms=5000)
        if not exact:
            # revert
            if m in cur:
                cur.remove(m)
            else:
                cur.add(m)
            continue
        if dim <= cur_dim or rng.random() < 0.05:
            cur_dim = dim
        else:
            if m in cur:
                cur.remove(m)
            else:
                cur.add(m)
        if cur_dim < best:
            best = cur_dim
            best_mons = sorted(cur)
            print(f"step {step} best {best}", flush=True)
        if cur_dim <= 4:
            hits.append(sorted(cur))
            status, terms = cover_decision(anf_table(n, sorted(cur)), n, 2, 40)
            print(f"FLOOR step {step} cover {status}", flush=True)
            if status == "SAT" and terms is not None:
                hh = anf_table(n, sorted(cur))
                ff = f3_table(n, terms)
                esc = sum(1 for x in range(1, 1 << n) if hh[x] == 0 and ff[x] == 0)
                print("escapes", esc, flush=True)
            break
    out = {
        "best_zdim": best,
        "best_mons": best_mons,
        "floor_hits": len(hits),
        "steps": 400,
    }
    (ROOT / "data" / "wave52d" / "anneal_n11.json").write_text(json.dumps(out, indent=2))
    print(json.dumps(out), flush=True)


if __name__ == "__main__":
    main()
