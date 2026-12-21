#!/usr/bin/env python3
"""Wave 7A e1+e2+e3 N=23 K=4 Gram-only character sweep. Hard 180s.

Evaluation rank at this size does not finish inside the cap, so this script
records Gram ranks and origin-pivot certificates only. Wave 6B already
certified o > 4 on this row, and the BBR separator gives o <= 5.
"""
from __future__ import annotations

from pathlib import Path
import json
import random
import sys
import time

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))

from families import e123, load_family  # noqa: E402
from scanlib import ART, compile_engine, run_solve, run_sweep, set_omp, write_json  # noqa: E402

T0 = time.time()
DEADLINE = T0 + 170


def main():
    ART.mkdir(parents=True, exist_ok=True)
    set_omp()
    compile_engine()
    q = load_family("e123_N23")
    n, K = 23, 4
    rng = random.Random(11000)
    alphas = [0, 63, (1 << 23) - 1]
    # one coordinate, one weight-5, one alternating
    alphas.append(1)
    alphas.append((1 << 5) - 1)
    alt = sum(1 << i for i in range(23) if i % 2)
    alphas.append(alt)
    seen = set(alphas)
    while len([a for a in alphas if a not in (0, 63, (1 << 23) - 1, 1, 31, alt)]) < 6:
        a = rng.randrange(1 << 23)
        if a not in seen:
            seen.add(a)
            alphas.append(a)
    rows = run_sweep(n, K, q, alphas, max(5, int(DEADLINE - time.time())))
    piv = sum(int(r["pivot"]) for r in rows)
    full = sum(int(r["full"]) for r in rows)
    rand_rows = [r for r in rows if int(r["alpha"]) not in (0, 63, (1 << 23) - 1, 1, 31, alt)]
    # the six trailing random alphas
    rand_rows = rows[-6:]
    w_min = None
    pick = None
    for r in rows:
        if int(r["pivot"]):
            w = int(r["wt"])
            if w_min is None or w < w_min:
                w_min = w
                pick = int(r["alpha"])
    dual = None
    if pick is not None and DEADLINE - time.time() >= 20:
        coeff = run_solve(n, K, pick, q, max(5, int(DEADLINE - time.time())))
        if coeff is not None:
            dual = {"name": "e123_N23", "N": 23, "K": 4, "alpha": pick, "wt": pick.bit_count(), "c": coeff}
    rec = {
        "name": "e123_N23",
        "N": 23,
        "K": 4,
        "M": 10903,
        "rankE": None,
        "o_gt": 1,
        "o_gt_source": "Wave 6B certificate and BBR separator o<=5",
        "exhaustive": False,
        "p_rand": (sum(int(r["pivot"]) for r in rand_rows) / len(rand_rows)) if rand_rows else None,
        "p_full": (sum(int(r["full"]) for r in rand_rows) / len(rand_rows)) if rand_rows else None,
        "rand": {
            "samples": len(rand_rows),
            "pivots": sum(int(r["pivot"]) for r in rand_rows),
            "full": sum(int(r["full"]) for r in rand_rows),
        },
        "tested": rows,
        "w_min": w_min,
        "any_pivot": piv > 0,
        "n_tested": len(rows),
        "seconds": round(time.time() - T0, 3),
        "note": "rankE not recomputed; Delta omitted",
    }
    print(
        f"e123_N23 K=4 tested={len(rows)} pivots={piv} full={full} "
        f"p_rand={rec['p_rand']} w_min={w_min} t={rec['seconds']:.1f}s",
        flush=True,
    )
    for r in rows:
        print(
            f"  alpha={r['alpha']} wt={r['wt']} rank={r['rank']} full={r['full']} pivot={r['pivot']}",
            flush=True,
        )
    write_json(ART / "large2.json", {"results": [rec], "duals": [dual] if dual else []})
    print(f"LARGE2_DONE t={time.time()-T0:.1f}s", flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
