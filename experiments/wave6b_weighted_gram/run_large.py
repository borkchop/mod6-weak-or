#!/usr/bin/env python3
"""Wave 6B BBR-scale symmetric Grams. Hard 180s.

N=23 K=4 evaluation rank does not finish inside the cap, so this script
records Gram ranks and origin-pivot certificates only.
"""
from __future__ import annotations

from pathlib import Path
import json
import sys
import time

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))

from engine_client import compile_engine  # noqa: E402
from families import bits, e123  # noqa: E402
from scan import ART, alternating, lowmask, random_alpha  # noqa: E402

T0 = time.time()
DEADLINE = T0 + 170


def gram(n, K, kind, alpha, qbits):
    import subprocess
    from engine_client import ENGINE, parse_kv

    p = subprocess.run(
        [str(ENGINE), "gram", str(n), str(K), kind, str(alpha), "1"],
        input=qbits,
        text=True,
        capture_output=True,
        timeout=max(5, int(DEADLINE - time.time())),
    )
    if p.returncode != 0:
        raise RuntimeError(p.stderr)
    lines = p.stdout.splitlines()
    rec = parse_kv(lines[0])
    coeff = None
    if len(lines) > 1 and lines[1].startswith("COEFF"):
        coeff = [int(x) for x in lines[1].split()[1:]]
    return rec, coeff


def main():
    ART.mkdir(parents=True, exist_ok=True)
    compile_engine()
    results = []
    duals = []
    plans = [
        (20, [4], True),
        (23, [2, 3], True),
        (24, [2, 3], True),
    ]
    for n, Ks, rescue in plans:
        q = e123(n)
        qbits = bits(q)
        family = [
            ("unw", 0),
            ("parity", 0),
            ("char", 1),
            ("char", (1 << n) - 1),
            ("char", alternating(n)),
            ("char", lowmask(n, 6)),
            ("char", random_alpha(n)),
        ]
        for K in Ks:
            for kind, alpha in family:
                if time.time() > DEADLINE:
                    results.append({"N": n, "K": K, "kind": kind, "alpha": alpha, "skipped": "deadline"})
                    print(f"SKIP e123 N={n} K={K} {kind} deadline", flush=True)
                    break
                t0 = time.time()
                rec, coeff = gram(n, K, kind, alpha, qbits)
                row = {
                    "name": f"e123_N{n}",
                    "N": n,
                    "K": K,
                    "kind": kind,
                    "alpha": alpha,
                    "rank": rec["rank"],
                    "pivot": rec["pivot"],
                    "M": rec["M"],
                    "seconds": round(time.time() - t0, 3),
                }
                results.append(row)
                print(
                    f"e123_N{n} K={K} {kind} alpha={alpha} rank={rec['rank']}/{rec['M']} "
                    f"pivot={rec['pivot']} t={row['seconds']:.1f}s",
                    flush=True,
                )
                if rescue and coeff and kind != "unw":
                    # Store the first non-unweighted certificate; unw failure is known from pivot.
                    if not any(d["N"] == n and d["K"] == K for d in duals):
                        duals.append({"name": f"e123_N{n}", "N": n, "K": K, "kind": kind, "alpha": alpha, "c": coeff})
            else:
                continue
            break
    (ART / "large.json").write_text(json.dumps({"results": results, "duals": duals}, indent=2) + "\n")
    print(f"LARGE_DONE rows={len(results)} duals={len(duals)} t={time.time()-T0:.1f}s", flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
