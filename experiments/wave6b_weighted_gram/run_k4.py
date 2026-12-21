#!/usr/bin/env python3
"""Decisive e123 N=23 K=4 origin-pivot test. Hard 180s."""
from __future__ import annotations

from pathlib import Path
import json
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))

from engine_client import ENGINE, compile_engine, parse_kv  # noqa: E402
from families import bits, e123  # noqa: E402
from scan import ART, alternating  # noqa: E402

T0 = time.time()


def main():
    ART.mkdir(parents=True, exist_ok=True)
    compile_engine()
    qbits = bits(e123(23))
    tests = [("unw", 0), ("parity", 0), ("char", 63), ("char", alternating(23))]
    rows = []
    dual = None
    for kind, alpha in tests:
        if time.time() - T0 > 165:
            rows.append({"kind": kind, "alpha": alpha, "skipped": "deadline"})
            print(f"SKIP {kind} deadline", flush=True)
            break
        t0 = time.time()
        p = subprocess.run(
            [str(ENGINE), "gram", "23", "4", kind, str(alpha), "1"],
            input=qbits,
            text=True,
            capture_output=True,
            timeout=80,
        )
        if p.returncode != 0:
            raise RuntimeError(p.stderr)
        lines = p.stdout.splitlines()
        rec = parse_kv(lines[0])
        row = {
            "name": "e123_N23",
            "N": 23,
            "K": 4,
            "kind": kind,
            "alpha": alpha,
            "rank": rec["rank"],
            "pivot": rec["pivot"],
            "M": rec["M"],
            "seconds": round(time.time() - t0, 3),
        }
        rows.append(row)
        print(
            f"e123_N23 K=4 {kind} alpha={alpha} rank={rec['rank']}/{rec['M']} pivot={rec['pivot']} t={row['seconds']:.1f}s",
            flush=True,
        )
        if rec["pivot"] and dual is None and len(lines) > 1 and lines[1].startswith("COEFF"):
            dual = {
                "name": "e123_N23",
                "N": 23,
                "K": 4,
                "kind": kind,
                "alpha": alpha,
                "c": [int(x) for x in lines[1].split()[1:]],
            }
    (ART / "k4.json").write_text(json.dumps({"results": rows, "dual": dual}, indent=2) + "\n")
    print(f"K4_DONE rows={len(rows)} dual={dual is not None} t={time.time()-T0:.1f}s", flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
