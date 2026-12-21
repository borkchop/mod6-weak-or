#!/usr/bin/env python3
"""Wave 7A e1+e2+e3 N=20 K=4 character sweep. Hard 180s."""
from __future__ import annotations

from pathlib import Path
import sys
import time

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))

from families import load_family  # noqa: E402
from scanlib import ART, compile_engine, measure_instance, set_omp, write_json  # noqa: E402

T0 = time.time()
DEADLINE = T0 + 170


def main():
    ART.mkdir(parents=True, exist_ok=True)
    set_omp()
    compile_engine()
    q = load_family("e123_N20")
    rec, dual = measure_instance(
        "e123_N20",
        q,
        4,
        n_rand=8,
        seed=10001,
        deadline=DEADLINE,
        exhaustive=False,
        shell_cap=1,
        compute_origin=False,
    )
    # Preserve the successful N=20 K=3 row already stored.
    prev = {}
    path = ART / "large.json"
    if path.exists():
        prev = __import__("json").loads(path.read_text())
    results = [r for r in prev.get("results", []) if r.get("K") == 3 and r.get("name") == "e123_N20" and "p_rand" in r]
    duals = [d for d in prev.get("duals", []) if d.get("K") == 3]
    results.append(rec)
    if dual:
        duals.append(dual)
    write_json(path, {"results": results, "duals": duals})
    print(f"LARGE_DONE t={time.time()-T0:.1f}s", flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
