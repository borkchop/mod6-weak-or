#!/usr/bin/env python3
"""Wave 7A trace cubic N=14 K=6 character sweep. Hard 180s."""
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
    results, duals = [], []
    q = load_family("trace_cubic_N14")
    rec, dual = measure_instance(
        "trace_cubic_N14",
        q,
        6,
        n_rand=16,
        seed=8202,
        deadline=DEADLINE,
        exhaustive=False,
        shell_cap=4,
        compute_origin=False,
    )
    results.append(rec)
    if dual:
        duals.append(dual)
    write_json(ART / "mid4.json", {"results": results, "duals": duals})
    print(f"MID4_DONE rows={len(results)} duals={len(duals)} t={time.time()-T0:.1f}s", flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
