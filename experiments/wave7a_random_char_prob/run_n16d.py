#!/usr/bin/env python3
"""Wave 7A trace cubic N=16 K=5 character sweep. Hard 180s."""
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
    q = load_family("trace_cubic_N16")
    rec, dual = measure_instance(
        "trace_cubic_N16",
        q,
        5,
        n_rand=8,
        seed=9300,
        deadline=DEADLINE,
        exhaustive=False,
        shell_cap=2,
        compute_origin=False,
    )
    duals = [dual] if dual else []
    write_json(ART / "n16d.json", {"results": [rec], "duals": duals})
    print(f"N16D_DONE t={time.time()-T0:.1f}s", flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
