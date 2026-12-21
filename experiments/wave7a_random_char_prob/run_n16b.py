#!/usr/bin/env python3
"""Wave 7A N=16 K=5 character sweep. Hard 180s."""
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
    jobs = [
        ("bent_plus_cubic_N16", 5, 16, False, 4),
        ("e2_N16", 5, 12, False, 4),
        ("lowcube_N16", 5, 12, False, 4),
        ("rand_cubic_N16", 5, 16, False, 4),
        ("trace_cubic_N16", 5, 16, False, 4),
    ]
    results, duals = [], []
    for i, (name, K, n_rand, origin, shell_cap) in enumerate(jobs):
        if time.time() > DEADLINE:
            results.append({"name": name, "K": K, "skipped": "deadline"})
            print(f"SKIP {name} K={K} deadline", flush=True)
            continue
        q = load_family(name)
        rec, dual = measure_instance(
            name,
            q,
            K,
            n_rand=n_rand,
            seed=9100 + i,
            deadline=DEADLINE,
            exhaustive=False,
            shell_cap=shell_cap,
            compute_origin=origin,
            kmax_origin=K + 1,
        )
        results.append(rec)
        if dual:
            duals.append(dual)
        write_json(ART / "n16b.json", {"results": results, "duals": duals})
    print(f"N16B_DONE rows={len(results)} duals={len(duals)} t={time.time()-T0:.1f}s", flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
