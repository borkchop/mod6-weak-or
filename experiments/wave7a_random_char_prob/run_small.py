#!/usr/bin/env python3
"""Wave 7A small-N character sweep, N<=12. Hard 180s."""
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
        # name, K, n_rand, exhaustive, origin
        ("dickson_N8", 3, 256, True, True),
        ("elliptic_N8", 3, 256, True, True),
        ("e123_N12", 2, 4096, True, True),
        ("dickson_N12", 5, 4096, True, True),
        ("elliptic_N12", 5, 4096, True, True),
        ("e2_N12", 5, 4096, True, True),
        ("bsum_N9", 6, 512, True, True),
        ("bsum_N12", 5, 4096, True, True),
        ("bsum_N12", 9, 128, False, False),
    ]
    results, duals = [], []
    for i, (name, K, n_rand, exh, origin) in enumerate(jobs):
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
            seed=7000 + i,
            deadline=DEADLINE,
            exhaustive=exh,
            shell_cap=32,
            compute_origin=origin,
            kmax_origin=K + 2,
        )
        results.append(rec)
        if dual:
            duals.append(dual)
    write_json(ART / "small.json", {"results": results, "duals": duals})
    print(f"SMALL_DONE rows={len(results)} duals={len(duals)} t={time.time()-T0:.1f}s", flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
