#!/usr/bin/env python3
"""Wave 6B core scan, N<=14, K=1..6. Hard 180s."""
from __future__ import annotations

from pathlib import Path
import sys
import time

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))

from engine_client import compile_engine  # noqa: E402
from scan import ART, scan_instance, write_results  # noqa: E402

T0 = time.time()
DEADLINE = T0 + 170


def main():
    ART.mkdir(parents=True, exist_ok=True)
    compile_engine()
    results, duals = [], []
    jobs = [
        ("elliptic_r4", range(1, 5), True, True, True),
        ("dickson_r4", range(1, 5), True, True, True),
        ("elliptic_r6", range(1, 7), True, True, True),
        ("dickson_r6", range(1, 7), False, True, True),
        ("gl_cubic_N12", range(1, 7), True, True, True),
        ("e123_N14", range(1, 5), True, True, True),
        ("rand_cubic_N14", range(1, 7), False, True, False),
        ("lowcube_cubic_N14", range(1, 7), False, False, True),
    ]
    for name, Ks, w1, shift, slice_ in jobs:
        scan_instance(name, Ks, w1, shift, slice_, DEADLINE, results, duals)
    write_results(ART / "core.json", results, duals)
    print(f"CORE_DONE rows={len(results)} duals={len(duals)} t={time.time()-T0:.1f}s", flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
