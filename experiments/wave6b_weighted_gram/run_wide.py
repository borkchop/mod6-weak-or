#!/usr/bin/env python3
"""Wave 6B N=16 and selected larger Grams. Hard 180s."""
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
        ("e123_N16", range(1, 5), True, False, True),
        ("rand_cubic_N16", range(1, 5), False, False, True),
        ("gl_cubic_N16", range(1, 5), False, False, True),
        ("e123_N20", range(1, 5), False, False, False),
        ("rand_cubic_N20", range(1, 4), False, False, False),
    ]
    for name, Ks, w1, shift, slice_ in jobs:
        scan_instance(name, Ks, w1, shift, slice_, DEADLINE, results, duals)
    write_results(ART / "wide.json", results, duals)
    print(f"WIDE_DONE rows={len(results)} duals={len(duals)} t={time.time()-T0:.1f}s", flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
