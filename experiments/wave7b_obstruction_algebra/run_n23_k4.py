#!/usr/bin/env python3
"""Wave 7B e1+e2+e3 at N=23, K=4: unweighted obstruction and two rescue characters."""
from __future__ import annotations

import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))

from engine_client import compile_engine  # noqa: E402
from families import alternating, lowmask  # noqa: E402
from scanlib import ART, scan_jobs  # noqa: E402

DEADLINE = time.time() + 170


def main() -> int:
    ART.mkdir(parents=True, exist_ok=True)
    compile_engine()
    n = 23
    specs = [
        "unw",
        f"char {(1 << n) - 1}",
        f"char {lowmask(n, 6)}",
        f"char {alternating(n)}",
    ]
    scan_jobs([("e123_N23", 4, specs, True)], DEADLINE, ART / "scan_n23_k4.json")
    print("N23K4_DONE", flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
