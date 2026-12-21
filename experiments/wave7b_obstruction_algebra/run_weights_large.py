#!/usr/bin/env python3
"""Wave 7B low-degree weights on e1+e2+e3 at N=20 and N=23. Hard 170s."""
from __future__ import annotations

import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))

from engine_client import compile_engine  # noqa: E402
from scanlib import ART, scan_jobs, weight_specs  # noqa: E402

DEADLINE = time.time() + 170


def main() -> int:
    ART.mkdir(parents=True, exist_ok=True)
    compile_engine()
    # N=23 K=4 is handled separately: one Gram already costs about 40s.
    jobs = [
        ("e123_N20", 3, weight_specs(20), True),
        ("e123_N23", 3, weight_specs(23)[:8], True),
    ]
    scan_jobs(jobs, DEADLINE, ART / "scan_weights_large.json")
    print("WEIGHTS_LARGE_DONE", flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
