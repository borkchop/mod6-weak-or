#!/usr/bin/env python3
"""Wave 7B character scan on N<=12. Hard 170s."""
from __future__ import annotations

import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))

from engine_client import compile_engine  # noqa: E402
from scanlib import ART, char_specs, scan_jobs  # noqa: E402

DEADLINE = time.time() + 170


def main() -> int:
    ART.mkdir(parents=True, exist_ok=True)
    compile_engine()
    jobs = []
    for K in (1, 2, 3):
        jobs.append(("dickson_N8", K, char_specs(8, True), True))
    for K in (1, 2, 3, 4, 5):
        jobs.append(("dickson_N12", K, char_specs(12, True), True))
        jobs.append(("e2_N12", K, char_specs(12, True), True))
    for K in (1, 2):
        jobs.append(("e123_N12", K, char_specs(12, True), True))
    scan_jobs(jobs, DEADLINE, ART / "scan_small.json")
    print("SMALL_DONE", flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
