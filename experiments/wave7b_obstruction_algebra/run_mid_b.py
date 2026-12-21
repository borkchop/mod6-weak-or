#!/usr/bin/env python3
"""Wave 7B character scan for e2, e123, lowcube, and random cubic. Hard 170s."""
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
    jobs = [
        ("e2_N14", 3, char_specs(14, False), True),
        ("e2_N14", 5, char_specs(14, False), True),
        ("e2_N16", 3, char_specs(16, False), True),
        ("e2_N16", 5, char_specs(16, False), True),
        ("e123_N14", 1, char_specs(14, True), True),
        ("e123_N14", 2, char_specs(14, True), True),
        ("e123_N16", 2, char_specs(16, True), True),
        ("e123_N16", 3, char_specs(16, False), True),
        ("lowcube_N14", 3, char_specs(14, True), True),
        ("rand_cubic_N14", 2, char_specs(14, True), True),
    ]
    scan_jobs(jobs, DEADLINE, ART / "scan_mid_b.json")
    print("MIDB_DONE", flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
