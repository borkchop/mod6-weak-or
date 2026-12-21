#!/usr/bin/env python3
"""Wave 7B character scan for Dickson and bent+cubic at N=14,16. Hard 170s."""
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
        ("dickson_N14", 2, char_specs(14, True), True),
        ("dickson_N14", 4, char_specs(14, False), True),
        ("dickson_N14", 6, char_specs(14, False), True),
        ("bent_plus_cubic_N14", 3, char_specs(14, True), True),
        ("bent_plus_cubic_N14", 6, char_specs(14, False), True),
        ("bent_plus_cubic_N16", 4, char_specs(16, False), True),
        ("bent_plus_cubic_N16", 5, char_specs(16, False), True),
    ]
    scan_jobs(jobs, DEADLINE, ART / "scan_mid.json")
    print("MID_DONE", flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
