#!/usr/bin/env python3
"""Wave 7B character scan on e1+e2+e3 at N=20 and N=23, K=3. Hard 170s."""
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
        ("e123_N20", 3, char_specs(20, False), True),
        ("e123_N20", 4, char_specs(20, False), True),
        ("e123_N23", 3, char_specs(23, False), True),
    ]
    scan_jobs(jobs, DEADLINE, ART / "scan_large.json")
    print("LARGE_DONE", flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
