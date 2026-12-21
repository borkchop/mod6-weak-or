#!/usr/bin/env python3
"""Wave 7B low-degree F3 weight scan on unweighted pivot failures. Hard 170s."""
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
    jobs = [
        ("dickson_N12", 1, weight_specs(12), True),
        ("dickson_N12", 2, weight_specs(12), True),
        ("e2_N12", 2, weight_specs(12), True),
        ("e2_N12", 4, weight_specs(12), True),
        ("e123_N12", 2, weight_specs(12), True),
        ("e123_N14", 2, weight_specs(14), True),
        ("lowcube_N14", 3, weight_specs(14), True),
        ("rand_cubic_N14", 2, weight_specs(14), True),
        ("dickson_N14", 2, weight_specs(14), True),
        ("bent_plus_cubic_N14", 3, weight_specs(14), True),
        ("e123_N16", 3, weight_specs(16), True),
        ("e2_N16", 5, weight_specs(16), True),
        ("dickson_N14", 6, weight_specs(14), True),
        ("bent_plus_cubic_N16", 5, weight_specs(16), True),
    ]
    scan_jobs(jobs, DEADLINE, ART / "scan_weights.json")
    print("WEIGHTS_DONE", flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
