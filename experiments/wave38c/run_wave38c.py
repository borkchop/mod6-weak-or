#!/usr/bin/env python3
"""Compile and run the Wave 38C searches under the per-script time cap."""

from __future__ import annotations

import subprocess
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
HERE = Path(__file__).resolve().parent
PER_SCRIPT = 180
TOTAL = 15 * 60


def run(cmd, timeout, cwd=ROOT):
    print("+", " ".join(cmd), flush=True)
    subprocess.run(cmd, cwd=cwd, check=True, timeout=timeout)


def main() -> int:
    t0 = time.time()

    def left():
        return TOTAL - (time.time() - t0)

    def cap():
        remain = left()
        if remain <= 5:
            raise SystemExit("total time cap exhausted")
        return min(PER_SCRIPT, remain)

    run(
        ["g++", "-O3", "-std=c++17", "-o", str(HERE / "cover_search"), str(HERE / "cover_search.cpp")],
        cap(),
    )
    run(
        ["g++", "-O3", "-std=c++17", "-o", str(HERE / "ring_search"), str(HERE / "ring_search.cpp")],
        cap(),
    )
    # Leave a few seconds inside the 180s script cap for process startup.
    run([str(HERE / "cover_search"), "170", str(HERE)], cap())
    run([str(HERE / "ring_search"), "60"], cap())
    run([sys.executable, str(ROOT / "scripts" / "verify_wave38c.py")], cap())
    print(f"TOTAL_ELAPSED {time.time() - t0:.3f}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
