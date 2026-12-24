#!/usr/bin/env python3
"""Run Wave 52D lane 1 and lane 2 and write summaries under data/wave52d."""

from __future__ import annotations

import json
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(HERE))

from lane1 import run_lane1
from lane2 import run_lane2


def build() -> None:
    subprocess.run(
        ["gcc", "-O3", "-march=native", "-o", str(HERE / "core"), str(HERE / "core.c")],
        check=True,
    )
    subprocess.run(
        ["gcc", "-O3", "-march=native", "-o", str(HERE / "covercnf"), str(HERE / "covercnf.c")],
        check=True,
    )
    subprocess.run(
        ["gcc", "-O3", "-march=native", "-o", str(HERE / "n28"), str(HERE / "n28.c")],
        check=True,
    )


def main() -> None:
    build()
    out = ROOT / "data" / "wave52d"
    out.mkdir(parents=True, exist_ok=True)
    n28 = subprocess.run([str(HERE / "n28"), "symcheck"], capture_output=True, text=True, check=True)
    (out / "n28_symcheck.txt").write_text(n28.stdout)
    scan = subprocess.run([str(HERE / "n28"), "scan"], capture_output=True, text=True, check=True)
    (out / "n28_scan.txt").write_text(scan.stdout)
    s1 = run_lane1(out)
    s2 = run_lane2(out)
    summary = {"lane1": s1, "lane2": {k: s2[k] for k in s2 if k != "families"}, "n28": n28.stdout}
    (out / "summary.json").write_text(json.dumps(summary, indent=2))
    print("LANE1 witnesses", s1.get("witness_names"))
    print("LANE2 best", s2.get("best_verified_M"), "at", s2.get("best_verified_m"))
    print("N28", n28.stdout.splitlines()[0])


if __name__ == "__main__":
    main()
