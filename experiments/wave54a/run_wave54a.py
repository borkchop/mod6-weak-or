#!/usr/bin/env python3
"""Wave 54A driver: bipartite versus symmetric Z/6Z matching vectors."""

from __future__ import annotations

import json
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
HERE = Path(__file__).resolve().parent
DATA = ROOT / "data" / "wave54a"
ENGINE = HERE / "engine"


def run(cmd, cwd=None):
    print("+", " ".join(cmd), flush=True)
    subprocess.check_call(cmd, cwd=cwd or ROOT)


def compile_engine() -> None:
    run(["gcc", "-O3", "-march=native", "-o", str(ENGINE), str(HERE / "engine.c")])


def main() -> int:
    DATA.mkdir(parents=True, exist_ok=True)
    compile_engine()
    log = []

    def eng(args):
        run([str(ENGINE), *args])

    # Exact calibrations that finish.
    eng(["exact_bip", "1", "62", "5000", str(DATA / "exact_bip_n1.txt")])
    eng(["exact_bip", "2", "62", "5000", str(DATA / "exact_bip_n2.txt")])
    eng(["exact_sym", "2", "62", "5000", str(DATA / "exact_sym_n2.txt")])
    eng(["exact_sym", "3", "62", "5000", str(DATA / "exact_sym_n3.txt")])
    eng(["exact_sym", "4", "62", "15000", str(DATA / "exact_sym_n4.txt")])
    eng(["exact_bip", "2", "26", "5000", str(DATA / "exact_bip_n2_s134.txt")])
    eng(["exact_sym", "4", "26", "10000", str(DATA / "exact_sym_n4_s134.txt")])

    # Recheck stored witnesses from the longer searches.
    for path in sorted(DATA.glob("*.txt")):
        n = int(path.read_text().split()[0])
        if n > 6:
            continue
        smask = "62"
        if "s134" in path.name:
            smask = "26"
        elif "s123" in path.name:
            smask = "14"
        elif "s145" in path.name:
            smask = "50"
        eng(["check", str(path), smask])

    summary = json.loads((DATA / "summary.json").read_text())
    (HERE / "run_log.txt").write_text(
        "Wave 54A replay finished. See data/wave54a/summary.json and scripts/verify_wave54a.py.\n",
        encoding="utf-8",
    )
    print("SUMMARY record_beaten", summary["record_beaten"], "c_above_half", summary["c_above_half"])
    return 0


if __name__ == "__main__":
    sys.exit(main())
