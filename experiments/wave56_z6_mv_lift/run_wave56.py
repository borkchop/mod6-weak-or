#!/usr/bin/env python3
"""Replay driver for Wave 56.

Recompiles the engine, reruns the lifting lemmas and the Grolmusz CRT
constructions, rechecks stored families, and invokes both independent
verifiers. Long searches are recorded as stored witnesses; pass --search
to repeat the short search battery.
"""

from __future__ import annotations

import json
import math
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
DATA = HERE / "data"
SEEDS = HERE / "seeds"
ENGINE = HERE / "engine"


def run(cmd, **kwargs):
    print("+", " ".join(cmd), flush=True)
    subprocess.check_call(cmd, **kwargs)


def load_M(path: Path) -> tuple[int, int]:
    n, M = map(int, path.read_text().splitlines()[0].split())
    return n, M


def main() -> None:
    DATA.mkdir(parents=True, exist_ok=True)
    run(
        [
            "g++",
            "-O3",
            "-march=native",
            "-std=c++17",
            "-fopenmp",
            "-o",
            str(ENGINE),
            str(HERE / "engine.cpp"),
        ]
    )
    run([sys.executable, str(HERE / "lifting.py")])
    run([sys.executable, str(HERE / "grolmusz.py")])

    if "--search" in sys.argv:
        run([str(ENGINE), "insert", "9", "62", str(SEEDS / "n9_M387.txt"), str(DATA / "n9_M390.txt")])
        run([str(ENGINE), "primecrt", "7", "8", "17", str(DATA / "n7_primecrt.txt")])
        run([str(ENGINE), "greedy", "7", "26", "6", "8", str(DATA / "n7_s134.txt")])

    # Engine check of every stored family against the full residue set.
    for path in sorted(SEEDS.glob("*.txt")) + sorted(DATA.glob("*.txt")):
        run([str(ENGINE), "check", str(path), "62"])

    run([sys.executable, str(HERE / "verify.py")])
    run([sys.executable, str(HERE / "verify_gram.py")])

    best = {}
    for path in sorted(SEEDS.glob("*.txt")) + sorted(DATA.glob("*.txt")):
        n, M = load_M(path)
        wall = 6 ** (n / 2.0)
        row = {
            "file": path.name,
            "n": n,
            "M": M,
            "c_poly": math.log(M) / (n * math.log(6.0)),
            "wall": wall,
            "crosses_wall": M > wall,
        }
        prev = best.get(str(n))
        if prev is None or M > prev["M"]:
            best[str(n)] = row

    summary = {
        "best_by_n": best,
        "cross_n_ge_7": any(best[k]["crosses_wall"] for k in best if int(k) >= 7),
        "n9_improved": best.get("9", {}).get("M", 0) >= 390,
        "lifting_report": "data/lifting_report.json",
        "grolmusz_report": "data/grolmusz_report.json",
    }
    (DATA / "summary.json").write_text(json.dumps(summary, indent=2) + "\n")
    print(json.dumps(summary, indent=2))
    print("WAVE56_OK")


if __name__ == "__main__":
    main()
