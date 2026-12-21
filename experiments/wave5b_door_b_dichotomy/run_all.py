#!/usr/bin/env python3
"""Replay Wave 5B. Each child script carries its own 180s alarm."""
from __future__ import annotations

from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
scripts = [
    "run_scaling.py",
    "run_n18.py",
    "run_hunt.py",
    "run_bbr.py",
    "verify.py",
]


def main():
    for name in scripts:
        print(f"=== {name} ===", flush=True)
        p = subprocess.run([sys.executable, "-B", str(ROOT / name)], cwd=str(ROOT.parents[1]))
        if p.returncode != 0:
            return p.returncode
    return 0


if __name__ == "__main__":
    sys.exit(main())
