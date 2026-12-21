#!/usr/bin/env python3
"""Solve a k-block weak-OR SMT instance with Z3 and print SAT/UNSAT."""
from __future__ import annotations

import argparse
import subprocess
import sys
import time


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("smt")
    ap.add_argument("--timeout", type=int, default=120)
    args = ap.parse_args()
    t0 = time.time()
    try:
        proc = subprocess.run(
            ["z3", f"-T:{args.timeout}", args.smt],
            capture_output=True,
            text=True,
            timeout=args.timeout + 5,
        )
    except subprocess.TimeoutExpired:
        print("Z3_TIMEOUT")
        return 3
    out = (proc.stdout or "") + (proc.stderr or "")
    print(out)
    print(f"Z3_SECONDS {time.time() - t0:.3f}")
    if "unsat" in out.splitlines()[0:3] or out.strip().startswith("unsat"):
        print("Z3_UNSAT")
        return 0
    if out.strip().startswith("sat"):
        print("Z3_SAT")
        return 0
    print("Z3_UNKNOWN")
    return 2


if __name__ == "__main__":
    sys.exit(main())
