#!/usr/bin/env python3
"""Project a known witness onto a smaller alphabet and repair by local search.

Also: insert one site into an n=6 witness and search nearby alphabets.
"""
from __future__ import annotations

import argparse
import json
import os
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, ".."))
LS = os.path.join(ROOT, "bin", "local_search")
VERIFY = os.path.join(HERE, "verify.py")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--init", required=True)
    ap.add_argument("--ms", required=True)
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--iters", type=int, default=200000)
    ap.add_argument("--restarts", type=int, default=8)
    ap.add_argument("--out", required=True)
    args = ap.parse_args()
    cmd = [
        LS, args.ms, "--init", args.init, "--seed", str(args.seed),
        "--iters", str(args.iters), "--restarts", str(args.restarts),
        "--out", args.out,
    ]
    p = subprocess.run(cmd)
    if os.path.exists(args.out):
        v = subprocess.run([sys.executable, VERIFY, args.out], capture_output=True, text=True)
        print(v.stdout)
        sys.exit(0 if v.returncode == 0 else 1)
    sys.exit(p.returncode)


if __name__ == "__main__":
    main()
