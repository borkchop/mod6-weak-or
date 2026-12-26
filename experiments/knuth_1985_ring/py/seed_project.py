#!/usr/bin/env python3
"""Project a witness onto a target alphabet and emit a FIXED rule file.

Entries whose neighbourhood still fits in the target alphabet are kept,
with the output clamped into range.  Used only as a search seed: SAT
would give a witness; UNSAT excludes only this seed.
"""
from __future__ import annotations

import argparse
import json


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("witness")
    ap.add_argument("ms")
    ap.add_argument("out")
    ap.add_argument("--free-sites", default="", help="comma sites whose rules stay free")
    args = ap.parse_args()
    w = json.load(open(args.witness))
    src = w["ms"]
    tgt = [int(x) for x in args.ms.split(",")]
    if len(src) != len(tgt):
        raise SystemExit("seed and target must have the same length")
    free = {int(x) for x in args.free_sites.split(",") if x != ""}
    n = len(tgt)
    lines = []
    for i, table in enumerate(w["rules"]):
        if i in free:
            continue
        ml, mr = tgt[(i - 1) % n], tgt[(i + 1) % n]
        for key, y in table.items():
            a, x, b = (int(t) for t in key.split(","))
            if a < ml and x < tgt[i] and b < mr:
                yy = y if y < tgt[i] else x
                lines.append(f"{i} {a} {x} {b} {yy}")
    with open(args.out, "w") as f:
        f.write("\n".join(lines) + "\n")
    print(f"wrote {len(lines)} fixed entries to {args.out}")


if __name__ == "__main__":
    main()
