#!/usr/bin/env python3
"""Decode a MiniSat model using the sidecar map from cnf_search."""
from __future__ import annotations

import argparse
import sys


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("map")
    ap.add_argument("model")
    args = ap.parse_args()
    mp = {}
    monos = []
    with open(args.map) as f:
        for line in f:
            parts = line.split()
            if not parts:
                continue
            if parts[0] == "M":
                M = int(parts[1])
            elif parts[0] in ("Q", "F0", "F1", "F2"):
                mp[parts[0]] = [int(x) for x in parts[1:]]
            elif parts[0] == "MONOS":
                monos = parts[1:]
    text = open(args.model).read().strip().split()
    if not text or text[0] != "SAT":
        print("NO_SAT_MODEL")
        return 1
    assign = {}
    for tok in text[1:]:
        if tok == "0":
            continue
        v = int(tok)
        assign[abs(v)] = v > 0
    q = [1 if assign.get(v, False) else 0 for v in mp["Q"]]
    f = []
    for a, b, c in zip(mp["F0"], mp["F1"], mp["F2"]):
        if assign.get(b, False):
            f.append(1)
        elif assign.get(c, False):
            f.append(2)
        else:
            f.append(0)
    print("MONOS", " ".join(monos))
    print("QCOEFF", " ".join(str(x) for x in q))
    print("FCOEFF", " ".join(str(x) for x in f))
    return 0


if __name__ == "__main__":
    sys.exit(main())
