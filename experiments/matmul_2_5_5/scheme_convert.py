#!/usr/bin/env python3
"""Convert between Leaps-in-Bounds matmul YAML/text and JSON factor matrices."""

from __future__ import annotations

import argparse
import json
import sys

from verify_python import load_scheme


def to_json(U, V, W, path, field="Z"):
    obj = {
        "n": [2, 5, 5],
        "rank": len(U),
        "field": field,
        "U": U,
        "V": V,
        "W": W,
    }
    with open(path, "w", encoding="utf-8") as fh:
        json.dump(obj, fh)
        fh.write("\n")


def to_yaml(U, V, W, path, value=None, notes=""):
    r = len(U)
    value = r if value is None else value
    lines = [
        "constant: matmul-rank-2-5-5",
        "bound: upper",
        f"value: {value}",
        "kind: witness",
        "witness:",
        "  format: matmul",
        "  data: |",
    ]
    for u, v, w in zip(U, V, W):
        us = " ".join(str(x) for x in u)
        vs = " ".join(str(x) for x in v)
        ws = " ".join(str(x) for x in w)
        lines.append(f"    {us} ; {vs} ; {ws}")
    lines += [
        "submitted_by:",
        "  name: Dan Borkhus",
        "  affiliation: Independent",
        "date: 2026-12-26",
    ]
    if notes:
        lines.append(f'notes: "{notes}"')
    with open(path, "w", encoding="utf-8") as fh:
        fh.write("\n".join(lines) + "\n")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("src")
    ap.add_argument("dst")
    ap.add_argument("--field", default="Z")
    args = ap.parse_args()
    U, V, W = load_scheme(args.src)
    if args.dst.endswith(".json"):
        to_json(U, V, W, args.dst, field=args.field)
    else:
        to_yaml(U, V, W, args.dst)
    print(f"wrote {args.dst} rank={len(U)}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
