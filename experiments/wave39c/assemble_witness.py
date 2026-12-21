#!/usr/bin/env python3
"""Assemble the Wave 39C witness from the four search outputs."""

from __future__ import annotations

import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
EXP = ROOT / "experiments" / "wave39c"


def load(name: str) -> dict:
    return json.loads((EXP / name).read_text())


def better(a: dict, b: dict) -> dict:
    # Compare lambda_num/lambda_den exactly.
    if a["lambda_num"] * b["lambda_den"] >= b["lambda_num"] * a["lambda_den"]:
        return a
    return b


def main() -> None:
    census = load("census.json")["best"]
    anneal = load("anneal.json")["best"]
    uni = better(census, anneal)
    multi = load("multi.json")
    pairs = load("pairs.json")
    witness = {
        "univariate": uni,
        "multi": multi,
        "pairs": pairs,
        "reduction_seed": {
            "c2": [0],
            "c3": [0, 1, 2, 1, 2, 1, 2, 1, 2, 1],
            "D": 9,
            "w": 4,
            "n": 12,
            "first_zero": 19,
        },
        "baseline_pr129": {"lambda_num": 487, "lambda_den": 244, "d3": 243},
    }
    out = ROOT / "data" / "wave39c_witness.json"
    out.write_text(json.dumps(witness, indent=2) + "\n")
    print(f"WROTE {out}")
    print(f"BEST_LAMBDA {uni['lambda_num']}/{uni['lambda_den']}")


if __name__ == "__main__":
    main()
