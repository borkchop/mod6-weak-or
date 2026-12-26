#!/usr/bin/env python3
"""Export verified control schemes used by Lane C."""
from __future__ import annotations

import json
import os
import sys

sys.path.insert(0, os.path.dirname(__file__))
from mm_lib import load_alphatensor_244, load_alphatensor_444, save_scheme, strassen2x2, transpose_bits
from verify_gf2_444 import verify_terms

HERE = os.path.dirname(os.path.abspath(__file__))
SEED = os.path.join(HERE, "seeds")


def main() -> int:
    os.makedirs(SEED, exist_ok=True)
    at = [(u, v, transpose_bits(w, 4, 4)) for u, v, w in load_alphatensor_444()]
    save_scheme(os.path.join(SEED, "alphatensor_r47.json"), at, name="alphatensor_r47")
    t244, _ = load_alphatensor_244()
    save_scheme(os.path.join(SEED, "alphatensor_244_r26.json"), t244, n=2, m=4, p=4, name="alphatensor_244_r26")
    save_scheme(os.path.join(SEED, "strassen2x2_r7.json"), strassen2x2(), n=2, m=2, p=2, name="strassen2x2")

    checks = [
        (os.path.join(SEED, "alphatensor_r47.json"), 4, 4, 4, 200),
        (os.path.join(SEED, "alphatensor_244_r26.json"), 2, 4, 4, 100),
        (os.path.join(SEED, "strassen2x2_r7.json"), 2, 2, 2, 50),
    ]
    ok = True
    for path, n, m, p, rnd in checks:
        with open(path, encoding="utf-8") as f:
            terms = [tuple(t) for t in json.load(f)["terms"]]
        rep = verify_terms(terms, n, m, p, rnd, 20261226)
        print(path, "VALID" if rep["valid"] else "INVALID", "rank", rep["rank"], "brent_bad", rep["brent_bad"])
        ok = ok and rep["valid"]
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
