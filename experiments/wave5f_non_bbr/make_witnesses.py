#!/usr/bin/env python3
from __future__ import annotations

import json
import os
import shutil

from witness_io import json_to_txt, symmetric_witness

HERE = os.path.dirname(os.path.abspath(__file__))


def main():
    src = "/tmp/witness_N10_e2.json"
    dst = os.path.join(HERE, "witness_N10_d2.json")
    if os.path.exists(src):
        shutil.copy(src, dst)
    elif not os.path.exists(dst):
        raise SystemExit("missing N=10 witness")
    with open(dst) as f:
        n10 = json.load(f)
    json_to_txt(n10, os.path.join(HERE, "witness_N10_d2.txt"))

    n27 = symmetric_witness(27, 3, (1, 1, 1), (0, 1, 2))
    with open(os.path.join(HERE, "witness_N27_d3.json"), "w") as f:
        json.dump(n27, f)
    json_to_txt(n27, os.path.join(HERE, "witness_N27_d3.txt"))
    print("wrote witnesses", "n10 q", len(n10["q"]), "b", len(n10["b"]), "n27 q", len(n27["q"]), "b", len(n27["b"]))


if __name__ == "__main__":
    main()
