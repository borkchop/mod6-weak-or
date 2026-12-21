#!/usr/bin/env python3
"""Export Wave 24D raw matching-vector families to the Wave 38A text format."""

from __future__ import annotations

import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SRC = ROOT / "data" / "wave24d_witnesses.json"
OUT = Path(__file__).resolve().parent / "out" / "seeds"


def write_family(path: Path, m: int, u, v) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("w") as fh:
        fh.write(f"{m} {len(u)}\n")
        for uu, vv in zip(u, v):
            fh.write(" ".join(str(x) for x in uu + vv) + "\n")


def main() -> None:
    data = json.loads(SRC.read_text())
    OUT.mkdir(parents=True, exist_ok=True)
    for fam in data["families"]:
        write_family(OUT / f"m{fam['m']}.txt", fam["m"], fam["u"], fam["v"])
        print(f"exported m={fam['m']} M={fam['M']}")


if __name__ == "__main__":
    main()
