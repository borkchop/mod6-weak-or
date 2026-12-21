#!/usr/bin/env python3
"""Locked Wave 7C replay.

The wrap-up cap stopped the unfinished sweep. This driver only checks that
the locked certificates are present. Verification is verify.py.
"""
from __future__ import annotations

from pathlib import Path

ROOT = Path(__file__).resolve().parent
ART = ROOT / "artifacts"
CERT = ART / "certs"


def main() -> None:
    rows = (ART / "results.tsv").read_text().splitlines()[1:]
    missing = []
    for ln in rows:
        name = ln.split("\t")[0]
        for ext in ("sep", "gate", "R", "kvan", "kdep"):
            path = CERT / f"{name}.{ext}"
            if not path.exists():
                missing.append(str(path))
    if missing:
        raise SystemExit("missing certificates: " + ", ".join(missing))
    print(f"LOCKED {len(rows)}/{len(rows)}")


if __name__ == "__main__":
    main()
