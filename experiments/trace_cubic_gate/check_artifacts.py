#!/usr/bin/env python3
"""Replay saved separator and dual certificates."""
from __future__ import annotations

import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from verify import check_dual_with_tamper, check_separator  # noqa: E402


def load_q(path: Path):
    bits = path.read_text().strip()
    return [int(c) for c in bits]


def load_sep(path: Path):
    lines = path.read_text().splitlines()
    header = lines[0].split()
    assert header[0] == "SEP"
    n, o, origin = map(int, header[1:])
    P = [int(c) for c in lines[1].strip()]
    return n, o, origin, P


def load_dual(path: Path):
    lines = path.read_text().splitlines()
    assert lines[0].startswith("DUAL ")
    supp = []
    for line in lines[1:]:
        if line.strip():
            x, w = line.split()
            supp.append((int(x), int(w)))
    return supp


def main():
    art = HERE / "artifacts"
    names = sorted({p.stem for p in art.glob("*.q")})
    if not names:
        raise SystemExit("no artifacts")
    for name in names:
        q = load_q(art / f"{name}.q")
        n, o, origin, P = load_sep(art / f"{name}.sep")
        assert n == len(q).bit_length() - 1
        deg, viol = check_separator(q, P, expect_deg=o)
        assert P[0] == origin
        supp = load_dual(art / f"{name}.dual")
        moments, origin_w, ns = check_dual_with_tamper(q, supp, o - 1)
        print(
            f"OK {name} N={n} o={o} sep_deg={deg} viol={viol} "
            f"dual={ns} moments={moments} origin={origin_w} tamper=1"
        )


if __name__ == "__main__":
    main()
