#!/usr/bin/env python3
"""Print monomial-orbit counts for every catalogue group."""
from __future__ import annotations

import json
import sys
from pathlib import Path

from groups import catalogue_n26, catalogue_n27, catalogue_n28, close_group, point_orbits
from orbits import monomial_orbits

ROOT = Path(__file__).resolve().parent


def order_if_small(n, gens, limit=20000):
    try:
        return len(close_group(n, gens, limit=limit))
    except RuntimeError:
        return None


def census(items, compute_order=True):
    rows = []
    for item in items:
        n, gens = item["n"], item["gens"]
        porb = point_orbits(n, gens)
        _, _, counts = monomial_orbits(n, gens)
        order = order_if_small(n, gens, limit=200000) if compute_order else None
        row = {
            "name": item["name"],
            "family": item["family"],
            "note": item["note"],
            "n": n,
            "order": order,
            "point_orbits": [len(o) for o in porb],
            "m1": counts[0],
            "m2": counts[1],
            "m3": counts[2],
            "M": sum(counts),
        }
        rows.append(row)
        ord_s = str(order) if order is not None else ">limit"
        print(
            f"{row['name']:28s} n={n:2d} |G|={ord_s:>7s}  "
            f"pt={row['point_orbits']}  orbits={counts[0]},{counts[1]},{counts[2]}  M={row['M']}",
            flush=True,
        )
    return rows


def main():
    which = sys.argv[1] if len(sys.argv) > 1 else "all"
    out = {}
    if which in ("all", "27"):
        print("=== N=27 ===", flush=True)
        out["n27"] = census(catalogue_n27())
    if which in ("all", "26"):
        print("=== N=26 ===", flush=True)
        out["n26"] = census(catalogue_n26())
    if which in ("all", "28"):
        print("=== N=28 ===", flush=True)
        out["n28"] = census(catalogue_n28())
    path = ROOT / "artifacts" / "orbit_census.json"
    path.write_text(json.dumps(out, indent=2))
    print("wrote", path)


if __name__ == "__main__":
    main()
