#!/usr/bin/env python3
"""Follow-up searches after the first Wave 52D pass.

Saves the squares control witness, tests trace and matching forms, searches
N=11 quadratics at the proved zero-subspace floor, and retries degree-3
ternary covers that timed out.
"""

from __future__ import annotations

import json
import random
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(HERE))

from common import anf_table, cover_decision, exact_zdim, f3_table
from lane1 import (
    matching_quadratic,
    monomials_of_table,
    quadratic_floor,
    random_mons,
    trace_monomial_table,
)


def save_witness(path: Path, witnesses: list) -> None:
    path.write_text(json.dumps(witnesses))


def try_cover(name, n, d, h, s, budget, witnesses, rows):
    dim, exact, basis = exact_zdim(h, n, timeout_ms=30000)
    status, terms = cover_decision(h, n, s, budget)
    row = {
        "name": name,
        "N": n,
        "d": d,
        "s": s,
        "zdim": dim,
        "zdim_exact": exact,
        "zbasis": basis,
        "zeros": sum(1 for b in h if b == 0),
        "cover": status,
        "degree": max((m.bit_count() for m in monomials_of_table(h, n)), default=0),
    }
    if status == "SAT" and terms is not None:
        f = f3_table(n, terms)
        esc = sum(1 for x in range(1, 1 << n) if h[x] == 0 and f[x] == 0)
        row["escapes"] = esc
        if esc == 0:
            witnesses.append({
                "kind": "weak_or",
                "name": name,
                "N": n,
                "d": row["degree"],
                "s": s,
                "h_mons": monomials_of_table(h, n),
                "F_terms": [{"mon": m, "c": c} for m, c in terms],
                "zdim": dim,
                "zdim_exact": exact,
            })
    rows.append(row)
    print(json.dumps({k: row[k] for k in row if k != "zbasis"}), flush=True)
    return row


def main() -> None:
    out = ROOT / "data" / "wave52d"
    witnesses = []
    rows = []

    # Squares control, rebuilt from the stored first-pass terms.
    first = json.loads((out / "lane1_rows.json").read_text())
    sq = next(r for r in first if r["name"] == "squares_e2_N10")
    witnesses.append({
        "kind": "weak_or",
        "name": "squares_e2_N10",
        "N": 10,
        "d": 2,
        "s": 2,
        "h_mons": sq["h_mons"],
        "F_terms": sq["covers"]["2"]["terms"],
        "zdim": sq["zdim"],
        "zdim_exact": sq["zdim_exact"],
    })

    # Matching / bent quadratic, and the same form with a linear term.
    for n in (10, 11, 12):
        h = anf_table(n, matching_quadratic(n))
        try_cover(f"matching_N{n}", n, 2, h, 2, 30, witnesses, rows)
        mons = matching_quadratic(n) + [1]
        h = anf_table(n, mons)
        try_cover(f"matching_plus_x0_N{n}", n, 2, h, 2, 30, witnesses, rows)

    # Trace forms on F_2^k, then padded by unused coordinates up to the target length.
    for k, targets in ((4, (10, 11)), (5, (10, 11)), (6, (11, 12)), (8, (11, 12, 14))):
        for exp in (3, 5, 7, 11, 13):
            base = trace_monomial_table(k, exp)
            base_mons = monomials_of_table(base, k)
            deg = max((m.bit_count() for m in base_mons), default=0)
            for n in targets:
                if n < k:
                    continue
                h = bytearray(1 << n)
                for x in range(1 << n):
                    h[x] = base[x & ((1 << k) - 1)]
                try_cover(f"tr{exp}_k{k}_N{n}", n, deg, bytes(h), 2, 25, witnesses, rows)

    # Hunt N=11 quadratics whose zero-subspace dimension meets the floor 4.
    rng = random.Random(5211)
    floor_hits = 0
    tried = 0
    n11 = []
    while tried < 120 and floor_hits < 8:
        tried += 1
        mons = random_mons(11, 2, rng, 0.5)
        h = anf_table(11, mons)
        dim, exact, basis = exact_zdim(h, 11, timeout_ms=8000)
        item = {"tried": tried, "zdim": dim, "exact": exact, "floor": quadratic_floor(11)}
        if exact and dim == 4:
            floor_hits += 1
            status, terms = cover_decision(h, 11, 2, 40)
            item["cover"] = status
            if status == "SAT" and terms is not None:
                f = f3_table(11, terms)
                esc = sum(1 for x in range(1, 1 << 11) if h[x] == 0 and f[x] == 0)
                item["escapes"] = esc
                if esc == 0:
                    witnesses.append({
                        "kind": "weak_or",
                        "name": f"quad_floor_N11_{tried}",
                        "N": 11,
                        "d": 2,
                        "s": 2,
                        "h_mons": mons,
                        "F_terms": [{"mon": m, "c": c} for m, c in terms],
                        "zdim": dim,
                        "zdim_exact": True,
                    })
        n11.append(item)
        print("N11", json.dumps(item), flush=True)

    # Retry degree-3 partners on the small-zero-subspace N=12 candidates.
    for r in first:
        if r["N"] == 12 and r["zdim"] <= 5:
            h = anf_table(12, r["h_mons"])
            try_cover(r["name"] + "_s3_retry", 12, r["degree"], h, 3, 120, witnesses, rows)

    # One N=14 and one N=16 cubic with a longer s=2 budget is already decided.
    # Retry s=3 at N=14 for the quartic of zdim 4, which is the most plausible partner.
    e4 = next(r for r in first if r["name"] == "e4_N14")
    h = anf_table(14, e4["h_mons"])
    try_cover("e4_N14_s3", 14, 4, h, 3, 90, witnesses, rows)

    summary = {
        "rows": rows,
        "n11_floor_search": {
            "tried": tried,
            "floor_hits": floor_hits,
            "covers": [x for x in n11 if x.get("cover")],
            "min_zdim": min(x["zdim"] for x in n11),
        },
        "witness_names": [w["name"] for w in witnesses],
    }
    (out / "supplement.json").write_text(json.dumps(summary, indent=2))
    save_witness(out / "lane1_witnesses.json", witnesses)
    print("WITNESSES", summary["witness_names"], flush=True)


if __name__ == "__main__":
    main()
