#!/usr/bin/env python3
"""Write the finite Grolmusz / Kutin / Veronese tables used by wave 19b."""
from __future__ import annotations

import importlib.util
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "wave19b"

spec = importlib.util.spec_from_file_location("baseline", ROOT / "scripts" / "wave19b_baseline.py")
baseline = importlib.util.module_from_spec(spec)
spec.loader.exec_module(baseline)


def main() -> None:
    OUT.mkdir(parents=True, exist_ok=True)
    lemma = [baseline.grolmusz_lemma_sizes(n) for n in range(2, 16)]
    # n=12 already has universe far above 1e6; stop once past the requested range.
    dims = list(range(6, 41)) + [50, 80, 100, 150, 200, 300, 500, 1000, 10000, 100000, 1000000]
    veronese = [baseline.veronese_row(h) for h in range(2, 28)]
    rows = []
    for m in dims:
        g_best = None
        for row in lemma:
            if row["universe"] <= m and (g_best is None or row["family"] > g_best["family"]):
                g_best = row
        k_best = baseline.best_kutin_for_dimension(m, t_limit=400)
        v_best = None
        for row in veronese:
            if row["dimension"] <= m and (v_best is None or row["family"] > v_best["family"]):
                v_best = row
        k_family = k_best["family_exact"]
        rows.append(
            {
                "m": m,
                "M_G": None if g_best is None else g_best["family"],
                "M_G_universe": None if g_best is None else g_best["universe"],
                "M_G_or_n": None if g_best is None else g_best["or_n"],
                "M_Kutin_collapsed": k_family,
                "M_Kutin_log10": k_best.get("log10_family"),
                "M_Kutin_dimension": k_best["dimension"],
                "M_Kutin_params": k_best["params"],
                "M_Veronese": None if v_best is None else v_best["family"],
                "M_Veronese_dimension": None if v_best is None else v_best["dimension"],
            }
        )
    payload = {
        "constants": {
            "normalization": "|F| = exp(c (log n)^2 / log log n), exp and log inverse",
            "grolmusz_2000_remark": "c roughly 3^{-2} = 1/9 for modulus 6",
            "kutin_attribution_of_grolmusz_all_n": "1/648",
            "best_published": "Kutin 2002: every c < 1/4 for infinitely many dimensions",
            "bdl_efremenko": "no improvement of the construction constant",
        },
        "grolmusz_lemma": [
            {
                "or_n": r["or_n"],
                "degree": r["degree"],
                "universe": r["universe"],
                "family": r["family"],
            }
            for r in lemma
        ],
        "curve": rows,
    }
    path = OUT / "finite_curves.json"
    path.write_text(json.dumps(payload, indent=2))
    print(f"wrote {path}")
    for row in rows:
        if row["m"] in (6, 20, 30, 50, 100, 200, 500, 1000, 10000, 100000, 1000000):
            print(row)


if __name__ == "__main__":
    main()
