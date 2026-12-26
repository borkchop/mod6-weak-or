#!/usr/bin/env python3
"""Refresh Gowers norms: exact U3 through N=16, pair-Monte-Carlo U4 for N>=14."""
from __future__ import annotations

from pathlib import Path
import json
import sys

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))

from families import FAMILIES_N16, anf_degree_f2  # noqa: E402
from scanlib import ART, Timer, compile_engine, dump_json, measure  # noqa: E402


def main() -> int:
    compile_engine()
    timer = Timer()
    args = sys.argv[1:]
    mode = "both"
    if args and args[0] in ("sep", "champ", "both"):
        mode = args.pop(0)
    ns = tuple(int(x) for x in args) or (14, 16)
    spec = json.loads((ART / "spectrum.json").read_text())
    hill_rows = []
    for fname in ("hill.json", "hill_n16.json"):
        p = ART / fname
        if p.exists():
            hill_rows.extend(json.loads(p.read_text())["rows"])
    out_sep = []
    out_hill = []
    for n in ns:
        for name in FAMILIES_N16:
            timer.check(25.0)
            q = (ART / "seps" / f"{name}_N{n}.q").read_text().strip()
            P = (ART / "seps" / f"{name}_N{n}.sep").read_text().strip()
            degq = anf_degree_f2(q)
            row = next(r for r in spec["rows"] if r["family"] == name and r["N"] == n)
            meas = None
            if mode in ("sep", "both"):
                meas = measure(q, P, n, int(row["K"]), degq, 1, 100000, seed=4242 + n)
            rec = None if meas is None else {
                "family": name,
                "N": n,
                "kind": "separator",
                "K": row["K"],
                "U2": meas["U2"],
                "U2c": meas["U2c"],
                "U3": meas["U3"],
                "U3c": meas["U3c"],
                "U3exact": meas["U3exact"],
                "U4": meas["U4"],
                "U4c": meas["U4c"],
                "U4se": meas["U4se"],
                "U4cse": meas["U4cse"],
                "U4exact": meas["U4exact"],
                "Ud1": meas["Ud1"],
                "Ud1c": meas["Ud1c"],
                "Ud1se": meas["Ud1se"],
                "Ud1cse": meas["Ud1cse"],
                "Ud1exact": meas["Ud1exact"],
                "Ud1k": meas["Ud1k"],
            }
            if mode in ("sep", "both"):
                out_sep.append(rec)
                print(
                    f"GOW sep {name} N={n} U{meas['Ud1k']}={meas['Ud1']:.5g} "
                    f"c={meas['Ud1c']:.5g} se={meas['Ud1cse']:.3g} exact={meas['Ud1exact']}",
                    flush=True,
                )
            h = next((r for r in hill_rows if r["family"] == name and r["N"] == n and r["K"] == r["o"] - 1), None)
            if h and mode in ("champ", "both"):
                champ = (ART / "hill" / f"{name}_N{n}_K{h['K']}.p").read_text().strip()
                hm = measure(q, champ, n, int(h["K"]), degq, 1, 100000, seed=5252 + n)
                out_hill.append({
                    "family": name,
                    "N": n,
                    "kind": "champ_o_minus_1",
                    "K": h["K"],
                    "rho": hm["rho"],
                    "U2c": hm["U2c"],
                    "U3c": hm["U3c"],
                    "U4c": hm["U4c"],
                    "U4cse": hm["U4cse"],
                    "Ud1c": hm["Ud1c"],
                    "Ud1cse": hm["Ud1cse"],
                    "Ud1exact": hm["Ud1exact"],
                    "Ud1k": hm["Ud1k"],
                })
                print(
                    f"GOW champ {name} N={n} K={h['K']} rho={hm['rho']:.5g} "
                    f"U{hm['Ud1k']}c={hm['Ud1c']:.5g}",
                    flush=True,
                )
    dump_json(
        ART / f"gowers_{mode}_n{'_'.join(map(str, ns))}.json",
        {"separators": out_sep, "champions": out_hill, "elapsed_s": timer.elapsed()},
    )
    print(f"GOWERS_DONE elapsed={timer.elapsed():.2f}", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
