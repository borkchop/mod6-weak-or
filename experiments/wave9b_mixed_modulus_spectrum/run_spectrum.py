#!/usr/bin/env python3
"""Exact mixed-modulus measurements on verified separators, N=12,14,16."""
from __future__ import annotations

from pathlib import Path
import json
import sys

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))

from families import FAMILIES_N16, anf_degree_f2, load_family  # noqa: E402
from scanlib import ART, Timer, compile_engine, dump_json, measure, polar  # noqa: E402


def load_sep(name: str, n: int) -> tuple[str, str, int]:
    meta = json.loads((ART / "separators.json").read_text())
    row = next(r for r in meta["rows"] if r["family"] == name and r["N"] == n)
    q = (ART / "seps" / f"{name}_N{n}.q").read_text().strip()
    P = (ART / "seps" / f"{name}_N{n}.sep").read_text().strip()
    return q, P, int(row["o"])


def main() -> int:
    compile_engine()
    timer = Timer()
    rows = []
    # N=12 exact U4 is the expensive slice; do it first.
    for n in (12, 14, 16):
        for name in FAMILIES_N16:
            timer.check(12.0)
            q, P, o = load_sep(name, n)
            degq = anf_degree_f2(q)
            cap = 0 if n <= 14 else 256
            pol = polar(q, n, cap)
            gmode = 1
            nsamp = 100000 if n >= 14 else 100000
            meas = measure(q, P, n, o, degq, gmode, nsamp, seed=1000 + n)
            if meas["sep_ok"] != 1 or meas["ident_max"] != 0:
                raise RuntimeError(f"separator/identity failed {name} N={n}: {meas}")
            row = {
                "family": name,
                "N": n,
                "K": o,
                "deg_q": degq,
                "polar_min": pol["min"],
                "polar_med": pol["med"],
                "polar_max": pol["max"],
                "polar_avg": pol["avg"],
                "polar_samples": pol["samples"],
                **{k: meas[k] for k in meas if k not in ("n", "K")},
            }
            rows.append(row)
            print(
                f"SPEC {name} N={n} o={o} polar={pol['min']}/{pol['med']}/{pol['max']} "
                f"bias={meas['bias']:.6g} mu={meas['mu']:.6g} rho={meas['rho']:.6g} "
                f"maxcorr={meas['max_alpha_corr']:.6g} ident={meas['ident_max']} "
                f"U{meas['Ud1k']}c={meas['Ud1c']:.6g} exact={meas['Ud1exact']}",
                flush=True,
            )
    dump_json(ART / "spectrum.json", {"n_rows": len(rows), "rows": rows, "elapsed_s": timer.elapsed()})
    print(f"SPECTRUM_DONE rows={len(rows)} elapsed={timer.elapsed():.2f}", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
