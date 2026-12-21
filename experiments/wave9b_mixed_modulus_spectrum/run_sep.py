#!/usr/bin/env python3
"""Interpolate verified origin separators for every Wave 9B family at N=12,14,16."""
from __future__ import annotations

from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))

from families import FAMILIES_N16, anf_degree_f2, load_family, qhash  # noqa: E402
from scanlib import (  # noqa: E402
    ART,
    Timer,
    check_separator,
    compile_engine,
    dump_json,
    f3_degree,
    interpolate,
)

ART.mkdir(parents=True, exist_ok=True)
(ART / "seps").mkdir(parents=True, exist_ok=True)


def main() -> int:
    compile_engine()
    timer = Timer()
    rows = []
    for n in (12, 14, 16):
        for name in FAMILIES_N16:
            timer.check(8.0)
            q = load_family(name, n)
            degq = anf_degree_f2(q)
            o, P, sec = interpolate(q, n)
            check_separator(q, P)
            degP = f3_degree(P, n)
            if degP != o:
                # interpolator returns a degree-<=o separator; record the ANF degree
                pass
            stem = f"{name}_N{n}"
            (ART / "seps" / f"{stem}.q").write_text(q)
            (ART / "seps" / f"{stem}.sep").write_text(P)
            row = {
                "family": name,
                "N": n,
                "deg_q": degq,
                "o": o,
                "deg_P": degP,
                "hash": qhash(q),
                "zeros": q.count("0"),
                "interp_s": sec,
            }
            rows.append(row)
            print(
                f"SEP {name} N={n} deg={degq} o={o} degP={degP} zeros={row['zeros']} t={sec:.3f}",
                flush=True,
            )
    dump_json(ART / "separators.json", {"n_rows": len(rows), "rows": rows, "elapsed_s": timer.elapsed()})
    print(f"SEP_DONE rows={len(rows)} elapsed={timer.elapsed():.2f}", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
