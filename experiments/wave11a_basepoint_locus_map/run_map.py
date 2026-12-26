#!/usr/bin/env python3
"""Exact basepoint-locus map for the Wave 11A families."""
from __future__ import annotations

from pathlib import Path
import sys
import time

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))

from families import FAMILIES, MAP_NS, anf_degree_f2, load_family, qhash  # noqa: E402
from scanlib import (  # noqa: E402
    ART,
    analyze_B,
    bsize_text,
    compile_engine,
    hist_text,
    load_dump,
    run_omap,
    weight_determined,
    write_q,
)

QDIR = ART / "qbits"
DDIR = ART / "omaps"


def main() -> int:
    t0 = time.time()
    compile_engine()
    ART.mkdir(parents=True, exist_ok=True)
    QDIR.mkdir(parents=True, exist_ok=True)
    DDIR.mkdir(parents=True, exist_ok=True)
    map_rows = [
        "name\tfamily\tN\tdeg\tqhash\tZ\tmin\tmed\tmax\to0\tgap\td_empty\tweight_o\thist\tbsize_from_half"
    ]
    b_rows = ["name\tN\tD\tsize\thas0\taff_rank\tweight_shell\tcoset\tweights"]
    for n in MAP_NS:
        for fam in FAMILIES:
            if time.time() - t0 > 170:
                print("TIME_CAP", flush=True)
                return 1
            name = f"{fam}_N{n}"
            q = load_family(fam, n)
            qpath = QDIR / f"{name}.q"
            dpath = DDIR / f"{name}.omap"
            write_q(qpath, q)
            rec = run_omap(n, qpath, dpath)
            rows = load_dump(dpath)
            wdet = int(weight_determined(rows))
            map_rows.append(
                "\t".join(
                    [
                        name,
                        fam,
                        str(n),
                        str(anf_degree_f2(q)),
                        qhash(q),
                        str(rec["Z"]),
                        str(rec["min"]),
                        str(rec["med"]),
                        str(rec["max"]),
                        str(rec["o0"]),
                        str(rec["gap"]),
                        str(rec["d_empty"]),
                        str(wdet),
                        hist_text(rec["hist"]),
                        bsize_text(rec["bsize"], n),
                    ]
                )
            )
            for D in range(n // 2, n):
                info = analyze_B(rows, n, D)
                b_rows.append(
                    "\t".join(
                        [
                            name,
                            str(n),
                            str(D),
                            str(info["size"]),
                            str(info["has0"]),
                            str(info["aff_rank"]),
                            str(info["weight_shell"]),
                            str(info["coset"]),
                            info["weights"],
                        ]
                    )
                )
            print(
                f"{name} o0={rec['o0']} min={rec['min']} med={rec['med']} "
                f"max={rec['max']} d_empty={rec['d_empty']} {time.time()-t0:.2f}s",
                flush=True,
            )
    (ART / "map.tsv").write_text("\n".join(map_rows) + "\n")
    (ART / "bstructure.tsv").write_text("\n".join(b_rows) + "\n")
    print(f"MAP_DONE {time.time()-t0:.2f}s", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
