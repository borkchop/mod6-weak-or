#!/usr/bin/env python3
"""Compute Wave 12A Hilbert, footprint, and syzygy tables."""
from __future__ import annotations

from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
ART = ROOT / "artifacts"
QDIR = ART / "qbits"
ENGINE = Path("/tmp/wave12a_engine")
sys.path.insert(0, str(ROOT))

from families import FAMILIES, MAP_NS, anf_degree_f2, load_family, qhash  # noqa: E402


def compile_engine() -> None:
    subprocess.run(
        [
            "g++",
            "-O3",
            "-std=c++17",
            "-march=native",
            "-fopenmp",
            "-o",
            str(ENGINE),
            str(ROOT / "engine.cpp"),
        ],
        check=True,
    )


def parse_engine(text: str) -> dict:
    lines = [ln.strip() for ln in text.splitlines() if ln.strip()]
    head = lines[0].split()
    rec = {}
    for i in range(0, len(head), 2):
        rec[head[i]] = head[i + 1]
    for ln in lines[1:]:
        key, val = ln.split(" ", 1)
        rec[key] = val
    return rec


def run_one(n: int, qpath: Path) -> dict:
    p = subprocess.run(
        [str(ENGINE), "hilbert", str(n), str(qpath)],
        text=True,
        capture_output=True,
        timeout=170,
    )
    if p.returncode != 0:
        raise RuntimeError(p.stderr or p.stdout)
    return parse_engine(p.stdout)


def main() -> None:
    compile_engine()
    ART.mkdir(parents=True, exist_ok=True)
    QDIR.mkdir(parents=True, exist_ok=True)
    rows = []
    header = [
        "name",
        "family",
        "N",
        "deg",
        "qhash",
        "Z",
        "ONES",
        "o",
        "dH",
        "alphaZ",
        "alphaPunct",
        "alpha1",
        "ksatZ",
        "ksat1",
        "degqF3",
        "degIndZ",
        "af",
        "gMax",
        "gMinGen",
        "gMaxGen",
        "gNGen",
        "lMax",
        "lMinGen",
        "lMaxGen",
        "lNGen",
        "HZ",
        "H1",
        "GSTD",
        "LSTD",
        "ideal",
        "pfill",
        "prank",
        "proddeg",
        "sepsupp",
        "sepones",
        "gzeros",
        "gextra",
        "gsupp",
    ]
    for fam in FAMILIES:
        for n in MAP_NS:
            name = f"{fam}_N{n}"
            q = load_family(fam, n)
            qpath = QDIR / f"{name}.q"
            qpath.write_text(q)
            rec = run_one(n, qpath)
            syz = {}
            for tok in rec["SYZ"].split():
                pass
            parts = rec["SYZ"].split()
            for i in range(0, len(parts), 2):
                syz[parts[i]] = parts[i + 1]
            row = {
                "name": name,
                "family": fam,
                "N": str(n),
                "deg": str(anf_degree_f2(q)),
                "qhash": qhash(q),
                "Z": rec["Z"],
                "ONES": rec["ONES"],
                "o": rec["o"],
                "dH": rec["dH"],
                "alphaZ": rec["alphaZ"],
                "alphaPunct": rec["alphaPunct"],
                "alpha1": rec["alpha1"],
                "ksatZ": rec["ksatZ"],
                "ksat1": rec["ksat1"],
                "degqF3": rec["degqF3"],
                "degIndZ": rec["degIndZ"],
                "af": rec["af"],
                "gMax": rec["gMax"],
                "gMinGen": rec["gMinGen"],
                "gMaxGen": rec["gMaxGen"],
                "gNGen": rec["gNGen"],
                "lMax": rec["lMax"],
                "lMinGen": rec["lMinGen"],
                "lMaxGen": rec["lMaxGen"],
                "lNGen": rec["lNGen"],
                "HZ": rec["HZ"],
                "H1": rec["H1"],
                "GSTD": rec["GSTD"],
                "LSTD": rec["LSTD"],
                "ideal": syz["ideal"],
                "pfill": syz["pfill"],
                "prank": syz["prank"],
                "proddeg": syz["proddeg"],
                "sepsupp": syz["sepsupp"],
                "sepones": syz["sepones"],
                "gzeros": syz["gzeros"],
                "gextra": syz["gextra"],
                "gsupp": syz["gsupp"],
            }
            rows.append(row)
            print(
                f"{name} o={row['o']} alphaZ={row['alphaZ']} "
                f"alphaP={row['alphaPunct']} ksat={row['ksatZ']} "
                f"dH={row['dH']} prod={row['proddeg']}",
                flush=True,
            )
    out = ART / "hilbert.tsv"
    with out.open("w") as f:
        f.write("\t".join(header) + "\n")
        for row in rows:
            f.write("\t".join(row[k] for k in header) + "\n")
    print(f"WROTE {out} rows {len(rows)}")


if __name__ == "__main__":
    main()
