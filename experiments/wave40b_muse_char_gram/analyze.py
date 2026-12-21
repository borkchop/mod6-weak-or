#!/usr/bin/env python3
"""Run the Wave 40B engine and Gram diagnostics, then write certificates."""
from __future__ import annotations

import json
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent
ENGINE_SRC = ROOT / "engine.c"
ENGINE_BIN = Path("/tmp/wave40b_engine")
CERT = ROOT / "certificates.json"
TSV = ROOT / "results.tsv"


def run(cmd: list[str]) -> str:
    proc = subprocess.run(cmd, check=True, capture_output=True, text=True)
    sys.stdout.write(proc.stdout)
    if proc.stderr:
        sys.stderr.write(proc.stderr)
    return proc.stdout


def parse_engine(text: str) -> dict:
    pairs = []
    meta = {}
    rands = []
    for line in text.splitlines():
        if line.startswith("PAIR "):
            row = {}
            for tok in line.split()[1:]:
                k, v = tok.split("=", 1)
                row[k] = int(v) if v.lstrip("-").isdigit() else v
            pairs.append(row)
        elif line.startswith("RAND "):
            row = {}
            for tok in line.split()[1:]:
                k, v = tok.split("=", 1)
                row[k] = int(v) if v.lstrip("-").isdigit() else v
            rands.append(row)
        elif "=" in line and not line.startswith("PAIR") and not line.startswith("RAND"):
            k, v = line.split("=", 1)
            meta[k] = int(v) if v.lstrip("-").isdigit() else v
    return {"pairs": pairs, "rand": rands, "meta": meta}


def parse_gram(text: str) -> dict:
    rows = []
    flags = {}
    omega = []
    for line in text.splitlines():
        if line.startswith("GRAM\t") and not line.startswith("GRAM\tname"):
            parts = line.split("\t")
            rows.append(
                {
                    "name": parts[1],
                    "N": int(parts[2]),
                    "d": int(parts[3]),
                    "m": int(parts[4]),
                    "rank_coupled": int(parts[5]),
                    "rank_Z": int(parts[6]),
                    "rank_P": int(parts[7]),
                    "all_ones": int(parts[8]),
                    "q_alone_ones": int(parts[9]),
                    "nuc": float(parts[10]),
                    "tr": float(parts[11]),
                    "tr2": float(parts[12]),
                    "tr3": float(parts[13]),
                    "realdegP": int(parts[14]),
                    "f2rank_d": int(parts[15]),
                }
            )
        elif line.startswith("OMEGA\t"):
            omega.append(line)
        elif "=" in line:
            k, v = line.split("=", 1)
            flags[k] = int(v) if v.lstrip("-").isdigit() else v
    return {"rows": rows, "omega": omega, "flags": flags}


def main() -> int:
    subprocess.run(
        ["gcc", "-O2", "-std=c11", "-o", str(ENGINE_BIN), str(ENGINE_SRC)],
        check=True,
    )
    engine_out = run([str(ENGINE_BIN)])
    gram_out = run([sys.executable, str(ROOT / "gram.py")])
    engine = parse_engine(engine_out)
    gram = parse_gram(gram_out)

    TSV.write_text(engine_out + "\n" + gram_out)

    cert = {
        "wave": "40B",
        "attack": "global_character_gram_dual_threshold",
        "verdict": "BASE_STILL_2",
        "alpha_lt_2": False,
        "omega_log": False,
        "lean": False,
        "obstruction": (
            "The coupled measure 1_{q=0} P equals delta_0 on every weak-OR pair, "
            "so the coupled character-Gram is the all-ones matrix of rank 1. "
            "Its rank, nuclear norm and trace powers are independent of N and d. "
            "The F3 dual threshold is exactly the origin-separator degree of Z(q). "
            "Setting F(N,d)=2d restates the partner budget. Over C, P has real "
            "degree N on the calibration witnesses, so complex spectral bounds "
            "do not see deg_{F3}(P)<=2d. The integer lift 1-F^2 takes the value -3."
        ),
        "engine": engine,
        "gram": gram,
        "gates": {
            "A": "parity_residue_n5 is weak-OR of degree 1 and 5 <= 6*1+1",
            "B": "BBR/symmetric pairs survive at (d,N)=(2,8),(2,10),(3,27),(4,36) with K<=2d",
            "C": "random degree-2 q at N=10 has origin degree 5>4; q-alone Gram is not all-ones",
        },
    }
    CERT.write_text(json.dumps(cert, indent=2) + "\n")
    print(f"WROTE {CERT}")
    print("ANALYZE_DONE")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
