#!/usr/bin/env python3
"""Wave 55 driver: rebuild exact small calibrations and recheck stored families."""

from __future__ import annotations

import json
import math
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
DATA = HERE / "data"
ENGINE = HERE / "engine"


def run(cmd):
    print("+", " ".join(cmd), flush=True)
    subprocess.check_call(cmd, cwd=ROOT)


def load(path: Path):
    lines = path.read_text().strip().splitlines()
    n, M = map(int, lines[0].split())
    U = [list(map(int, lines[1 + i].split())) for i in range(M)]
    V = [list(map(int, lines[1 + M + i].split())) for i in range(M)]
    return n, M, U, V


def family_S(U, V):
    S = set()
    for i in range(len(U)):
        for j in range(len(V)):
            if i != j:
                S.add(sum(a * b for a, b in zip(U[i], V[j])) % 6)
    return sorted(S)


def rec_from_file(path: Path, allowed=None):
    n, M, U, V = load(path)
    S = family_S(U, V)
    c = math.log(M) / math.log(6) / n
    wall = 6 ** (n / 2.0)
    return {
        "file": path.name,
        "n": n,
        "M": M,
        "S": S,
        "allowed_S": allowed,
        "c": c,
        "wall": wall,
        "crosses_half": M > wall,
    }


def main() -> int:
    DATA.mkdir(parents=True, exist_ok=True)
    run(["g++", "-O3", "-march=native", "-std=c++17", "-fopenmp", "-o", str(ENGINE), str(HERE / "engine.cpp")])
    run([str(ENGINE), "exact", "1", "62", "5000", str(DATA / "exact_n1.txt")])
    run([str(ENGINE), "exact", "2", "62", "10000", str(DATA / "exact_n2.txt")])

    # Recheck every stored txt family with the engine.
    for path in sorted(DATA.glob("*.txt")):
        n = int(path.read_text().split()[0])
        smask = 62
        name = path.name
        for tag, mask in [
            ("s134", 26),
            ("s1245", 54),
            ("s12", 6),
            ("s14", 18),
            ("s25", 36),
            ("s45", 48),
            ("s24", 20),
            ("s15", 34),
            ("s135", 42),
            ("s1", 2),
            ("s2", 4),
            ("s3", 8),
            ("s4", 16),
            ("s5", 32),
        ]:
            if tag in name:
                smask = mask
                break
        run([str(ENGINE), "check", str(path), str(smask)])

    families = []
    for path in sorted(DATA.glob("*.txt")):
        families.append(rec_from_file(path))

    n2_s = json.loads((DATA / "exact_n2_ssets.json").read_text())
    summary = {
        "wave": "55",
        "normalization": "c_poly = log_6(M)/n; wall c_poly > 1/2 iff M > 6^{n/2}",
        "dgy_constant_unchanged": 0.475,
        "headline_file": "n4_M50.txt",
        "headline": rec_from_file(DATA / "n4_M50.txt"),
        "best_by_dimension": {},
        "families": families,
        "exact_n2_ssets": n2_s,
        "lifts": json.loads((DATA / "lifts.json").read_text()) if (DATA / "lifts.json").exists() else {},
        "n3_exact_notes": json.loads((DATA / "exact_n3_notes.json").read_text())
        if (DATA / "exact_n3_notes.json").exists()
        else {},
    }
    best = {}
    for rec in families:
        n = rec["n"]
        if n not in best or rec["M"] > best[n]["M"]:
            best[n] = rec
    summary["best_by_dimension"] = {str(k): best[k] for k in sorted(best)}
    (DATA / "summary.json").write_text(json.dumps(summary, indent=2))
    print("HEADLINE", summary["headline"])
    run([sys.executable, str(HERE / "verify.py")])
    run([sys.executable, str(HERE / "verify_gram.py")])
    return 0


if __name__ == "__main__":
    sys.exit(main())
