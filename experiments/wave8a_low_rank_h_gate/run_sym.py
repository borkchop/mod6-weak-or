#!/usr/bin/env python3
"""Symmetric Lucas H-gate scan. Hard 180s."""
from __future__ import annotations

import subprocess
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent
ART = ROOT / "artifacts"
ENGINE = Path("/tmp/wave8a_engine")
T0 = time.time()
DEADLINE = T0 + 170


def compile_engine() -> None:
    subprocess.run(
        ["g++", "-O3", "-march=native", "-std=c++17", "-o", str(ENGINE), str(ROOT / "engine.cpp")],
        check=True,
    )


def run_sym(fam: str, nmax: int) -> str:
    remain = DEADLINE - time.time()
    if remain < 5:
        raise TimeoutError(f"sym {fam} missed the deadline")
    p = subprocess.run(
        [str(ENGINE), "sym", fam, str(nmax)],
        check=True,
        capture_output=True,
        text=True,
        timeout=remain,
    )
    return p.stdout


def main() -> None:
    ART.mkdir(parents=True, exist_ok=True)
    compile_engine()
    jobs = [("e123", 100), ("e2", 100), ("d4", 100), ("d5", 100)]
    chunks = []
    for fam, nmax in jobs:
        chunks.append(run_sym(fam, nmax))
        print(f"SYM_OK {fam} N<={nmax} t={time.time()-T0:.2f}s", flush=True)
    (ART / "sym_raw.txt").write_text("".join(chunks))
    # Locked request rows.
    want = {
        "e123": [8, 12, 16, 20, 23, 24, 27, 28, 32, 36, 40, 48, 64, 81, 100],
        "e2": list(range(8, 101)),
        "d4": list(range(16, 101)),
        "d5": list(range(16, 101)),
    }
    rows = ["family\tN\tdH_sym\to_sym\tgap\trigid\tcoeff"]
    for fam, _nmax in jobs:
        text = (ART / "sym_raw.txt").read_text().splitlines()
        by = {}
        for ln in text:
            if not ln.startswith(fam + " "):
                continue
            parts = ln.split()
            by[int(parts[1])] = parts
        for n in want[fam]:
            p = by[n]
            rows.append("\t".join([p[0], p[1], p[2], p[3], p[4], p[5], p[6]]))
    (ART / "sym_locked.tsv").write_text("\n".join(rows) + "\n")
    print(f"SYM_DONE rows={len(rows)-1} t={time.time()-T0:.2f}s")


if __name__ == "__main__":
    main()
