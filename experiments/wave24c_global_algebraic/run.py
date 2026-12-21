#!/usr/bin/env python3
"""Wave 24C driver. Each engine stage is capped well below 3 minutes."""
from __future__ import annotations

import json
import os
import subprocess
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent
ART = ROOT / "artifacts"
ENGINE = Path("/tmp/wave24c_engine")
SRC = ROOT / "engine.c"


def compile_engine() -> None:
    subprocess.run(
        ["gcc", "-O3", "-std=c11", "-o", str(ENGINE), str(SRC)],
        check=True,
    )


def run_engine(args: list[str], timeout: float = 170.0) -> str:
    t0 = time.time()
    p = subprocess.run(
        [str(ENGINE), *args],
        text=True,
        capture_output=True,
        timeout=timeout,
    )
    dt = time.time() - t0
    if dt > 180:
        raise RuntimeError(f"stage exceeded 3 min: {args} ({dt:.1f}s)")
    if p.returncode != 0:
        raise RuntimeError(p.stderr or p.stdout or f"engine failed {args}")
    sys.stdout.write(p.stdout)
    sys.stdout.flush()
    return p.stdout


TAGS = {
    "EXHAUSTIVE",
    "ADVERSARY_SEARCH",
    "NZSPAN",
    "NZ_PRODUCT",
    "COMM",
    "CHEAP",
    "FAMILY",
}


def parse_kv(line: str) -> dict:
    parts = line.split()
    if parts and parts[0] in TAGS:
        parts = parts[1:]
    rec = {}
    i = 0
    while i + 1 < len(parts):
        rec[parts[i]] = parts[i + 1]
        i += 2
    return rec


def main() -> None:
    ART.mkdir(parents=True, exist_ok=True)
    compile_engine()
    t_all = time.time()
    records: dict = {"exhaustive": [], "families": [], "adversary": [], "nzspan": [], "comm": [], "cheap": []}

    print("=== exhaustive ===")
    for n, d in [(4, 2), (4, 3), (5, 2), (6, 2)]:
        out = run_engine(["exhaustive", str(n), str(d)])
        rec = {"N": n, "D": d, "raw": out}
        for line in out.splitlines():
            if line.startswith("EXHAUSTIVE"):
                rec.update(parse_kv(line))
            if line.startswith("ADVERSARY "):
                rec["qbits"] = line.split()[1]
        records["exhaustive"].append(rec)

    print("=== families exact ===")
    families = [
        (8, "matching", 2, 1),
        (8, "ed", 2, 1),
        (8, "ed", 3, 1),
        (8, "e1ed", 4, 1),
        (8, "and", 3, 1),
        (8, "rand", 3, 11),
        (8, "rand", 4, 13),
        (10, "matching", 2, 1),
        (10, "e1ed", 4, 1),
        (10, "ed", 3, 1),
        (10, "rand", 3, 17),
        (10, "rand", 4, 19),
        (12, "matching", 2, 1),
        (12, "e1ed", 4, 1),
        (12, "ed", 3, 1),
        (12, "ed", 4, 1),
        (12, "rand", 4, 23),
    ]
    for n, name, d, seed in families:
        out = run_engine(["family", str(n), name, str(d), str(seed)])
        rec = {"N": n, "family": name, "D": d, "seed": seed, "raw": out}
        for line in out.splitlines():
            if line.startswith("N "):
                rec.update(parse_kv(line))
            if line.startswith("HILB"):
                rec["hilb"] = line.split()[1:]
            if line.startswith("QBITS"):
                rec["qbits"] = line.split()[1]
        records["families"].append(rec)

    print("=== adversary ===")
    for n, d, steps, seed in [
        (8, 2, 250, 3),
        (8, 3, 250, 5),
        (8, 4, 250, 7),
        (10, 2, 200, 9),
        (10, 3, 180, 11),
        (10, 4, 160, 13),
    ]:
        out = run_engine(["adversary", str(n), str(d), str(steps), str(seed)])
        rec = {"N": n, "D": d, "raw": out}
        for line in out.splitlines():
            if line.startswith("ADVERSARY_SEARCH"):
                rec.update(parse_kv(line))
            if line.startswith("N "):
                rec.update(parse_kv(line))
            if line.startswith("QBITS"):
                rec["qbits"] = line.split()[1]
            if line.startswith("HILB"):
                rec["hilb"] = line.split()[1:]
        records["adversary"].append(rec)

    print("=== nzspan / communication ===")
    for n, D, samples, seed in [(6, 2, 300, 1), (7, 2, 200, 2), (7, 3, 200, 3), (8, 2, 80, 4), (8, 3, 60, 5)]:
        out = run_engine(["nzspan", str(n), str(D), str(samples), str(seed)])
        rec = {"N": n, "D": D, "raw": out}
        for line in out.splitlines():
            if line.startswith("NZSPAN") or line.startswith("NZ_PRODUCT"):
                rec.update(parse_kv(line))
        records["nzspan"].append(rec)
    for n in (4, 5, 6):
        out = run_engine(["comm", str(n)])
        rec = parse_kv(out.strip().splitlines()[-1])
        rec["raw"] = out
        records["comm"].append(rec)

    print("=== cheap N<=24 ===")
    for n in (16, 20, 24):
        for name, d, seed in [
            ("matching", 2, 1),
            ("e1ed", 4, 1),
            ("ed", 3, 1),
            ("ed", 4, 1),
            ("and", 4, 1),
            ("rand", 3, 29),
            ("rand", 4, 31),
            ("parity", 1, 1),
        ]:
            out = run_engine(["cheapfamily", str(n), name, str(d), str(seed)])
            rec = {"N": n, "family": name, "D": d, "seed": seed, "raw": out}
            for line in out.splitlines():
                if line.startswith("FAMILY") or line.startswith("CHEAP"):
                    rec.update(parse_kv(line))
            records["cheap"].append(rec)

    elapsed = time.time() - t_all
    records["elapsed_sec"] = elapsed
    (ART / "results.json").write_text(json.dumps(records, indent=2))
    print(f"WROTE {ART / 'results.json'} ELAPSED {elapsed:.1f}")
    if elapsed > 18 * 60:
        raise SystemExit("total run exceeded 18 min")


if __name__ == "__main__":
    main()
