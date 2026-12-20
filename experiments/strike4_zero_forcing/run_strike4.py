#!/usr/bin/env python3
"""Build the strike-4 zero-forcing tables and certificates."""
from __future__ import annotations

import json
import os
import signal
import subprocess
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import families  # noqa: E402

signal.alarm(180)
# The driver itself is capped; each child engine also alarms at 180s.

ENGINE = HERE / "zf_engine"
SEARCH = HERE / "d3_search"


def parse_engine(text: str) -> dict:
    out: dict = {"sep": {}, "dual": {}, "partner": {}}
    for line in text.splitlines():
        if line.startswith("N "):
            out["N"] = int(line.split()[1])
        elif line.startswith("SIZE "):
            out["size"] = int(line.split()[1])
        elif line.startswith("O "):
            out["o"] = int(line.split()[1])
        elif line.startswith("CUBE "):
            parts = line.split()
            out["subspace_cube"] = int(parts[1])
            out["subspace_complete"] = int(parts[3])
        elif line.startswith("D3LO "):
            parts = line.split()
            out["d3_lo_engine"] = int(parts[1])
            out["d3_hi_engine"] = int(parts[3])
            out["d3_status_engine"] = parts[5]
        elif line.startswith("SEP "):
            terms = {}
            for tok in line.split()[1:]:
                if tok == "1":
                    continue
                if ":" in tok:
                    m, c = tok.split(":")
                    terms[int(m)] = int(c)
            out["sep"] = terms
        elif line.startswith("DUAL "):
            parts = line.split()
            out["dual_D"] = int(parts[1])
            terms = {}
            for tok in parts[2:]:
                m, c = tok.split(":")
                terms[int(m)] = int(c)
            out["dual"] = terms
        elif line.startswith("PART "):
            terms = {}
            for tok in line.split()[1:]:
                if ":" in tok:
                    m, c = tok.split(":")
                    if int(m) or int(c):
                        terms[int(m)] = int(c)
            out["partner"] = terms
        elif line.startswith("TIMEOUT "):
            out["timeout"] = int(line.split()[1])
    return out


def run_engine(n: int, zeros: list[int], cube: int = 0) -> dict:
    masks = [str(x) for x in zeros if x]
    cmd = [
        str(ENGINE), str(n),
        "--cube", str(cube),
        "--max-d3", "0",
        "--rand-trials", "1",
        "--masks", *masks,
    ]
    text = subprocess.check_output(cmd, text=True)
    return parse_engine(text)


def run_search(n: int, zeros: list[int], deg: int, budget: int, complete: bool, trials: int) -> tuple[bool, str, dict]:
    path = Path("/tmp/strike4_masks.txt")
    path.write_text("\n".join(str(x) for x in zeros if x) + "\n")
    cmd = [str(SEARCH), str(n), str(deg), str(budget), "--trials", str(trials), "--file", str(path)]
    if complete:
        cmd.insert(4, "--complete")
    text = subprocess.check_output(cmd, text=True)
    found = text.startswith("FOUND 1")
    how = "none"
    partner = {}
    for line in text.splitlines():
        if line.startswith("FOUND "):
            how = line.split("HOW ")[1].split()[0]
        elif line.startswith("PART "):
            for tok in line.split()[1:]:
                m, c = tok.split(":")
                partner[int(m)] = int(c)
    return found, how, partner


def partner_degree(n: int, zeros: list[int], o: int) -> tuple[int, int, str, dict]:
    """Return d3_lo, d3_hi, status, partner witness of degree d3_hi."""
    lo = (o + 1) // 2
    hi = o
    witness: dict = {}
    # separator partner of degree o is always available from the engine; filled later
    status = "bracket"
    for d in range(max(lo, 1), o + 1):
        # complete search only when the monomial count is modest
        mons = sum(1 for m in range(1, 1 << n) if m.bit_count() <= d)
        complete = (mons <= 42) or (n <= 8 and d <= 3) or (d == 1 and n <= 10)
        budget = 6_000_000 if complete else 50_000
        trials = 40 if n >= 10 else (200 if d >= 3 else 40)
        found, how, partner = run_search(n, zeros, d, budget, complete, trials)
        if found:
            hi = d
            witness = partner
            status = "exact" if d == lo else "upper"
            if d == lo:
                lo = d
            return lo, hi, "exact" if hi == lo else status, witness
        if how == "exhausted":
            lo = d + 1
            continue
        # incomplete: cannot raise the lower bound
        status = "incomplete"
        break
    return lo, hi, status, witness


def record(name: str, n: int, zeros: list[int]) -> dict:
    t0 = time.time()
    eng = run_engine(n, zeros, cube=0)
    o = eng["o"]
    lo, hi, status, partner = partner_degree(n, zeros, o)
    if not partner:
        # b = - (P - 1) = 1-P wait: P = 1 + sum c_m, partner 1-P has coeffs -c_m
        partner = {m: (-c) % 3 for m, c in eng["sep"].items() if (-c) % 3}
        hi = max(hi, o)
        if status == "exact" and lo != hi:
            status = "bracket"
    coord = families.coordinate_cube_dim(n, zeros)
    # coordinate cube forces d3 >= ceil(cube/2) and o >= cube
    lo = max(lo, (coord + 1) // 2)
    rec = {
        "name": name,
        "N": n,
        "zeros": zeros,
        "size": len(zeros),
        "o": o,
        "coord_cube": coord,
        "d3_lo": lo,
        "d3_hi": hi,
        "d3_status": "exact" if lo == hi else status,
        "sep": {str(k): v for k, v in eng["sep"].items()},
        "dual": {str(k): v for k, v in eng.get("dual", {}).items()},
        "dual_D": eng.get("dual_D", -1),
        "partner": {str(k): v for k, v in partner.items()},
        "seconds": round(time.time() - t0, 3),
    }
    print(
        f"{name} N={n} |Z|={len(zeros)} o={o} cube={coord} "
        f"d3=[{lo},{hi}] {rec['d3_status']} t={rec['seconds']}",
        flush=True,
    )
    return rec


def main() -> int:
    if not ENGINE.exists() or not SEARCH.exists():
        subprocess.check_call(["g++", "-O3", "-std=c++17", str(HERE / "zf_engine.cpp"), "-o", str(ENGINE)])
        subprocess.check_call(["g++", "-O3", "-std=c++17", str(HERE / "d3_search.cpp"), "-o", str(SEARCH)])

    jobs: list[tuple[str, int, list[int]]] = []
    for n in range(1, 7):
        jobs.append((f"cube_N{n}", n, list(range(1 << n))))
    for n in range(2, 8):
        jobs.append((f"even_N{n}", n, families.even_zeros(n)))
    for n, w in [(6, 2), (6, 3), (7, 3), (8, 3), (8, 4), (9, 3), (9, 6)]:
        jobs.append((f"slice_N{n}_w{w}", n, families.slice_zeros(n, w)))
    for n, w in [(6, 2), (7, 2), (8, 2)]:
        jobs.append((f"ball_N{n}_w{w}", n, families.ball_zeros(n, w)))
    for r in range(2, 6):
        n, z = families.dickson_zeros(r)
        jobs.append((f"dickson_r{r}", n, z))
    n, z = families.dickson_zeros(4, linear_mask=1)
    jobs.append(("dickson_r4_lin1", n, z))
    # dickson_r6 is handled by run_r6.py so this driver stays inside alarm(180).
    for r in range(2, 5):
        n, z = families.elliptic_zeros(r)
        jobs.append((f"elliptic_r{r}", n, z))
    for b in (2, 3):
        n, z = families.block_cubic_zeros(b)
        jobs.append((f"blockcubic_B{b}", n, z))
    for n in (8, 10, 12):
        jobs.append((f"e123_N{n}", n, families.e123_zeros(n)))

    records = []
    for name, n, zeros in jobs:
        records.append(record(name, n, zeros))

    art = HERE / "artifacts"
    art.mkdir(exist_ok=True)
    cert = {"records": records}
    (art / "certificates.json").write_text(json.dumps(cert))
    # compact table without zero lists
    lines = ["name\tN\tsize\to\tcoord_cube\td3_lo\td3_hi\tstatus"]
    for rec in records:
        lines.append(
            f"{rec['name']}\t{rec['N']}\t{rec['size']}\t{rec['o']}\t{rec['coord_cube']}\t"
            f"{rec['d3_lo']}\t{rec['d3_hi']}\t{rec['d3_status']}"
        )
    (HERE / "results.tsv").write_text("\n".join(lines) + "\n")
    print("WROTE", HERE / "results.tsv")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
