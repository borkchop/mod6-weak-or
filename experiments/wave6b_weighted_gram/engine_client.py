"""Thin client for the Wave 6B Gram engine."""
from __future__ import annotations

from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parent
ENGINE = Path("/tmp/wave6b_engine")


def compile_engine() -> None:
    subprocess.run(
        ["g++", "-O3", "-std=c++17", "-fopenmp", "-o", str(ENGINE), str(ROOT / "engine.cpp")],
        check=True,
    )


def parse_kv(line: str) -> dict:
    out = {"raw": line}
    for tok in line.split():
        if "=" in tok:
            k, v = tok.split("=", 1)
            out[k] = int(v) if v.lstrip("-").isdigit() else v
    return out


def run_batch(n: int, K: int, qbits: str, jobs: list[str], timeout: int = 170) -> dict:
    payload = qbits + "\n" + str(len(jobs)) + "\n" + "\n".join(jobs) + "\n"
    p = subprocess.run(
        [str(ENGINE), "batch", str(n), str(K)],
        input=payload,
        text=True,
        capture_output=True,
        timeout=timeout,
    )
    if p.returncode != 0:
        raise RuntimeError(f"engine batch failed rc={p.returncode} stderr={p.stderr}")
    ev = None
    rows = []
    coeffs = []
    for line in p.stdout.splitlines():
        if line.startswith("EVAL"):
            ev = parse_kv(line)
        elif line.startswith("COEFF"):
            parts = line.split()
            coeffs.append({"kind": parts[1], "alpha": int(parts[2]), "c": [int(x) for x in parts[3:]]})
        elif line.startswith(("GRAM", "SHIFT", "SLICE")):
            rows.append(parse_kv(line))
    if ev is None:
        raise RuntimeError("missing EVAL line")
    return {"eval": ev, "rows": rows, "coeffs": coeffs}
