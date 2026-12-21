"""Compile and call the Wave 11C engine."""
from __future__ import annotations

from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parent
ART = ROOT / "artifacts"
ENGINE = Path("/tmp/wave11c_engine")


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


def run_engine(args, payload="", timeout=60) -> str:
    p = subprocess.run(
        [str(ENGINE), *map(str, args)],
        input=payload,
        text=True,
        capture_output=True,
        timeout=timeout,
    )
    if p.returncode != 0:
        raise RuntimeError(
            f"engine {args} rc={p.returncode} stderr={p.stderr} stdout={p.stdout[:400]}"
        )
    return p.stdout


def parse_kv(line: str) -> dict:
    out = {}
    for tok in line.split():
        if "=" not in tok:
            continue
        k, v = tok.split("=", 1)
        if v.lstrip("-").isdigit():
            out[k] = int(v)
        else:
            try:
                out[k] = float(v)
            except ValueError:
                out[k] = v
    return out


def exact_row(n: int, membership: str, kstart: int = 0) -> dict:
    out = run_engine(["exact", n, kstart], membership + "\n", timeout=60)
    lines = out.splitlines()
    rec = parse_kv(lines[0])
    rec["sep"] = lines[1].strip()
    rec["gate"] = lines[2].strip()
    rec["membership"] = membership
    return rec
