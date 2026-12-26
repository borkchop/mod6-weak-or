"""Shared Wave 8B scan helpers."""
from __future__ import annotations

from pathlib import Path
import subprocess
import time

ROOT = Path(__file__).resolve().parent
ART = ROOT / "artifacts"
ENGINE = Path("/tmp/wave8b_engine")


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


def parse_kv(line: str) -> dict:
    out = {"raw": line}
    for tok in line.split():
        if "=" not in tok:
            continue
        k, v = tok.split("=", 1)
        if v == "inf":
            out[k] = v
        elif v.lstrip("-").isdigit():
            out[k] = int(v)
        else:
            try:
                out[k] = float(v)
            except ValueError:
                out[k] = v
    return out


def remaining(deadline: float) -> int:
    return max(1, int(deadline - time.time()))


def run_engine(args: list[str], qbits: str | None, timeout: int, extra_in: str = "") -> str:
    payload = ""
    if qbits is not None:
        payload = qbits + "\n" + extra_in
    elif extra_in:
        payload = extra_in
    p = subprocess.run(
        [str(ENGINE), *args],
        input=payload,
        text=True,
        capture_output=True,
        timeout=timeout,
    )
    if p.returncode != 0:
        raise RuntimeError(f"engine {args} failed rc={p.returncode} stderr={p.stderr} stdout={p.stdout}")
    return p.stdout
