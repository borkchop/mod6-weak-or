"""Shared Wave 10C helpers: compile the engine, parse rows, expand tables."""
from __future__ import annotations

from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parent
ART = ROOT / "artifacts"
ENGINE = Path("/tmp/wave10c_engine")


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


def run_engine(args, payload="", timeout=120) -> str:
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


def f3_degree(P: str, n: int) -> int:
    c = [int(ch) for ch in P]
    for i in range(n):
        bit = 1 << i
        for x in range(1 << n):
            if x & bit:
                c[x] = (c[x] - c[x ^ bit]) % 3
    deg = -1
    for mask, v in enumerate(c):
        if v:
            deg = max(deg, mask.bit_count())
    return deg


def check_separator(q: str, P: str) -> None:
    if P[0] == "0":
        raise AssertionError("separator origin")
    for x, (qx, px) in enumerate(zip(q, P)):
        if x and qx == "0" and px != "0":
            raise AssertionError(f"separator nonzero on zero {x}")


def check_gate(q: str, H: str) -> None:
    if H[0] != "1":
        raise AssertionError("gate origin")
    for x, (qx, hx) in enumerate(zip(q, H)):
        if qx == "1" and hx != "0":
            raise AssertionError(f"gate nonzero on one {x}")
