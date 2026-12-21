"""Subprocess wrappers around the Wave 6E engine."""
from __future__ import annotations

from pathlib import Path
import subprocess

from families import bits

ROOT = Path(__file__).resolve().parent
ENGINE = Path("/tmp/wave6e_engine")


def compile_engine() -> None:
    subprocess.run(
        ["g++", "-O3", "-std=c++17", "-fopenmp", "-o", str(ENGINE), str(ROOT / "engine.cpp")],
        check=True,
    )


def run_engine(args, q, timeout=120) -> str:
    qbits = bits(q) if isinstance(q, list) else q
    p = subprocess.run(
        [str(ENGINE), *args],
        input=qbits,
        text=True,
        capture_output=True,
        timeout=timeout,
    )
    if p.returncode != 0:
        raise RuntimeError(f"engine {args} rc={p.returncode} {p.stderr}")
    return p.stdout


def exact_o(q, timeout=120):
    n = len(q).bit_length() - 1
    out = run_engine(["sep", str(n)], q, timeout=timeout).splitlines()
    o, deg = out[0].split()
    sep = [int(c) for c in out[1].strip()]
    return int(o), int(deg), sep


def hilbert(q, K, mon_cap=20000, timeout=120):
    n = len(q).bit_length() - 1
    text = run_engine(["hilbert", str(n), str(K), str(mon_cap)], q, timeout=timeout)
    rec = {}
    for line in text.splitlines():
        if "=" not in line:
            continue
        key, val = line.split("=", 1)
        rec[key] = val
    head = text.splitlines()[0].split()
    for part in head:
        k, v = part.split("=")
        rec[k] = int(v)
    rec["h"] = [int(x) for x in rec["h"].split(",")] if rec.get("h") else []
    rec["C"] = [int(x) for x in rec["C"].split(",")] if rec.get("C") else []
    rec["rank_le"] = [int(x) for x in rec["rank_le"].split(",")] if rec.get("rank_le") else []
    rec["lead"] = [int(x) for x in rec["lead"].split(",") if x] if rec.get("lead") else []
    rec["lead_count"] = int(rec.get("lead_count", 0))
    return rec


def ranks(q, K, timeout=60):
    n = len(q).bit_length() - 1
    line = run_engine(["ranks", str(n), str(K), "8000"], q, timeout=timeout).strip()
    rec = {}
    for part in line.split():
        k, v = part.split("=")
        rec[k] = int(v)
    return rec
