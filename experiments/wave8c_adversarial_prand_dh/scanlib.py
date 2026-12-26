"""Shared Wave 8C helpers. Each driver keeps a 170s internal deadline."""
from __future__ import annotations

import json
import subprocess
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent
ART = ROOT / "artifacts"
ENGINE = Path("/tmp/wave8c_engine")
SEED = 20261221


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
        if v.lstrip("-").isdigit():
            out[k] = int(v)
        else:
            try:
                out[k] = float(v)
            except ValueError:
                out[k] = v
    return out


def remaining(deadline: float) -> int:
    return max(1, int(deadline - time.time()))


def run_engine(args, inp=None, timeout=60) -> subprocess.CompletedProcess:
    return subprocess.run(
        [str(ENGINE), *map(str, args)],
        input=inp,
        text=True,
        capture_output=True,
        timeout=timeout,
    )


def family(name: str, n: int, seed: int = 1) -> str:
    p = run_engine(["family", n, name, seed], timeout=30)
    if p.returncode != 0:
        raise RuntimeError(p.stderr)
    return p.stdout.strip()


def origin(n: int, q: str, kmax: int, want_gate: int, timeout: int) -> dict:
    p = run_engine(["origin", n, kmax, want_gate], inp=q, timeout=timeout)
    lines = p.stdout.splitlines()
    if not lines:
        raise RuntimeError(p.stderr or "origin failed")
    rec = parse_kv(lines[0])
    for line in lines[1:]:
        if line.startswith("SEP "):
            rec["sep"] = line.split()[1]
        elif line.startswith("GATE "):
            rec["gate"] = line.split()[1]
    rec["rc"] = p.returncode
    return rec


def eval_rank(n: int, K: int, q: str, timeout: int) -> dict:
    p = run_engine(["eval", n, K], inp=q, timeout=timeout)
    if p.returncode != 0:
        raise RuntimeError(p.stderr)
    return parse_kv(p.stdout.splitlines()[0])


def prand(n: int, K: int, q: str, samples: int, seed: int, exhaustive: int, witness: int, timeout: int) -> dict:
    p = run_engine(
        ["prand", n, K, samples, seed, exhaustive, witness],
        inp=q,
        timeout=timeout,
    )
    if p.returncode != 0:
        raise RuntimeError(p.stderr or p.stdout)
    lines = p.stdout.splitlines()
    rec = parse_kv(lines[0])
    if len(lines) > 1 and lines[1].startswith("DUAL "):
        bits = lines[1].split()
        rec["dual_alpha"] = int(bits[1])
        rec["dual_c"] = [int(x) for x in bits[2:]]
    return rec


def septry(n: int, k: int, q: str, timeout: int) -> bool:
    p = run_engine(["septry", n, k], inp=q, timeout=timeout)
    rec = parse_kv(p.stdout.splitlines()[0])
    return int(rec["ok"]) == 1


def check_dual(n: int, K: int, alpha: int, q: str, coeff: list[int], timeout: int = 30) -> bool:
    inp = q + "\n" + " ".join(str(c) for c in coeff) + "\n"
    p = run_engine(["checkdual", n, K, alpha], inp=inp, timeout=timeout)
    return p.returncode == 0 and "ok=1" in p.stdout


def dump_json(path: Path, obj) -> None:
    path.write_text(json.dumps(obj, indent=2) + "\n")
