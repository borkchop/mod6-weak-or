"""Shared Wave 9B helpers: compile the engine, parse rows, expand tables."""
from __future__ import annotations

from math import comb
from pathlib import Path
import json
import subprocess
import time

ROOT = Path(__file__).resolve().parent
ART = ROOT / "artifacts"
ENGINE = Path("/tmp/wave9b_engine")
DEADLINE_S = 170.0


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
        raise RuntimeError(f"engine {args} rc={p.returncode} stderr={p.stderr} stdout={p.stdout[:400]}")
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


def interpolate(q: str, n: int) -> tuple[int, str, float]:
    out = run_engine(["interp", n], q + "\n", timeout=120)
    lines = out.splitlines()
    meta = parse_kv(lines[0])
    return int(meta["o"]), lines[1].strip(), float(meta["time"])


def polar(q: str, n: int, sample_cap: int = 0) -> dict:
    args = ["polar", n]
    if sample_cap:
        args.append(sample_cap)
    return parse_kv(run_engine(args, q + "\n", timeout=90).splitlines()[0])


def measure(q: str, P: str, n: int, K: int, degq: int, gowers_mode: int = 1, nsamp: int = 100000,
            seed: int = 1) -> dict:
    out = run_engine(
        ["measure", n, K, degq, gowers_mode, nsamp, seed],
        q + "\n" + P + "\n",
        timeout=120,
    )
    return parse_kv(out.splitlines()[0])


def hill(q: str, n: int, K: int, restarts: int, passes: int, seed: int = 1) -> tuple[dict, str]:
    out = run_engine(["hill", n, K, restarts, passes, seed], q + "\n", timeout=120)
    lines = out.splitlines()
    return parse_kv(lines[0]), lines[1].strip()


def randmax(q: str, n: int, K: int, trials: int, seed: int = 1) -> tuple[dict, str]:
    out = run_engine(["randmax", n, K, trials, seed], q + "\n", timeout=90)
    lines = out.splitlines()
    return parse_kv(lines[0]), lines[1].strip()


def measure_sym(q: str, coeff: list[int], n: int, K: int, degq: int = 3) -> dict:
    out = run_engine(
        ["measure_sym", n, K, degq, 0, 0, 1],
        q + "\n" + "".join(map(str, coeff)) + "\n",
        timeout=120,
    )
    return parse_kv(out.splitlines()[0])


def e123_sym(n: int) -> tuple[int, list[int], str]:
    out = run_engine(["e123sym", n], timeout=30)
    lines = out.splitlines()
    meta = parse_kv(lines[0].replace("coeff=", "coeff="))
    # coeff is concatenated digits
    raw = lines[0]
    o = int(raw.split("o=")[1].split()[0])
    coeff_s = raw.split("coeff=")[1].strip()
    coeff = [int(c) for c in coeff_s]
    if n <= 20 and len(lines) > 1:
        P = lines[1].strip()
    else:
        P = ""
    return o, coeff, P


def expand_symmetric(n: int, coeff: list[int]) -> str:
    D = len(coeff) - 1
    vals = []
    for x in range(1 << n):
        w = x.bit_count()
        v = 0
        for k in range(D + 1):
            if k <= w:
                v = (v + coeff[k] * (comb(w, k) % 3)) % 3
        vals.append(str(v))
    return "".join(vals)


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
        raise AssertionError("P(0)=0")
    for x in range(1, len(q)):
        if q[x] == "0" and P[x] != "0":
            raise AssertionError(f"separator fails at {x}")


def dump_json(path: Path, obj) -> None:
    path.write_text(json.dumps(obj, indent=2) + "\n")


class Timer:
    def __init__(self, cap: float = DEADLINE_S):
        self.t0 = time.time()
        self.cap = cap

    def elapsed(self) -> float:
        return time.time() - self.t0

    def remaining(self) -> float:
        return self.cap - self.elapsed()

    def check(self, need: float = 5.0) -> None:
        if self.remaining() < need:
            raise TimeoutError(f"script cap {self.cap}s exceeded at {self.elapsed():.1f}s")
