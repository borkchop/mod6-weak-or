"""Compile and call the Wave 11D engine."""
from __future__ import annotations

from pathlib import Path
import json
import subprocess
import time

ROOT = Path(__file__).resolve().parent
ART = ROOT / "artifacts"
ENGINE = Path("/tmp/wave11d_engine")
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
        raise RuntimeError(
            f"engine {args} rc={p.returncode} stderr={p.stderr} stdout={p.stdout[:500]}"
        )
    return p.stdout


def parse_kv(line: str) -> dict:
    out = {}
    for tok in line.split():
        if "=" not in tok:
            continue
        k, v = tok.split("=", 1)
        if "," in v:
            out[k] = v
            continue
        if v.lstrip("-").isdigit():
            out[k] = int(v)
        else:
            try:
                out[k] = float(v)
            except ValueError:
                out[k] = v
    return out


def interpolate(q: str, n: int) -> tuple[int, str, float]:
    out = run_engine(["interp", n], q + "\n", timeout=90)
    lines = out.splitlines()
    meta = parse_kv(lines[0])
    return int(meta["o"]), lines[1].strip(), float(meta["time"])


def measure(q: str, P: str, n: int) -> dict:
    out = run_engine(["measure", n], q + "\n" + P + "\n", timeout=30)
    return parse_kv(out.splitlines()[0])


def exactmin1(q: str, n: int) -> tuple[dict, str]:
    out = run_engine(["exactmin1", n], q + "\n", timeout=90)
    lines = out.splitlines()
    return parse_kv(lines[0]), lines[1].strip()


def minleak(q: str, n: int, K: int, budget_ms: int, seed: int, start_p: str = "") -> tuple[dict, str]:
    payload = q + "\n"
    if start_p:
        payload += start_p + "\n"
    out = run_engine(
        ["minleak", n, K, budget_ms, seed],
        payload,
        timeout=max(30, budget_ms / 1000 + 20),
    )
    lines = out.splitlines()
    return parse_kv(lines[0]), lines[1].strip()


def shellmeas(q: str, P: str, n: int) -> dict:
    out = run_engine(["shellmeas", n], q + "\n" + P + "\n", timeout=60)
    return parse_kv(out.splitlines()[0])


def shellsym(q: str, n: int, K: int) -> tuple[dict, str]:
    out = run_engine(["shellsym", n, K], q + "\n", timeout=60)
    lines = out.splitlines()
    return parse_kv(lines[0]), lines[1].strip()


def shellsearch(q: str, n: int, K: int, budget_ms: int, seed: int, start_p: str = "") -> tuple[dict, str]:
    payload = q + "\n"
    if start_p:
        payload += start_p + "\n"
    out = run_engine(
        ["shellsearch", n, K, budget_ms, seed],
        payload,
        timeout=max(40, budget_ms / 1000 + 25),
    )
    lines = out.splitlines()
    return parse_kv(lines[0]), lines[1].strip()


def tryk(q: str, n: int, k: int) -> bool:
    out = run_engine(["tryk", n, k], q + "\n", timeout=60)
    return "ok=1" in out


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
