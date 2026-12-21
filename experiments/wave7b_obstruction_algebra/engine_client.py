"""Compile and call the Wave 7B F3 engine."""
from __future__ import annotations

from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parent
ENGINE = Path("/tmp/wave7b_engine")


def compile_engine() -> None:
    subprocess.run(
        [
            "g++",
            "-O3",
            "-march=native",
            "-std=c++17",
            "-fopenmp",
            "-o",
            str(ENGINE),
            str(ROOT / "engine.cpp"),
        ],
        check=True,
    )


def run_batch(n: int, K: int, qbits: str, specs: list[str], dump: int = 1, timeout: int = 170) -> dict:
    payload = qbits + "\n" + str(len(specs)) + "\n" + "\n".join(specs) + "\n"
    proc = subprocess.run(
        [str(ENGINE), "batch", str(n), str(K), str(dump)],
        input=payload,
        text=True,
        capture_output=True,
        timeout=timeout,
    )
    if proc.returncode != 0:
        raise RuntimeError(f"engine failed rc={proc.returncode}\n{proc.stderr}\n{proc.stdout[-2000:]}")
    return parse_batch(proc.stdout)


def parse_batch(text: str) -> dict:
    lines = text.splitlines()
    out: dict = {"rows": []}
    cur = None
    for line in lines:
        if line.startswith("EVAL"):
            parts = dict(tok.split("=", 1) for tok in line.split()[1:])
            out["eval"] = {k: int(v) if k != "eval_s" else float(v) for k, v in parts.items()}
        elif line.startswith("GRAM"):
            if cur is not None:
                out["rows"].append(cur)
            # spec may contain spaces
            spec = line.split(" spec=", 1)[1].split(" kind=", 1)[0]
            rest = line.split(" kind=", 1)[1]
            parts = dict(tok.split("=", 1) for tok in ("kind=" + rest).split())
            cur = {
                "spec": spec,
                "kind": parts["kind"],
                "alpha": int(parts["alpha"]),
                "rank": int(parts["rank"]),
                "dimker": int(parts["dimker"]),
                "delta": int(parts["delta"]),
                "pivot": int(parts["pivot"]),
            }
        elif line.startswith("DUAL") and cur is not None:
            parts = dict(tok.split("=", 1) for tok in line.split()[1:])
            cur["dual_ok"] = int(parts["ok"])
            cur["dual_sum"] = int(parts["sum"])
        elif line.startswith("F ") and cur is not None:
            parts = dict(tok.split("=", 1) for tok in line.split()[1:])
            cur["f"] = {k: int(v) for k, v in parts.items()}
        elif line.startswith("PROFILE") and cur is not None:
            cur["profile"] = line.split()[1:]
        elif line.startswith("FCOEFF") and cur is not None:
            cur["fcoeff"] = [int(v) for v in line.split()[1:]]
        elif line.startswith("COEFF") and cur is not None:
            cur["c"] = [int(v) for v in line.split()[1:]]
        elif line.startswith("OBSTRUCTION"):
            raise RuntimeError(line)
    if cur is not None:
        out["rows"].append(cur)
    return out
