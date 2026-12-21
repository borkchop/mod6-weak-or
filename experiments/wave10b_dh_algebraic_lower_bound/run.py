#!/usr/bin/env python3
"""Wave 10B driver: H-gate anatomy and constructive castle tests."""
from __future__ import annotations

from pathlib import Path
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parent
ART = ROOT / "artifacts"
QDIR = ART / "qbits"
GDIR = ART / "gates"
sys.path.insert(0, str(ROOT))

from families import HARD_FAMILIES, HARD_NS, load_family, qhash  # noqa: E402

ENGINE = Path("/tmp/wave10b_engine")
TIMEOUT = 170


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


def write_qbits() -> None:
    QDIR.mkdir(parents=True, exist_ok=True)
    GDIR.mkdir(parents=True, exist_ok=True)
    for fam in HARD_FAMILIES:
        for n in HARD_NS:
            q = load_family(fam, n)
            (QDIR / f"{fam}_N{n}.q").write_text(q)


def run_one(fam: str, n: int) -> str:
    name = f"{fam}_N{n}"
    qpath = QDIR / f"{name}.q"
    t0 = time.time()
    p = subprocess.run(
        [str(ENGINE), "analyze", str(n), str(qpath), str(GDIR), name],
        text=True,
        capture_output=True,
        timeout=TIMEOUT,
    )
    dt = time.time() - t0
    if p.returncode != 0:
        raise RuntimeError(f"{name} failed: {p.stderr}\n{p.stdout}")
    print(f"# {name} {dt:.2f}s hash={qhash(load_family(fam, n))}", flush=True)
    return p.stdout


def main() -> int:
    compile_engine()
    write_qbits()
    ART.mkdir(parents=True, exist_ok=True)
    chunks = []
    # Split so each invocation stays inside the 3-minute script cap:
    # this driver itself may exceed 3 minutes if all rows run together,
    # so callers should pass a slice: run.py N... or run.py fam.
    args = sys.argv[1:]
    rows = [(fam, n) for n in HARD_NS for fam in HARD_FAMILIES]
    if args:
        if args[0].isdigit():
            want_n = {int(a) for a in args}
            rows = [r for r in rows if r[1] in want_n]
        else:
            rows = [r for r in rows if r[0] in args or f"{r[0]}_N{r[1]}" in args]
    out_lines = []
    t0 = time.time()
    for fam, n in rows:
        if time.time() - t0 > 165:
            print("TIME_CAP", flush=True)
            break
        text = run_one(fam, n)
        out_lines.append(text)
        print(text, end="", flush=True)
    (ART / "raw_scan.txt").write_text("".join(out_lines) if not (ART / "raw_scan.txt").exists() else (ART / "raw_scan.txt").read_text() + "".join(out_lines))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
