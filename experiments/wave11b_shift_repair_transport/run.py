#!/usr/bin/env python3
"""Wave 11B driver. Each invocation is one slice and stays inside 3 minutes.

Slices:
  python3 -B run.py rank
  python3 -B run.py base
  python3 -B run.py exhaust 8
  python3 -B run.py exhaust 10 FAM
  python3 -B run.py shifts N [FAM]
"""
from __future__ import annotations

from pathlib import Path
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parent
ART = ROOT / "artifacts"
QDIR = ART / "qbits"
WDIR = ART / "witnesses"
sys.path.insert(0, str(ROOT))

from families import FAMILIES, HARD_NS, load_family, qhash  # noqa: E402

ENGINE = Path("/tmp/wave11b_engine")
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
    WDIR.mkdir(parents=True, exist_ok=True)
    for fam in FAMILIES:
        for n in HARD_NS:
            q = load_family(fam, n)
            (QDIR / f"{fam}_N{n}.q").write_text(q)


def run_engine(args: list[str], log_name: str) -> str:
    t0 = time.time()
    p = subprocess.run(
        [str(ENGINE), *args],
        text=True,
        capture_output=True,
        timeout=TIMEOUT,
    )
    dt = time.time() - t0
    if p.returncode != 0:
        raise RuntimeError(f"{args} failed after {dt:.2f}s: {p.stderr}\n{p.stdout}")
    print(f"# {' '.join(args)} {dt:.2f}s", flush=True)
    print(p.stdout, end="", flush=True)
    log = ART / log_name
    with log.open("a") as f:
        f.write(p.stdout)
    return p.stdout


def main() -> int:
    if len(sys.argv) < 2:
        print("need a slice: rank | base | exhaust | shifts", file=sys.stderr)
        return 2
    compile_engine()
    write_qbits()
    ART.mkdir(parents=True, exist_ok=True)
    slice_name = sys.argv[1]
    t0 = time.time()

    if slice_name == "rank":
        for n in HARD_NS:
            for fam in FAMILIES:
                if time.time() - t0 > 160:
                    print("TIME_CAP", flush=True)
                    return 0
                name = f"{fam}_N{n}"
                run_engine(["rank", str(n), str(QDIR / f"{name}.q"), name], "rank_raw.txt")
        return 0

    if slice_name == "base":
        for n in HARD_NS:
            for fam in FAMILIES:
                if time.time() - t0 > 160:
                    print("TIME_CAP", flush=True)
                    return 0
                name = f"{fam}_N{n}"
                run_engine(["base", str(n), str(QDIR / f"{name}.q"), str(WDIR), name], "base_raw.txt")
        return 0

    if slice_name == "exhaust":
        n = int(sys.argv[2])
        fams = sys.argv[3:] or list(FAMILIES)
        for fam in fams:
            if time.time() - t0 > 160:
                print("TIME_CAP", flush=True)
                return 0
            name = f"{fam}_N{n}"
            print(f"# hash {name} {qhash(load_family(fam, n))}", flush=True)
            run_engine(["exhaust", str(n), str(QDIR / f"{name}.q"), name], "exhaust_raw.txt")
        return 0

    if slice_name == "shifts":
        n = int(sys.argv[2])
        fams = sys.argv[3:] or list(FAMILIES)
        nsamples = 3 if n <= 10 else 2
        heavy = 1
        for fam in fams:
            if time.time() - t0 > 150:
                print("TIME_CAP", flush=True)
                return 0
            name = f"{fam}_N{n}"
            run_engine(
                ["shifts", str(n), str(QDIR / f"{name}.q"), str(WDIR), name, str(nsamples), str(heavy)],
                "shifts_raw.txt",
            )
        return 0

    print(f"unknown slice {slice_name}", file=sys.stderr)
    return 2


if __name__ == "__main__":
    raise SystemExit(main())
