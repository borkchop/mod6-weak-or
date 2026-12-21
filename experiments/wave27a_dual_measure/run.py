"""Reproduce the Wave 27A exact tables.

Build first:
  g++ -O3 -std=c++17 -o engine engine.cpp
"""
from __future__ import annotations

import subprocess
from pathlib import Path

HERE = Path(__file__).resolve().parent
ENGINE = HERE / "engine"


def run(args: list[str]) -> str:
    return subprocess.check_output([str(ENGINE), *args], text=True, cwd=HERE)


def main() -> None:
    if not ENGINE.exists():
        raise SystemExit("build engine first: g++ -O3 -std=c++17 -o engine engine.cpp")
    chunks = []
    chunks.append(run(["sanity"]))
    chunks.append(run(["ksweep", "5", "parity", "0", "1"]))
    chunks.append(run(["ksweep", "8", "e123", "0", "3"]))
    chunks.append(run(["ksweep", "10", "rand", "1", "2"]))
    chunks.append(run(["slices", "8", "e123", "0", "3"]))
    for n, d, samples in ((8, 3, 40), (10, 2, 80), (10, 3, 24), (12, 3, 16)):
        chunks.append(run(["minhunt", str(n), str(d), str(samples)]))
        chunks.append(run(["prand", str(n), str(d), str(samples)]))
    text = "\n".join(chunks)
    out = HERE / "results.txt"
    out.write_text(text)
    print(text)
    print(f"wrote {out}")


if __name__ == "__main__":
    main()
