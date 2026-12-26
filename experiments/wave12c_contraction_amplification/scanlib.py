"""Wave 12C engine helpers."""
from __future__ import annotations

from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parent
ART = ROOT / "artifacts"
ENGINE = Path("/tmp/wave12c_engine")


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


def run_batch(jobs: list[str], timeout: int = 170) -> list[str]:
    if not jobs:
        return []
    payload = str(len(jobs)) + "\n" + "\n".join(jobs) + "\n"
    p = subprocess.run(
        [str(ENGINE), "batch"],
        input=payload,
        text=True,
        capture_output=True,
        timeout=timeout,
    )
    if p.returncode != 0:
        raise RuntimeError(p.stderr or p.stdout)
    lines = p.stdout.splitlines()
    if len(lines) != len(jobs):
        raise RuntimeError(f"batch size {len(lines)} != {len(jobs)}")
    for ln in lines:
        if ln.startswith("ERR"):
            raise RuntimeError(ln)
    return lines


def f2_rank(vecs: list[int]) -> int:
    basis: list[int] = []
    for v in vecs:
        y = v
        for b in basis:
            y = min(y, y ^ b)
        if y:
            basis.append(y)
            basis.sort(reverse=True)
    return len(basis)


def combinations_masks(n: int, k: int):
    mask = (1 << k) - 1
    limit = 1 << n
    while mask < limit:
        yield mask
        # Gosper
        c = mask & -mask
        r = mask + c
        mask = (((r ^ mask) >> 2) // c) | r


def restrict_table(q: str, n: int, mask: int) -> str:
    free = [i for i in range(n) if ((mask >> i) & 1) == 0]
    m = len(free)
    out = []
    for y in range(1 << m):
        x = 0
        for j, i in enumerate(free):
            if (y >> j) & 1:
                x |= 1 << i
        out.append(q[x])
    return "".join(out)


def subspace_table(q: str, n: int, basis: list[int]) -> str:
    k = len(basis)
    out = []
    for y in range(1 << k):
        x = 0
        for i, b in enumerate(basis):
            if (y >> i) & 1:
                x ^= b
        out.append(q[x])
    return "".join(out)


def random_basis(n: int, k: int, rng) -> list[int]:
    basis: list[int] = []
    guard = 0
    while len(basis) < k:
        v = rng.randrange(1, 1 << n)
        if f2_rank(basis + [v]) == len(basis) + 1:
            basis.append(v)
        guard += 1
        if guard > 10000:
            raise RuntimeError("failed to sample basis")
    return basis
