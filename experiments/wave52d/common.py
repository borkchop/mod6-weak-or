"""Shared evaluation helpers for the Wave 52D search driver.

The independent verifier does not import this module.
"""

from __future__ import annotations

import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
HERE = Path(__file__).resolve().parent
CORE = HERE / "core"
COVERCNF = HERE / "covercnf"


def anf_table(n: int, mons: list[int]) -> bytes:
    h = bytearray(1 << n)
    for x in range(1 << n):
        s = 0
        for m in mons:
            if x & m == m:
                s ^= 1
        h[x] = s
    return bytes(h)


def table_from_predicate(n: int, pred) -> bytes:
    return bytes(1 if pred(x) else 0 for x in range(1 << n))


def f3_table(n: int, terms: list[tuple[int, int]]) -> bytes:
    out = bytearray(1 << n)
    for x in range(1 << n):
        acc = 0
        for m, c in terms:
            if x & m == m:
                acc += c
        out[x] = acc % 3
    return bytes(out)


def greedy_zdim(h: bytes, n: int, trials: int = 200, seed: int = 1) -> tuple[int, list[int]]:
    proc = subprocess.run(
        [str(CORE), "greedy", str(n), str(trials), str(seed)],
        input=h,
        capture_output=True,
        check=True,
    )
    parts = proc.stdout.decode().split()
    dim = int(parts[1])
    basis = [int(x) for x in parts[5:]] if len(parts) > 5 else []
    return dim, basis


def exists_zdim(h: bytes, n: int, k: int, timeout_ms: float) -> tuple[str, list[int]]:
    proc = subprocess.run(
        [str(CORE), "exists", str(n), str(k), str(timeout_ms)],
        input=h,
        capture_output=True,
    )
    text = proc.stdout.decode().strip()
    if proc.returncode == 3 or text.startswith("TIMEOUT"):
        return "TIMEOUT", []
    parts = text.split()
    if parts[0] == "YES":
        basis = [int(x) for x in parts[parts.index("BASIS") + 1 :]]
        return "YES", basis
    if parts[0] == "NO":
        return "NO", []
    return "TIMEOUT", []


def exact_zdim(h: bytes, n: int, timeout_ms: float = 20000) -> tuple[int, bool, list[int]]:
    """Exact maximum zero-subspace dimension when the proof finishes.

    Returns (dim, exact, basis). If exact is false, dim is a verified lower bound.
    """
    dim, basis = greedy_zdim(h, n, trials=240, seed=1)
    # Raise the lower bound by direct existence tests, then refute the next dimension.
    k = dim + 1
    spent_budget = timeout_ms
    while k <= n:
        status, b = exists_zdim(h, n, k, spent_budget)
        if status == "YES":
            dim, basis = k, b
            k += 1
            continue
        if status == "NO":
            return dim, True, basis
        return dim, False, basis
    return dim, True, basis


def cover_decision(h: bytes, n: int, s: int, timeout_s: float) -> tuple[str, list[tuple[int, int]] | None]:
    cnf = Path("/tmp/wave52d_cover.cnf")
    mp = Path("/tmp/wave52d_cover.map")
    subprocess.run(
        [str(COVERCNF), str(n), str(s), str(cnf), str(mp)],
        input=h,
        check=True,
    )
    try:
        proc = subprocess.run(
            ["cadical", "-q", str(cnf)],
            capture_output=True,
            text=True,
            timeout=timeout_s,
        )
    except subprocess.TimeoutExpired:
        return "TIMEOUT", None
    out = proc.stdout
    if proc.returncode == 20 or "s UNSATISFIABLE" in out:
        return "UNSAT", None
    if not (proc.returncode == 10 or "s SATISFIABLE" in out):
        return "TIMEOUT", None
    model = set()
    for line in out.splitlines():
        if line.startswith("v "):
            for tok in line.split()[1:]:
                lit = int(tok)
                if lit > 0:
                    model.add(lit)
    lines = mp.read_text().split()
    mcount = int(lines[0])
    mons = [int(x) for x in lines[1 : 1 + mcount]]
    terms = []
    for i, mon in enumerate(mons):
        vals = [3 * i + 1, 3 * i + 2, 3 * i + 3]
        val = next(t for t in range(3) if vals[t] in model)
        if val:
            terms.append((mon, val))
    return "SAT", terms


def escapes(h: bytes, f: bytes) -> int:
    return sum(1 for x in range(1, len(h)) if h[x] == 0 and f[x] == 0)


def origin_degree_f3(h: bytes, n: int, kmax: int) -> int:
    pts = [0] + [x for x in range(1, 1 << n) if h[x] == 0]
    m = len(pts)
    basis: dict[int, list[int]] = {}

    def reduce(vec: list[int]) -> list[int]:
        v = vec[:]
        for piv, row in basis.items():
            factor = v[piv]
            if factor:
                v = [(v[i] - factor * row[i]) % 3 for i in range(m)]
        return v

    target = [0] * m
    target[0] = 1
    for deg in range(kmax + 1):
        for mon in range(1 << n):
            if mon.bit_count() != deg:
                continue
            col = [1 if (x & mon) == mon else 0 for x in pts]
            col = reduce(col)
            piv = next((i for i, a in enumerate(col) if a), None)
            if piv is None:
                continue
            inv = 1 if col[piv] == 1 else 2
            col = [(inv * a) % 3 for a in col]
            for p, row in list(basis.items()):
                if row[piv]:
                    factor = row[piv]
                    basis[p] = [(row[i] - factor * col[i]) % 3 for i in range(m)]
            basis[piv] = col
        if not any(reduce(target)):
            return deg
    return -1
