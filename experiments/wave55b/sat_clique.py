"""Exact clique decisions for small Wave 55B product graphs.

The compatibility graph has one vertex per pair (i, j). Two vertices are
adjacent when the corresponding represented vectors form a legal matching
pair. CryptoMiniSat decides whether a clique of a given size exists.
"""

from __future__ import annotations

import subprocess
import tempfile
from pathlib import Path


def sequential_at_least(lits: list[int], k: int, next_var: int) -> tuple[list[list[int]], int]:
    """Sinz sequential counter for sum(lits) >= k. Returns clauses and next free var."""
    n = len(lits)
    if k <= 0:
        return [], next_var
    if k > n:
        return [[1], [-1]], next_var  # unsat
    # s[i][j] means among the first i literals, at least j are true. 1-based j.
    s = [[0] * (k + 1) for _ in range(n + 1)]
    for i in range(1, n + 1):
        for j in range(1, k + 1):
            s[i][j] = next_var
            next_var += 1
    clauses: list[list[int]] = []
    # i = 1
    clauses.append([-lits[0], s[1][1]])
    clauses.append([lits[0], -s[1][1]])
    for j in range(2, k + 1):
        clauses.append([-s[1][j]])
    for i in range(2, n + 1):
        x = lits[i - 1]
        clauses.append([-x, s[i][1]])
        clauses.append([-s[i - 1][1], s[i][1]])
        clauses.append([x, s[i - 1][1], -s[i][1]])
        for j in range(2, k + 1):
            clauses.append([-s[i - 1][j], s[i][j]])
            clauses.append([-x, -s[i - 1][j - 1], s[i][j]])
            clauses.append([s[i - 1][j], x, -s[i][j]])
            clauses.append([s[i - 1][j], s[i - 1][j - 1], -s[i][j]])
    clauses.append([s[n][k]])
    return clauses, next_var


def write_clique_cnf(path: Path, nverts: int, conflicts: list[tuple[int, int]], k: int) -> None:
    # Vertices are 1..nverts in DIMACS.
    clauses: list[list[int]] = []
    for a, b in conflicts:
        clauses.append([-(a + 1), -(b + 1)])
    card, _ = sequential_at_least(list(range(1, nverts + 1)), k, nverts + 1)
    clauses.extend(card)
    nvars = nverts
    for cl in clauses:
        for lit in cl:
            nvars = max(nvars, abs(lit))
    with path.open("w", encoding="utf-8") as f:
        f.write(f"p cnf {nvars} {len(clauses)}\n")
        for cl in clauses:
            f.write(" ".join(str(x) for x in cl) + " 0\n")


def solve_cnf(path: Path, timeout_s: int) -> str:
    try:
        r = subprocess.run(
            ["cryptominisat5", "--maxtime", str(timeout_s), str(path)],
            capture_output=True,
            text=True,
        )
    except FileNotFoundError:
        return "NOSOLVER"
    out = (r.stdout or "") + "\n" + (r.stderr or "")
    if "s UNSATISFIABLE" in out:
        return "UNSAT"
    if "s SATISFIABLE" in out:
        return "SAT"
    return "UNKNOWN"


def decide_clique_at_least(nverts: int, conflicts: list[tuple[int, int]], k: int, timeout_s: int) -> str:
    with tempfile.TemporaryDirectory() as td:
        cnf = Path(td) / "clique.cnf"
        write_clique_cnf(cnf, nverts, conflicts, k)
        return solve_cnf(cnf, timeout_s)


def load_conflict_dump(path: Path) -> tuple[int, list[tuple[int, int]]]:
    lines = path.read_text(encoding="utf-8").splitlines()
    p = int(lines[0])
    edges = []
    for ln in lines[1:]:
        if not ln.strip():
            continue
        a, b = map(int, ln.split())
        edges.append((a, b))
    return p, edges
