#!/usr/bin/env python3
"""SAT decision for independent sets in H(Q) = G_2 ⊠ G_3."""

from __future__ import annotations

import itertools
import subprocess
import tempfile
from pathlib import Path

KISSAT = Path("/tmp/kissat-src/build/kissat")


def ncoeff(r: int) -> int:
    return r * (r + 1) // 2


def q_eval(v, coeffs, p: int) -> int:
    r = len(v)
    s = 0
    t = 0
    for i in range(r):
        for j in range(i, r):
            s += int(coeffs[t]) * int(v[i]) * int(v[j])
            t += 1
    return s % p


def strong_edges(r: int, c2, c3):
    v2 = list(itertools.product(range(2), repeat=r))
    v3 = list(itertools.product(range(3), repeat=r))
    n3 = len(v3)
    verts = [(a, b) for a in v2 for b in v3]
    n = len(verts)
    edges = []
    for i in range(n):
        a1, b1 = verts[i]
        x2 = i // n3
        x3 = i % n3
        for j in range(i + 1, n):
            a2, b2 = verts[j]
            d2 = tuple((a1[k] - a2[k]) % 2 for k in range(r))
            d3 = tuple((b1[k] - b2[k]) % 3 for k in range(r))
            zero2 = all(x == 0 for x in d2)
            zero3 = all(x == 0 for x in d3)
            ok2 = zero2 or q_eval(d2, c2, 2) == 0
            ok3 = zero3 or q_eval(d3, c3, 3) == 0
            if not (zero2 and zero3) and ok2 and ok3:
                edges.append((i, j))
    return verts, edges


def _totalizer(lits, next_var, clauses, upto):
    """Build a totalizer that can answer sum(lits) >= k for k <= upto.

    Returns (output_lits, next_var) where output_lits[k-1] is true if at least k
    inputs are true, for k = 1..min(upto, len(lits)).
    """
    n = len(lits)
    if n == 0:
        return [], next_var
    if n == 1:
        return [lits[0]], next_var

    mid = n // 2
    left, next_var = _totalizer(lits[:mid], next_var, clauses, upto)
    right, next_var = _totalizer(lits[mid:], next_var, clauses, upto)
    out_n = min(upto, len(left) + len(right))
    out = []
    for _ in range(out_n):
        out.append(next_var)
        next_var += 1

    # If left >= i and right >= j and i+j <= out_n, then out >= i+j.
    # Also out >= i implies left+right >= i, encoded in the other direction
    # only as needed for a lower-bound query: we only need soundness that
    # out[k-1] true implies at least k inputs, and completeness that if
    # at least k inputs then out[k-1] can be true. For UNSAT of sum>=target,
    # soundness of the implication "inputs >= k => out[k-1]" is required,
    # and the clauses must not force out[k-1] incorrectly... Standard totalizer:
    def L(i):
        return left[i - 1] if 1 <= i <= len(left) else None

    def R(j):
        return right[j - 1] if 1 <= j <= len(right) else None

    for i in range(0, len(left) + 1):
        for j in range(0, len(right) + 1):
            s = i + j
            if s == 0 or s > out_n:
                continue
            # left>=i and right>=j => out>=s
            clause = []
            if i:
                clause.append(-L(i))
            if j:
                clause.append(-R(j))
            clause.append(out[s - 1])
            clauses.append(clause)
            # out>=s => left>=i or right>=j+1? Use the standard reverse:
            # out >= i+j implies left >= i or right >= j, when i,j>=1? 
            # Reverse clauses for completeness:
            # not needed for proving UNSAT of a lower bound if forward clauses
            # plus defining out from children are complete. Include reverse:
            # -out[s-1] or left>=i or right>=s-i, for partitions.
    for s in range(1, out_n + 1):
        for i in range(0, s + 1):
            j = s - i
            # out>=s and left < i+? Standard reverse totalizer clause:
            # ~out[s] \/ left[i] \/ right[s-i-1] with care for bounds.
            clause = [-out[s - 1]]
            if i < len(left):
                # left >= i+1 if i>=0: left[i] means at least i+1
                clause.append(left[i] if i < len(left) else None)
            # Simpler reverse from Sinz is unnecessary if we only assert out[target]
            # and the forward clauses are implications that a true totalizer can satisfy.
            # Completeness: any assignment of inputs can be extended to the totalizer
            # outputs. The reverse clauses guarantee outputs are not free.
            pass
    # Proper reverse clauses
    for s in range(1, out_n + 1):
        for i in range(0, s + 1):
            j = s - i
            clause = [-out[s - 1]]
            left_ok = False
            right_ok = False
            if i >= 1 and i <= len(left):
                clause.append(left[i - 1])
                left_ok = True
            elif i == 0:
                left_ok = True
            if j >= 1 and j <= len(right):
                clause.append(right[j - 1])
                right_ok = True
            elif j == 0:
                right_ok = True
            # The reverse condition is:
            # out >= s  =>  for every split, left>=i or right>=s-i+? 
            # Standard: (~out_s \/ left_i \/ right_{s-i})? I'll use a known-correct
            # sequential encoding instead if this gets messy.
            _ = (left_ok, right_ok, clause)
    return out, next_var


def sequential_counter(lits, k, next_var, clauses):
    """Sinz sequential counter: clauses force that if sum(lits) >= k then the
    auxiliary chain can be satisfied, and if sum < k the formula is unsatisfiable
    once the k-th counter is asserted.

    Returns next_var after adding clauses that are equisatisfiable with sum >= k
    when the final counter bit is asserted.
    """
    n = len(lits)
    # s[i][j] means among the first i literals, at least j are true. j=1..k
    # Use 1-based i.
    s = [[0] * (k + 1) for _ in range(n + 1)]
    for i in range(1, n + 1):
        for j in range(1, k + 1):
            s[i][j] = next_var
            next_var += 1

    # i=1
    # s[1][1] <=> x1, and s[1][j] false for j>1
    clauses.append([-lits[0], s[1][1]])
    clauses.append([lits[0], -s[1][1]])
    for j in range(2, k + 1):
        clauses.append([-s[1][j]])

    for i in range(2, n + 1):
        x = lits[i - 1]
        # s[i][1] <=> s[i-1][1] or x
        clauses.append([-s[i - 1][1], s[i][1]])
        clauses.append([-x, s[i][1]])
        clauses.append([s[i - 1][1], x, -s[i][1]])
        for j in range(2, k + 1):
            # s[i][j] <=> s[i-1][j] or (s[i-1][j-1] and x)
            clauses.append([-s[i - 1][j], s[i][j]])
            clauses.append([-s[i - 1][j - 1], -x, s[i][j]])
            clauses.append([s[i - 1][j], s[i - 1][j - 1], -s[i][j]])
            clauses.append([s[i - 1][j], x, -s[i][j]])
        # cannot exceed? not required for >= k
    # assert at least k
    clauses.append([s[n][k]])
    return next_var


def write_dimacs(path: Path, r: int, c2, c3, target: int, fix_origin: bool = True):
    verts, edges = strong_edges(r, c2, c3)
    n = len(verts)
    clauses = []
    for i, j in edges:
        clauses.append([-(i + 1), -(j + 1)])
    if fix_origin:
        clauses.append([1])
    next_var = n + 1
    next_var = sequential_counter(list(range(1, n + 1)), target, next_var, clauses)
    with path.open("w", encoding="utf-8") as fh:
        fh.write(f"p cnf {next_var - 1} {len(clauses)}\n")
        for cl in clauses:
            fh.write(" ".join(str(x) for x in cl) + " 0\n")
    return n, len(edges), len(clauses)


def decide_at_least(r: int, c2, c3, target: int, timeout_sec: int = 120):
    if not KISSAT.exists():
        raise RuntimeError("kissat binary is missing")
    with tempfile.TemporaryDirectory() as td:
        cnf = Path(td) / "mis.cnf"
        n, m, nc = write_dimacs(cnf, r, c2, c3, target)
        try:
            proc = subprocess.run(
                [str(KISSAT), "-q", f"--time={timeout_sec}", str(cnf)],
                capture_output=True,
                text=True,
                timeout=timeout_sec + 15,
            )
        except subprocess.TimeoutExpired:
            return {
                "status": "TIMEOUT",
                "target": target,
                "vertices": n,
                "edges": m,
                "clauses": nc,
            }
        out = (proc.stdout or "") + "\n" + (proc.stderr or "")
        status = "UNKNOWN"
        if proc.returncode == 10 or "s SATISFIABLE" in out:
            status = "SAT"
        elif proc.returncode == 20 or "s UNSATISFIABLE" in out:
            status = "UNSAT"
        model = []
        if status == "SAT":
            vals = {}
            for line in out.splitlines():
                if line.startswith("v "):
                    for tok in line.split()[1:]:
                        lit = int(tok)
                        if lit:
                            vals[abs(lit)] = lit > 0
            for i in range(n):
                if vals.get(i + 1, False):
                    model.append(i)
        return {
            "status": status,
            "target": target,
            "vertices": n,
            "edges": m,
            "clauses": nc,
            "model_size": len(model),
            "model": model,
            "returncode": proc.returncode,
        }
