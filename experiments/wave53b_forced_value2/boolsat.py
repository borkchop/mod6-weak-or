#!/usr/bin/env python3
"""Complete Boolean-separator decision from an affine F_3 separator space.

Reads the stdout of `sep space` or rebuilds the space by calling `sep`.
A Boolean separator exists iff some point of the affine space takes no
value 2 on the Boolean cube.
"""
from __future__ import annotations

import subprocess
import sys
from pathlib import Path

from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Cadical195


def parse_space(text: str):
    lines = [ln for ln in text.splitlines() if ln.strip()]
    if not lines or not lines[0].startswith("SPACE LINEAR 1"):
        return None
    header = lines[0].split()
    dim = int(header[header.index("DIM") + 1])
    base = [int(v) for v in lines[1].split()[1:]]
    kern = []
    for ln in lines[2:]:
        if ln.startswith("KERN"):
            kern.append([int(v) for v in ln.split()[1:]])
    if len(kern) != dim:
        raise RuntimeError("kernel dimension mismatch")
    return dim, base, kern


def decide_from_space(dim, base, kern, time_note=None):
    """Return (exists, assignment or None). Complete."""
    L = len(base)
    # Forced value 2 is an immediate obstruction.
    for x in range(L):
        if base[x] == 2 and all(kern[f][x] == 0 for f in range(dim)):
            return False, None
    if dim == 0:
        return (all(v != 2 for v in base), [])

    pool = IDPool()
    # one-hot ternary free variables: bit t of variable f
    def var(f, t):
        return pool.id(("f", f, t))

    solver = Cadical195()
    for f in range(dim):
        lits = [var(f, t) for t in range(3)]
        solver.add_clause(lits)
        for a in range(3):
            for b in range(a + 1, 3):
                solver.add_clause([-var(f, a), -var(f, b)])

    # For each cube point, forbid total value 2.
    # State machine: after processing a prefix of free variables, the partial
    # sum is encoded by one-hot state bits.
    for x in range(L):
        # skip points whose value is independent of every free variable
        active = [f for f in range(dim) if kern[f][x]]
        if not active:
            if base[x] == 2:
                solver.delete()
                return False, None
            continue
        # state s_i,t means partial sum after i active variables equals t
        def st(i, t, x=x):
            return pool.id(("s", x, i, t))

        solver.add_clause([st(0, base[x])])
        solver.add_clause([-st(0, (base[x] + 1) % 3)])
        solver.add_clause([-st(0, (base[x] + 2) % 3)])
        for i, f in enumerate(active):
            k = kern[f][x]
            for t in range(3):
                # state i,t and f=u imply state i+1, t+k*u
                for u in range(3):
                    solver.add_clause([-st(i, t), -var(f, u), st(i + 1, (t + k * u) % 3)])
            # exactly one state at i+1, optional but helps
            solver.add_clause([st(i + 1, 0), st(i + 1, 1), st(i + 1, 2)])
        solver.add_clause([-st(len(active), 2)])

    sat = solver.solve()
    if not sat:
        solver.delete()
        return False, None
    model = set(solver.get_model())
    assign = []
    for f in range(dim):
        chosen = [t for t in range(3) if var(f, t) in model]
        if len(chosen) != 1:
            solver.delete()
            raise RuntimeError("non one-hot model")
        assign.append(chosen[0])
    solver.delete()
    # verify
    vals = base[:]
    for f, a in enumerate(assign):
        if a:
            vals = [(vals[x] + a * kern[f][x]) % 3 for x in range(L)]
    if any(v == 2 for v in vals) or vals[0] != 1:
        raise RuntimeError("SAT model failed verification")
    return True, assign


def run_sep_space(sep: Path, N: int, K: int, anf: str) -> str:
    return subprocess.check_output([str(sep), "space", str(N), str(K), anf], text=True)


def main():
    if len(sys.argv) != 5:
        print("usage: boolsat.py SEP N K ANF", file=sys.stderr)
        sys.exit(2)
    sep = Path(sys.argv[1])
    N, K, anf = int(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
    text = run_sep_space(sep, N, K, anf)
    parsed = parse_space(text)
    if parsed is None:
        print("BOOLEAN 0 LINEAR 0")
        return
    dim, base, kern = parsed
    ok, assign = decide_from_space(dim, base, kern)
    print(f"BOOLEAN {1 if ok else 0} LINEAR 1 DIM {dim}")
    if ok:
        print("ASSIGN", " ".join(map(str, assign)))


if __name__ == "__main__":
    main()
