"""Unrestricted degree-two CNF, Kissat driver and DRAT check."""

import argparse
import itertools
import json
from pathlib import Path
import subprocess
import time

from verify import verify


class Formula:
    def __init__(self):
        self.size = 0
        self.clauses = []
        self.phase = set()

    def bit(self, prefer):
        self.size += 1
        v = self.size if prefer else -self.size
        self.phase.add(v)
        return v

    def field(self, p, guess):
        if p == 2:
            v = self.bit(guess)
            return -v, v
        t = tuple(self.bit(i == guess) for i in range(p))
        self.clauses.append(t)
        self.clauses.extend((-u, -v) for u, v in itertools.combinations(t, 2))
        return t

    def add(self, x, y):
        def preferred(t):
            return next(i for i, lit in enumerate(t) if lit in self.phase)

        p = len(x)
        z = self.field(p, (preferred(x) + preferred(y)) % p)
        for i, u in enumerate(x):
            for j, v in enumerate(y):
                self.clauses.append((-u, -v, z[(i + j) % p]))
        return z

    def lex(self, pairs):
        # a <= b until a strict inequality releases all later comparisons.
        guard = ()
        for a, b in pairs:
            self.clauses.append((*guard, -a, b))
            eq = self.bit((a in self.phase) == (b in self.phase))
            self.clauses.append((*guard, a, b, eq))
            self.clauses.append((*guard, -a, -b, eq))
            guard = (-eq,)

    def write(self, path):
        with path.open("w") as f:
            f.write(f"p cnf {self.size} {len(self.clauses)}\n")
            for clause in self.clauses:
                f.write(" ".join(map(str, clause)) + " 0\n")


def encode(n, lex=True, warm=True):
    cnf = Formula()
    mons = [(i,) for i in range(n)] + list(itertools.combinations(range(n), 2))
    coeff = {}
    for p in (2, 3):

        def hint(m):
            # Phase only. Start near the two-parity norm, with one edge removed.
            if not warm:
                return 0
            if len(m) == 1:
                return 1
            i, j = m
            cross = i < n // 2 <= j
            return int(cross) if p == 2 else 2 * int(not cross and m != (0, 1))

        coeff[p] = {m: cnf.field(p, hint(m)) for m in mons}
    if lex:
        q = coeff[2]
        for i, j in itertools.combinations(range(n), 2):
            # Compare the word (-linear bits, upper triangle) to its transposition.
            def edge(u, v):
                return q[tuple(sorted((u, v)))][1]

            cnf.lex(
                [(-q[i,][1], -q[j,][1])]
                + [(edge(i, k), edge(j, k)) for k in range(n) if k not in (i, j)]
            )
        # Negating b makes its first nonzero coefficient 1.
        prefix = ()
        for t in coeff[3].values():
            cnf.clauses.append((*prefix, -t[2]))
            if len(prefix) == 8:
                break
            prefix += (-t[0],)

    def values(p):
        c = coeff[p]
        table = [None]
        for j in range(n):
            slope = [c[j,]]
            table.append(c[j,])
            for x in range(1, 1 << j):
                i = x.bit_length() - 1
                slope.append(cnf.add(slope[x ^ (1 << i)], c[i, j]))
                table.append(cnf.add(table[x], slope[x]))
        return table

    q, b = values(2), values(3)
    for x in range(1, 1 << n):
        cnf.clauses.append((q[x][1], -b[x][0]))
    return cnf, coeff, b


def run(args):
    n = args.n
    base = args.out
    base.mkdir(parents=True, exist_ok=True)
    formula, coeff, _ = encode(n, not args.no_lex, not args.cold)
    if solve(args, formula, coeff) == 0:
        raise SystemExit(2)


def solve(args, formula, coeff, flags=()):
    n = args.n
    base = args.out
    path = base / "problem.cnf"
    formula.write(path)
    print(
        f"N={n} terms/side={len(coeff[2])} vars={formula.size} "
        f"clauses={len(formula.clauses)}",
        flush=True,
    )
    proof = base / "proof.drat"
    log = base / "kissat.log"
    cmd = [
        "kissat",
        *flags,
        f"--time={args.seconds}",
        f"--seed={args.seed}",
        str(path),
        str(proof),
    ]
    start = time.monotonic()
    with log.open("w") as f:
        rc = subprocess.run(cmd, stdout=f).returncode
    print(f"Kissat exit={rc} seconds={time.monotonic()-start:.3f}", flush=True)
    if rc == 0:
        print("UNKNOWN")
    elif rc == 10:
        model = {
            int(v)
            for line in log.read_text().splitlines()
            if line.startswith("v ")
            for v in line.split()[1:]
        }
        data = {"n": n, "d": 2}
        for name, p in [("q", 2), ("b", 3)]:
            data[name] = []
            for m, t in coeff[p].items():
                (val,) = [i for i, v in enumerate(t) if v in model]
                if val:
                    data[name].append([val, list(m)])
        witness = base / "witness.json"
        witness.write_text(json.dumps(data, indent=2) + "\n")
        verify(json.loads(witness.read_text()), n, 2)
    elif rc == 20:
        trim(args.trim, path, proof, base / "trim.log")
    else:
        raise RuntimeError("solver failed")
    return rc


def trim(executable, path, proof, check):
    with check.open("w") as f:
        subprocess.run([executable, str(path), str(proof)], stdout=f, check=True)
    if "s VERIFIED" not in check.read_text().splitlines():
        raise RuntimeError("no VERIFIED result")
    print("UNSAT, drat-trim VERIFIED")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int, choices=range(1, 15))
    parser.add_argument("out", type=Path)
    parser.add_argument("--seconds", type=int, default=120)
    parser.add_argument("--seed", type=int, default=0)
    parser.add_argument("--trim", default="drat-trim")
    parser.add_argument("--no-lex", action="store_true")
    parser.add_argument("--cold", action="store_true")
    run(parser.parse_args())
