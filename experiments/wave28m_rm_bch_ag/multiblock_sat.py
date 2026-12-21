#!/usr/bin/env python3
"""SAT search for multi-block mod-6 weak-OR pairs.

Each block-weight cell must have q = 1 or F != 0. Cadical decides the
Boolean/ternary coefficient problem exactly for a fixed block shape.
"""
from __future__ import annotations

import argparse
import itertools
import subprocess
import sys
from math import comb
from pathlib import Path


def types_upto(d: int, blocks: int):
    out = []
    for exps in itertools.product(range(d + 1), repeat=blocks):
        s = sum(exps)
        if 1 <= s <= d:
            out.append(exps)
    return out


def mono(weights, exps, p):
    v = 1
    for w, e in zip(weights, exps):
        v *= comb(w, e)
        v %= p
        if v == 0:
            return 0
    return v


class Sat:
    def __init__(self):
        self.n = 0
        self.clauses = []

    def var(self):
        self.n += 1
        return self.n

    def add(self, *lits):
        self.clauses.append(tuple(lits))

    def at_most_one(self, vs):
        for a, b in itertools.combinations(vs, 2):
            self.add(-a, -b)

    def exactly_one(self, vs):
        self.add(*vs)
        self.at_most_one(vs)

    def xor_true(self, lits, out):
        """out <=> XOR(lits). Tseitin."""
        if not lits:
            self.add(-out)
            return
        if len(lits) == 1:
            self.add(-out, lits[0])
            self.add(out, -lits[0])
            return
        # sequential
        prev = lits[0]
        for i, lit in enumerate(lits[1:], start=1):
            nxt = self.var() if i < len(lits) - 1 else out
            # nxt = prev XOR lit
            self.add(-nxt, -prev, -lit)
            self.add(-nxt, prev, lit)
            self.add(nxt, -prev, lit)
            self.add(nxt, prev, -lit)
            prev = nxt

    def write(self, path: Path):
        with path.open("w") as f:
            f.write(f"p cnf {self.n} {len(self.clauses)}\n")
            for cl in self.clauses:
                f.write(" ".join(str(x) for x in cl) + " 0\n")


def encode(d, sizes, cnf_path: Path):
    blocks = len(sizes)
    tys = types_upto(d, blocks)
    sat = Sat()
    qv = [sat.var() for _ in tys]
    # one-hot F coefficients: 0,1,2
    fv = [[sat.var() for _ in range(3)] for _ in tys]
    for t in range(len(tys)):
        sat.exactly_one(fv[t])

    ranges = [range(s + 1) for s in sizes]
    for weights in itertools.product(*ranges):
        if all(w == 0 for w in weights):
            continue
        q_lits = [qv[i] for i, ex in enumerate(tys) if mono(weights, ex, 2)]
        q_true = sat.var()
        sat.xor_true(q_lits, q_true)

        # F value != 0. Compute via DP over coefficients contributing to this cell.
        # Use a compact encoding: enumerate? too big. Sequential mod-3 sum.
        contrib = []
        for i, ex in enumerate(tys):
            m = mono(weights, ex, 3)
            if m:
                contrib.append((i, m))
        # state variables: after k terms, residue r in {0,1,2}
        # start residue 0
        prev = [None, None, None]
        # residue 0 true, others false: use constants via unit clauses on fresh vars
        s0, s1, s2 = sat.var(), sat.var(), sat.var()
        sat.add(s0)
        sat.add(-s1)
        sat.add(-s2)
        prev = [s0, s1, s2]
        for idx, (ti, m) in enumerate(contrib):
            n0, n1, n2 = sat.var(), sat.var(), sat.var()
            sat.exactly_one([n0, n1, n2])
            # n_r <=> exists c in {0,1,2} with prev_{r - m*c} and fv[ti][c]
            for r in range(3):
                nv = (n0, n1, n2)[r]
                support = []
                for c in range(3):
                    pr = (r - m * c) % 3
                    # aux = prev[pr] AND fv[ti][c]
                    aux = sat.var()
                    sat.add(-aux, prev[pr])
                    sat.add(-aux, fv[ti][c])
                    sat.add(aux, -prev[pr], -fv[ti][c])
                    support.append(aux)
                # nv <=> OR support
                for aux in support:
                    sat.add(-aux, nv)
                sat.add(-nv, *support)
            prev = [n0, n1, n2]
        f_nonzero = sat.var()
        # f_nonzero <=> not prev0
        sat.add(-f_nonzero, -prev[0])
        sat.add(f_nonzero, prev[0])
        # q_true OR f_nonzero
        sat.add(q_true, f_nonzero)

    sat.write(cnf_path)
    return tys


def parse_model(model_text, tys, d):
    vals = {}
    for tok in model_text.split():
        if tok in ("v", "s", "SATISFIABLE", "UNSATISFIABLE", "c"):
            continue
        try:
            lit = int(tok)
        except ValueError:
            continue
        vals[abs(lit)] = lit > 0
    # reconstruct by re-encoding variable order: q then f one-hot then aux.
    # Safer to re-run evaluation from a stored map. We instead re-solve extraction
    # by walking the same allocation order as encode().
    return vals


def extract(d, sizes, vals):
    blocks = len(sizes)
    tys = types_upto(d, blocks)
    # encode() allocates q vars 1..nt, then f one-hot
    nt = len(tys)
    q = []
    f = []
    for i in range(nt):
        q.append(1 if vals.get(i + 1, False) else 0)
    base = nt
    for i in range(nt):
        trip = [vals.get(base + 3 * i + c + 1, False) for c in range(3)]
        if trip[1]:
            f.append(1)
        elif trip[2]:
            f.append(2)
        else:
            f.append(0)
    return tys, q, f


def verify(d, sizes, tys, q, f):
    ranges = [range(s + 1) for s in sizes]
    bad = []
    for weights in itertools.product(*ranges):
        if all(w == 0 for w in weights):
            continue
        qv = 0
        fv = 0
        for i, ex in enumerate(tys):
            if q[i] and mono(weights, ex, 2):
                qv ^= 1
            fv = (fv + f[i] * mono(weights, ex, 3)) % 3
        if qv == 0 and fv == 0:
            bad.append(weights)
    return bad


def solve_shape(d, sizes, work: Path, timeout_s: int):
    cnf = work / "inst.cnf"
    out = work / "inst.out"
    tys = encode(d, sizes, cnf)
    try:
        proc = subprocess.run(
            ["cadical", "-q", str(cnf)],
            capture_output=True,
            text=True,
            timeout=timeout_s,
        )
    except subprocess.TimeoutExpired:
        return "TIMEOUT", None
    text = proc.stdout + "\n" + proc.stderr
    if proc.returncode == 20 or text.strip().endswith("UNSATISFIABLE") or "\ns UNSATISFIABLE" in text or text.startswith("s UNSATISFIABLE"):
        return "UNSAT", None
    if proc.returncode != 10 and "s SATISFIABLE" not in text:
        return "UNKNOWN", text[-400:]
    vals = {}
    for line in text.splitlines():
        if line.startswith("v "):
            for tok in line.split()[1:]:
                lit = int(tok)
                if lit:
                    vals[abs(lit)] = lit > 0
    tys, q, f = extract(d, sizes, vals)
    bad = verify(d, sizes, tys, q, f)
    if bad:
        return "BADMODEL", bad[:5]
    return "SAT", (tys, q, f)


def shapes(N, blocks):
    def rec(remain, left, start, cur):
        if left == 1:
            if remain >= start:
                yield tuple(cur + [remain])
            return
        for v in range(start, remain - left + 2):
            yield from rec(remain - v, left - 1, v, cur + [v])
    yield from rec(N, blocks, 1, [])


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--d", type=int, required=True)
    ap.add_argument("--N", type=int, required=True)
    ap.add_argument("--blocks", type=int, default=3)
    ap.add_argument("--timeout", type=int, default=20)
    ap.add_argument("--max-shapes", type=int, default=1000)
    args = ap.parse_args()
    work = Path(f"/tmp/wave28m_sat_{args.d}_{args.N}_{args.blocks}")
    work.mkdir(exist_ok=True)
    print(f"SAT d={args.d} N={args.N} blocks={args.blocks} types={len(types_upto(args.d, args.blocks))}")
    checked = 0
    for sh in shapes(args.N, args.blocks):
        checked += 1
        if checked > args.max_shapes:
            break
        status, payload = solve_shape(args.d, sh, work, args.timeout)
        print(f"{status} sizes={sh}", flush=True)
        if status == "SAT":
            tys, q, f = payload
            print("WITNESS")
            print("Q", [(tys[i], q[i]) for i in range(len(tys)) if q[i]])
            print("F", [(tys[i], f[i]) for i in range(len(tys)) if f[i]])
            # independent re-verify
            bad = verify(args.d, sh, tys, q, f)
            print("bad", len(bad))
            return 0
        if status == "TIMEOUT":
            print("stopping on timeout")
            return 2
    print(f"NO_WITNESS checked={checked}")
    return 1


if __name__ == "__main__":
    sys.exit(main())
