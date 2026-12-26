#!/usr/bin/env python3
"""Exact GF(2) tensor-rank SAT / XOR-SAT for compressed cores.

Primary solver: CryptoMiniSat via pycryptosat, with native XOR clauses.
Cross-check / fallback: CaDiCaL and Kissat on a Tseitin CNF encoding of the
same XOR constraints.

A SAT model is lifted back to ambient 16-bit factors by the caller; this
module only decides the compressed core.
"""
from __future__ import annotations

import argparse
import json
import time
from typing import Dict, List, Optional, Sequence, Tuple

from pysat.solvers import Solver as PysatSolver

try:
    from pycryptosat import Solver as CmsSolver
except ImportError:  # pragma: no cover
    CmsSolver = None


def parse_core_hex(hexstr: str, nbits: int) -> List[int]:
    bits = []
    for ch in hexstr:
        v = int(ch, 16)
        for t in range(4):
            bits.append((v >> t) & 1)
            if len(bits) == nbits:
                return bits
    if len(bits) < nbits:
        bits.extend([0] * (nbits - len(bits)))
    return bits[:nbits]


class VarPool:
    def __init__(self) -> None:
        self.n = 0

    def new(self) -> int:
        self.n += 1
        return self.n


def encode_rank_instance(
    core: Sequence[int],
    rU: int,
    rV: int,
    rW: int,
    rank: int,
    symmetry: bool = True,
    lock_u_library: Optional[Sequence[int]] = None,
) -> Tuple[VarPool, List[List[int]], List[Tuple[List[int], bool]], Dict]:
    """Return CNF clauses, XOR constraints, and a variable map.

    lock_u_library, if given, is a list of nonzero U-coordinate masks. Each
    replacement term's U vector is forced to equal one library entry.
    """
    vp = VarPool()
    cnf: List[List[int]] = []
    xors: List[Tuple[List[int], bool]] = []

    U = [[vp.new() for _ in range(rU)] for _ in range(rank)]
    V = [[vp.new() for _ in range(rV)] for _ in range(rank)]
    W = [[vp.new() for _ in range(rW)] for _ in range(rank)]

    def nonzero(bits: List[int]) -> None:
        cnf.append(bits[:])

    for s in range(rank):
        nonzero(U[s])
        nonzero(V[s])
        nonzero(W[s])

    if lock_u_library:
        lib = [m for m in lock_u_library if m]
        if not lib:
            raise ValueError("empty U library")
        for s in range(rank):
            sel = [vp.new() for _ in lib]
            cnf.append(sel[:])  # at least one
            for i in range(len(sel)):
                for j in range(i + 1, len(sel)):
                    cnf.append([-sel[i], -sel[j]])
            for p, mask in enumerate(lib):
                for a in range(rU):
                    bit = (mask >> a) & 1
                    # sel => (U[s][a] == bit)
                    if bit:
                        cnf.append([-sel[p], U[s][a]])
                    else:
                        cnf.append([-sel[p], -U[s][a]])

    # Cubic rank-1 products and XOR equations for every core entry.
    P = [[[0 for _ in range(rW)] for _ in range(rV)] for _ in range(rank)]
    for s in range(rank):
        for a in range(rU):
            for b in range(rV):
                and_uv = vp.new()
                # and_uv <=> U[s][a] & V[s][b]
                cnf.append([-and_uv, U[s][a]])
                cnf.append([-and_uv, V[s][b]])
                cnf.append([and_uv, -U[s][a], -V[s][b]])
                for c in range(rW):
                    p = vp.new()
                    P[s][a][b]  # keep structure
                    # p <=> and_uv & W[s][c]
                    cnf.append([-p, and_uv])
                    cnf.append([-p, W[s][c]])
                    cnf.append([p, -and_uv, -W[s][c]])
                    # stash p in a side table
                    P[s][a][b] = P[s][a][b]  # no-op to keep linter quiet
                    if c == 0:
                        pass
                    # store p by extending P to 4D via dict
        # rebuild properly below

    # The loop above allocated unused and_uv per (s,a,b) but P storage is messy.
    # Re-encode products cleanly.
    # Reset by rebuilding from scratch for correctness.
    return _encode_clean(core, rU, rV, rW, rank, symmetry, lock_u_library)


def _encode_clean(
    core: Sequence[int],
    rU: int,
    rV: int,
    rW: int,
    rank: int,
    symmetry: bool,
    lock_u_library: Optional[Sequence[int]],
) -> Tuple[VarPool, List[List[int]], List[Tuple[List[int], bool]], Dict]:
    vp = VarPool()
    cnf: List[List[int]] = []
    xors: List[Tuple[List[int], bool]] = []
    U = [[vp.new() for _ in range(rU)] for _ in range(rank)]
    V = [[vp.new() for _ in range(rV)] for _ in range(rank)]
    W = [[vp.new() for _ in range(rW)] for _ in range(rank)]

    for s in range(rank):
        cnf.append(U[s][:])
        cnf.append(V[s][:])
        cnf.append(W[s][:])

    if lock_u_library:
        lib = [int(m) for m in lock_u_library if int(m)]
        for s in range(rank):
            sel = [vp.new() for _ in lib]
            cnf.append(sel[:])
            for i in range(len(sel)):
                for j in range(i + 1, len(sel)):
                    cnf.append([-sel[i], -sel[j]])
            for p, mask in enumerate(lib):
                for a in range(rU):
                    if (mask >> a) & 1:
                        cnf.append([-sel[p], U[s][a]])
                    else:
                        cnf.append([-sel[p], -U[s][a]])

    prod = {}
    for s in range(rank):
        for a in range(rU):
            for b in range(rV):
                and_uv = vp.new()
                cnf.append([-and_uv, U[s][a]])
                cnf.append([-and_uv, V[s][b]])
                cnf.append([and_uv, -U[s][a], -V[s][b]])
                for c in range(rW):
                    p = vp.new()
                    cnf.append([-p, and_uv])
                    cnf.append([-p, W[s][c]])
                    cnf.append([p, -and_uv, -W[s][c]])
                    prod[(s, a, b, c)] = p

    nbits = rU * rV * rW
    if len(core) != nbits:
        raise ValueError(f"core length {len(core)} != {nbits}")
    for a in range(rU):
        for b in range(rV):
            for c in range(rW):
                idx = (a * rV + b) * rW + c
                lits = [prod[(s, a, b, c)] for s in range(rank)]
                xors.append((lits, bool(core[idx])))

    if symmetry and rank >= 2 and lock_u_library is None:
        # Strict lexicographic order on the concatenated (U|V|W) bitstrings.
        # Over GF(2) a nonzero rank-1 tensor has a unique factor triple, and
        # duplicate triples cancel, so strict order is sound.
        codes = []
        for s in range(rank):
            codes.append(U[s] + V[s] + W[s])
        for s in range(rank - 1):
            _lex_less(cnf, vp, codes[s], codes[s + 1])

    meta = {"U": U, "V": V, "W": W, "rank": rank, "rU": rU, "rV": rV, "rW": rW}
    return vp, cnf, xors, meta


def _lex_less(cnf: List[List[int]], vp: VarPool, left: List[int], right: List[int]) -> None:
    """Enforce left < right lexicographically, most significant bit first (index 0)."""
    n = len(left)
    # eq_prefix[i] means bits 0..i-1 equal. eq_prefix[0] is true.
    eq = None  # None means constant true
    for i in range(n):
        # if prefix equal so far, left[i] <= right[i], and not (left==right) at the end
        # left < right: exists i with prefix equal, left[i]=0, right[i]=1
        # Encode: prefix_eq => ~(left & ~right) i.e. left <= right at this bit when prefix eq
        # and forbid all equal.
        li, ri = left[i], right[i]
        if eq is None:
            # left[i] <= right[i]: ~left | right
            cnf.append([-li, ri])
            # eq_next <=> (left[i] == right[i])
            eq_next = vp.new()
            # eq_next => (li == ri)
            cnf.append([-eq_next, -li, ri])
            cnf.append([-eq_next, li, -ri])
            # (li == ri) => eq_next
            cnf.append([eq_next, li, ri])
            cnf.append([eq_next, -li, -ri])
            eq = eq_next
        else:
            # eq => (~li | ri)
            cnf.append([-eq, -li, ri])
            eq_next = vp.new()
            # eq_next <=> eq & (li == ri)
            cnf.append([-eq_next, eq])
            cnf.append([-eq_next, -li, ri])
            cnf.append([-eq_next, li, -ri])
            cnf.append([eq_next, -eq, li, ri])
            cnf.append([eq_next, -eq, -li, -ri])
            eq = eq_next
    # not all equal
    if eq is not None:
        cnf.append([-eq])


def xor_to_cnf(cnf: List[List[int]], xors: List[Tuple[List[int], bool]], vp: VarPool) -> None:
    """Tseitin expansion of XOR constraints into CNF."""
    for lits, rhs in xors:
        if not lits:
            if rhs:
                cnf.append([])  # unsat
            continue
        if len(lits) == 1:
            cnf.append([lits[0] if rhs else -lits[0]])
            continue
        # sequential XOR
        prev = lits[0]
        for lit in lits[1:]:
            x = vp.new()
            # x <=> prev XOR lit
            cnf.append([-x, -prev, -lit])
            cnf.append([-x, prev, lit])
            cnf.append([x, -prev, lit])
            cnf.append([x, prev, -lit])
            prev = x
        cnf.append([prev if rhs else -prev])


def decode_model(model_true: Sequence[int], meta: Dict) -> List[Tuple[int, int, int]]:
    terms = []
    for s in range(meta["rank"]):
        u = v = w = 0
        for a, var in enumerate(meta["U"][s]):
            if var in model_true:
                u |= 1 << a
        for b, var in enumerate(meta["V"][s]):
            if var in model_true:
                v |= 1 << b
        for c, var in enumerate(meta["W"][s]):
            if var in model_true:
                w |= 1 << c
        terms.append((u, v, w))
    return terms


def solve_cms(
    cnf: List[List[int]],
    xors: List[Tuple[List[int], bool]],
    time_limit: float,
) -> Tuple[str, Optional[List[int]], float]:
    if CmsSolver is None:
        return "NOSOLVER", None, 0.0
    t0 = time.time()
    solver = CmsSolver(threads=1)
    for cl in cnf:
        solver.add_clause(cl)
    for lits, rhs in xors:
        solver.add_xor_clause(lits, rhs)
    sat, sol = solver.solve(time_limit=time_limit)
    elapsed = time.time() - t0
    if sat is None:
        return "TIMEOUT", None, elapsed
    if not sat:
        return "UNSAT", None, elapsed
    true_vars = [i for i in range(1, len(sol)) if sol[i]]
    return "SAT", true_vars, elapsed


def solve_pysat(
    cnf: List[List[int]],
    name: str,
    time_limit: float,
) -> Tuple[str, Optional[List[int]], float]:
    t0 = time.time()
    solver = PysatSolver(name=name, bootstrap_with=cnf)
    # conf budget as a coarse timeout proxy, plus wall clock via interrupt if needed
    # Use solve_limited with a conflict budget scaled from the time limit.
    budget = max(1000, int(time_limit * 20000))
    solver.conf_budget(budget)
    ans = solver.solve_limited()
    elapsed = time.time() - t0
    model = solver.get_model() if ans else None
    solver.delete()
    if ans is None:
        return "TIMEOUT", None, elapsed
    if ans is False:
        return "UNSAT", None, elapsed
    true_vars = [lit for lit in model if lit > 0]
    return "SAT", true_vars, elapsed


def decide_core(
    core_bits: Sequence[int],
    rU: int,
    rV: int,
    rW: int,
    rank: int,
    time_limit: float = 8.0,
    solver: str = "cms",
    lock_u_library: Optional[Sequence[int]] = None,
    symmetry: bool = True,
) -> dict:
    vp, cnf, xors, meta = _encode_clean(
        core_bits, rU, rV, rW, rank, symmetry=symmetry, lock_u_library=lock_u_library
    )
    if solver == "cms":
        status, true_vars, elapsed = solve_cms(cnf, xors, time_limit)
    else:
        cnf2 = [cl[:] for cl in cnf]
        vp2 = VarPool()
        vp2.n = vp.n
        xor_to_cnf(cnf2, xors, vp2)
        status, true_vars, elapsed = solve_pysat(cnf2, solver, time_limit)
    terms = decode_model(true_vars, meta) if status == "SAT" and true_vars is not None else None
    if terms is not None and not core_matches(core_bits, rU, rV, rW, terms):
        status = "SAT_BAD_MODEL"
        terms = None
    return {
        "status": status,
        "seconds": elapsed,
        "solver": solver,
        "rank_target": rank,
        "rU": rU,
        "rV": rV,
        "rW": rW,
        "terms": terms,
        "nvars": vp.n,
        "ncnf": len(cnf),
        "nxor": len(xors),
        "mode_fixed": lock_u_library is not None,
    }


def core_matches(core: Sequence[int], rU: int, rV: int, rW: int, terms: Sequence[Tuple[int, int, int]]) -> bool:
    got = [0] * (rU * rV * rW)
    for u, v, w in terms:
        if not u or not v or not w:
            return False
        for a in range(rU):
            if ((u >> a) & 1) == 0:
                continue
            for b in range(rV):
                if ((v >> b) & 1) == 0:
                    continue
                for c in range(rW):
                    if (w >> c) & 1:
                        got[(a * rV + b) * rW + c] ^= 1
    return list(got) == list(core)


def selftest() -> None:
    # Rank-1 core of size 2x2x2.
    rU = rV = rW = 2
    terms = [(0b01, 0b11, 0b10)]
    core = [0] * 8
    for u, v, w in terms:
        for a in range(2):
            for b in range(2):
                for c in range(2):
                    if ((u >> a) & 1) and ((v >> b) & 1) and ((w >> c) & 1):
                        core[(a * 2 + b) * 2 + c] ^= 1
    r1 = decide_core(core, 2, 2, 2, 1, time_limit=2.0, solver="cms", symmetry=False)
    assert r1["status"] == "SAT", r1
    r0 = decide_core(core, 2, 2, 2, 1, time_limit=2.0, solver="cms")
    assert r0["status"] == "SAT", r0
    # The 2x2x2 matrix multiplication tensor has rank 7 over GF(2)? Use a known
    # rank-2 tensor and ask for rank 1, which must be UNSAT.
    t2 = [(0b01, 0b01, 0b01), (0b10, 0b10, 0b10)]
    core2 = [0] * 8
    for u, v, w in t2:
        for a in range(2):
            for b in range(2):
                for c in range(2):
                    if ((u >> a) & 1) and ((v >> b) & 1) and ((w >> c) & 1):
                        core2[(a * 2 + b) * 2 + c] ^= 1
    uns = decide_core(core2, 2, 2, 2, 1, time_limit=2.0, solver="cms")
    assert uns["status"] == "UNSAT", uns
    sat2 = decide_core(core2, 2, 2, 2, 2, time_limit=2.0, solver="cms")
    assert sat2["status"] == "SAT", sat2
    # Kissat cross-check on the UNSAT instance.
    uns_k = decide_core(core2, 2, 2, 2, 1, time_limit=2.0, solver="kissat404")
    assert uns_k["status"] == "UNSAT", uns_k
    print("sat_rank selftest ok")


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--selftest", action="store_true")
    ap.add_argument("--core-jsonl")
    ap.add_argument("--limit", type=int, default=20)
    ap.add_argument("--time", type=float, default=5.0)
    args = ap.parse_args()
    if args.selftest:
        selftest()
        return 0
    if not args.core_jsonl:
        ap.error("need --selftest or --core-jsonl")
    n = 0
    with open(args.core_jsonl, "r", encoding="utf-8") as f:
        for line in f:
            if n >= args.limit:
                break
            obj = json.loads(line)
            bits = parse_core_hex(obj["core"], obj["rU"] * obj["rV"] * obj["rW"])
            res = decide_core(bits, obj["rU"], obj["rV"], obj["rW"], obj["target"], time_limit=args.time)
            print(json.dumps({k: res[k] for k in ("status", "seconds", "rank_target", "rU", "rV", "rW")}))
            n += 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
