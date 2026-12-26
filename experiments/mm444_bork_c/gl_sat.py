#!/usr/bin/env python3
"""Orbit-reduced GF(2) Brent SAT encoder for GL(4,2) conjugation families."""
from __future__ import annotations

import argparse
import json
import os
import subprocess
import sys
import time
from typing import Dict, List, Optional, Sequence, Tuple

from pycryptosat import Solver

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from gl_conj import Action, coordinates, family_action
from sat_brent import CNF

KISSAT = "/tmp/kissat/build/kissat"


class StreamCNF:
    """DIMACS writer that does not retain every clause in memory."""

    def __init__(self, path: str):
        self.path = path
        self.nv = 0
        self.clauses: List[List[int]] = []
        self.xors: List[Tuple[List[int], bool]] = []

    def var(self) -> int:
        self.nv += 1
        return self.nv

    def add(self, clause: Sequence[int]) -> None:
        self.clauses.append(list(clause))

    def add_xor(self, vs: Sequence[int], rhs: bool) -> None:
        seen: Dict[int, int] = {}
        for v in vs:
            if v:
                seen[v] = seen.get(v, 0) ^ 1
        xs = [v for v, p in seen.items() if p]
        if not xs:
            if rhs:
                self.add([])
            return
        self.xors.append((xs, bool(rhs)))

    def and3(self, a: int, b: int, c: int) -> int:
        t = self.var()
        self.add([-t, a])
        self.add([-t, b])
        self.add([-t, c])
        self.add([t, -a, -b, -c])
        return t

    def materialize(self) -> CNF:
        cnf = CNF()
        cnf.nv = self.nv
        cnf.clauses = self.clauses
        cnf.xors = self.xors
        return cnf

    def write_dimacs(self, path: Optional[str] = None) -> Tuple[int, int]:
        path = path or self.path
        extra: List[List[int]] = []
        nv = self.nv

        def new() -> int:
            nonlocal nv
            nv += 1
            return nv

        for vs, rhs in self.xors:
            if len(vs) == 1:
                extra.append([vs[0] if rhs else -vs[0]])
                continue
            acc = vs[0]
            for v in vs[1:]:
                z = new()
                extra.append([-z, acc, v])
                extra.append([-z, -acc, -v])
                extra.append([z, -acc, v])
                extra.append([z, acc, -v])
                acc = z
            extra.append([acc if rhs else -acc])
        clauses = self.clauses + extra
        with open(path, "w", encoding="utf-8") as f:
            f.write(f"p cnf {nv} {len(clauses)}\n")
            for cl in clauses:
                f.write(" ".join(str(x) for x in cl) + " 0\n")
        return nv, len(clauses)


def _xor_eq(cnf: StreamCNF, lit: int, combo: Sequence[int]) -> None:
    cnf.add_xor([lit, *combo], False)


def _linear_bits(cnf: StreamCNF, coords: Sequence[int], basis: Sequence[int]) -> List[int]:
    bits = []
    for bit in range(16):
        combo = [coords[i] for i, mask in enumerate(basis) if (mask >> bit) & 1]
        v = cnf.var()
        _xor_eq(cnf, v, combo)
        bits.append(v)
    return bits


def _image_bits(cnf: StreamCNF, src: Sequence[int], table: Sequence[int]) -> List[int]:
    """Output bits of a linear map given by table[mask]."""
    # Recover the linear action on basis vectors from the table.
    cols = [table[1 << j] for j in range(16)]
    out = []
    for bit in range(16):
        combo = [src[j] for j in range(16) if (cols[j] >> bit) & 1]
        v = cnf.var()
        _xor_eq(cnf, v, combo)
        out.append(v)
    return out


def encode_equivariant(
    action: Action,
    n_fixed: int,
    n_orbits: int,
    force: Optional[dict] = None,
) -> Tuple[StreamCNF, dict]:
    cnf = StreamCNF("")
    ufix, wfix = action.fixed_factor_masks()
    ubasis = action.basis(ufix)
    wbasis = action.basis(wfix)
    if len(ubasis) != (len(ufix).bit_length() - 1) or len(wbasis) != (len(wfix).bit_length() - 1):
        raise RuntimeError("centralizer basis size mismatch")

    terms_u: List[List[int]] = []
    terms_v: List[List[int]] = []
    terms_w: List[List[int]] = []
    fixed_coords = []
    orbit_bits = []

    for s in range(n_fixed):
        uc = [cnf.var() for _ in ubasis]
        vc = [cnf.var() for _ in ubasis]
        wc = [cnf.var() for _ in wbasis]
        U = _linear_bits(cnf, uc, ubasis)
        V = _linear_bits(cnf, vc, ubasis)
        W = _linear_bits(cnf, wc, wbasis)
        terms_u.append(U)
        terms_v.append(V)
        terms_w.append(W)
        fixed_coords.append((uc, vc, wc))
        if force is not None:
            fu, fv, fw = force["fixed"][s]
            for bit, var in zip(coordinates(fu, ubasis), uc):
                cnf.add([var if bit else -var])
            for bit, var in zip(coordinates(fv, ubasis), vc):
                cnf.add([var if bit else -var])
            for bit, var in zip(coordinates(fw, wbasis), wc):
                cnf.add([var if bit else -var])

    for s in range(n_orbits):
        U = [cnf.var() for _ in range(16)]
        V = [cnf.var() for _ in range(16)]
        W = [cnf.var() for _ in range(16)]
        orbit_bits.append((U, V, W))
        # Representative itself, then the remaining images.
        # A forced control expands only the distinct orbit images. Expanding a
        # short orbit by the whole group would repeat terms and cancel them over GF(2).
        terms_u.append(U)
        terms_v.append(V)
        terms_w.append(W)
        image_indices = list(range(1, action.order))
        if force is not None:
            rep = tuple(force["orbit_reps"][s])
            image_indices = []
            seen = {rep}
            for gi in range(1, action.order):
                img = action.apply(rep, gi)
                if img not in seen:
                    seen.add(img)
                    image_indices.append(gi)
        for gi in image_indices:
            terms_u.append(_image_bits(cnf, U, action.u_maps[gi]))
            terms_v.append(_image_bits(cnf, V, action.u_maps[gi]))
            terms_w.append(_image_bits(cnf, W, action.w_maps[gi]))
        if force is not None:
            fu, fv, fw = force["orbit_reps"][s]
            for bit in range(16):
                cnf.add([U[bit] if (fu >> bit) & 1 else -U[bit]])
                cnf.add([V[bit] if (fv >> bit) & 1 else -V[bit]])
                cnf.add([W[bit] if (fw >> bit) & 1 else -W[bit]])

    rank = len(terms_u)
    # Brent equations. Duplicate expanded terms cancel inside the XOR.
    for ij in range(16):
        for kl in range(16):
            for ab in range(16):
                lits = []
                for s in range(rank):
                    lits.append(cnf.and3(terms_u[s][ij], terms_v[s][kl], terms_w[s][ab]))
                i, j = divmod(ij, 4)
                k, l = divmod(kl, 4)
                a, b = divmod(ab, 4)
                target = j == k and i == a and l == b
                cnf.add_xor(lits, target)

    meta = {
        "rank_expanded": rank,
        "n_fixed": n_fixed,
        "n_orbits": n_orbits,
        "group_order": action.order,
        "u_centralizer_dim": len(ubasis),
        "w_centralizer_dim": len(wbasis),
        "vars": cnf.nv,
        "clauses": len(cnf.clauses),
        "xors": len(cnf.xors),
        "terms_u": terms_u,
        "terms_v": terms_v,
        "terms_w": terms_w,
    }
    return cnf, meta


def decode_terms(sol: Sequence[bool], meta: dict) -> List[Tuple[int, int, int]]:
    terms = []
    for U, V, W in zip(meta["terms_u"], meta["terms_v"], meta["terms_w"]):
        u = v = w = 0
        for i, var in enumerate(U):
            if var < len(sol) and sol[var]:
                u |= 1 << i
        for i, var in enumerate(V):
            if var < len(sol) and sol[var]:
                v |= 1 << i
        for i, var in enumerate(W):
            if var < len(sol) and sol[var]:
                w |= 1 << i
        terms.append((u, v, w))
    return terms


def solve_cms(cnf: StreamCNF, timeout: float) -> Tuple[str, Optional[List[bool]], float]:
    solver = Solver(threads=1)
    for cl in cnf.clauses:
        if not cl:
            return "UNSAT", None, 0.0
        solver.add_clause(cl)
    for vs, rhs in cnf.xors:
        solver.add_xor_clause(vs, rhs)
    t0 = time.time()
    sat, sol = solver.solve(time_limit=timeout)
    elapsed = time.time() - t0
    if sat is None:
        return "TIMEOUT", None, elapsed
    if not sat:
        return "UNSAT", None, elapsed
    return "SAT", sol, elapsed


def _parse_model(text: str) -> Optional[List[bool]]:
    vals: Dict[int, bool] = {}
    for line in text.splitlines():
        if not line.startswith("v "):
            continue
        for tok in line.split()[1:]:
            if tok == "0":
                continue
            lit = int(tok)
            vals[abs(lit)] = lit > 0
    if not vals:
        return None
    n = max(vals)
    sol = [False] * (n + 1)
    for v, b in vals.items():
        sol[v] = b
    return sol


def solve_external(cnf_path: str, solver: str, timeout: int) -> Tuple[str, Optional[List[bool]], float, str]:
    if solver == "cadical":
        cmd = ["cadical", "-t", str(timeout), cnf_path]
    elif solver == "kissat":
        cmd = [KISSAT, f"--time={timeout}", cnf_path]
    elif solver == "cryptominisat":
        cmd = ["cryptominisat", f"--maxtime={timeout}", cnf_path]
    else:
        raise ValueError(solver)
    t0 = time.time()
    proc = subprocess.run(cmd, capture_output=True, text=True)
    elapsed = time.time() - t0
    out = proc.stdout + "\n" + proc.stderr
    if "UNSATISFIABLE" in out:
        status = "UNSAT"
    elif "SATISFIABLE" in out:
        status = "SAT"
    else:
        status = "TIMEOUT"
    model = _parse_model(out) if status == "SAT" else None
    return status, model, elapsed, out


def run_instance(
    family: str,
    n_fixed: int,
    n_orbits: int,
    timeout: float,
    force: Optional[dict],
    work: str,
    solvers: Sequence[str],
) -> dict:
    action = family_action(family)
    t0 = time.time()
    cnf, meta = encode_equivariant(action, n_fixed, n_orbits, force=force)
    encode_s = time.time() - t0
    os.makedirs(work, exist_ok=True)
    tag = f"{family}_f{n_fixed}_o{n_orbits}_{'forced' if force else 'free'}"
    dimacs = os.path.join(work, tag + ".cnf")
    nv, ncl = cnf.write_dimacs(dimacs)
    result = {
        "family": family,
        "n_fixed": n_fixed,
        "n_orbits": n_orbits,
        "expanded_slots": meta["rank_expanded"],
        "forced": force is not None,
        "encode_seconds": encode_s,
        "vars": meta["vars"],
        "clauses": meta["clauses"],
        "xors": meta["xors"],
        "dimacs_vars": nv,
        "dimacs_clauses": ncl,
        "u_centralizer_dim": meta["u_centralizer_dim"],
        "w_centralizer_dim": meta["w_centralizer_dim"],
        "solvers": {},
    }
    if "cms" in solvers:
        status, sol, elapsed = solve_cms(cnf, timeout)
        rec = {"status": status, "seconds": elapsed}
        if status == "SAT" and sol is not None:
            rec["terms"] = decode_terms(sol, meta)
        result["solvers"]["cryptominisat-xor"] = rec
    for solver in solvers:
        if solver == "cms":
            continue
        status, model, elapsed, _out = solve_external(dimacs, solver, int(timeout))
        rec = {"status": status, "seconds": elapsed}
        if status == "SAT" and model is not None:
            rec["terms"] = decode_terms(model, meta)
        result["solvers"][solver] = rec
    # Drop the CNF; it is regenerable and large.
    try:
        os.remove(dimacs)
    except OSError:
        pass
    return result


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--family", required=True)
    ap.add_argument("--fixed", type=int, required=True)
    ap.add_argument("--orbits", type=int, required=True)
    ap.add_argument("--timeout", type=float, default=30)
    ap.add_argument("--work", default="/tmp/mm444_gl_cnf")
    ap.add_argument("--solvers", default="cms,kissat,cadical")
    ap.add_argument("--out", default="")
    args = ap.parse_args()
    solvers = [s for s in args.solvers.split(",") if s]
    result = run_instance(args.family, args.fixed, args.orbits, args.timeout, None, args.work, solvers)
    slim = json.loads(json.dumps(result))
    for rec in slim["solvers"].values():
        rec.pop("terms", None)
    print(json.dumps(slim))
    if args.out:
        with open(args.out, "w", encoding="utf-8") as f:
            json.dump(result, f)
            f.write("\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
