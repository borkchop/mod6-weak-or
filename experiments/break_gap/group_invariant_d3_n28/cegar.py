#!/usr/bin/env python3
"""Exact joint (q, b) orbit-CEGAR for degree-3 mod-6 weak-OR pairs.

Master: CaDiCaL over M binary coefficients of q and M ternary coefficients of b.
Oracle: OpenMP 2^N checker.  A G-invariant pair is constant on G-orbits of
points, so one representative per violated profile is enough.
"""
from __future__ import annotations

import argparse
import json
import subprocess
import sys
import time
from pathlib import Path
from typing import List, Sequence, Tuple

from pysat.solvers import Cadical195

CADICAL = str(Path(__file__).resolve().parent / "bin" / "cadical")

from groups import catalogue_n26, catalogue_n27, catalogue_n28
from orbits import expand_coeffs, monomial_orbits, profile_of_point
from polyio import is_fully_symmetric, write_poly

ROOT = Path(__file__).resolve().parent
ART = ROOT / "artifacts"
LOGS = ROOT / "logs"
PROOFS = ROOT / "proofs"


def compile_checkers() -> Tuple[Path, Path]:
    fast = ROOT / "check_fast"
    ver = ROOT / "verify"
    enum = ROOT / "enum_profiles"
    src_fast = ROOT / "check_fast.cpp"
    src_ver = ROOT / "verify.c"
    src_enum = ROOT / "enum_profiles.cpp"
    if (not fast.exists()) or fast.stat().st_mtime < src_fast.stat().st_mtime:
        subprocess.check_call(
            ["g++", "-std=c++17", "-O3", "-fopenmp", str(src_fast), "-o", str(fast)]
        )
    if (not ver.exists()) or ver.stat().st_mtime < src_ver.stat().st_mtime:
        subprocess.check_call(["cc", "-O3", str(src_ver), "-o", str(ver)])
    if (not enum.exists()) or enum.stat().st_mtime < src_enum.stat().st_mtime:
        subprocess.check_call(["g++", "-std=c++17", "-O3", str(src_enum), "-o", str(enum)])
    return fast, ver


def enumerate_profiles(n: int, gens, orbit_of, m: int):
    enum = ROOT / "enum_profiles"
    inp = ART / "_enum.in"
    ART.mkdir(exist_ok=True)
    lines = [f"{n} {len(gens)} {m} {len(orbit_of)}"]
    for g in gens:
        lines.append(" ".join(str(x) for x in g))
    for mask, oid in orbit_of.items():
        lines.append(f"{mask} {oid}")
    inp.write_text("\n".join(lines) + "\n")
    proc = subprocess.run(
        [str(enum), "mix", "2500"], stdin=inp.open(), capture_output=True, text=True
    )
    if proc.returncode != 0:
        raise RuntimeError(proc.stderr)
    rows = []
    it = iter(proc.stdout.splitlines())
    nprof = int(next(it))
    for _ in range(nprof):
        parts = [int(x) for x in next(it).split()]
        mask = parts[0]
        c2 = parts[1:1 + m]
        c3 = parts[1 + m:]
        rows.append((mask, c2, c3))
    return rows, proc.stderr.strip()


def run_checker(fast: Path, poly: Path, hunt: int = 0) -> Tuple[int, List[int], str]:
    cmd = [str(fast), str(poly)]
    if hunt:
        cmd += ["hunt", str(hunt)]
    proc = subprocess.run(cmd, capture_output=True, text=True)
    viols = []
    nviol = None
    for line in proc.stdout.splitlines():
        if line.startswith("n="):
            parts = dict(p.split("=", 1) for p in line.split() if "=" in p)
            nviol = int(parts["violations"])
        elif line.startswith("viol "):
            viols.append(int(line.split()[1]))
    if nviol is None:
        raise RuntimeError(f"checker failed: {proc.stdout}\n{proc.stderr}")
    return nviol, viols, proc.stdout


def independent_verify(ver: Path, poly: Path) -> Tuple[bool, str]:
    proc = subprocess.run([str(ver), str(poly)], capture_output=True, text=True)
    return proc.returncode == 0, proc.stdout.strip()


def seed_masks(n: int, max_wt: int) -> List[int]:
    from itertools import combinations
    out = []
    for k in range(1, max_wt + 1):
        for comb in combinations(range(n), k):
            m = 0
            for i in comb:
                m |= 1 << i
            out.append(m)
    return out


def find_group(name: str, n: int) -> dict:
    cats = {26: catalogue_n26, 27: catalogue_n27, 28: catalogue_n28}[n]()
    for item in cats:
        if item["name"] == name:
            return item
    raise KeyError(name)


class Master:
    """Incremental CaDiCaL encoding of G-invariant evaluation profiles."""

    def __init__(self, m: int, with_proof: bool = True):
        self.m = m
        self.next = 1
        self.clauses: List[List[int]] = []
        self.q = [self._new() for _ in range(m)]
        self.b: List[List[int]] = []
        for _ in range(m):
            bits = [self._new() for _ in range(3)]
            self.b.append(bits)
            self.clauses.append(bits[:])
            self.clauses.append([-bits[0], -bits[1]])
            self.clauses.append([-bits[0], -bits[2]])
            self.clauses.append([-bits[1], -bits[2]])
        self.false = self._new()
        self.true = self._new()
        self.clauses.append([-self.false])
        self.clauses.append([self.true])
        self.seen = set()
        self.masks: List[int] = []
        self.solver = Cadical195(with_proof=with_proof)
        self._flushed = 0
        self.with_proof = with_proof
        self._model = None
        self.solve_timeout = 90

    def _new(self) -> int:
        v = self.next
        self.next += 1
        return v

    def add_clause(self, clause: Sequence[int]) -> None:
        self.clauses.append(list(clause))

    def flush(self) -> None:
        while self._flushed < len(self.clauses):
            self.solver.add_clause(self.clauses[self._flushed])
            self._flushed += 1

    def xor2(self, a: int, b: int) -> int:
        if a == self.false:
            return b
        if b == self.false:
            return a
        if a == self.true:
            c = self._new()
            self.add_clause([-c, -b])
            self.add_clause([c, b])
            return c
        if b == self.true:
            return self.xor2(b, a)
        c = self._new()
        self.add_clause([-a, -b, -c])
        self.add_clause([a, b, -c])
        self.add_clause([a, -b, c])
        self.add_clause([-a, b, c])
        return c

    def xor_lits(self, lits: List[int]) -> int:
        cleaned = []
        rhs = False
        for x in lits:
            if x == self.false:
                continue
            if x == self.true:
                rhs = not rhs
                continue
            cleaned.append(x)
        if not cleaned:
            return self.true if rhs else self.false
        acc = cleaned[0]
        for x in cleaned[1:]:
            acc = self.xor2(acc, x)
        if rhs:
            acc = self.xor2(acc, self.true)
        return acc

    def onehot_const(self, v: int) -> List[int]:
        v %= 3
        return [self.true if v == 0 else self.false,
                self.true if v == 1 else self.false,
                self.true if v == 2 else self.false]

    def add_term(self, state: List[int], orbit: int, coeff: int) -> List[int]:
        coeff %= 3
        if coeff == 0:
            return state
        nxt = [self._new() for _ in range(3)]
        self.add_clause(nxt[:])
        self.add_clause([-nxt[0], -nxt[1]])
        self.add_clause([-nxt[0], -nxt[2]])
        self.add_clause([-nxt[1], -nxt[2]])
        bits = self.b[orbit]
        for j in range(3):
            for v in range(3):
                k = (j + coeff * v) % 3
                # state[j] & b=v -> nxt[k].  With one-hot state/b/nxt this is exact.
                self.add_clause([-state[j], -bits[v], nxt[k]])
        return nxt

    def add_profile(self, mask: int, c2, c3) -> bool:
        key = (tuple(int(x) for x in c2), tuple(int(x) % 3 for x in c3))
        if key in self.seen:
            return False
        self.seen.add(key)
        self.masks.append(mask)
        q_lits = [self.q[i] for i in range(self.m) if c2[i] & 1]
        qv = self.xor_lits(q_lits)
        state = self.onehot_const(0)
        used = False
        for i, c in enumerate(c3):
            if c % 3 == 0:
                continue
            used = True
            state = self.add_term(state, i, c)
        if used:
            self.add_clause([qv, state[1], state[2]])
        else:
            self.add_clause([qv])
        return True

    def require_nonsymmetric(self, reps: Sequence[int]) -> int:
        bydeg = {1: [], 2: [], 3: []}
        for i, r in enumerate(reps):
            bydeg[r.bit_count()].append(i)
        diffs = []
        for d in (1, 2, 3):
            ids = bydeg[d]
            for a, c in zip(ids, ids[1:]):
                diffs.append(self.xor2(self.q[a], self.q[c]))
                # b_a != b_c
                neq = self._new()
                # neq <=> not all three digits agree
                agree = self._new()
                t = []
                for v in range(3):
                    tv = self._new()
                    t.append(tv)
                    self.add_clause([-tv, self.b[a][v]])
                    self.add_clause([-tv, self.b[c][v]])
                    self.add_clause([tv, -self.b[a][v], -self.b[c][v]])
                self.add_clause([-agree, t[0], t[1], t[2]])
                self.add_clause([agree, -t[0]])
                self.add_clause([agree, -t[1]])
                self.add_clause([agree, -t[2]])
                self.add_clause([-neq, -agree])
                self.add_clause([neq, agree])
                diffs.append(neq)
        if diffs:
            self.add_clause(diffs)
        return len(diffs)

    def solve(self) -> bool:
        # Prefer the standalone CaDiCaL binary when present: it is faster on
        # the larger invariant CNFs than the PySAT binding's default path.
        if Path(CADICAL).exists():
            cnf = ART / "_live.cnf"
            ART.mkdir(exist_ok=True)
            with cnf.open("w") as f:
                f.write(f"p cnf {self.next-1} {len(self.clauses)}\n")
                for cl in self.clauses:
                    f.write(" ".join(map(str, cl)) + " 0\n")
            out = ART / "_live.sat"
            proc = subprocess.run(
                [CADICAL, "-t", str(self.solve_timeout), str(cnf)],
                capture_output=True, text=True,
            )
            text = proc.stdout
            out.write_text(text)
            if "s UNSATISFIABLE" in text:
                return False
            if "s SATISFIABLE" in text:
                model = []
                for line in text.splitlines():
                    if line.startswith("v "):
                        model.extend(int(x) for x in line.split()[1:] if x != "0")
                self._model = set(x for x in model if x > 0)
                return True
            raise TimeoutError("CaDiCaL timed out or returned unknown")
        self.flush()
        ok = bool(self.solver.solve())
        if ok:
            self._model = set(x for x in self.solver.get_model() if x > 0)
        return ok

    def decode(self) -> Tuple[List[int], List[int]]:
        model = self._model if self._model is not None else set(
            x for x in self.solver.get_model() if x > 0
        )
        q = [1 if self.q[i] in model else 0 for i in range(self.m)]
        b = []
        for bits in self.b:
            if bits[1] in model:
                b.append(1)
            elif bits[2] in model:
                b.append(2)
            else:
                b.append(0)
        return q, b

    def proof(self):
        return self.solver.get_proof() if self.with_proof else None

    def close(self) -> None:
        self.solver.delete()


def cegar_group(
    name: str,
    n: int,
    seed_wt: int = 3,
    hunt: int = 1024,
    max_iters: int = 100000,
    time_limit: float = 0.0,
    require_nonsymmetric: bool = False,
    save_proof: bool = True,
) -> dict:
    ART.mkdir(exist_ok=True)
    LOGS.mkdir(exist_ok=True)
    PROOFS.mkdir(exist_ok=True)
    fast, ver = compile_checkers()
    item = find_group(name, n)
    gens = item["gens"]
    t_start = time.time()
    orbit_of, reps, counts = monomial_orbits(n, gens)
    m = sum(counts)
    tag = f"{name}_n{n}{'_nonsym' if require_nonsymmetric else ''}"
    log_path = LOGS / f"{tag}.log"
    log = log_path.open("w")

    def emit(msg: str) -> None:
        print(msg, flush=True)
        log.write(msg + "\n")
        log.flush()

    emit(f"group={name} n={n} orbits={counts} M={m} gens={len(gens)}")
    master = Master(m, with_proof=save_proof)
    seeded = 0
    for x in seed_masks(n, seed_wt):
        c2, c3 = profile_of_point(x, orbit_of, m)
        if master.add_profile(x, c2, c3):
            seeded += 1
    emit(f"seed weight<={seed_wt}: {seeded} distinct profiles")
    forced = 0
    enum_note = ""
    if n >= 27:
        rows, enum_note = enumerate_profiles(n, gens, orbit_of, m)
        emit(f"enumerated {enum_note}")
        for mask, c2, c3 in rows:
            if master.add_profile(mask, c2, c3):
                forced += 1
        emit(f"enumerated seed profiles added: {forced}")

    if require_nonsymmetric:
        nd = master.require_nonsymmetric(reps)
        if nd == 0:
            emit("require-nonsymmetric: one orbit per degree, impossible")
            result = {
                "group": name, "n": n, "M": m, "orbits": counts,
                "status": "UNSAT", "iterations": 0, "profiles": len(master.seen),
                "wall_s": round(time.time() - t_start, 3),
                "note": "one orbit per degree; every invariant pair is symmetric",
            }
            master.close()
            log.close()
            (ART / f"{tag}.result.json").write_text(json.dumps(result, indent=2))
            return result
        emit(f"require-nonsymmetric: {nd} difference witnesses")

    it = 0
    result = {
        "group": name,
        "n": n,
        "M": m,
        "orbits": counts,
        "seed_profiles": seeded,
        "status": "UNKNOWN",
        "require_nonsymmetric": require_nonsymmetric,
    }
    poly_path = ART / f"{tag}.poly"

    while it < max_iters:
        if time_limit and (time.time() - t_start) > time_limit:
            result["status"] = "TIMEOUT"
            emit("TIMEOUT")
            break
        it += 1
        t_solve = time.time()
        try:
            sat = master.solve()
        except TimeoutError:
            result["status"] = "TIMEOUT"
            emit(f"  solve timeout after {time.time()-t_solve:.3f}s")
            break
        emit(f"  solve {time.time()-t_solve:.3f}s sat={sat}")
        if not sat:
            result["status"] = "UNSAT"
            emit(
                f"UNSAT at iter={it} profiles={len(master.seen)} "
                f"vars={master.next-1} clauses={len(master.clauses)}"
            )
            cert = {
                "group": name,
                "n": n,
                "M": m,
                "orbits": counts,
                "masks": master.masks,
                "require_nonsymmetric": require_nonsymmetric,
                "vars": master.next - 1,
                "clauses": len(master.clauses),
                "note": "CaDiCaL UNSAT on the listed G-invariant evaluation profiles",
            }
            cpath = PROOFS / f"{tag}.unsat.json"
            cpath.write_text(json.dumps(cert))
            emit(f"wrote unsat profile certificate {cpath} masks={len(master.masks)}")
            if save_proof:
                proof = master.proof()
                if proof is not None:
                    ppath = PROOFS / f"{tag}.drat"
                    ppath.write_text("\n".join(proof) + "\n")
                    emit(f"wrote DRAT {ppath} lines={len(proof)}")
            break
        q_orb, b_orb = master.decode()
        q, b = expand_coeffs(n, orbit_of, q_orb, b_orb)
        write_poly(poly_path, n, q, b)
        nviol, viols, _raw = run_checker(fast, poly_path, hunt=hunt)
        emit(
            f"iter={it} profiles={len(master.seen)} viol={nviol} sample={len(viols)} "
            f"q={''.join(map(str, q_orb))} b={''.join(map(str, b_orb))}"
        )
        if nviol == 0:
            ok, vout = independent_verify(ver, poly_path)
            emit(f"checker reported 0 violations; independent: {vout}")
            expected = (1 << n) - 1
            if (not ok) or f"scanned={expected}" not in vout or "violations=0" not in vout:
                result["status"] = "CHECKER_MISMATCH"
                emit("independent verifier did not confirm a full zero-violation scan")
                break
            symmetric = is_fully_symmetric(n, q, b)
            if require_nonsymmetric and symmetric:
                result["status"] = "SYMMETRIC_ONLY"
                emit("verified pair is fully symmetric; rejected")
                break
            result["status"] = "SAT"
            result["q_orbit"] = q_orb
            result["b_orbit"] = b_orb
            result["symmetric"] = symmetric
            result["independent"] = vout
            witness = {
                "n": n,
                "d": 3,
                "group": name,
                "q_orbit": q_orb,
                "b_orbit": b_orb,
                "orbit_reps": reps,
                "q": {str(k): v for k, v in q.items() if v},
                "b": {str(k): v for k, v in b.items() if v},
                "independent": vout,
                "symmetric": symmetric,
            }
            wpath = ART / f"WITNESS_{tag}.json"
            wpath.write_text(json.dumps(witness, indent=2))
            emit(f"verified witness -> {wpath} symmetric={symmetric}")
            if n == 28 and not symmetric:
                dest = ROOT / "WITNESS_N28.json"
                dest.write_text(json.dumps(witness, indent=2))
                emit(f"copied N=28 non-symmetric witness to {dest}")
            break
        added = 0
        for x in viols:
            c2, c3 = profile_of_point(x, orbit_of, m)
            if master.add_profile(x, c2, c3):
                added += 1
        if added == 0:
            _n2, viols2, _ = run_checker(fast, poly_path, hunt=max(hunt * 8, 2048))
            for x in viols2:
                c2, c3 = profile_of_point(x, orbit_of, m)
                if master.add_profile(x, c2, c3):
                    added += 1
            if added == 0:
                result["status"] = "STUCK"
                emit("violations remain but no new profile; encoding bug suspected")
                break
        emit(f"  added {added} new profiles")

    master.close()
    result.update(
        iterations=it,
        profiles=len(master.seen),
        vars=master.next - 1,
        clauses=len(master.clauses),
        wall_s=round(time.time() - t_start, 3),
        log=str(log_path),
    )
    emit(json.dumps({k: result[k] for k in result if k not in ("q_orbit", "b_orbit")}, default=str))
    log.close()
    (ART / f"{tag}.result.json").write_text(json.dumps(result, indent=2, default=str))
    return result


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("name")
    ap.add_argument("--n", type=int, required=True)
    ap.add_argument("--seed-wt", type=int, default=3)
    ap.add_argument("--hunt", type=int, default=256)
    ap.add_argument("--time-limit", type=float, default=0.0)
    ap.add_argument("--require-nonsymmetric", action="store_true")
    ap.add_argument("--no-proof", action="store_true")
    args = ap.parse_args()
    res = cegar_group(
        args.name,
        args.n,
        seed_wt=args.seed_wt,
        hunt=args.hunt,
        time_limit=args.time_limit,
        require_nonsymmetric=args.require_nonsymmetric,
        save_proof=not args.no_proof,
    )
    print("RESULT", res["status"], "M", res["M"], "iters", res["iterations"], "time", res["wall_s"])
    if res["status"] not in ("SAT", "UNSAT"):
        sys.exit(1)


if __name__ == "__main__":
    main()
