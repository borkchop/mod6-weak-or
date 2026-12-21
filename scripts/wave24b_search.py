#!/usr/bin/env python3
"""Wave 24B search: non-symmetric / multi-block / cyclic / bipartite weak-OR.

Each phase respects a per-script deadline. Captures are written as sparse ANF
witnesses for the independent cube checker.
"""
from __future__ import annotations

import json
import os
import subprocess
import sys
import time
from itertools import combinations
from pathlib import Path

from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Cadical195

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "data" / "wave24b"
OUT.mkdir(parents=True, exist_ok=True)
EVAL_SRC = ROOT / "scripts" / "wave24b_eval.c"
EVAL_BIN = Path("/tmp/wave24b_eval")
T0 = time.time()
DEADLINE = float(os.environ.get("WAVE24B_DEADLINE", "170"))


def elapsed() -> float:
    return time.time() - T0


def remaining() -> float:
    return DEADLINE - elapsed()


def compile_eval() -> None:
    subprocess.check_call(
        ["gcc", "-O3", "-march=native", "-std=c11", "-D_DEFAULT_SOURCE", "-o", str(EVAL_BIN), str(EVAL_SRC)]
    )


def emit_witness(path: Path, n: int, d: int, q_monos, f_monos) -> None:
    lines = [f"{n} {d}", str(len(q_monos))]
    for m in q_monos:
        mm = tuple(sorted(m))
        lines.append(str(len(mm)) + " " + " ".join(map(str, mm)))
    lines.append(str(len(f_monos)))
    for c, m in f_monos:
        mm = tuple(sorted(m))
        lines.append(f"{c} {len(mm)} " + " ".join(map(str, mm)))
    path.write_text("\n".join(lines) + "\n")


def cube_check(path: Path, batch: int = 48) -> dict:
    r = subprocess.run(
        [str(EVAL_BIN), "bads", str(path), str(batch)],
        capture_output=True, text=True, check=False,
    )
    lines = (r.stdout or "").strip().splitlines()
    rec = {"ok": r.returncode == 0, "line": lines[0] if lines else "", "stderr": r.stderr, "bads": []}
    if lines:
        for tok in lines[0].split():
            if tok.startswith("bad="):
                rec["bad"] = int(tok.split("=", 1)[1])
            if tok.startswith("first="):
                rec["first"] = int(tok.split("=", 1)[1])
    if len(lines) >= 2 and lines[1].startswith("BADS"):
        rec["bads"] = [int(x) for x in lines[1].split()[2:]]
    return rec


def monomials(n: int, d: int):
    out = []
    for k in range(1, d + 1):
        out.extend(combinations(range(n), k))
    return out


def submasks_upto(mask: int, d: int):
    bits = [i for i in range(mask.bit_length()) if mask & (1 << i)]
    # bits relative to the mask's high bit; use n from mask
    bits = [i for i in range(32) if mask & (1 << i)]
    res = []
    for k in range(1, min(d, len(bits)) + 1):
        for comb in combinations(bits, k):
            m = 0
            for i in comb:
                m |= 1 << i
            res.append(m)
    return res


# ---------- group actions ----------

def cyclic_orbit_id_map(n: int, d: int):
    """Map each monomial (tuple) to an orbit id under rotation."""
    oid = {}
    orbits = []
    for k in range(1, d + 1):
        unseen = set(combinations(range(n), k))
        while unseen:
            start = next(iter(unseen))
            orb = []
            for r in range(n):
                m = tuple(sorted((x + r) % n for x in start))
                if m not in oid:
                    oid[m] = len(orbits)
                    orb.append(m)
                unseen.discard(m)
            orbits.append(orb)
    return oid, orbits


def bipartite_orbit_id_map(a: int, b: int, d: int):
    """Edges of K_{a,b}: index i*b+j for left i, right j. Group S_a x S_b."""
    n = a * b

    def e_uv(idx):
        return divmod(idx, b)  # left, right

    def idx_of(l, r):
        return l * b + r

    gens = []
    for i in range(a - 1):
        gens.append(("L", i))
    for j in range(b - 1):
        gens.append(("R", j))

    def act_idx(g, idx):
        l, r = e_uv(idx)
        if g[0] == "L" and (l == g[1] or l == g[1] + 1):
            l = g[1] + 1 if l == g[1] else g[1]
        if g[0] == "R" and (r == g[1] or r == g[1] + 1):
            r = g[1] + 1 if r == g[1] else g[1]
        return idx_of(l, r)

    oid = {}
    orbits = []
    for k in range(1, d + 1):
        unseen = set(combinations(range(n), k))
        while unseen:
            start = next(iter(unseen))
            orbset = set()
            stack = [start]
            while stack:
                m = stack.pop()
                if m in orbset:
                    continue
                orbset.add(m)
                for g in gens:
                    nxt = tuple(sorted(act_idx(g, i) for i in m))
                    if nxt not in orbset:
                        stack.append(nxt)
            orb = sorted(orbset)
            my = len(orbits)
            for m in orb:
                oid[m] = my
                unseen.discard(m)
            orbits.append(orb)
    return oid, orbits, n


def johnson_orbit_id_map(nv: int, d: int):
    edges = list(combinations(range(nv), 2))
    eidx = {e: i for i, e in enumerate(edges)}
    n = len(edges)
    gens = []
    for i in range(nv - 1):
        p = list(range(nv))
        p[i], p[i + 1] = p[i + 1], p[i]
        gens.append(p)

    def act_edge(perm, ei):
        a, b = edges[ei]
        a, b = perm[a], perm[b]
        if a > b:
            a, b = b, a
        return eidx[(a, b)]

    oid = {}
    orbits = []
    for k in range(1, d + 1):
        unseen = set(combinations(range(n), k))
        while unseen:
            start = next(iter(unseen))
            orbset = set()
            stack = [start]
            while stack:
                m = stack.pop()
                if m in orbset:
                    continue
                orbset.add(m)
                for g in gens:
                    nxt = tuple(sorted(act_edge(g, i) for i in m))
                    if nxt not in orbset:
                        stack.append(nxt)
            orb = sorted(orbset)
            my = len(orbits)
            for m in orb:
                oid[m] = my
                unseen.discard(m)
            orbits.append(orb)
    return oid, orbits, n


def expand_invariant(n, orbits, c2, c3):
    q, f = [], []
    for o, orb in enumerate(orbits):
        if c2[o] % 2:
            q.extend(orb)
        cf = c3[o] % 3
        if cf:
            for m in orb:
                f.append((cf, m))
    return q, f


# ---------- SAT encoding for invariant coefficients ----------

class InvSAT:
    def __init__(self, n, d, oid, norb):
        self.n = n
        self.d = d
        self.oid = oid
        self.norb = norb
        self.pool = IDPool()
        self.solver = Cadical195()
        self.q = [self.pool.id(f"q{o}") for o in range(norb)]
        # ternary coeffs one-hot
        self.f = [[self.pool.id(f"f{o}_{v}") for v in range(3)] for o in range(norb)]
        for o in range(norb):
            self.solver.add_clause(self.f[o])  # at least one
            self.solver.add_clause([-self.f[o][0], -self.f[o][1]])
            self.solver.add_clause([-self.f[o][0], -self.f[o][2]])
            self.solver.add_clause([-self.f[o][1], -self.f[o][2]])
        self.nconst = 0

    def add_input(self, mask: int) -> None:
        """Force q(mask) != 0 or F(mask) != 0."""
        if mask == 0:
            return
        # count orbit occurrences among submasks
        cnt = [0] * self.norb
        for sm in submasks_upto(mask, self.d):
            mono = tuple(i for i in range(self.n) if sm & (1 << i))
            cnt[self.oid[mono]] += 1
        # q = XOR of q_o over orbits with odd count
        xor_vars = [self.q[o] for o in range(self.norb) if cnt[o] & 1]
        # F = sum c_o * (cnt[o] mod 3)
        # encode F != 0
        q_true = self._xor_flag(xor_vars)  # var true iff q=1; None if q identically 0
        f_nz = self._f_nonzero(cnt)
        if q_true is None and f_nz is None:
            # both identically 0: unsat constraint
            self.solver.add_clause([])
        elif q_true is None:
            self.solver.add_clause([f_nz])
        elif f_nz is None:
            self.solver.add_clause([q_true])
        else:
            self.solver.add_clause([q_true, f_nz])
        self.nconst += 1

    def _xor_flag(self, vars_):
        if not vars_:
            return None
        acc = vars_[0]
        for v in vars_[1:]:
            nid = self.pool.id(("xor", acc, v, self.nconst, self.pool.top))
            # nid <=> acc XOR v
            self.solver.add_clause([-nid, acc, v])
            self.solver.add_clause([-nid, -acc, -v])
            self.solver.add_clause([nid, -acc, v])
            self.solver.add_clause([nid, acc, -v])
            acc = nid
        return acc

    def _f_nonzero(self, cnt):
        # running sum mod 3; start at 0
        # s[i][v] after i terms
        terms = []
        for o in range(self.norb):
            m = cnt[o] % 3
            if m == 0:
                continue
            terms.append((o, m))
        if not terms:
            return None  # F identically 0
        # prefix
        # p_v means current sum == v
        p = [self.pool.id(("p0", self.nconst, v)) for v in range(3)]
        self.solver.add_clause([p[0]])
        self.solver.add_clause([-p[1]])
        self.solver.add_clause([-p[2]])
        for ti, (o, m) in enumerate(terms):
            np = [self.pool.id(("p", self.nconst, ti, v)) for v in range(3)]
            # for each possible coeff value
            for prev in range(3):
                for val in range(3):
                    add = (val * m) % 3
                    nxt = (prev + add) % 3
                    # p[prev] & f[o][val] -> np[nxt]
                    self.solver.add_clause([-p[prev], -self.f[o][val], np[nxt]])
            # np exactly one follows from construction if p and f one-hot; force at least
            self.solver.add_clause(np)
            p = np
        # F nonzero iff not p[0]
        nz = self.pool.id(("fnz", self.nconst))
        self.solver.add_clause([-nz, -p[0]])
        self.solver.add_clause([nz, p[0]])
        return nz

    def solve(self):
        if not self.solver.solve():
            return None
        model = set(self.solver.get_model())
        c2 = [1 if self.q[o] in model else 0 for o in range(self.norb)]
        c3 = []
        for o in range(self.norb):
            val = 0
            for v in range(3):
                if self.f[o][v] in model:
                    val = v
            c3.append(val)
        return c2, c3


def cegar_invariant(name, n, d, oid, orbits, seed_masks, budget):
    print(f"CEGAR {name} n={n} d={d} orbits={len(orbits)} budget={budget:.1f}s", flush=True)
    sat = InvSAT(n, d, oid, len(orbits))
    seen = set()
    for m in seed_masks:
        if m and m not in seen:
            sat.add_input(m)
            seen.add(m)
    t_end = time.time() + budget
    it = 0
    while time.time() < t_end and remaining() > 8:
        it += 1
        sol = sat.solve()
        if sol is None:
            print(f"  {name}: UNSAT after {it} iters, constraints={sat.nconst}", flush=True)
            return {"status": "UNSAT", "iters": it, "constraints": sat.nconst}
        c2, c3 = sol
        q, f = expand_invariant(n, orbits, c2, c3)
        path = OUT / f"{name}_cand.txt"
        emit_witness(path, n, d, q, f)
        rec = cube_check(path)
        print(f"  iter {it} {rec.get('line')}", flush=True)
        if rec.get("ok"):
            wit = OUT / f"{name}_witness.txt"
            emit_witness(wit, n, d, q, f)
            meta = {"name": name, "n": n, "d": d, "c2": c2, "c3": c3, "iters": it}
            (OUT / f"{name}_witness.json").write_text(json.dumps(meta, indent=2))
            return {"status": "SAT", "witness": str(wit), "meta": meta}
        bads = rec.get("bads") or []
        if not bads:
            bad = rec.get("first", -1)
            if bad is None or bad < 0:
                print("  checker failed without first mask", rec, flush=True)
                return {"status": "ERROR", "rec": rec}
            bads = [bad]
        added = 0
        for bad in bads:
            if bad and bad not in seen:
                sat.add_input(bad)
                seen.add(bad)
                added += 1
        if added == 0:
            print("  no new counterexamples", rec, flush=True)
            return {"status": "ERROR", "rec": rec}
        # also add a rotation/orbit of the bad mask if cyclic? skip, cube is complete
    print(f"  {name}: UNKNOWN timeout iters={it} constraints={sat.nconst}", flush=True)
    return {"status": "UNKNOWN", "iters": it, "constraints": sat.nconst}


def seed_low_weight(n, wmax):
    masks = []
    for w in range(1, wmax + 1):
        for comb in combinations(range(n), w):
            m = 0
            for i in comb:
                m |= 1 << i
            masks.append(m)
            if len(masks) >= 25000:
                return masks
    return masks


def unrestricted_cegar(n, d, budget):
    """Unrestricted CEGAR: each monomial is its own orbit."""
    print(f"CEGAR unrestricted n={n} d={d} budget={budget:.1f}s", flush=True)
    mons = monomials(n, d)
    oid = {m: i for i, m in enumerate(mons)}
    orbits = [(m,) for m in mons]
    # reuse invariant encoder: orbit id map needs tuple keys
    return cegar_invariant(
        f"unres_n{n}_d{d}", n, d, oid, orbits, seed_low_weight(n, 3), budget
    )


def phase_johnson_census():
    src = ROOT / "scripts" / "wave24b_johnson.c"
    binp = Path("/tmp/wave24b_johnson")
    subprocess.check_call(
        ["gcc", "-O3", "-std=c11", "-D_DEFAULT_SOURCE", "-o", str(binp), str(src)]
    )
    results = []
    for n, d in [(8, 3), (9, 3), (7, 3), (8, 2)]:
        if remaining() < 15:
            break
        r = subprocess.run(
            [str(binp), "census", str(n), str(d), "20"],
            capture_output=True, text=True, check=False,
        )
        results.append({"n": n, "d": d, "out": r.stdout, "err": r.stderr[-400:]})
        print(r.stdout, flush=True)
    (OUT / "johnson_census.json").write_text(json.dumps(results, indent=2))
    return results


def main():
    compile_eval()
    report = {"phases": []}

    captures = []

    # Phase 1: bipartite K_{4,7} d=3 on N=28 (10 orbits)
    if remaining() > 20:
        oid, orbits, n = bipartite_orbit_id_map(4, 7, 3)
        rec = cegar_invariant(
            "bip47_d3", n, 3, oid, orbits, seed_low_weight(n, 3), min(28.0, remaining() - 12)
        )
        report["phases"].append({"bip47_d3": rec})
        if rec.get("status") == "SAT":
            captures.append(rec)

    # Phase 2: cyclic Z_28 d=3
    if remaining() > 20:
        oid, orbits = cyclic_orbit_id_map(28, 3)
        rec = cegar_invariant(
            "cyc28_d3", 28, 3, oid, orbits, seed_low_weight(28, 3), min(32.0, remaining() - 12)
        )
        report["phases"].append({"cyc28_d3": rec})
        if rec.get("status") == "SAT":
            captures.append(rec)

    # Phase 3: unrestricted CEGAR d=3 N=28
    if remaining() > 25:
        rec = unrestricted_cegar(28, 3, min(50.0, remaining() - 8))
        report["phases"].append({"unres28": rec})
        if rec.get("status") == "SAT":
            captures.append(rec)

    report["captures"] = captures
    report["elapsed"] = elapsed()
    (OUT / "search_report.json").write_text(json.dumps(report, indent=2, default=str))
    print("SEARCH_DONE", json.dumps({"captures": len(captures), "elapsed": elapsed()}), flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
