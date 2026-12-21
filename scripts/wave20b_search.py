#!/usr/bin/env python3
"""Direct block-quotient SAT for mod-6 weak-OR pairs.

Each block is one swap class, so a multilinear pair is determined by
coefficients of block-elementary monomials and is checked on count vectors.
This is a single SAT instance over the quotient, not a CEGIS master.
"""

from __future__ import annotations

import argparse
import itertools
import json
import math
import os
import sys
import time
from typing import Dict, Iterable, List, Optional, Sequence, Tuple

from pysat.solvers import Cadical195

Exp = Tuple[int, ...]
Term = Tuple[Exp, int]


def binom_mod(n: int, k: int, p: int) -> int:
    if k < 0 or n < 0 or k > n:
        return 0
    return math.comb(n, k) % p


def monomials(profile: Sequence[int], degree: int) -> List[Exp]:
    ranges = [range(b + 1) for b in profile]
    out: List[Exp] = []
    for exp in itertools.product(*ranges):
        s = sum(exp)
        if 1 <= s <= degree:
            out.append(exp)
    return out


def count_vectors(profile: Sequence[int]) -> Iterable[Tuple[int, ...]]:
    return itertools.product(*[range(b + 1) for b in profile])


def eval_terms(weights: Sequence[int], terms: Sequence[Term], p: int) -> int:
    total = 0
    for exp, coeff in terms:
        if coeff == 0:
            continue
        prod = coeff
        for w, e in zip(weights, exp):
            prod *= math.comb(w, e)
            if prod == 0:
                break
        total += prod
    return total % p


def violations(profile: Sequence[int], q_terms: Sequence[Term], f_terms: Sequence[Term]) -> List[Tuple[int, ...]]:
    bad = []
    for w in count_vectors(profile):
        if all(x == 0 for x in w):
            continue
        if eval_terms(w, q_terms, 2) == 0 and eval_terms(w, f_terms, 3) == 0:
            bad.append(w)
    return bad


class QuotientSAT:
    def __init__(self, profile: Sequence[int], degree: int):
        self.profile = tuple(profile)
        self.degree = degree
        self.monos = monomials(self.profile, degree)
        self.solver = Cadical195()
        self.next_var = 1
        self.qvar: Dict[Exp, int] = {}
        self.f1: Dict[Exp, int] = {}
        self.f2: Dict[Exp, int] = {}
        for m in self.monos:
            self.qvar[m] = self._new()
            self.f1[m] = self._new()
            self.f2[m] = self._new()
            # F coefficient in {0,1,2}: not both bits.
            self.solver.add_clause([-self.f1[m], -self.f2[m]])
        self._encode_classes()

    def _new(self) -> int:
        v = self.next_var
        self.next_var += 1
        return v

    def _encode_classes(self) -> None:
        for w in count_vectors(self.profile):
            if all(x == 0 for x in w):
                continue
            q_lits = []
            # Active ternary contributions: (coeff selector already encoded)
            active: List[Tuple[Exp, int]] = []
            for m in self.monos:
                b2 = 1
                b3 = 1
                for wi, ei in zip(w, m):
                    if ei:
                        b2 = (b2 * binom_mod(wi, ei, 2)) % 2
                        b3 = (b3 * binom_mod(wi, ei, 3)) % 3
                        if b2 == 0 and b3 == 0:
                            break
                if b2 == 1:
                    q_lits.append(self.qvar[m])
                if b3 != 0:
                    active.append((m, b3))
            q_true = self._xor_true(q_lits)
            f_nz = self._f_nonzero(active)
            # q != 0 OR F != 0
            self.solver.add_clause([q_true, f_nz])

    def _xor_true(self, lits: List[int]) -> int:
        """Return a literal that is true iff the XOR of lits is 1. Empty XOR is false."""
        if not lits:
            v = self._new()
            self.solver.add_clause([-v])
            return v
        acc = lits[0]
        for lit in lits[1:]:
            nxt = self._new()
            # nxt <=> acc XOR lit
            self.solver.add_clause([-nxt, acc, lit])
            self.solver.add_clause([-nxt, -acc, -lit])
            self.solver.add_clause([nxt, -acc, lit])
            self.solver.add_clause([nxt, acc, -lit])
            acc = nxt
        return acc

    def _f_nonzero(self, active: List[Tuple[Exp, int]]) -> int:
        """Literal true iff the ternary evaluation is nonzero mod 3."""
        # One-hot state (s0, s1, s2), start at 0.
        s = [self._new(), self._new(), self._new()]
        self.solver.add_clause([s[0]])
        self.solver.add_clause([-s[1]])
        self.solver.add_clause([-s[2]])
        for m, b3 in active:
            ns = [self._new(), self._new(), self._new()]
            # Exactly one of ns, enforced by implications from the unique predecessor.
            for old in range(3):
                for val in range(3):
                    # val is the contribution of this monomial
                    # contribution = (b3 * coeff) mod 3
                    # coeff 0 -> 0; coeff 1 -> b3; coeff 2 -> (2*b3) mod 3
                    new = (old + val) % 3
                    # When state is `old` and coeff produces `val`, ns[new] holds.
                    # Encode: s[old] & coeff=c -> ns[new]
                    if val == 0:
                        # coeff 0: not f1 and not f2
                        self.solver.add_clause([-s[old], self.f1[m], self.f2[m], ns[new]])
                    elif (b3 == 1 and val == 1) or (b3 == 2 and val == 2):
                        # coeff 1
                        self.solver.add_clause([-s[old], -self.f1[m], ns[new]])
                    elif (b3 == 1 and val == 2) or (b3 == 2 and val == 1):
                        # coeff 2
                        self.solver.add_clause([-s[old], -self.f2[m], ns[new]])
            # ns is functional, so the three implications plus previous one-hot suffice
            # if we also force at least the reached state. The clauses above set the
            # correct bit true. Force the other bits false via the same cases.
            for old in range(3):
                for coeff, val in ((0, 0), (1, b3 % 3), (2, (2 * b3) % 3)):
                    new = (old + val) % 3
                    for bit in range(3):
                        if bit == new:
                            continue
                        if coeff == 0:
                            self.solver.add_clause([-s[old], self.f1[m], self.f2[m], -ns[bit]])
                        elif coeff == 1:
                            self.solver.add_clause([-s[old], -self.f1[m], -ns[bit]])
                        else:
                            self.solver.add_clause([-s[old], -self.f2[m], -ns[bit]])
            s = ns
        # nonzero iff not s0
        nz = self._new()
        self.solver.add_clause([-nz, -s[0]])
        self.solver.add_clause([nz, s[0]])
        return nz

    def assume_seed(self, q_terms: Sequence[Term], f_terms: Sequence[Term], free_pred) -> None:
        """Fix coefficients of monomials rejected by free_pred to the seed values."""
        qmap = {tuple(e): c for e, c in q_terms}
        fmap = {tuple(e): c for e, c in f_terms}
        for m in self.monos:
            if free_pred(m):
                continue
            qc = qmap.get(m, 0)
            fc = fmap.get(m, 0)
            self.solver.add_clause([self.qvar[m] if qc else -self.qvar[m]])
            if fc == 0:
                self.solver.add_clause([-self.f1[m]])
                self.solver.add_clause([-self.f2[m]])
            elif fc == 1:
                self.solver.add_clause([self.f1[m]])
                self.solver.add_clause([-self.f2[m]])
            elif fc == 2:
                self.solver.add_clause([-self.f1[m]])
                self.solver.add_clause([self.f2[m]])

    def solve(self, timeout_s: float) -> Optional[bool]:
        # Cadical interrupt via conflict budget slices.
        deadline = time.time() + timeout_s
        # ~2e5 conflicts is usually well under a few seconds; loop until deadline.
        while time.time() < deadline:
            self.solver.conf_budget(200000)
            res = self.solver.solve_limited(expect_interrupt=True)
            if res is True or res is False:
                return res
        return None

    def model_terms(self) -> Tuple[List[Term], List[Term]]:
        model = set(self.solver.get_model() or [])
        q_terms: List[Term] = []
        f_terms: List[Term] = []
        for m in self.monos:
            qc = 1 if self.qvar[m] in model else 0
            if self.f1[m] in model:
                fc = 1
            elif self.f2[m] in model:
                fc = 2
            else:
                fc = 0
            if qc:
                q_terms.append((m, qc))
            if fc:
                f_terms.append((m, fc))
        return q_terms, f_terms

    def close(self) -> None:
        self.solver.delete()


def terms_to_json(terms: Sequence[Term]) -> List:
    return [[list(exp), coeff] for exp, coeff in terms]


def save_witness(path: str, d: int, profile: Sequence[int], q_terms, f_terms, meta: dict) -> None:
    os.makedirs(os.path.dirname(path) or ".", exist_ok=True)
    payload = {
        "d": d,
        "N": sum(profile),
        "profile": list(profile),
        "q": terms_to_json(q_terms),
        "F": terms_to_json(f_terms),
        "meta": meta,
    }
    with open(path, "w", encoding="utf-8") as fh:
        json.dump(payload, fh, indent=2)
        fh.write("\n")


def load_terms(raw) -> List[Term]:
    return [(tuple(exp), int(coeff)) for exp, coeff in raw]


def search_profile(
    d: int,
    profile: Sequence[int],
    timeout_s: float,
    seed: Optional[dict] = None,
    lift_block: Optional[int] = None,
) -> dict:
    t0 = time.time()
    enc = QuotientSAT(profile, d)
    mode = "free"
    if seed is not None and lift_block is not None:
        # Fix every monomial that does not touch the lifted block to the seed,
        # embedded by exponent 0 on any new coordinate already present in profile.
        seed_profile = tuple(seed["profile"])

        def free_pred(m: Exp) -> bool:
            return m[lift_block] != 0

        # Build seed terms aligned to the new profile: seed monomials keep their
        # exponents on the unlifted coordinates. Caller must pass a seed whose
        # profile matches profile with the lifted coordinate removed or reduced.
        q_seed = []
        f_seed = []
        for exp, coeff in load_terms(seed["q"]):
            q_seed.append((tuple(exp), coeff))
        for exp, coeff in load_terms(seed["F"]):
            f_seed.append((tuple(exp), coeff))
        # Only valid when seed profile length equals current profile length
        # and seed exponents are a prefix embedding. The lift helper prepares that.
        if len(seed_profile) == len(profile):
            enc.assume_seed(q_seed, f_seed, free_pred)
            mode = "lift"
    remaining = max(0.05, timeout_s - (time.time() - t0))
    status = enc.solve(remaining)
    elapsed = time.time() - t0
    result = {
        "d": d,
        "profile": list(profile),
        "N": sum(profile),
        "mode": mode,
        "monomials": len(enc.monos),
        "seconds": round(elapsed, 3),
    }
    if status is True:
        q_terms, f_terms = enc.model_terms()
        bad = violations(profile, q_terms, f_terms)
        result["status"] = "SAT" if not bad else "SAT_INVALID"
        result["violations"] = len(bad)
        result["q"] = terms_to_json(q_terms)
        result["F"] = terms_to_json(f_terms)
    elif status is False:
        result["status"] = "UNSAT"
    else:
        result["status"] = "UNKNOWN"
    enc.close()
    return result


def embed_seed_for_increment(seed: dict, block_index: int) -> dict:
    """Increase one block size by 1. Seed coefficients stay on the same exponents."""
    profile = list(seed["profile"])
    profile[block_index] += 1
    return {
        "d": seed["d"],
        "N": sum(profile),
        "profile": profile,
        "q": seed["q"],
        "F": seed["F"],
    }


def embed_seed_with_singleton(seed: dict) -> dict:
    """Append a singleton block. Seed monomials gain a trailing exponent 0."""
    def lift_terms(raw):
        out = []
        for exp, coeff in raw:
            out.append((list(exp) + [0], coeff))
        return out

    profile = list(seed["profile"]) + [1]
    return {
        "d": seed["d"],
        "N": sum(profile),
        "profile": profile,
        "q": lift_terms(seed["q"]),
        "F": lift_terms(seed["F"]),
    }


def symmetric_seed(d: int, n: int) -> Optional[dict]:
    """Exhaustive symmetric seed: coefficients of e1..ed."""
    if n > 40 and d > 4:
        # Still tiny coefficient space, but evaluation of n up to 80 is fine.
        pass
    coeffs_q = list(range(1, d + 1))
    # Enumerate q in {0,1}^d and F in {0,1,2}^d, constants excluded (degree >= 1 built in).
    best = None
    for qbits in itertools.product([0, 1], repeat=d):
        q_terms = [((k,), qbits[k - 1]) for k in coeffs_q if qbits[k - 1]]
        # Precompute q zeros
        zeros = []
        for w in range(1, n + 1):
            if eval_terms((w,), q_terms, 2) == 0:
                zeros.append(w)
        for fvals in itertools.product([0, 1, 2], repeat=d):
            f_terms = [((k,), fvals[k - 1]) for k in coeffs_q if fvals[k - 1]]
            ok = True
            # weights where q is nonzero are already covered; check q-zeros and also
            # all weights for safety.
            for w in range(1, n + 1):
                if eval_terms((w,), q_terms, 2) == 0 and eval_terms((w,), f_terms, 3) == 0:
                    ok = False
                    break
            if ok:
                best = {
                    "d": d,
                    "N": n,
                    "profile": [n],
                    "q": terms_to_json(q_terms),
                    "F": terms_to_json(f_terms),
                }
                return best
    return best


def two_block_profiles(n: int, max_block: int) -> List[Tuple[int, int]]:
    out = []
    for a in range(1, n // 2 + 1):
        b = n - a
        if a <= max_block and b <= max_block:
            out.append((a, b))
    return out


def three_block_profiles(n: int, max_block: int) -> List[Tuple[int, int, int]]:
    out = []
    for a in range(1, n // 3 + 1):
        for b in range(a, (n - a) // 2 + 1):
            c = n - a - b
            if b <= c <= max_block and c >= 1:
                out.append((a, b, c))
    return out


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--mode", required=True, choices=[
        "calib", "symseed", "twoblock", "threeblock", "lift", "profile",
    ])
    ap.add_argument("--d", type=int, default=0)
    ap.add_argument("--N", type=int, default=0)
    ap.add_argument("--profile", default="")
    ap.add_argument("--timeout", type=float, default=20.0)
    ap.add_argument("--max-block", type=int, default=0)
    ap.add_argument("--seed", default="")
    ap.add_argument("--out", default="")
    ap.add_argument("--log", default="")
    ap.add_argument("--limit", type=int, default=0)
    args = ap.parse_args()

    log_path = args.log
    def emit(obj):
        line = json.dumps(obj, separators=(",", ":"))
        print(line, flush=True)
        if log_path:
            with open(log_path, "a", encoding="utf-8") as fh:
                fh.write(line + "\n")

    if args.mode == "calib":
        # Reproduce the Lean (6,71) record and the known (7,71) obstruction.
        q = [
            ((0, 1), 1), ((0, 2), 1), ((0, 3), 1), ((0, 4), 1), ((0, 5), 1), ((0, 6), 1), ((0, 7), 1),
            ((1, 0), 0), ((1, 1), 1), ((1, 2), 1), ((1, 3), 1), ((1, 4), 1), ((1, 5), 0), ((1, 6), 1),
            ((2, 0), 1), ((2, 1), 0), ((2, 2), 1), ((2, 3), 0), ((2, 4), 1), ((2, 5), 0),
            ((3, 0), 0), ((3, 1), 0), ((3, 2), 1), ((3, 3), 0), ((3, 4), 1),
            ((4, 0), 1), ((4, 1), 0), ((4, 2), 0), ((4, 3), 0),
            ((5, 0), 1), ((5, 1), 1), ((5, 2), 0),
            ((6, 0), 1), ((6, 1), 0),
        ]
        f = [
            ((0, 1), 2), ((0, 2), 0), ((0, 3), 1), ((0, 4), 2), ((0, 5), 2), ((0, 6), 2), ((0, 7), 1),
            ((1, 0), 1), ((1, 1), 2), ((1, 2), 2), ((1, 3), 0), ((1, 4), 0), ((1, 5), 1), ((1, 6), 0),
            ((2, 0), 0), ((2, 1), 2), ((2, 2), 0), ((2, 3), 1), ((2, 4), 2), ((2, 5), 1),
            ((3, 0), 1), ((3, 1), 1), ((3, 2), 0), ((3, 3), 0), ((3, 4), 0),
            ((4, 0), 2), ((4, 1), 2), ((4, 2), 0), ((4, 3), 0),
            ((5, 0), 1), ((5, 1), 1), ((5, 2), 0),
            ((6, 0), 2), ((6, 1), 2),
        ]
        q = [(e, c) for e, c in q if c]
        f = [(e, c) for e, c in f if c]
        bad = violations((6, 71), q, f)
        emit({"calib": "lean_6_71", "violations": len(bad), "classes": 7 * 72 - 1})
        if bad:
            return 1
        sat = search_profile(7, (6, 71), args.timeout)
        emit({"calib": "sat_6_71", "status": sat["status"], "seconds": sat["seconds"], "violations": sat.get("violations")})
        unsat = search_profile(7, (7, 71), args.timeout)
        emit({"calib": "sat_7_71", "status": unsat["status"], "seconds": unsat["seconds"]})
        return 0 if sat["status"] == "SAT" and unsat["status"] == "UNSAT" else 1

    if args.mode == "symseed":
        seed = symmetric_seed(args.d, args.N)
        if seed is None:
            emit({"status": "NO_SYMMETRIC_SEED", "d": args.d, "N": args.N})
            return 1
        bad = violations(seed["profile"], load_terms(seed["q"]), load_terms(seed["F"]))
        seed["violations"] = len(bad)
        emit(seed)
        if args.out:
            save_witness(args.out, args.d, seed["profile"], load_terms(seed["q"]), load_terms(seed["F"]), {"kind": "symmetric"})
        return 0 if not bad else 1

    if args.mode == "profile":
        profile = tuple(int(x) for x in args.profile.split(",") if x)
        res = search_profile(args.d, profile, args.timeout)
        emit({k: res[k] for k in res if k not in ("q", "F")})
        if res["status"] == "SAT" and args.out:
            save_witness(args.out, args.d, profile, load_terms(res["q"]), load_terms(res["F"]), {"mode": "free"})
            return 0
        return 0 if res["status"] != "SAT_INVALID" else 1

    if args.mode == "twoblock":
        max_block = args.max_block or args.N
        found = 0
        for profile in two_block_profiles(args.N, max_block):
            res = search_profile(args.d, profile, args.timeout)
            emit({k: res[k] for k in res if k not in ("q", "F")})
            if res["status"] == "SAT":
                found += 1
                if args.out:
                    path = args.out
                    if os.path.isdir(path) or path.endswith("/"):
                        path = os.path.join(path, f"d{args.d}_n{args.N}_{profile[0]}_{profile[1]}.json")
                    save_witness(path, args.d, profile, load_terms(res["q"]), load_terms(res["F"]), {"mode": "twoblock"})
                # Keep scanning so every capture is recorded, but a capture is success.
            if res["status"] == "SAT_INVALID":
                return 1
        emit({"summary": "twoblock", "d": args.d, "N": args.N, "captures": found})
        return 0

    if args.mode == "threeblock":
        max_block = args.max_block or args.N
        profiles = three_block_profiles(args.N, max_block)
        if args.limit:
            profiles = profiles[: args.limit]
        found = 0
        t_start = time.time()
        for profile in profiles:
            # Leave a margin so the process exits before an external 180s kill
            # with a partial but honest log.
            if time.time() - t_start > 165:
                emit({"summary": "threeblock_partial", "d": args.d, "N": args.N, "captures": found, "stopped": list(profile)})
                return 0
            res = search_profile(args.d, profile, args.timeout)
            emit({k: res[k] for k in res if k not in ("q", "F")})
            if res["status"] == "SAT":
                found += 1
                if args.out:
                    path = os.path.join(args.out, f"d{args.d}_n{args.N}_{'_'.join(map(str, profile))}.json")
                    save_witness(path, args.d, profile, load_terms(res["q"]), load_terms(res["F"]), {"mode": "threeblock"})
            if res["status"] == "SAT_INVALID":
                return 1
        emit({"summary": "threeblock", "d": args.d, "N": args.N, "captures": found, "profiles": len(profiles)})
        return 0

    if args.mode == "lift":
        with open(args.seed, encoding="utf-8") as fh:
            seed = json.load(fh)
        found = 0
        # Single-coordinate lifts: grow each existing block by 1, and append a singleton.
        candidates = []
        for i in range(len(seed["profile"])):
            grown = list(seed["profile"])
            grown[i] += 1
            candidates.append(("grow", i, tuple(grown), seed))
        singleton_seed = embed_seed_with_singleton(seed)
        candidates.append(("singleton", len(seed["profile"]), tuple(singleton_seed["profile"]), singleton_seed))

        for kind, idx, profile, aligned in candidates:
            # First try the warm start that freezes coefficients not touching the new coordinate.
            t0 = time.time()
            enc = QuotientSAT(profile, seed["d"])
            if kind == "grow":
                # Seed exponents remain valid; monomials with positive exponent on the grown
                # block may use the new maximum only if the seed block already allowed
                # that exponent. Coefficients of seed monomials are fixed when the grown
                # exponent equals the old block usage and we freeze monomials that do not
                # increase any exponent on the grown block beyond the seed... Simpler:
                # freeze every monomial whose exponent on the grown block is <= old size
                # AND that monomial existed in the seed support sense: exponent <= old size.
                old_size = seed["profile"][idx]

                def free_pred(m, idx=idx, old_size=old_size):
                    return m[idx] > old_size or True and m[idx] >= 0 and False or m[idx] == old_size + 1 or m[idx] > 0 and False

                # Warm start used below explicitly.
                q_terms = load_terms(aligned["q"] if kind == "singleton" else seed["q"])
                f_terms = load_terms(aligned["F"] if kind == "singleton" else seed["F"])

                def free_grow(m, idx=idx):
                    # Free any monomial that uses the new point, i.e. any positive
                    # exponent on the grown block is allowed to change only when the
                    # exponent could not appear before? The new variable is symmetric
                    # with the block, so EVERY coefficient may need to change.
                    # A stricter warm start freezes the slice in which the new point is 0:
                    # that slice is exactly the seed, and for a symmetric block the
                    # exponent pattern does not separate "new point absent".
                    # So the honest warm start for a symmetric grow is: keep seed
                    # coefficients as the initial assignment only via phase, not hard freeze.
                    return True

                enc.assume_seed(q_terms, f_terms, free_grow)
                # Phase hints: Cadical respects set_phases.
                phases = []
                qmap = {e: c for e, c in q_terms}
                fmap = {e: c for e, c in f_terms}
                for m in enc.monos:
                    phases.append(enc.qvar[m] if qmap.get(m, 0) else -enc.qvar[m])
                    fc = fmap.get(m, 0)
                    phases.append(enc.f1[m] if fc == 1 else -enc.f1[m])
                    phases.append(enc.f2[m] if fc == 2 else -enc.f2[m])
                try:
                    enc.solver.set_phases(phases)
                except Exception:
                    pass
            else:
                q_terms = load_terms(aligned["q"])
                f_terms = load_terms(aligned["F"])

                def free_singleton(m, idx=idx):
                    return m[idx] != 0

                enc.assume_seed(q_terms, f_terms, free_singleton)

            status = enc.solve(args.timeout)
            elapsed = round(time.time() - t0, 3)
            rec = {"lift": kind, "block": idx, "profile": list(profile), "seconds": elapsed}
            if status is True:
                q_out, f_out = enc.model_terms()
                bad = violations(profile, q_out, f_out)
                rec["status"] = "SAT" if not bad else "SAT_INVALID"
                rec["violations"] = len(bad)
                if not bad:
                    found += 1
                    if args.out:
                        path = os.path.join(args.out, f"lift_d{seed['d']}_{kind}_{idx}_{'_'.join(map(str, profile))}.json")
                        save_witness(path, seed["d"], profile, q_out, f_out, {"mode": "lift", "kind": kind})
            elif status is False:
                rec["status"] = "UNSAT"
            else:
                rec["status"] = "UNKNOWN"
            enc.close()
            emit(rec)
            if rec.get("status") == "SAT_INVALID":
                return 1
            # If the frozen singleton lift fails, also try a free solve of the same profile.
            if kind == "singleton" and rec["status"] != "SAT":
                res = search_profile(seed["d"], profile, args.timeout)
                emit({k: res[k] for k in res if k not in ("q", "F")} | {"lift": "singleton_free"})
                if res["status"] == "SAT" and args.out:
                    found += 1
                    path = os.path.join(args.out, f"lift_d{seed['d']}_singleton_free_{'_'.join(map(str, profile))}.json")
                    save_witness(path, seed["d"], profile, load_terms(res["q"]), load_terms(res["F"]), {"mode": "singleton_free"})
        emit({"summary": "lift", "captures": found})
        return 0

    return 2


if __name__ == "__main__":
    sys.exit(main())
