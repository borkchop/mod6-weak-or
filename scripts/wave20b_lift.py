#!/usr/bin/env python3
"""Warm-start and one-sided repairs from a verified block witness.

The quotient encoder is the same direct count-vector SAT as wave20b_search.py.
Lifts never build a CEGIS master: the seed slice is either frozen or used only
as a phase hint, and the added coordinate contributes a sparse set of monomials.
"""

from __future__ import annotations

import argparse
import json
import os
import sys
import time

from pysat.solvers import Cadical195, CryptoMinisat

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from wave20b_search import (  # noqa: E402
    QuotientSAT,
    load_terms,
    save_witness,
    terms_to_json,
    violations,
)


def phases_from_seed(enc: QuotientSAT, q_terms, f_terms):
    qmap = {tuple(e): c for e, c in q_terms}
    fmap = {tuple(e): c for e, c in f_terms}
    phases = []
    for m in enc.monos:
        phases.append(enc.qvar[m] if qmap.get(m, 0) else -enc.qvar[m])
        fc = fmap.get(m, 0)
        phases.append(enc.f1[m] if fc == 1 else -enc.f1[m])
        phases.append(enc.f2[m] if fc == 2 else -enc.f2[m])
    return phases


def solve_cadical(enc: QuotientSAT, timeout_s: float):
    deadline = time.time() + timeout_s
    while time.time() < deadline:
        enc.solver.conf_budget(150000)
        res = enc.solver.solve_limited(expect_interrupt=True)
        if res is True or res is False:
            return res
        try:
            enc.solver.clear_interrupt()
        except Exception:
            pass
    return None


def pin_q_zero(enc: QuotientSAT, pred) -> None:
    for m in enc.monos:
        if pred(m):
            enc.solver.add_clause([-enc.qvar[m]])


def pin_f_zero(enc: QuotientSAT, pred) -> None:
    for m in enc.monos:
        if pred(m):
            enc.solver.add_clause([-enc.f1[m]])
            enc.solver.add_clause([-enc.f2[m]])


def attempt(profile, degree, timeout_s, seed_q, seed_f, frozen_pred, zero_new_q, zero_new_f, label):
    """frozen_pred(m) is true on seed-slice monomials, which stay fixed.

    New monomials stay free unless zero_new_q or zero_new_f pins that side to 0.
    """
    t0 = time.time()
    enc = QuotientSAT(profile, degree)
    q_terms = load_terms(seed_q)
    f_terms = load_terms(seed_f)
    if frozen_pred is not None:
        enc.assume_seed(q_terms, f_terms, lambda m: not frozen_pred(m))
        if zero_new_q:
            pin_q_zero(enc, lambda m: not frozen_pred(m))
        if zero_new_f:
            pin_f_zero(enc, lambda m: not frozen_pred(m))
    try:
        enc.solver.set_phases(phases_from_seed(enc, q_terms, f_terms))
    except Exception:
        pass
    status = solve_cadical(enc, timeout_s)
    rec = {
        "label": label,
        "profile": list(profile),
        "seconds": round(time.time() - t0, 3),
        "freeze": frozen_pred is not None,
        "fix_q": zero_new_q,
        "fix_f": zero_new_f,
    }
    witness = None
    if status is True:
        q_out, f_out = enc.model_terms()
        bad = violations(profile, q_out, f_out)
        rec["status"] = "SAT" if not bad else "SAT_INVALID"
        rec["violations"] = len(bad)
        if not bad:
            witness = (q_out, f_out)
    elif status is False:
        rec["status"] = "UNSAT"
    else:
        rec["status"] = "UNKNOWN"
    enc.close()
    return rec, witness


def align_grow(seed, index):
    profile = list(seed["profile"])
    profile[index] += 1
    return profile, seed["q"], seed["F"]


def align_singleton(seed):
    profile = list(seed["profile"]) + [1]

    def lift(raw):
        return [[list(exp) + [0], coeff] for exp, coeff in raw]

    return profile, lift(seed["q"]), lift(seed["F"])


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--seed", required=True)
    ap.add_argument("--timeout", type=float, default=20.0)
    ap.add_argument("--out", required=True)
    ap.add_argument("--log", default="")
    ap.add_argument("--singleton-only", action="store_true")
    args = ap.parse_args()

    with open(args.seed, encoding="utf-8") as fh:
        seed = json.load(fh)
    if "F" not in seed and "b" in seed:
        seed["F"] = seed["b"]

    def emit(obj):
        line = json.dumps(obj, separators=(",", ":"))
        print(line, flush=True)
        if args.log:
            with open(args.log, "a", encoding="utf-8") as fh:
                fh.write(line + "\n")

    captures = 0
    jobs = []
    if not args.singleton_only:
        for i in range(len(seed["profile"])):
            profile, q, f = align_grow(seed, i)
            jobs.append(("grow_phase", i, profile, q, f, None, False, False))
    profile, q, f = align_singleton(seed)
    new_index = len(profile) - 1
    # Freeze every coefficient whose singleton exponent is 0: that slice is the seed.
    jobs.append(("singleton_freeze", new_index, profile, q, f, lambda m, k=new_index: m[k] == 0, False, False))
    jobs.append(("singleton_fix_q", new_index, profile, q, f, lambda m, k=new_index: m[k] == 0, True, False))
    jobs.append(("singleton_fix_f", new_index, profile, q, f, lambda m, k=new_index: m[k] == 0, False, True))
    jobs.append(("singleton_phase", new_index, profile, q, f, None, False, False))

    t_start = time.time()
    for label, idx, profile, q, f, freeze, fix_q, fix_f in jobs:
        if time.time() - t_start > 165:
            emit({"summary": "lift_partial", "captures": captures})
            return 0
        rec, witness = attempt(profile, seed["d"], args.timeout, q, f, freeze, fix_q, fix_f, f"{label}:{idx}")
        emit(rec)
        if rec["status"] == "SAT_INVALID":
            return 1
        if witness is not None:
            captures += 1
            path = os.path.join(args.out, f"lift_{label}_{'_'.join(map(str, profile))}.json")
            save_witness(path, seed["d"], profile, witness[0], witness[1], {"mode": label, "seed": args.seed})
            emit({"capture": path, "profile": list(profile), "N": sum(profile)})
    emit({"summary": "lift", "captures": captures})
    return 0


if __name__ == "__main__":
    sys.exit(main())
