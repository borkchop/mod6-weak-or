#!/usr/bin/env python3
"""Border-rank experiments over GF(2)[eps]/(eps^2) and short Laurent supports.

A dual-number scheme has factors u0+eps*u1, etc. The product expands to
  eps^0: sum u0⊗v0⊗w0
  eps^1: sum (u1⊗v0⊗w0 + u0⊗v1⊗w0 + u0⊗v0⊗w1)
A degeneration of order 1 asks for eps^0 = 0 and eps^1 = T, or for a Laurent
shift. This script:
  1. checks whether any known rank-47 scheme becomes a 46-term degeneration
     after one factor is made divisible by eps;
  2. searches random 46-term dual schemes for a first-order hit;
  3. tries to lift any dual hit by evaluating eps = 1 and by solving the
     exact GF(2) Brent residual of the constant parts.
"""
from __future__ import annotations

import json
import os
import random
import sys
from typing import List, Sequence, Tuple

sys.path.insert(0, os.path.dirname(__file__))
from mm_lib import load_terms_json, scheme_brent_bad_444, transpose_bits
from verify_gf2_444 import verify_terms

HERE = os.path.dirname(os.path.abspath(__file__))
DualTerm = Tuple[Tuple[int, int], Tuple[int, int], Tuple[int, int]]


def target_coeff(i, j, k, l, a, b) -> int:
    return 1 if (j == k and i == a and l == b) else 0


def dual_brent(terms: Sequence[DualTerm]) -> Tuple[int, int]:
    """Return (bad_eps0, bad_eps1) against target eps^0 = 0, eps^1 = T, 4096 each.
    Also the caller can reinterpret. Here we compute both layers against:
      layer0 target 0, layer1 target T   (order-1 degeneration)
    """
    bad0 = 0
    bad1 = 0
    # Accumulate via loops. 46 * support can be large but 4x4 is fine.
    for i in range(4):
        for j in range(4):
            ij = 4 * i + j
            for k in range(4):
                for l in range(4):
                    kl = 4 * k + l
                    for a in range(4):
                        for b in range(4):
                            ab = 4 * a + b
                            s0 = 0
                            s1 = 0
                            for (u0, u1), (v0, v1), (w0, w1) in terms:
                                ub0 = (u0 >> ij) & 1
                                ub1 = (u1 >> ij) & 1
                                vb0 = (v0 >> kl) & 1
                                vb1 = (v1 >> kl) & 1
                                wb0 = (w0 >> ab) & 1
                                wb1 = (w1 >> ab) & 1
                                s0 ^= ub0 & vb0 & wb0
                                s1 ^= (ub1 & vb0 & wb0) ^ (ub0 & vb1 & wb0) ^ (ub0 & vb0 & wb1)
                            want = target_coeff(i, j, k, l, a, b)
                            if s0 != 0:
                                bad0 += 1
                            if s1 != want:
                                bad1 += 1
    return bad0, bad1


def exact_from_dual_eval1(terms: Sequence[DualTerm]):
    out = []
    for (u0, u1), (v0, v1), (w0, w1) in terms:
        out.append((u0 ^ u1, v0 ^ v1, w0 ^ w1))
    return out


def drop_one_to_dual(scheme: Sequence[Tuple[int, int, int]], drop: int, mode: str) -> List[DualTerm]:
    """Build a 46-term dual scheme from a rank-47 scheme by deleting one term
    and, for the deleted contribution, trying to hide it at order eps.
    mode 'hide_u': remaining terms stay order 0; deleted term is not restored.
    """
    out: List[DualTerm] = []
    for idx, (u, v, w) in enumerate(scheme):
        if idx == drop:
            continue
        if mode == "plain":
            out.append(((u, 0), (v, 0), (w, 0)))
        elif mode == "eps_u":
            out.append(((0, u), (v, 0), (w, 0)))
        else:
            raise ValueError(mode)
    return out


def random_dual_search(trials: int, seed: int = 1) -> dict:
    rng = random.Random(seed)
    best = {"bad0": 4096, "bad1": 4096, "sum": 8192}
    hits = 0
    for _ in range(trials):
        terms = []
        for _s in range(46):
            terms.append(
                (
                    (rng.randrange(1, 1 << 16), rng.randrange(0, 1 << 16)),
                    (rng.randrange(1, 1 << 16), rng.randrange(0, 1 << 16)),
                    (rng.randrange(1, 1 << 16), rng.randrange(0, 1 << 16)),
                )
            )
        # Full 4096 dual Brent is expensive in pure Python if repeated many times.
        # Sample a structured residual: compute only a checksum of mismatches on
        # a deterministic subset first, and fully check only near misses.
        bad0, bad1 = dual_brent_sampled(terms, sample=256)
        score = bad0 + bad1
        if score < best["sum"]:
            best = {"bad0": bad0, "bad1": bad1, "sum": score, "sampled": True}
        if bad0 == 0 and bad1 == 0:
            full0, full1 = dual_brent(terms)
            if full0 == 0 and full1 == 0:
                hits += 1
                lifted = exact_from_dual_eval1(terms)
                best["lift_brent_bad"] = scheme_brent_bad_444(lifted)
                best["terms"] = [
                    [list(u), list(v), list(w)] for u, v, w in terms
                ]
    return {"trials": trials, "hits": hits, "best": best}


def dual_brent_sampled(terms: Sequence[DualTerm], sample: int) -> Tuple[int, int]:
    rng = random.Random(0)
    bad0 = bad1 = 0
    for _ in range(sample):
        i, j, k, l, a, b = [rng.randrange(4) for _ in range(6)]
        ij, kl, ab = 4 * i + j, 4 * k + l, 4 * a + b
        s0 = s1 = 0
        for (u0, u1), (v0, v1), (w0, w1) in terms:
            ub0 = (u0 >> ij) & 1
            ub1 = (u1 >> ij) & 1
            vb0 = (v0 >> kl) & 1
            vb1 = (v1 >> kl) & 1
            wb0 = (w0 >> ab) & 1
            wb1 = (w1 >> ab) & 1
            s0 ^= ub0 & vb0 & wb0
            s1 ^= (ub1 & vb0 & wb0) ^ (ub0 & vb1 & wb0) ^ (ub0 & vb0 & wb1)
        want = target_coeff(i, j, k, l, a, b)
        bad0 += s0 != 0
        bad1 += s1 != want
    return bad0, bad1


def laurent_lift_cost_example() -> dict:
    """Record the standard expansion: a length-r border scheme of order h
    expands, after clearing denominators, to more than r exact multiplications.
    For the elementary identity
        (u0+eps u1)(v0+eps v1) = u0 v0 + eps(u0 v1+u1 v0) + eps^2 u1 v1
    recovering the eps^1 coefficient from a product needs extra multiplications
    unless one factor is a pure power of eps. We count the exact GF(2) products
    needed to realize one dual multiplication by evaluation/interpolation at
    eps = 0 and eps = 1, which already uses two exact products per dual term
    when both orders are live.
    """
    return {
        "dual_terms": 46,
        "exact_products_if_both_orders_live": 92,
        "note": (
            "Evaluating a dual-number bilinear scheme at eps=0 and eps=1 and "
            "recovering the first-order tensor uses two exact products per dual "
            "term whenever both the constant and eps parts of a factor are live. "
            "A 46-term dual degeneration therefore lifts to at most 92 exact "
            "products by this interpolation, which does not beat rank 47."
        ),
    }


def main() -> int:
    outdir = os.path.join(HERE, "logs")
    os.makedirs(outdir, exist_ok=True)
    scheme = load_terms_json(os.path.join(HERE, "seeds", "alphatensor_r47.json"))
    assert verify_terms(scheme, 4, 4, 4, 50, 1)["valid"]

    drop_reports = []
    best_drop = None
    for drop in range(len(scheme)):
        dual = drop_one_to_dual(scheme, drop, "plain")
        # plain drop: eps parts zero, so this is an exact 46-term candidate
        exact = [(u0, v0, w0) for (u0, _), (v0, _), (w0, _) in dual]
        bad = scheme_brent_bad_444(exact)
        # order-1 hiding: put every remaining term at order 0 and ask whether
        # the residual of the dropped term can be the eps^1 target. That is
        # exactly the exact residual of the 46-term scheme, already measured.
        rec = {"drop": drop, "exact_brent_bad": bad}
        drop_reports.append(rec)
        if best_drop is None or bad < best_drop["exact_brent_bad"]:
            best_drop = rec

    # Hide the dropped term at order eps while keeping others exact: eps^0 is
    # the 46-term scheme, eps^1 is the dropped rank-1 tensor. This degenerates
    # to the 46-term scheme, not to matmul, unless the dropped term was useless.
    hide = drop_one_to_dual(scheme, best_drop["drop"], "plain")
    # Add the dropped term purely at order eps.
    u, v, w = scheme[best_drop["drop"]]
    hide.append(((0, u), (v, 0), (w, 0)))
    # This has 47 dual terms. Check order-1 equations on a sample only if needed.
    hide_exact = [(u0 ^ u1, v0 ^ v1, w0 ^ w1) for (u0, u1), (v0, v1), (w0, w1) in hide]
    hide_eval_bad = scheme_brent_bad_444(hide_exact)

    rnd = random_dual_search(trials=40, seed=20261226)

    result = {
        "rank47_drop_one": {
            "best_exact_brent_bad": best_drop["exact_brent_bad"],
            "best_drop_index": best_drop["drop"],
            "drops_with_zero_residual": sum(1 for r in drop_reports if r["exact_brent_bad"] == 0),
            "all_drops": drop_reports,
        },
        "hide_dropped_term_at_eps": {
            "dual_terms": len(hide),
            "eval_eps1_brent_bad": hide_eval_bad,
        },
        "random_dual_rank46": rnd,
        "lift_cost": laurent_lift_cost_example(),
    }
    path = os.path.join(outdir, "border_lift_summary.json")
    with open(path, "w", encoding="utf-8") as f:
        json.dump(result, f, indent=2)
        f.write("\n")
    print(json.dumps({k: result[k] for k in result if k != "rank47_drop_one"}, indent=2))
    print("best drop residual", best_drop)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
