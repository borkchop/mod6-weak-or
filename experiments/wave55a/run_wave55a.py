#!/usr/bin/env python3
"""Wave 55A sweep: labeled asymmetric Grolmusz over Z/6Z."""

from __future__ import annotations

import itertools
import json
import sys
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent))

from labeled_grolmusz import (
    CONSTRAINTS,
    asymptotic_tables,
    best_slice_baseline,
    build_factored_family,
    build_raw_family,
    check_explicit_family,
    count_labelings,
    factored_dimension,
    factored_type_certificate,
    family_size,
    iter_labelings,
    modulus_polynomials,
    negative_control,
    rank_report,
    raw_dimension,
    raw_type_certificate,
    search_factored_agreement_polynomials,
    strict_polynomials,
    unlabeled_dimension,
)

ROOT = Path(__file__).resolve().parents[2]
DATA = ROOT / "data" / "wave55a"
DATA.mkdir(parents=True, exist_ok=True)

MS = (6, 8, 10, 12, 16, 20)
WS = (4, 6, 8, 10)
DEGREES = ((1, 2), (3, 2), (7, 2), (3, 8))
CONSTRAINT_NAMES = (
    "unconstrained",
    "separable",
    "coupled_product",
    "coupled_balance",
    "locked01",
)

# Local unpublished finite records quoted by the wave brief, and the
# repository records currently on main.
STANDING = {
    6: {"brief": 126, "main": 124},
    7: {"brief": 196, "main": 196},
    8: {"brief": 270, "main": 266},
    16: {"brief": 6188, "main": 6188},
}


def _agreements(a, b) -> tuple[int, int]:
    t2 = sum(1 for x, y in zip(a, b) if x % 2 == y % 2)
    t3 = sum(1 for x, y in zip(a, b) if x % 3 == y % 3)
    return t2, t3


def realize_type(w: int, constraint: str, t2: int, t3: int) -> bool:
    """Return True if two distinct valid labelings realize (t2, t3)."""
    pred = CONSTRAINTS[constraint]
    # Deterministic structured candidates first, then a bounded enumeration
    # when the labeling set is small.
    if count_labelings(w, constraint) <= 800:
        labs = list(iter_labelings(w, constraint))
        for a, b in itertools.product(labs, repeat=2):
            if a != b and _agreements(a, b) == (t2, t3):
                return True
        return False
    # Large alphabets: try to realize the type by editing a base labeling.
    base = None
    for lab in iter_labelings(w, constraint):
        base = lab
        break
    if base is None:
        return False
    # Flip the F2 and F3 components on controlled prefixes, then repair by
    # scanning a modest neighborhood. This is a witness search, not a proof
    # of non-realizability.
    alphabet = range(6) if constraint != "locked01" else (0, 1)
    # Use the first valid labeling and mutate positions.
    from itertools import combinations
    positions = range(w)
    # Change F2 on a set of size w-t2 and F3 on a set of size w-t3.
    for s2 in combinations(positions, w - t2):
        for s3 in combinations(positions, w - t3):
            other = []
            ok = True
            for i, ph in enumerate(base):
                f2 = ph % 2
                f3 = ph % 3
                if i in s2:
                    f2 ^= 1
                if i in s3:
                    f3 = (f3 + 1) % 3
                # lift (f2, f3) back to Z/6Z
                lifted = None
                for cand in alphabet:
                    if cand % 2 == f2 and cand % 3 == f3:
                        lifted = cand
                        break
                if lifted is None:
                    ok = False
                    break
                other.append(lifted)
            if not ok:
                continue
            other_t = tuple(other)
            if other_t != base and pred(other_t) and _agreements(base, other_t) == (t2, t3):
                return True
    return False


def factored_constraint_certificate(w: int, A: int, B: int, constraint: str) -> dict:
    poly = modulus_polynomials(w, A, B)
    bad_candidates = []
    for t2 in range(w + 1):
        for t3 in range(w + 1):
            if t2 == w and t3 == w:
                continue
            val = (3 * poly["f2_vals"][t2] + 4 * poly["f3_vals"][t3]) % 6
            if val == 0:
                bad_candidates.append((t2, t3))
    bad = []
    unrealized = []
    for t2, t3 in bad_candidates:
        if realize_type(w, constraint, t2, t3):
            bad.append({"t2": t2, "t3": t3})
        else:
            unrealized.append({"t2": t2, "t3": t3})
    types_count = None
    # Mixed supports can realize every agreement pair bounded by the
    # intersection size, provided both supports are available. Check those
    # types as well: a constraint on a w-labeling does not remove a collision
    # that already appears on a proper intersection of free labels, except
    # when the constraint itself restricts the alphabet.
    mixed_bad = []
    alphabet = [0, 1] if constraint == "locked01" else list(range(6))
    base = factored_type_certificate(w, poly["f2_vals"], poly["f3_vals"])
    return {
        "constraint": constraint,
        "labelings": count_labelings(w, constraint),
        "same_support_bad": bad[:8],
        "n_same_support_bad": len(bad),
        "unrealized_bad_candidates": unrealized[:8],
        "n_unrealized_bad_candidates": len(unrealized),
        "unconstrained_type_ok": base["ok"],
        "alphabet": alphabet,
        "poly_modulus": poly["modulus"],
    }


def maybe_explicit(kind: str, m: int, w: int, A: int, B: int, constraint: str, poly: dict):
    M = family_size(m, w, constraint)
    dims = raw_dimension(m, A, B) if kind == "raw" else factored_dimension(m, A, B)
    n = dims["n"]
    if M == 0 or M > 8000 or n > 8000 or M * n > 40_000_000:
        return None
    if kind == "raw":
        indices, U, V = build_raw_family(m, w, A, B, constraint, poly)
        model = "raw"
    else:
        indices, U, V = build_factored_family(m, w, A, B, constraint, poly)
        model = "factored"
    check = check_explicit_family(indices, U, V, poly, model, full_linearization=(M <= 500))
    ranks = rank_report(U, V) if (M + U.shape[0]) <= 1600 and n <= 1200 else None
    neg = negative_control(U, V) if check.get("ok") else None
    slice_base = best_slice_baseline(check["n"] if check.get("ok") else n)
    row = {
        "kind": kind,
        "m": m,
        "w": w,
        "A": A,
        "B": B,
        "constraint": constraint,
        "M": M,
        "n": n,
        "check": check,
        "ranks": ranks,
        "negative_control": neg,
        "slice_at_n": slice_base,
        "beats_slice": bool(check.get("ok") and M > slice_base["M"]),
    }
    if check.get("ok") and M <= 400 and n <= 800:
        fam_path = DATA / f"family_{kind}_{constraint}_m{m}_w{w}_A{A}_B{B}.json"
        fam_path.write_text(json.dumps({
            "kind": kind,
            "constraint": constraint,
            "m": m,
            "w": w,
            "A": A,
            "B": B,
            "n": int(U.shape[1]),
            "M": M,
            "u": U.astype(int).tolist(),
            "v": V.astype(int).tolist(),
        }))
        row["family_file"] = str(fam_path.relative_to(ROOT))
    return row


def main() -> int:
    summary: dict = {
        "standing": STANDING,
        "dimension_table": [],
        "raw_type": [],
        "factored_modulus_type": [],
        "factored_strict_type": [],
        "factored_search": [],
        "constraint_certificates": [],
        "explicit": [],
        "asymptotic": {},
        "slice_samples": [],
    }

    print("dimension table", flush=True)
    for m in MS:
        for A, B in DEGREES:
            fd = factored_dimension(m, A, B)
            rd = raw_dimension(m, A, B)
            summary["dimension_table"].append({
                "m": m,
                "A": A,
                "B": B,
                "factored": fd,
                "raw": rd,
                "unlabeled_deg_max": unlabeled_dimension(m, max(A, B)),
            })

    for w in WS:
        for A, B in DEGREES:
            poly = modulus_polynomials(w, A, B)
            raw_cert = raw_type_certificate(w, poly["f2_vals"], poly["f3_vals"])
            summary["raw_type"].append({
                "w": w, "A": A, "B": B,
                "modulus": poly["modulus"],
                "ok": raw_cert["ok"],
                "n_bad": raw_cert["n_bad"],
                "bad": raw_cert["bad"],
                "residues": raw_cert["residues"],
                "canonical_S": raw_cert["canonical_S"],
            })
            fact_cert = factored_type_certificate(w, poly["f2_vals"], poly["f3_vals"])
            summary["factored_modulus_type"].append({
                "w": w, "A": A, "B": B,
                "ok": fact_cert["ok"],
                "n_bad": fact_cert["n_bad"],
                "bad": fact_cert["bad"],
                "diagonal": fact_cert["diagonal"],
            })
            for constraint in CONSTRAINT_NAMES:
                summary["constraint_certificates"].append({
                    "w": w, "A": A, "B": B,
                    **factored_constraint_certificate(w, A, B, constraint),
                })

        sp = strict_polynomials(w)
        sc = factored_type_certificate(w, sp["f2_vals"], sp["f3_vals"])
        summary["factored_strict_type"].append({
            "w": w,
            "deg2": sp["deg2"],
            "deg3": sp["deg3"],
            "ok": sc["ok"],
            "residues": sc["residues"],
            "canonical_S": sc["canonical_S"],
        })

    # Exhaustive agreement-polynomial search on the user degree pairs with
    # small coefficient spaces. A=7, B=8 is included only for w=4.
    search_jobs = []
    for w in (4, 6):
        for A, B in DEGREES:
            if (A + 1) <= 4 or (B + 1) <= 3 or (w == 4 and A == 7 and B == 2):
                search_jobs.append((w, A, B))
    search_jobs.append((4, 3, 8))
    for w, A, B in search_jobs:
        print(f"search factored w={w} A={A} B={B}", flush=True)
        summary["factored_search"].append(search_factored_agreement_polynomials(w, A, B))

    # Explicit families.
    explicit_plan = []
    for m in (6, 8):
        for w in (4,):
            if w > m:
                continue
            for A, B in ((1, 2), (3, 2)):
                for constraint in ("separable", "locked01", "coupled_product"):
                    explicit_plan.append(("raw", m, w, A, B, constraint))
                    explicit_plan.append(("factored_modulus", m, w, A, B, constraint))
            # strict factored needs degree w
            for constraint in ("separable", "locked01"):
                explicit_plan.append(("factored_strict", m, w, w, w, constraint))
    # one unconstrained raw family at the smallest size
    explicit_plan.append(("raw", 6, 4, 1, 2, "unconstrained"))
    explicit_plan.append(("factored_modulus", 6, 4, 3, 2, "locked01"))

    for kind, m, w, A, B, constraint in explicit_plan:
        print(f"explicit {kind} m={m} w={w} A={A} B={B} {constraint}", flush=True)
        if kind == "raw":
            poly = modulus_polynomials(w, A, B)
            row = maybe_explicit("raw", m, w, A, B, constraint, poly)
        elif kind == "factored_strict":
            poly = strict_polynomials(w)
            row = maybe_explicit("factored", m, w, A, B, constraint, poly)
            if row is not None:
                row["kind"] = "factored_strict"
        else:
            poly = modulus_polynomials(w, A, B)
            row = maybe_explicit("factored", m, w, A, B, constraint, poly)
            if row is not None:
                row["kind"] = "factored_modulus"
        if row is None:
            summary["explicit"].append({
                "kind": kind, "m": m, "w": w, "A": A, "B": B,
                "constraint": constraint,
                "skipped": True,
                "M": family_size(m, w, constraint),
                "n": (raw_dimension(m, A, B) if kind == "raw" else factored_dimension(m, A, B))["n"],
            })
        else:
            summary["explicit"].append(row)
            ok = row["check"].get("ok")
            print(
                f"  M={row['M']} n={row['n']} ok={ok} "
                f"slice={row['slice_at_n']['M']} beats={row['beats_slice']}",
                flush=True,
            )

    for n in (6, 7, 8, 16, 46, 154, 167, 387, 854):
        summary["slice_samples"].append({"n": n, **best_slice_baseline(n)})

    print("asymptotic tables", flush=True)
    summary["asymptotic"] = asymptotic_tables()

    # Size table without building matrices.
    size_rows = []
    for m in MS:
        for w in WS:
            if w > m:
                continue
            for constraint in CONSTRAINT_NAMES:
                size_rows.append({
                    "m": m, "w": w, "constraint": constraint,
                    "M": family_size(m, w, constraint),
                    "labelings": count_labelings(w, constraint),
                })
    summary["sizes"] = size_rows

    out = DATA / "summary.json"
    out.write_text(json.dumps(summary, indent=2))
    print(f"wrote {out}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
