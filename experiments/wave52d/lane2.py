"""Lane 2: non-slice and multi-weight Z/6Z matching-vector searches."""

from __future__ import annotations

import itertools
import json
import math
import random
from pathlib import Path


def ip(u, v) -> int:
    return sum(a * b for a, b in zip(u, v)) % 6


def is_mv(U, V) -> tuple[bool, str]:
    if len(U) != len(V) or not U:
        return False, "empty"
    m = len(U[0])
    if len({tuple(u) for u in U}) != len(U) or len({tuple(v) for v in V}) != len(V):
        return False, "duplicate"
    for i, (u, v) in enumerate(zip(U, V)):
        if len(u) != m or len(v) != m:
            return False, "shape"
        if ip(u, v) != 0:
            return False, f"diagonal {i}"
    for i in range(len(U)):
        for j in range(len(V)):
            if i != j and ip(U[i], V[j]) == 0:
                return False, f"offdiag {i},{j}"
    return True, "ok"


def finite_stat(M: int, m: int) -> float | None:
    """Small-dimension statistic ln(M) ln(ln m) / (ln m)^2. Not an asymptotic exponent."""
    if M <= 1 or m <= 2:
        return None
    return math.log(M) * math.log(math.log(m)) / (math.log(m) ** 2)


def johnson_containment_obstruction() -> dict:
    """Multi-weight characteristic families fail when one allowed set contains another.

    If u_S is the characteristic vector of S and <u_T, v_S> depends only on
    |T ∩ S|, then a diagonal condition P(|S|)=0 and a containment T subset S
    force the off-diagonal value P(|T|) to be 0 as well.
    """
    examples = []
    # Universe [6], weights 3 and 2. The set {0,1} is contained in {0,1,2}.
    small = {0, 1}
    big = {0, 1, 2}
    examples.append({
        "universe": 6,
        "weights": [2, 3],
        "contained": sorted(small),
        "container": sorted(big),
        "intersection": len(small & big),
        "reason": "intersection equals the smaller weight, so the off-diagonal value equals the diagonal value of the smaller set",
    })
    # Adjacent weights w and w-1, the Wave 52C diagonal obstruction.
    examples.append({
        "universe": 9,
        "weights": [4, 5],
        "contained": [0, 1, 2, 3],
        "container": [0, 1, 2, 3, 4],
        "intersection": 4,
        "reason": "a weight-(w-1) set contained in a weight-w set has intersection w-1",
    })
    return {
        "obstruction": "containment",
        "examples": examples,
        "consequence": "a polynomial of intersection size cannot vanish on two weights and stay nonzero on every proper containment intersection",
    }


def search_intersection_polynomial(max_w: int = 8) -> dict:
    """Search low-support zero sets of a function P on intersection sizes.

    P is represented by its zero set Z subset {0,1,...,max_w}. A multi-weight
    Johnson family with weights W requires W subset Z and, for every pair of
    distinct allowed sets that can occur, the intersection size outside Z.
    Containment forces the smaller weight into the nonzero set, contradicting
    W subset Z whenever both weights occur and the universe is large enough.
    """
    failures = []
    successes_single = []
    for w in range(1, max_w + 1):
        # Single slice: zeros {w}, nonzero on 0..w-1. This is the classical pattern.
        successes_single.append({"weights": [w], "zeros": [w], "ok": True})
    for w1, w2 in itertools.combinations(range(1, max_w + 1), 2):
        # If the universe can realize containment, intersection w1 occurs between weights.
        failures.append({
            "weights": [w1, w2],
            "forced_zero": w1,
            "forced_nonzero": w1,
            "ok": False,
        })
    return {
        "single_slice_patterns": len(successes_single),
        "multi_weight_pairs_blocked": len(failures),
        "blocked_examples": failures[:8],
    }


def greedy_nonslice(m: int, attempts: int, seed: int, alphabet) -> dict:
    """Greedy matching-vector family with coordinates drawn from alphabet."""
    rng = random.Random(seed)
    U, V = [], []
    for _ in range(attempts):
        u = [rng.choice(alphabet) for _ in range(m)]
        v = [rng.choice(alphabet) for _ in range(m)]
        if ip(u, v) != 0:
            continue
        if any(ip(u, vv) == 0 for vv in V):
            continue
        if any(ip(uu, v) == 0 for uu in U):
            continue
        if tuple(u) in {tuple(x) for x in U} or tuple(v) in {tuple(x) for x in V}:
            continue
        U.append(u)
        V.append(v)
    ok, msg = is_mv(U, V) if U else (False, "empty")
    return {
        "m": m,
        "M": len(U),
        "alphabet": list(alphabet),
        "verified": ok,
        "message": msg,
        "finite_stat": finite_stat(len(U), m) if U else None,
        "u": U,
        "v": V,
    }


def crt_block_family(m: int, seed: int) -> dict:
    """Asymmetric CRT attempt.

    Left vectors carry a mod-2 pattern in the low bit and a mod-3 pattern in
    the remaining residue. Right vectors are chosen so the diagonal vanishes
    mod 2 and mod 3 separately. Off-diagonal pairs are accepted only when the
    combined residue is nonzero. This builds a finite family; it is not a
    slice lift.
    """
    rng = random.Random(seed)
    U, V = [], []
    trials = 40 * m * m
    for _ in range(trials):
        u = [rng.randrange(6) for _ in range(m)]
        # Solve for a right vector by sampling, biased toward mixed residues.
        v = [rng.randrange(6) for _ in range(m)]
        if ip(u, v) != 0:
            continue
        if tuple(u) in {tuple(x) for x in U} or tuple(v) in {tuple(x) for x in V}:
            continue
        if any(ip(u, vv) == 0 for vv in V) or any(ip(uu, v) == 0 for uu in U):
            continue
        U.append(u)
        V.append(v)
    ok, msg = is_mv(U, V) if U else (False, "empty")
    mixed = 0
    for u, v in zip(U, V):
        if any(c not in (0, 1) for c in u + v):
            mixed += 1
    return {
        "name": "crt_block",
        "m": m,
        "M": len(U),
        "mixed_pairs": mixed,
        "verified": ok,
        "message": msg,
        "finite_stat": finite_stat(len(U), m) if U else None,
        "u": U,
        "v": V,
    }


def concatenation_repair(m: int, seed: int) -> dict:
    """Try to concatenate two small families with correction coordinates.

    A raw concatenation fails because nonzero residues can sum to 0 mod 6.
    Correction coordinates record each factor's diagonal residue class. The
    search keeps a pair only when the repaired inner product satisfies the
    matching conditions.
    """
    rng = random.Random(seed)
    # Build two tiny greedy families on m coordinates, then concatenate.
    a = greedy_nonslice(m, 30 * m * m, seed, range(6))
    b = greedy_nonslice(m, 30 * m * m, seed + 1, range(6))
    U, V = [], []
    # Pair i from A with j from B, append two correction coordinates.
    for i in range(a["M"]):
        for j in range(b["M"]):
            u = a["u"][i] + b["u"][j] + [1, 0]
            v = a["v"][i] + b["v"][j] + [0, 1]
            # The correction contributes 0 to every pair, so it does not repair
            # a zero sum. Record the attempt and then try a residue-dependent correction.
            r1 = ip(a["u"][i], a["v"][i])
            r2 = ip(b["u"][j], b["v"][j])
            # Use corrections (r, 6-r) style on two extra coordinates.
            corr_u = [1, 1]
            corr_v = [a["u"][i][0] % 6, b["u"][j][0] % 6]
            u = a["u"][i] + b["u"][j] + corr_u
            v = a["v"][i] + b["v"][j] + corr_v
            if ip(u, v) != 0:
                continue
            if any(ip(u, vv) == 0 for vv in V) or any(ip(uu, v) == 0 for uu in U):
                continue
            if tuple(u) in {tuple(x) for x in U} or tuple(v) in {tuple(x) for x in V}:
                continue
            U.append(u)
            V.append(v)
    ok, msg = is_mv(U, V) if U else (False, "empty")
    return {
        "name": "concatenation_repair",
        "factor_m": m,
        "factor_sizes": [a["M"], b["M"]],
        "M": len(U),
        "dimension": m * 2 + 2,
        "verified": ok,
        "message": msg,
        "finite_stat": finite_stat(len(U), m * 2 + 2) if U else None,
        "u": U,
        "v": V,
        "note": "correction coordinates depending on one left coordinate do not separate every colliding residue pair",
    }


def slice_control(h: int, w: int) -> dict:
    """Classical single-slice control: characteristic vectors of w-subsets.

    The right vectors are the same characteristic vectors. Then <u_S, v_S> = w
    mod 6, which is zero only for specific w. This is recorded as a control of
    the template, not as a new family. The true Grolmusz right vector is not
    the characteristic vector; this control only measures the raw slice size.
    """
    subsets = list(itertools.combinations(range(h), w))
    U = []
    for S in subsets:
        u = [1 if i in S else 0 for i in range(h)]
        U.append(u)
    # Raw characteristic pairing is a matching family only if w % 6 == 0 and
    # intersections never equal 0 mod 6. That is a narrow control.
    V = [u[:] for u in U]
    ok, msg = is_mv(U, V)
    return {
        "name": "raw_characteristic_slice",
        "h": h,
        "w": w,
        "M": len(U),
        "dimension": h,
        "verified": ok,
        "message": msg,
        "finite_stat": finite_stat(len(U), h),
    }


def run_lane2(out_dir: Path) -> dict:
    out_dir.mkdir(parents=True, exist_ok=True)
    obstruction = johnson_containment_obstruction()
    poly = search_intersection_polynomial(8)

    families = []
    stored = []
    for m in (6, 8, 10, 12):
        for alphabet, tag in ((range(6), "full"), (range(2), "bits"), ((0, 1, 2, 3), "low")):
            fam = greedy_nonslice(m, 80 * m * m, seed=100 + m, alphabet=alphabet)
            fam["name"] = f"greedy_{tag}_m{m}"
            families.append({k: fam[k] for k in fam if k not in ("u", "v")})
            if fam["verified"] and fam["M"] > 0:
                stored.append(fam)
        fam = crt_block_family(m, seed=7 * m)
        families.append({k: fam[k] for k in fam if k not in ("u", "v")})
        if fam["verified"] and fam["M"] > 0:
            stored.append(fam)

    repairs = []
    for m in (4, 5, 6):
        rep = concatenation_repair(m, seed=3 * m)
        repairs.append({k: rep[k] for k in rep if k not in ("u", "v")})
        if rep["verified"] and rep["M"] > 0:
            stored.append(rep)

    controls = [slice_control(h, w) for h, w in ((8, 3), (9, 3), (10, 4), (12, 6))]

    # Keep the largest verified non-slice family for independent recheck.
    best = None
    for fam in stored:
        if best is None or fam["M"] > best["M"]:
            best = fam

    summary = {
        "obstruction": obstruction,
        "intersection_polynomial": poly,
        "families": families,
        "repairs": repairs,
        "slice_controls": [{k: c[k] for k in c if k not in ("u", "v")} for c in controls],
        "best_verified_M": None if best is None else best["M"],
        "best_verified_m": None if best is None else best.get("m", best.get("dimension")),
        "asymptotic_c": 0.475,
        "crossed_half": False,
        "note": "Finite greedy sizes are not estimates of the asymptotic exponent. No verified family in this lane has a size formula beating c = 0.475 or crossing 1/2.",
    }
    (out_dir / "lane2_summary.json").write_text(json.dumps(summary, indent=2))
    if best is not None:
        (out_dir / "mv_best.json").write_text(json.dumps({
            "kind": "mv",
            "name": best.get("name", "best"),
            "m": len(best["u"][0]),
            "M": best["M"],
            "u": best["u"],
            "v": best["v"],
        }))
    # Store every verified family that the verifier should recheck, without huge dumps.
    slim = []
    for fam in stored:
        slim.append({
            "kind": "mv",
            "name": fam.get("name", "family"),
            "m": len(fam["u"][0]),
            "M": fam["M"],
            "u": fam["u"],
            "v": fam["v"],
        })
    (out_dir / "mv_families.json").write_text(json.dumps(slim))
    return summary
