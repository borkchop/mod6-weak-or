#!/usr/bin/env python3
"""Adversarial dichotomy hunt. Hard 180s alarm."""
from __future__ import annotations

from itertools import combinations
from pathlib import Path
import json
import random
import signal
import sys
import time

ROOT = Path(__file__).resolve().parent
ART = ROOT / "artifacts"
sys.path.insert(0, str(ROOT))

from engine_client import Timeout, compile_engine, exact_o, sq1, sq2, stats  # noqa: E402
from families import (  # noqa: E402
    apply_linear,
    bits,
    block_pullback,
    dickson,
    e123,
    e2_only,
    elliptic,
    even_weights,
    is_parity_like,
    random_gl,
    random_poly,
    restrict_literal,
    slice_set,
    synthetic_from_set,
)

DEADLINE = 175.0
T0 = time.time()


def alarm_handler(signum, frame):
    raise TimeoutError("hard 180s timeout")


def remaining():
    return DEADLINE - (time.time() - T0)


def check_time():
    if remaining() < 6:
        raise TimeoutError("hunt budget exhausted")


def origin_of_set(points, n):
    return exact_o(synthetic_from_set(points, n))


def best_slice_bounds(q):
    n = len(q).bit_length() - 1
    if n >= 16:
        Sa = slice_set(q, [1])
        Sb = slice_set(q, [2])
        best = max(origin_of_set(Sa, n), origin_of_set(Sb, n))
        U = set(Sa) | set(Sb)
        multi = origin_of_set(sorted(U), n)
        it = origin_of_set(slice_set(q, [1, 2]), n)
        return best, max(best, it), multi
    best = 0
    sets = []
    for i in range(n):
        Sa = slice_set(q, [1 << i])
        sets.append(Sa)
        best = max(best, origin_of_set(Sa, n))
    U = set()
    for Sa in sets:
        U.update(Sa)
    multi = origin_of_set(sorted(U), n)
    it = best
    if n >= 2:
        S2 = slice_set(q, [1, 2])
        it = max(it, origin_of_set(S2, n))
    return best, it, multi


def antipodal_restrictions(q, d):
    """Search coordinate-block and literal-face restrictions to parity-like zeros.

    A hit is a restriction whose zero set is parity_m with even m>=8, which
    forces d_3^sq >= 3 by the parity_8 antipodal obstruction plus dummy bits
    only when the restricted arity is exactly 8. For m>8 we record the hit
    but do not claim d_3^sq>=3 unless m==8.
    """
    n = len(q).bit_length() - 1
    hits = []

    # Pair blocks, consecutive and a few shifted pairings.
    if n >= 16 and n % 2 == 0:
        blocks = [[2 * k, 2 * k + 1] for k in range(n // 2)]
        pb = block_pullback(q, n, blocks)
        if is_parity_like(pb) and (n // 2) >= 8:
            hits.append({"kind": "pair_blocks", "m": n // 2, "parity8_force": (n // 2) == 8})

    # 4-blocks (BBR style) pulling to parity.
    if n >= 8 and n % 4 == 0:
        blocks = [list(range(4 * k, 4 * k + 4)) for k in range(n // 4)]
        pb = block_pullback(q, n, blocks)
        if is_parity_like(pb):
            hits.append({"kind": "quad_blocks", "m": n // 4, "parity8_force": (n // 4) == 8})

    # Literal faces: freeze up to 4 coordinates, look for parity_8 or parity_m even >=8.
    max_freeze = 3 if n <= 12 else 2
    coords = list(range(n))
    freeze_sets = []
    for r in range(0, max_freeze + 1):
        freeze_sets.extend(combinations(coords, r))
        if len(freeze_sets) > 80:
            break
    for fs in freeze_sets:
        if remaining() < 8:
            break
        # try all 0/1 assignments on the frozen set, cap at 8 assignments
        assigns = 1 << len(fs)
        step = 1 if assigns <= 8 else assigns // 8
        for mask in range(0, assigns, step):
            assign = {fs[i]: (mask >> i) & 1 for i in range(len(fs))}
            rq, m = restrict_literal(q, n, assign)
            if m < 8 or rq[0] != 0:
                continue
            if is_parity_like(rq):
                hits.append(
                    {
                        "kind": "literal_face",
                        "assign": assign,
                        "m": m,
                        "parity8_force": m == 8,
                    }
                )
                return hits  # one witness is enough
            # even-weight zeros of a quadratic/cubic face
            if m == 8 and rq == even_weights(8):
                hits.append({"kind": "literal_even", "assign": assign, "m": 8, "parity8_force": True})
                return hits
    return hits


def square_status(q, d):
    n = len(q).bit_length() - 1
    st1, coeff = sq1(q) if n <= 12 else ("SKIP", None)
    if st1 == "SAT":
        return {"d3sq_le": 1, "d3sq_gt_d": False, "witness": "deg1", "coeff": coeff}
    st2 = "SKIP"
    # Degree-2 DFS is reliable at N<=10; N=12 can exceed the hunt budget.
    if n <= 8 or (n <= 10 and remaining() > 30 and d == 2):
        try:
            st2, _ = sq2(q, timeout=12)
        except Exception:
            st2 = "TIMEOUT"
    if st2 == "SAT":
        return {"d3sq_le": 2, "d3sq_gt_d": 2 > d, "witness": "deg2"}
    if st2 == "UNSAT":
        return {"d3sq_ge": 3, "d3sq_gt_d": 3 > d, "witness": "deg2_UNSAT"}
    return {"d3sq_unknown": True, "sq1": st1, "sq2": st2}


def classify(q, name, d, N_bbr):
    check_time()
    n = len(q).bit_length() - 1
    st = stats(q)
    o = exact_o(q)
    sa, it, multi = best_slice_bounds(q)
    cube = st["cube"]
    certified = max(sa, it, multi)
    hits = antipodal_restrictions(q, d)
    sq = square_status(q, d)
    door_a = certified > cube  # pushes strictly past coordinate-cube bound
    door_a_strong = certified > 2 * d or o > 2 * d
    # parity_8 forces d_3^sq >= 3, which kills d=2 partners and matches but does
    # not exceed the d=3 budget.
    door_b = sq.get("d3sq_gt_d") is True or (
        d < 3 and any(h.get("parity8_force") for h in hits)
    )
    small_o = o <= 2 * d
    evade_multiface = certified <= cube
    evade_b = not door_b
    # Mission hunt: small o and no antipodal restriction. Also record cube-gap evasion.
    both_evade = small_o and evade_b
    evade_both_mechanisms = evade_multiface and evade_b
    rec = {
        "name": name,
        "d": d,
        "N": n,
        "deg": st["degF2"],
        "cube_dim": cube,
        "single_Sa_o": sa,
        "iterated_Sa_o": it,
        "multi_face_o": multi,
        "exact_o": o,
        "certified": certified,
        "gap_over_cube": o - cube,
        "door_a_cube_gap": door_a,
        "door_a_beats_2d": door_a_strong,
        "antipodal_hits": hits,
        "square": sq,
        "door_b": door_b,
        "small_o": small_o,
        "both_evade": both_evade,
        "evade_multiface": evade_multiface,
        "evade_both_mechanisms": evade_both_mechanisms,
        "above_bbr": n > N_bbr,
        "qbits": bits(q) if n <= 12 else None,
    }
    flag = "EVADE" if both_evade else "HIT"
    print(
        f"{flag} {name:24s} d={d} N={n:2d} o={o} cube={cube} cert={certified} "
        f"A={door_a} B={door_b} sq={sq} hits={len(hits)}",
        flush=True,
    )
    return rec


def sample_low_cube_cubic(n, seed, trials=18):
    rng = random.Random(seed)
    best = None
    best_cube = n
    for t in range(trials):
        q = random_poly(n, 3, seed + 17 * t)
        from families import cube_dim_of_q

        c = cube_dim_of_q(q)
        if c < best_cube:
            best, best_cube = q, c
    return best, best_cube


def main():
    signal.signal(signal.SIGALRM, alarm_handler)
    signal.alarm(180)
    ART.mkdir(parents=True, exist_ok=True)
    compile_engine()
    rows = []
    try:
        # Degree-2 BBR gate and nearby quadratics.
        for n in (8, 10, 11, 12):
            rows.append(classify(e2_only(n), f"e2_N{n}", 2, N_bbr=10))
        for n in (8, 10, 12):
            rows.append(classify(elliptic(n // 2), f"elliptic_N{n}", 2, 10))
        rows.append(classify(dickson(4), "dickson_r4", 2, 10))
        rows.append(classify(even_weights(8), "parity_8", 2, 10))
        for s in range(4):
            rows.append(classify(random_poly(8, 2, 100 + s), f"rand_quad_N8_s{s}", 2, 10))
        for s in range(3):
            rows.append(classify(random_poly(10, 2, 200 + s), f"rand_quad_N10_s{s}", 2, 10))
        q = apply_linear(random_poly(10, 2, 300), 10, random_gl(10, 500))
        rows.append(classify(q, "gl_quad_N10", 2, 10))

        # Degree-3 hunt.
        for n in (10, 12, 14, 16):
            rows.append(classify(e123(n), f"e123_N{n}", 3, N_bbr=23))
        for n, seeds in ((10, range(3)), (12, range(2)), (14, range(1))):
            for s in seeds:
                rows.append(classify(random_poly(n, 3, 400 + s), f"rand_cubic_N{n}_s{s}", 3, 23))
        for n in (10, 12, 14):
            q, c = sample_low_cube_cubic(n, 800 + n)
            rec = classify(q, f"lowcube_cubic_N{n}", 3, 23)
            rec["sampled_cube"] = c
            rows.append(rec)
        if remaining() > 20:
            q = apply_linear(e123(12), 12, random_gl(12, 77))
            rows.append(classify(q, "e123_N12_gl", 3, 23))
        if remaining() > 20:
            rows.append(classify(e123(16), "e123_N16_repeat", 3, 23))
    except TimeoutError as exc:
        print(f"HUNT_TIMEOUT {exc} remaining={remaining():.1f}", flush=True)

    evaders = [r for r in rows if r["both_evade"]]
    above = [r for r in evaders if r["above_bbr"]]
    summary = {
        "tested": len(rows),
        "evaders": [
            {"name": r["name"], "d": r["d"], "N": r["N"], "o": r["exact_o"], "cube": r["cube_dim"]}
            for r in evaders
        ],
        "evaders_above_bbr": [
            {"name": r["name"], "d": r["d"], "N": r["N"], "o": r["exact_o"]} for r in above
        ],
        "evade_both_mechanisms": [
            {"name": r["name"], "d": r["d"], "N": r["N"], "o": r["exact_o"], "cube": r["cube_dim"]}
            for r in rows
            if r.get("evade_both_mechanisms")
        ],
        "door_a_count": sum(1 for r in rows if r["door_a_cube_gap"]),
        "door_b_count": sum(1 for r in rows if r["door_b"]),
        "neither_count": sum(1 for r in rows if (not r["door_a_cube_gap"]) and (not r["door_b"])),
    }
    (ART / "hunt.json").write_text(json.dumps({"rows": rows, "summary": summary}, indent=2) + "\n")
    print("HUNT_SUMMARY", json.dumps(summary), flush=True)
    print(f"HUNT_DONE t={time.time()-T0:.1f}s", flush=True)
    signal.alarm(0)
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except Exception as exc:
        print(f"HUNT_FAIL {exc}", file=sys.stderr)
        sys.exit(1)
