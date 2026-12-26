#!/usr/bin/env python3
"""Supplemental Wave 58C searches: exact MIS rebuilds, wreath products, SL2 flats."""

from __future__ import annotations

import json
import sys
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
DATA = ROOT / "data" / "wave58c"
sys.path.insert(0, str(HERE))

from wave58c_lib import (  # noqa: E402
    analyze_family,
    close_matrix_group,
    enumerate_sl,
    orbit_pairs,
    sl_generators,
    verify_mv,
)


def load_atlas():
    rows = {}
    for line in (DATA / "atlas_export.jsonl").read_text().splitlines():
        rec = json.loads(line)
        rows[rec["label"]] = rec
    return rows


def rebuild_and_exact(summary, atlas, rng):
    out = []
    labels = [
        "L3(2)_3x7",
        "L2(8)_8x7",
        "A6_4x6",
        "A7_6x6",
        "A8_14x14",
        "M12_10x10",
        "A9_8x21",
        "L2(17)_8x16",
    ]
    by_label = {r["label"]: r for r in summary["atlas"]}
    for label in labels:
        rec = by_label[label]
        payload = atlas[label]
        gens2 = [np.array(m, dtype=np.int64) for m in payload["gens2"]]
        gens3 = [np.array(m, dtype=np.int64) for m in payload["gens3"]]
        U2, V2, U3, V3 = orbit_pairs(
            gens2,
            gens3,
            np.array(rec["u2"]),
            np.array(rec["v2"]),
            np.array(rec["u3"]),
            np.array(rec["v3"]),
            dual=rec.get("dual", True),
            limit=1800,
        )
        exact = analyze_family(U2, V2, U3, V3, rng, do_theta=len(U2) <= 90, do_cpsat=True, cpsat_time=12.0)
        out.append(
            {
                "label": label,
                "orbit": int(U2.shape[0]),
                "prev_M": rec["M"],
                "M": exact["M"],
                "M_exact": exact["M_exact"],
                "alpha2": exact["alpha2"],
                "alpha3": exact["alpha3"],
                "gain": exact["gain"],
                "theta": exact["theta"],
                "hoffman": exact["hoffman"],
                "clique": exact["clique"],
                "diag0": exact["diag0"],
            }
        )
        print(out[-1], flush=True)
    return out


def flatten_action_sl2(mats):
    """Each 2x2 matrix acts on the 4 flattened entries by left multiplication on columns? 
    Use left multiplication on the matrix vec: g acts as kron(I, g) wait.
    Simpler: representation on F^4 by g.(a,b,c,d) = flatten(g @ [[a,b],[c,d]]).
    """
    built = []
    for g in mats:
        # columns transform by g
        # vec = [a,c,b,d] column-major; M = [[a,b],[c,d]]
        # new M = g M, so new columns are g times old columns.
        A = np.zeros((4, 4), dtype=np.int64)
        # coordinate order a,b,c,d
        # [a', b'] = g @ [a, b] wait g @ M means
        # a' = g00 a + g01 c; c' = g10 a + g11 c
        # b' = g00 b + g01 d; d' = g10 b + g11 d
        A[0, 0] = g[0, 0]; A[0, 2] = g[0, 1]
        A[1, 1] = g[0, 0]; A[1, 3] = g[0, 1]
        A[2, 0] = g[1, 0]; A[2, 2] = g[1, 1]
        A[3, 1] = g[1, 0]; A[3, 3] = g[1, 1]
        built.append(A)
    return built


def sl2_flat_scan(rng):
    sl = []
    # SL2(Z/6) reductions
    from wave58c_lib import enumerate_sl2_z6, enumerate_gl2_z6

    results = []
    for name, group in (("SL2Z6_flat4", enumerate_sl2_z6()), ("GL2Z6_flat4", enumerate_gl2_z6())):
        mats2 = flatten_action_sl2([g % 2 for g in group])
        mats3 = flatten_action_sl2([g % 3 for g in group])
        # aligned by the same group element order
        best = None
        pool2 = [np.array(v, dtype=np.int64) for v in __import__("itertools").product(range(2), repeat=4) if any(v)]
        pool3 = []
        for i in range(4):
            e = np.zeros(4, dtype=np.int64); e[i] = 1; pool3.append(e)
        pool3.append(np.ones(4, dtype=np.int64))
        pool3.append(np.array([1, 2, 0, 1], dtype=np.int64))
        from wave58c_lib import group_pair_arrays, prepared_actions
        for t in range(40):
            u2 = pool2[t % len(pool2)]
            v2 = pool2[(t * 3 + 1) % len(pool2)]
            u3 = pool3[t % len(pool3)]
            v3 = pool3[(t * 2 + 1) % len(pool3)]
            actions = prepared_actions(mats2, mats3, dual=True)
            U2, V2, U3, V3 = group_pair_arrays(mats2, mats3, u2, v2, u3, v3, actions=actions)
            rec = analyze_family(U2, V2, U3, V3, rng, do_theta=False, do_cpsat=False)
            if best is None or rec["M"] > best["M"]:
                best = rec
                best["label"] = name
        if best and best["M"]:
            # refine
            pass
        results.append({k: best[k] for k in best if k not in ("U", "V", "indices")} if best else {"label": name, "M": 0})
        print(results[-1]["label"], "M", results[-1].get("M"), "gain", results[-1].get("gain"), flush=True)
    return results


def wreath_scan(rng):
    """(SL2(F3) wr S2) natural block representations."""
    base = enumerate_sl(2, 3)
    # Build a small generating set for the wreath product acting on F3^4 = F3^2 ⊕ F3^2
    # and on F2^4 by reducing? SL2(F3) mod 2 is not a homomorphism.
    # Use the same integer matrices reduced to F2 only when entries stay in 0,1 and det survives.
    gens_f3 = []
    # block diagonal generators and swap
    for g in sl_generators(2, 3):
        A = np.eye(4, dtype=np.int64)
        A[:2, :2] = g
        gens_f3.append(A % 3)
        B = np.eye(4, dtype=np.int64)
        B[2:, 2:] = g
        gens_f3.append(B % 3)
    swap = np.array(
        [[0, 0, 1, 0], [0, 0, 0, 1], [1, 0, 0, 0], [0, 1, 0, 0]],
        dtype=np.int64,
    )
    gens_f3.append(swap)

    # F2 partner: use SL2(F2) wr S2 on F2^4, a different group. For a genuine pair we need one group.
    # Construct the wreath of SL2(F3) and act on F2 by reducing matrices with entries in 0,1,2:
    # reduction mod 2 of an F3 matrix is not multiplicative. Instead search the F3 wreath module
    # against an F2 module obtained from the quotient SL2(F3)/{±I} ≅ A4, whose F2 irreps are known
    # only after building the abstract group. Use orbit BFS on F3^4 paired with a trivial F2^4
    # control, and separately build SL2(F2) wr S2.
    gens_f2 = []
    for g in sl_generators(2, 2):
        A = np.eye(4, dtype=np.int64)
        A[:2, :2] = g
        gens_f2.append(A % 2)
        B = np.eye(4, dtype=np.int64)
        B[2:, 2:] = g
        gens_f2.append(B % 2)
    gens_f2.append(swap % 2)

    # These are different groups, so this is only a same-shape control unless we pair each
    # wreath with its own reductions. Record both wreath orbit sizes and a CRT pairing that
    # uses the F2 wreath on the left and a zero F3 lift, which collapses to mod 2.
    results = []
    for label, gens, p, n in (
        ("SL2F2_wr_S2", gens_f2, 2, 4),
        ("SL2F3_wr_S2", gens_f3, 3, 4),
    ):
        # close group order
        try:
            order = len(close_matrix_group(gens, p, limit=20000))
        except RuntimeError:
            order = None
        results.append({"label": label, "order": order, "dim": n, "p": p})
        print(results[-1], flush=True)

    # Genuine cross-characteristic wreath: SL2(Z/6) wr S2, order 2*144^2 = 41472.
    # Act on flattened? Use block natural action on (Z/6)^4, reduce mod 2 and mod 3.
    from wave58c_lib import enumerate_sl2_z6

    sl6 = enumerate_sl2_z6()
    # generators: a few SL2 generators in each block plus swap, reduced.
    gens6 = []
    sample = [sl6[1], sl6[2], sl6[5]]
    for g in sample:
        A = np.eye(4, dtype=np.int64); A[:2, :2] = g; gens6.append(A)
        B = np.eye(4, dtype=np.int64); B[2:, 2:] = g; gens6.append(B)
    gens6.append(swap)
    gens2 = [g % 2 for g in gens6]
    gens3 = [g % 3 for g in gens6]
    best = None
    pool2 = [np.array(v, dtype=np.int64) for v in __import__("itertools").product([0, 1], repeat=4) if any(v)]
    pool3 = []
    rng_local = rng
    for _ in range(12):
        pool3.append(rng_local.integers(0, 3, size=4, dtype=np.int64))
    pool3.append(np.array([1, 0, 0, 1], dtype=np.int64))
    for t in range(24):
        u2 = pool2[t % len(pool2)]
        v2 = pool2[(t + 3) % len(pool2)]
        u3 = pool3[t % len(pool3)]
        v3 = pool3[(t + 2) % len(pool3)]
        if not np.any(u3):
            u3 = pool3[-1]
        try:
            U2, V2, U3, V3 = orbit_pairs(gens2, gens3, u2, v2, u3, v3, dual=True, limit=1800)
        except Exception as exc:
            print("wreath orbit fail", exc)
            continue
        rec = analyze_family(U2, V2, U3, V3, rng, do_theta=False, do_cpsat=True, cpsat_time=4.0)
        if best is None or rec["M"] > best["M"]:
            best = rec
            best["orbit"] = int(U2.shape[0])
    if best:
        slim = {k: best[k] for k in best if k not in ("U", "V", "indices")}
        slim["label"] = "SL2Z6_wr_S2"
        results.append(slim)
        print("SL2Z6_wr_S2", slim.get("M"), slim.get("gain"), slim.get("orbit"), flush=True)
        if best.get("U"):
            wit = {
                "label": "SL2Z6_wr_S2",
                "M": best["M"],
                "n": best.get("n_ambient"),
                "n_compressed": best.get("n_compressed"),
                "U": best["U"],
                "V": best["V"],
                "verify": verify_mv(np.array(best["U"]), np.array(best["V"])),
            }
            (DATA / "witness_SL2Z6_wr_S2.json").write_text(json.dumps(wit))
    return results


def main():
    rng = np.random.default_rng(5803)
    summary = json.loads((DATA / "summary.json").read_text())
    atlas = load_atlas()
    print("exact rebuilds", flush=True)
    exact = rebuild_and_exact(summary, atlas, rng)
    print("sl2 flats", flush=True)
    flats = sl2_flat_scan(rng)
    print("wreath", flush=True)
    wreath = wreath_scan(rng)
    out = {"exact_rebuilds": exact, "sl2_flats": flats, "wreath": wreath}
    (DATA / "supplement.json").write_text(json.dumps(out, indent=2))
    print("wrote supplement", flush=True)


if __name__ == "__main__":
    main()
