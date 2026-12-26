#!/usr/bin/env python3
"""Wave 59C driver: sparse non-Grolmusz S-separators and lift checks.

Writes data/wave59c/*.json. The independent verifier is scripts/verify_wave59c.py.
"""

from __future__ import annotations

import json
import sys
import time
from math import comb
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

from decoder import search_sparse_decoder
from lib import (
    CANONICAL_S,
    all_s_sets,
    compose_direct_sum,
    compose_product,
    cube_xor_linearize,
    elementary_symmetric_layer,
    evaluation_rank,
    is_layer_separator,
    is_weak_or,
    layer_linearize,
    mv_exponent_stat,
    popcount,
    realized_residues,
    support_counts,
    symmetric_covers,
    symmetric_expand,
)
from search import pair_from_record, solve_weak_or

DATA = ROOT / "data" / "wave59c"
DATA.mkdir(parents=True, exist_ok=True)

SYM = {
    1: ([0, 1], [0, 1], 5),
    2: ([0, 0, 1], [0, 1, 0], 8),
    3: ([0, 1, 1, 1], [0, 0, 2, 1], 27),
    4: ([0, 1, 1, 1, 1], [0, 0, 1, 1, 1], 36),
}


def dump(name: str, obj) -> None:
    (DATA / name).write_text(json.dumps(obj, indent=2, sort_keys=True) + "\n")


def pair_json(q, f) -> dict:
    return {
        "q": {str(k): int(v) for k, v in sorted(q.items()) if v},
        "F": {str(k): int(v) for k, v in sorted(f.items()) if v},
    }


def linear_layer_pair(h: int, w: int, b: int = 1):
    a = (-b * w) % 6
    q, f = {}, {}
    if a % 2:
        q[0] = a % 2
    if a % 3:
        f[0] = a % 3
    for i in range(h):
        if b % 2:
            q[1 << i] = b % 2
        if b % 3:
            f[1 << i] = b % 3
    return q, f, a, b


def exact_weak_or_table():
    rows = []
    witnesses = {}
    for n, tl in [(4, 10), (5, 10), (6, 15), (7, 20), (8, 30), (9, 120)]:
        rec = solve_weak_or(n, minimize="union", time_limit=tl)
        if rec["status"] != "OPTIMAL":
            raise RuntimeError(f"expected optimal min-union at N={n}, got {rec['status']}")
        q, f = pair_from_record(rec)
        ok, bad = is_weak_or(n, q, f)
        if not ok:
            raise RuntimeError(f"solver witness failed at N={n}, point {bad}")
        lin = cube_xor_linearize(n, q, f)
        if not lin["matching"]:
            raise RuntimeError(f"XOR lift failed at N={n}: {lin['reason']}")
        sc = support_counts(q, f)
        row = {
            "N": n,
            "status": rec["status"],
            "min_union": rec["n_union"],
            "n_q": rec["n_q"],
            "n_F": rec["n_F"],
            "degree": max(sc["degree_q"], sc["degree_F"]),
            "xor_dim": lin["dim_monomials"],
            "M": lin["M"],
            "S": lin["S"],
            "residues": realized_residues(n, q, f),
            "rank_q": evaluation_rank(n, sc["monomials_q"], 2),
            "rank_F": evaluation_rank(n, sc["monomials_F"], 3),
            "elapsed_s": rec["elapsed_s"],
        }
        rows.append(row)
        witnesses[f"cube_N{n}"] = {
            "kind": "weak_or_cube",
            "N": n,
            "optimal_union": True,
            **pair_json(q, f),
            "union": rec["n_union"],
            "xor_dim": lin["dim_monomials"],
            "u": lin["u"],
            "v": lin["v"],
            "M": lin["M"],
            "S": lin["S"],
        }
        print(f"exact N={n} union={rec['n_union']} xor_dim={lin['dim_monomials']} M={lin['M']}", flush=True)
    return rows, witnesses


def feasible_weak_or_table():
    rows = []
    witnesses = {}
    jobs = [
        (10, 4, 180, None),
        (11, 4, 240, None),
        (12, 5, 180, 40),
    ]
    for n, deg, tl, cap in jobs:
        rec = solve_weak_or(
            n,
            degree=deg,
            minimize="union" if cap is None else None,
            max_union=cap,
            time_limit=tl,
        )
        row = {
            "N": n,
            "degree_cap": deg,
            "union_cap": cap,
            "status": rec["status"],
            "union": rec.get("n_union"),
            "bound": rec.get("best_bound"),
            "elapsed_s": rec["elapsed_s"],
            "optimal": rec["status"] == "OPTIMAL",
        }
        if rec.get("q") is not None:
            q, f = pair_from_record(rec)
            ok, bad = is_weak_or(n, q, f)
            if not ok:
                raise RuntimeError(f"feasible witness failed N={n} at {bad}")
            lin = cube_xor_linearize(n, q, f)
            row.update(
                {
                    "xor_dim": lin["dim_monomials"],
                    "M": lin["M"],
                    "matching": lin["matching"],
                    "S": lin["S"],
                    "c_stat": mv_exponent_stat(lin["M"], lin["dim_monomials"]),
                }
            )
            witnesses[f"cube_N{n}"] = {
                "kind": "weak_or_cube",
                "N": n,
                "optimal_union": False,
                **pair_json(q, f),
                "union": rec["n_union"],
                "xor_dim": lin["dim_monomials"],
                "u": lin["u"],
                "v": lin["v"],
                "M": lin["M"],
                "S": lin["S"],
            }
        rows.append(row)
        print(f"feasible N={n} status={rec['status']} union={rec.get('n_union')} xor={row.get('xor_dim')}", flush=True)
    return rows, witnesses


def symmetric_baseline():
    rows = []
    for n in range(6, 13):
        d = min(dd for dd, (_, _, w) in SYM.items() if w >= n)
        bq, bf, w = SYM[d]
        if not symmetric_covers(n, bq, bf):
            raise RuntimeError(f"symmetric baseline failed N={n}")
        q, f = symmetric_expand(n, bq, bf)
        sc = support_counts(q, f)
        rows.append(
            {
                "N": n,
                "d": d,
                "W": w,
                "union": sc["n_union"],
                "n_q": sc["n_q"],
                "n_F": sc["n_F"],
                "rank_q": evaluation_rank(n, sc["monomials_q"], 2),
                "rank_F": evaluation_rank(n, sc["monomials_F"], 3),
            }
        )
    return rows


def canonical_table():
    rows = []
    witnesses = {}
    for n, tl in [(6, 30), (7, 60), (8, 90)]:
        rec = solve_weak_or(n, degree=4, minimize="union", time_limit=tl, S=CANONICAL_S)
        row = {
            "N": n,
            "S": list(CANONICAL_S),
            "status": rec["status"],
            "union": rec.get("n_union"),
            "bound": rec.get("best_bound"),
            "elapsed_s": rec["elapsed_s"],
        }
        if rec.get("q") is not None:
            q, f = pair_from_record(rec)
            residues = realized_residues(n, q, f)
            if not set(residues) <= set(CANONICAL_S):
                raise RuntimeError(f"canonical residues escaped: {residues}")
            ok, bad = is_weak_or(n, q, f)
            if not ok:
                raise RuntimeError(f"canonical witness failed N={n} at {bad}")
            row["residues"] = residues
            witnesses[f"canon_N{n}"] = {
                "kind": "weak_or_cube",
                "N": n,
                "S_limit": list(CANONICAL_S),
                **pair_json(q, f),
                "union": rec["n_union"],
                "residues": residues,
            }
        rows.append(row)
        print(f"canonical N={n} {rec['status']} union={rec.get('n_union')}", flush=True)
    return rows, witnesses


def layer_table():
    rows = []
    witnesses = {}
    # Linear separators for w <= 5.
    for w, b in [(1, 1), (2, 2), (3, 1), (4, 1), (5, 1)]:
        h = 8
        q, f, a, bb = linear_layer_pair(h, w, b)
        ok, reason = is_layer_separator(h, w, q, f)
        if not ok:
            raise RuntimeError(reason)
        lin = layer_linearize(h, w, q, f)
        if not lin["matching"]:
            raise RuntimeError(lin["reason"])
        rows.append(
            {
                "h": h,
                "w": w,
                "kind": "linear",
                "a": a,
                "b": bb,
                "union": support_counts(q, f)["n_union"],
                "M": lin["M"],
                "dim": lin["dim_monomials"],
                "S": lin["S"],
                "matching": True,
            }
        )
        witnesses[f"layer_h{h}_w{w}"] = {
            "kind": "layer",
            "h": h,
            "w": w,
            **pair_json(q, f),
            "u": lin["u"],
            "v": lin["v"],
            "M": lin["M"],
            "dim": lin["dim_monomials"],
            "S": lin["S"],
        }
        print(f"linear layer w={w} M={lin['M']} dim={lin['dim_monomials']}", flush=True)

    # w=6 obstruction sample and a non-linear separator.
    h, w = 8, 6
    rec = solve_weak_or(
        h,
        minimize="union",
        time_limit=90,
        allow_constant=True,
        require_linear_cover=False,
        forced_zero_weight=w,
        nonzero_below_weight=w,
    )
    row = {"h": h, "w": w, "kind": "search", "status": rec["status"], "union": rec.get("n_union"), "bound": rec.get("best_bound")}
    if rec.get("q") is not None:
        q, f = pair_from_record(rec)
        ok, reason = is_layer_separator(h, w, q, f)
        if not ok:
            raise RuntimeError(reason)
        lin = layer_linearize(h, w, q, f)
        row.update({"M": lin["M"], "dim": lin["dim_monomials"], "matching": lin["matching"], "S": lin["S"]})
        witnesses[f"layer_h{h}_w{w}"] = {
            "kind": "layer",
            "h": h,
            "w": w,
            **pair_json(q, f),
            "u": lin["u"],
            "v": lin["v"],
            "M": lin["M"],
            "dim": lin["dim_monomials"],
            "S": lin["S"],
        }
    rows.append(row)
    print(f"search layer h=8 w=6 {rec['status']} union={rec.get('n_union')}", flush=True)

    # Symmetric degree needed for layer weight w, by exhaustive binomial coefficients.
    sym_rows = []
    for w in range(1, 13):
        found = None
        for d in range(0, 5):
            hit = False
            from itertools import product

            for cq in product(range(2), repeat=d + 1):
                for cf in product(range(3), repeat=d + 1):
                    if layer_binom_ok(w, cq, cf):
                        found = {"w": w, "degree": d, "q": list(cq), "F": list(cf)}
                        hit = True
                        break
                if hit:
                    break
            if found:
                break
        if not found:
            raise RuntimeError(f"no symmetric layer separator for w={w}")
        # expansion sparsity on h=12 if degree terms are present
        h = 12
        sparsity = 0
        for k in range(found["degree"] + 1):
            if found["q"][k] or found["F"][k]:
                sparsity += comb(h, k)
        found["h"] = h
        found["symmetric_expansion"] = sparsity
        sym_rows.append(found)
        print(f"sym layer w={w} deg={found['degree']} expansion_h12={sparsity}", flush=True)
    return rows, witnesses, sym_rows


def layer_binom_ok(w, cq, cf) -> bool:
    def val(s, coeffs, p):
        total = 0
        for k, c in enumerate(coeffs):
            total += c * (comb(s, k) % p)
        return total % p

    if not (val(w, cq, 2) == 0 and val(w, cf, 3) == 0):
        return False
    for s in range(w):
        if val(s, cq, 2) == 0 and val(s, cf, 3) == 0:
            return False
    return True


def composition_table():
    q5 = {1 << i: 1 for i in range(5)}
    f5 = {1 << i: 1 for i in range(5)}
    qs, fs, n = compose_direct_sum(5, q5, f5, q5, f5)
    qp, fp, n = compose_product(5, q5, f5, q5, f5)
    sum_ok, sum_bad = is_weak_or(10, qs, fs)
    prod_ok, prod_bad = is_weak_or(10, qp, fp)
    # Linear w=6 obstruction: b*k == 0 mod 6 for k=6, so weight 0 collides with weight 6? 
    # P(t)=b(t-6). At t=0, P=-6b == 0. So the empty point is a zero.
    linear_w6_zero = True
    for b in range(1, 6):
        a = (-b * 6) % 6
        # value at weight 0 is a; a = -6b = 0 mod 6. Always zero.
        if a % 6 != 0:
            linear_w6_zero = False
    return {
        "seed": "linear N=5 pair, q=F=sum x_i",
        "direct_sum_weak_or": sum_ok,
        "direct_sum_common_zero": sum_bad,
        "product_weak_or": prod_ok,
        "product_common_zero": prod_bad,
        "linear_layer_w6_collides_with_origin": linear_w6_zero,
    }


def decoder_table():
    rows = []
    for S in all_s_sets(3, 5):
        deg = 30 if tuple(S) == tuple(CANONICAL_S) else 16
        rec = search_sparse_decoder(S, max_sparsity=3 if len(S) <= 4 else 4, max_degree=deg)
        rows.append(rec)
        print(f"decoder S={list(S)} upper={rec['min_sparsity_upper']} found={None if rec['found'] is None else rec['found']['sparsity']}", flush=True)
    return rows


def main():
    t0 = time.time()
    exact_rows, exact_w = exact_weak_or_table()
    feas_rows, feas_w = feasible_weak_or_table()
    sym_rows = symmetric_baseline()
    canon_rows, canon_w = canonical_table()
    layer_rows, layer_w, sym_layer = layer_table()
    comp = composition_table()
    dec_rows = decoder_table()

    witnesses = {}
    witnesses.update(exact_w)
    witnesses.update(feas_w)
    witnesses.update(canon_w)
    witnesses.update(layer_w)
    dump("witnesses.json", witnesses)

    summary = {
        "wave": "59C",
        "verdict": "PROMISING",
        "wall2": "open",
        "c_record": 0.475,
        "exact_weak_or": exact_rows,
        "feasible_weak_or": feas_rows,
        "symmetric_baseline": sym_rows,
        "canonical": canon_rows,
        "layers": layer_rows,
        "symmetric_layers": sym_layer,
        "composition": comp,
        "decoders": dec_rows,
        "elapsed_s": round(time.time() - t0, 3),
    }
    dump("summary.json", summary)
    print(f"wrote {DATA} in {summary['elapsed_s']}s", flush=True)


if __name__ == "__main__":
    main()
