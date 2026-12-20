#!/usr/bin/env python3
"""Exact recursive glued-flat dual-measure experiments.

Run from the repository root:

    python3 experiments/recursive_glued_measures/run.py
"""
from pathlib import Path
import csv
import math
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

from core import (  # noqa: E402
    active_shifts,
    bbr_layer,
    cubic_xor,
    derivative,
    e1e2e3,
    polar_rank,
    random_poly,
)
from exact import (  # noqa: E402
    Interpolator,
    check_certificate,
    dual_from_gate,
    tamper_and_reject,
)
from flats import max_linear_zero_dim  # noqa: E402
from n27_gate import report as n27_report  # noqa: E402
from recursive import (  # noqa: E402
    high_rank_active_shifts,
    recursive_certificate,
    separator_active_stats,
)

OUT = HERE / "results.tsv"


def log2_ceil(n):
    return math.ceil(math.log2(n)) if n > 1 else 0


def make_high_o_selector(interp, cache):
    def origin_of(host, a):
        key = (tuple(host), a)
        if key not in cache:
            da = derivative(host, a)
            cache[key] = interp.solve(da)[0]
        return cache[key]

    def selector(host, n, limit):
        scored = []
        # Weight representatives keep the N=12 scan finite, then fill by origin degree.
        seen_weights = set()
        candidates = []
        for a in active_shifts(host):
            weight = a.bit_count()
            if weight not in seen_weights or len(candidates) < 3 * limit:
                candidates.append(a)
                seen_weights.add(weight)
        for a in candidates:
            scored.append((origin_of(host, a), polar_rank(host, n, a), a))
        scored.sort(reverse=True)
        return [a for _, _, a in scored[:limit]]

    return selector


def derivative_profile(interp, q, n):
    rows = []
    seen = set()
    for a in active_shifts(q):
        weight = a.bit_count()
        if weight in seen:
            continue
        seen.add(weight)
        da = derivative(q, a)
        od, sep, _ = interp.solve(da)
        rows.append(
            {
                "a": a,
                "weight": weight,
                "rank": polar_rank(q, n, a),
                "o_deriv": od,
                "P_at_a": None,
                "zeros": da.count(0),
            }
        )
    rows.sort(key=lambda row: (-row["o_deriv"], row["rank"], row["weight"]))
    return rows


def analyze(interp, family, label, q, n, depths, selector, flat_nodes=400_000):
    origin, separator, gate = interp.solve(q)
    dual = dual_from_gate(gate)
    dual_cutoff = origin - 1
    ok, msg = check_certificate(q, n, dual_cutoff, dual)
    if not ok:
        raise AssertionError(f"interpolator dual failed for {family} {label}: {msg}")
    tampers = tamper_and_reject(q, n, dual_cutoff, dual)
    if not all(rejected for _, rejected, _ in tampers):
        raise AssertionError(f"tamper was accepted for {family} {label}: {tampers}")

    flat_dim, nodes, complete = max_linear_zero_dim(q, n, node_limit=flat_nodes)
    stats = separator_active_stats(q, separator)
    derivs = derivative_profile(interp, q, n)
    for row in derivs:
        row["P_at_a"] = separator[row["a"]]

    depth_rows = []
    for depth in depths:
        cert = recursive_certificate(q, n, depth, shift_selector=selector)
        if cert["mu"] is not None and not cert["verified"]:
            raise AssertionError(f"unverified recursive dual for {family} {label} depth {depth}")
        if cert["mu"] is not None and not cert["tamper_rejected"]:
            raise AssertionError(f"tamper survived for {family} {label} depth {depth}")
        depth_rows.append(cert)

    rank_control = None
    if depths and max(depths) >= 1:
        rank_control = recursive_certificate(
            q, n, 1, shift_selector=high_rank_active_shifts
        )

    best_o = max((row["o_deriv"] for row in derivs), default=None)
    high_rank = max(derivs, key=lambda row: row["rank"]) if derivs else None
    high_o = max(derivs, key=lambda row: row["o_deriv"]) if derivs else None
    return {
        "family": family,
        "label": label,
        "N": n,
        "zeros": q.count(0),
        "o": origin,
        "log2N": log2_ceil(n),
        "flat_dim": flat_dim,
        "flat_complete": complete,
        "flat_nodes": nodes,
        "dual_support": len(dual),
        "active": stats["active"],
        "sep_nz_active": stats["separator_nonzero_active"],
        "sep_support": stats["separator_support"],
        "best_deriv_o": best_o,
        "high_rank": None if high_rank is None else high_rank["rank"],
        "high_rank_o": None if high_rank is None else high_rank["o_deriv"],
        "high_o_rank": None if high_o is None else high_o["rank"],
        "derivs": derivs,
        "depths": depth_rows,
        "rank_control_cutoff": None if rank_control is None else rank_control["cutoff"],
    }


def write_rows(rows):
    fieldnames = [
        "family",
        "label",
        "N",
        "zeros",
        "o",
        "log2N",
        "flat_dim",
        "flat_complete",
        "dual_support",
        "active",
        "sep_nz_active",
        "best_deriv_o",
        "high_rank",
        "high_rank_o",
        "high_o_rank",
        "depth",
        "cutoff",
        "support",
        "atoms",
        "verified",
        "tamper_rejected",
        "f2_control_accepted",
        "rank_control_cutoff",
    ]
    with OUT.open("w", newline="") as handle:
        writer = csv.DictWriter(handle, fieldnames=fieldnames, delimiter="\t")
        writer.writeheader()
        for row in rows:
            for cert in row["depths"]:
                writer.writerow(
                    {
                        "family": row["family"],
                        "label": row["label"],
                        "N": row["N"],
                        "zeros": row["zeros"],
                        "o": row["o"],
                        "log2N": row["log2N"],
                        "flat_dim": row["flat_dim"],
                        "flat_complete": int(row["flat_complete"]),
                        "dual_support": row["dual_support"],
                        "active": row["active"],
                        "sep_nz_active": row["sep_nz_active"],
                        "best_deriv_o": row["best_deriv_o"],
                        "high_rank": row["high_rank"],
                        "high_rank_o": row["high_rank_o"],
                        "high_o_rank": row["high_o_rank"],
                        "depth": cert["depth"],
                        "cutoff": cert["cutoff"],
                        "support": cert["support"],
                        "atoms": cert["atoms"],
                        "verified": int(cert["verified"]),
                        "tamper_rejected": int(cert["tamper_rejected"]),
                        "f2_control_accepted": int(cert["f2_control"]["accepted"]),
                        "rank_control_cutoff": row["rank_control_cutoff"],
                    }
                )


def print_report(row):
    print(
        f"{row['family']} {row['label']}: N={row['N']} zeros={row['zeros']} "
        f"o={row['o']} log2N={row['log2N']} flat_dim={row['flat_dim']}"
        f"{'' if row['flat_complete'] else '+'} "
        f"exact_dual_supp={row['dual_support']} "
        f"best_o(Da)={row['best_deriv_o']} "
        f"high_rank={row['high_rank']} high_rank_o={row['high_rank_o']} "
        f"high_o_rank={row['high_o_rank']} "
        f"rank_control_cutoff={row['rank_control_cutoff']}"
    )
    for item in row["derivs"]:
        print(
            f"  wt={item['weight']} a={item['a']} rank={item['rank']} "
            f"o(Da)={item['o_deriv']} P(a)={item['P_at_a']} |Z(Da)|={item['zeros']}"
        )
    for cert in row["depths"]:
        print(
            f"  depth={cert['depth']} cutoff={cert['cutoff']} "
            f"support={cert['support']} atoms={cert['atoms']} "
            f"verified={cert['verified']} tamper_rejected={cert['tamper_rejected']} "
            f"f2_control_accepted={cert['f2_control']['accepted']}"
        )


def instances():
    for n in range(6, 13):
        yield "e1e2e3", f"N{n}", e1e2e3(n), n, (0, 1, 2)
    for n, s in ((8, 2), (8, 3), (10, 2), (12, 2), (12, 3)):
        yield "BBR", f"N{n}_mod{1 << s}", bbr_layer(n, s), n, (0, 1)
    for triples, free in ((2, 0), (3, 0), (3, 1)):
        q, n = cubic_xor(triples, free)
        yield "cubic_xor", f"t{triples}_s{free}", q, n, (0, 1, 2)
    for n, degree, seed in (
        (8, 3, 1),
        (8, 3, 2),
        (8, 4, 1),
        (8, 4, 2),
        (10, 3, 1),
        (10, 4, 1),
        (12, 3, 1),
        (12, 4, 1),
    ):
        depths = (0, 1) if n >= 12 else (0, 1, 2)
        yield "random", f"N{n}_d{degree}_s{seed}", random_poly(n, degree, seed), n, depths


def print_n27_gate():
    print("structured gate e1+e2+e3")
    for n in (27, 28):
        row = n27_report(n)
        print(
            f"  N={n} rank_wt1={row['rank_wt1']} rank_wt2={row['rank_wt2']} "
            f"rank_wt3={row['rank_wt3']} P(wt1)={row['P_wt1']} P(wt2)={row['P_wt2']} "
            f"P_failures={row['P_failures']}"
        )
        print(f"  wt2_cube={row['wt2_cube']} wt2_construction={row['wt2_construction']}")
        print(f"  wt1_construction={row['wt1_construction']}")
        if "W26_subspace" in row:
            print(f"  W26_subspace={row['W26_subspace']}")
        if n == 27:
            if row["P_failures"] or row["wt1_construction"]["separator_degree"] != 9:
                raise AssertionError("N=27 weight-1 gate failed")
            if row["wt2_construction"]["separator_degree"] != 13 or row["wt2_cube"]["dim"] != 13:
                raise AssertionError("N=27 weight-2 gate failed")
            if row["rank_wt1"] != 26 or row["rank_wt2"] != 2:
                raise AssertionError("N=27 polar ranks changed")
            if row["P_wt1"] == 0 or row["P_wt2"] != 0:
                raise AssertionError("N=27 separator vanishing pattern changed")
        if n == 28:
            if 28 not in row["P_failures"]:
                raise AssertionError("N=28 should record that P fails at weight 28")
            if row["wt2_construction"]["separator_degree"] != 14 or row["wt2_cube"]["dim"] != 14:
                raise AssertionError("N=28 weight-2 gate failed")


def main():
    print_n27_gate()
    interp = Interpolator()
    cache = {}
    selector = make_high_o_selector(interp, cache)
    rows = []
    try:
        for family, label, q, n, depths in instances():
            row = analyze(interp, family, label, q, n, depths, selector)
            print_report(row)
            rows.append(row)
    finally:
        interp.close()
    write_rows(rows)
    print(f"wrote {OUT}")
    print("growth: family label N o cutoff support support/2^(cutoff+1)")
    for row in rows:
        cert = row["depths"][-1]
        cutoff = cert["cutoff"]
        support = cert["support"]
        denom = 1 << (cutoff + 1) if cutoff >= 0 else 1
        ratio = support / denom
        print(row["family"], row["label"], row["N"], row["o"], cutoff, support, f"{ratio:.3f}")


if __name__ == "__main__":
    main()
