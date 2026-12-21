#!/usr/bin/env python3
"""Fast finish path: verified tables, short hunt, artifacts."""
from __future__ import annotations

import json
import math
import random
import subprocess
import sys
import time
from math import floor
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(Path(__file__).resolve().parent))

from mvlib import (  # noqa: E402
    bbr_poly,
    compact_dim,
    compact_mv_from_poly,
    factorization_from_mv,
    family_inner_product_set,
    grolmusz_binary_dim,
    ip_mod,
    is_weak_or_poly,
    linear_weight_poly,
    pad_family,
    poly_degree,
    tensor_families,
    units_only,
    verify_mv_family,
)
from run_wave13d import cpsat_mv, cpsat_weak_or_poly, parse_cpp_family, structured_attempts

OUT = ROOT / "experiments" / "wave13d"
ART = OUT / "artifacts"
ART.mkdir(parents=True, exist_ok=True)
TABLE_MS = [4, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30]
HUNT_MS = [6, 8, 9, 10, 12, 14, 16]


def dgy_bound(m):
    b2 = floor(5 * (6 ** m) / (2 ** ((m - 1) / 2)))
    b3 = floor(5 * (6 ** m) / (3 ** ((m - 1) / 2)))
    return min(b2, b3, 6 ** m)


def dh13_bound(m):
    return min(6 ** m, floor(100 * (6 ** (m / 2 + 8.47))), floor(100 * (6 ** (m / 2 + 4.0))))


def save_json(path, obj):
    path.write_text(json.dumps(obj, indent=2) + "\n")


def serialize_family(name, U, V, meta):
    ok, msg = verify_mv_family(U, V)
    if not ok:
        raise RuntimeError(f"{name}: {msg}")
    fac = factorization_from_mv(U, V)
    M = len(U)
    for i in range(M):
        for j in range(M):
            if fac["A"][i][j] * fac["B"][i][j] != (1 if i == j else 0):
                raise RuntimeError("factorization")
    return {
        "name": name,
        "M": M,
        "m": len(U[0]),
        "U": U,
        "V": V,
        "A": fac["A"],
        "B": fac["B"],
        "rank_F2_B": fac["rank_F2_B"],
        "rank_F3_A": fac["rank_F3_A"],
        "offdiag_inner_products": family_inner_product_set(U, V),
        "symmetric": U == V,
        "meta": meta,
    }


def add_poly_rec(found, n, d, kind, poly, extra=None):
    if not is_weak_or_poly(poly, n):
        raise RuntimeError(f"bad poly {kind} n={n}")
    rec = {
        "n": n,
        "d": d,
        "kind": kind,
        "poly": poly,
        "M": 1 << n,
        "compact_dim": compact_dim(n, d),
        "grolmusz_binary_dim": grolmusz_binary_dim(n, d),
    }
    if extra:
        rec.update(extra)
    found.append(rec)


def best_for_dim(polys, m, pred):
    best = None
    for p in polys:
        if not pred(p):
            continue
        if p["compact_dim"] <= m:
            score = (p["M"], -p["compact_dim"], -p["d"])
            if best is None or score > best[0]:
                best = (score, p)
    return None if best is None else best[1]


def main():
    t0 = time.time()
    rng = random.Random(20261221)
    subprocess.check_call(
        ["g++", "-O3", "-std=c++17", str(OUT / "search_mv.cpp"), "-o", str(OUT / "search_mv")]
    )
    exe = str(OUT / "search_mv")

    polys = []
    searched = []
    for n in range(1, 6):
        lin = linear_weight_poly(n)
        add_poly_rec(polys, n, 1, "linear_weight", lin["poly"])
    for n in range(2, 11):
        bbr = bbr_poly(n)
        d = max(bbr["d"], poly_degree(bbr["poly"]))
        add_poly_rec(
            polys,
            n,
            d,
            "bbr_symmetric",
            bbr["poly"],
            {"a": bbr["a"], "b": bbr["b"]},
        )
    for n, d, sec in [
        (6, 2, 3),
        (7, 2, 3),
        (8, 2, 3),
        (9, 2, 3),
        (10, 2, 4),
        (11, 2, 8),
        (8, 3, 3),
        (9, 3, 3),
        (11, 3, 5),
        (12, 3, 5),
        (12, 4, 4),
    ]:
        poly, status = cpsat_weak_or_poly(n, d, sec)
        searched.append({"n": n, "d": d, "status": status, "found": poly is not None})
        print("polysearch", searched[-1], flush=True)
        if poly is not None:
            add_poly_rec(polys, n, poly_degree(poly), f"cpsat_deg{d}", poly, {"status": status})

    save_json(
        ART / "weak_or_polynomials.json",
        {
            "polynomials": [
                {**{k: v for k, v in p.items() if k != "poly"}, "poly": {str(k): v for k, v in p["poly"].items()}}
                for p in polys
            ],
            "searched": searched,
        },
    )

    table = []
    witnesses_meta = []
    for m in TABLE_MS:
        bbr_only = best_for_dim(polys, m, lambda p: p["kind"] == "bbr_symmetric")
        lin_or_bbr = best_for_dim(polys, m, lambda p: p["kind"] in ("bbr_symmetric", "linear_weight"))
        best = best_for_dim(polys, m, lambda p: True)
        row = {
            "m": m,
            "M_BBR_compact": 0 if bbr_only is None else bbr_only["M"],
            "BBR_construction": None
            if bbr_only is None
            else {k: bbr_only[k] for k in ("n", "d", "kind", "M", "compact_dim", "grolmusz_binary_dim")},
            "M_linear_or_BBR": 0 if lin_or_bbr is None else lin_or_bbr["M"],
            "M_best_lowdegree_compact": 0 if best is None else best["M"],
            "best_poly_construction": None
            if best is None
            else {k: best[k] for k in ("n", "d", "kind", "M", "compact_dim", "grolmusz_binary_dim")},
            "upper_trivial_6m": 6 ** m,
            "upper_DGY": dgy_bound(m),
            "upper_DH13": dh13_bound(m),
            "upper_min": min(6 ** m, dgy_bound(m), dh13_bound(m)),
        }
        table.append(row)
        print("table", m, row["M_BBR_compact"], row["M_best_lowdegree_compact"], flush=True)
        if best is not None:
            U, V, dim = compact_mv_from_poly(best["n"], best["poly"], best["d"])
            U, V = pad_family(U, V, m)
            payload = serialize_family(
                f"poly_compact_m{m}",
                U,
                V,
                {"construction": row["best_poly_construction"], "source": "compact_from_weak_or"},
            )
            save_json(ART / f"poly_compact_m{m}.json", payload)
            witnesses_meta.append(payload["name"])
        if bbr_only is not None:
            U, V, dim = compact_mv_from_poly(bbr_only["n"], bbr_only["poly"], bbr_only["d"])
            U, V = pad_family(U, V, m)
            payload = serialize_family(
                f"bbr_compact_m{m}",
                U,
                V,
                {"construction": row["BBR_construction"], "source": "classical_bbr_compact"},
            )
            save_json(ART / f"bbr_compact_m{m}.json", payload)

    save_json(ART / "benchmark_table.json", table)

    hunt = []
    tensor = []
    for m in HUNT_MS:
        base = best_for_dim(polys, m, lambda p: True)
        base_M = 0 if base is None else base["M"]
        local = {
            "M": base_M,
            "method": "baseline_construction",
            "payload": json.loads((ART / f"poly_compact_m{m}.json").read_text()),
        }
        print(f"hunt m={m} baseline={base_M}", flush=True)

        for name, U, V in structured_attempts(m, rng):
            if len(U) > local["M"]:
                local = {
                    "M": len(U),
                    "method": name,
                    "payload": serialize_family(f"hunt_m{m}_{name}", U, V, {"method": name}),
                }

        if m <= 6:
            proc = subprocess.run(
                [exe, "sym", str(m), "0", "7", "4000"], capture_output=True, text=True, timeout=8
            )
            fam, sym_best = parse_cpp_family(proc.stdout)
            local["sym_best"] = sym_best
            print("  sym", sym_best, flush=True)
            if fam and len(fam[0]) > local["M"]:
                local = {
                    "M": len(fam[0]),
                    "method": "symmetric_clique",
                    "payload": serialize_family(
                        f"hunt_m{m}_sym", fam[0], fam[1], {"method": "symmetric_clique"}
                    ),
                }

        target = local["M"] + 1
        UU, VV, st = cpsat_mv(m, target, 6 if m <= 10 else 4, symmetric=False)
        print("  cpsat", target, st, flush=True)
        if UU is not None:
            local = {
                "M": len(UU),
                "method": "cpsat",
                "payload": serialize_family(f"hunt_m{m}_cpsat", UU, VV, {"method": "cpsat", "status": st}),
            }

        for Mtry in (local["M"] + 1, local["M"] + 4):
            proc = subprocess.run(
                [exe, "asym", str(m), str(Mtry), str(50 + m + Mtry), "2500"],
                capture_output=True,
                text=True,
                timeout=6,
            )
            fam, _ = parse_cpp_family(proc.stdout)
            if fam and len(fam[0]) > local["M"]:
                local = {
                    "M": len(fam[0]),
                    "method": "cpp_local_search",
                    "payload": serialize_family(
                        f"hunt_m{m}_cpp", fam[0], fam[1], {"method": "cpp_local_search"}
                    ),
                }

        save_json(ART / f"best_m{m}.json", local["payload"])
        hunt.append(
            {
                "m": m,
                "baseline_M": base_M,
                "best_M": local["M"],
                "method": local["method"],
                "beat_baseline": local["M"] > base_M,
                "sym_best": local.get("sym_best"),
                "logM_over_m": math.log(local["M"]) / m,
            }
        )

        U, V = local["payload"]["U"], local["payload"]["V"]
        row = {
            "m": m,
            "M": local["M"],
            "offdiag_S": family_inner_product_set(U, V),
            "units_only": units_only(U, V),
            "tensor_M": local["M"] ** 2,
            "tensor_dim": m * m,
        }
        if local["M"] <= 40:
            TU, TV = tensor_families(U, V, U, V)
            ok, msg = verify_mv_family(TU, TV)
            row["naive_tensor_ok"] = bool(ok)
            row["naive_tensor_msg"] = msg
        else:
            row["naive_tensor_ok"] = False
            row["naive_tensor_msg"] = "skipped_large"
        tensor.append(row)
        print("  result", hunt[-1], "tensor", row["naive_tensor_ok"], flush=True)

    save_json(ART / "hunt_results.json", hunt)
    save_json(ART / "tensor_checks.json", tensor)

    index = []
    for path in sorted(ART.glob("*.json")):
        if path.name in {
            "benchmark_table.json",
            "hunt_results.json",
            "tensor_checks.json",
            "index.json",
            "weak_or_polynomials.json",
        }:
            continue
        data = json.loads(path.read_text())
        if "U" in data:
            index.append(
                {
                    "file": path.name,
                    "name": data["name"],
                    "M": data["M"],
                    "m": data["m"],
                    "rank_F2_B": data["rank_F2_B"],
                    "rank_F3_A": data["rank_F3_A"],
                }
            )
    save_json(ART / "index.json", {"witnesses": index, "table": table, "hunt": hunt, "tensor": tensor})
    print("elapsed", round(time.time() - t0, 2), "witnesses", len(index), flush=True)


if __name__ == "__main__":
    main()
