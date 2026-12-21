#!/usr/bin/env python3
"""Wave 13D: finite-m tables, MV hunt, tensor checks."""
from __future__ import annotations

import json
import math
import random
import subprocess
import sys
import time
from itertools import combinations
from math import comb, floor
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

OUT = ROOT / "experiments" / "wave13d"
ART = OUT / "artifacts"
ART.mkdir(parents=True, exist_ok=True)

TABLE_MS = [4, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30]
HUNT_MS = [6, 8, 9, 10, 12, 14, 16]


def dgy_bound(m: int) -> int:
    b2 = floor(5 * (6 ** m) / (2 ** ((m - 1) / 2)))
    b3 = floor(5 * (6 ** m) / (3 ** ((m - 1) / 2)))
    return min(b2, b3, 6 ** m)


def dh13_bound(m: int) -> int:
    raw_847 = floor(100 * (6 ** (m / 2 + 8.47)))
    raw_4 = floor(100 * (6 ** (m / 2 + 4.0)))
    return min(6 ** m, raw_847, raw_4)


def monomials_upto(n, d):
    ms = [0]
    for k in range(1, d + 1):
        for idxs in combinations(range(n), k):
            mask = 0
            for i in idxs:
                mask |= 1 << i
            ms.append(mask)
    return ms


def cpsat_weak_or_poly(n, d, seconds):
    from ortools.sat.python import cp_model

    mons = monomials_upto(n, d)
    model = cp_model.CpModel()
    coeff = [model.NewIntVar(0, 5, f"c{i}") for i in range(len(mons))]
    model.Add(coeff[0] == 0)
    for x in range(1, 1 << n):
        s = sum(coeff[i] for i, mask in enumerate(mons) if mask & ~x == 0)
        r = model.NewIntVar(1, 5, f"r{x}")
        q = model.NewIntVar(0, max(1, len(mons)), f"q{x}")
        model.Add(s == 6 * q + r)
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = float(seconds)
    solver.parameters.num_search_workers = 4
    st = solver.Solve(model)
    status = solver.StatusName(st)
    if st not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        return None, status
    poly = {mons[i]: solver.Value(coeff[i]) for i in range(len(mons)) if solver.Value(coeff[i])}
    if not is_weak_or_poly(poly, n):
        raise RuntimeError("CP-SAT returned an invalid weak-OR polynomial")
    return poly, status


def discover_polynomials():
    """Return list of verified weak-OR polynomials with compact dimensions."""
    found = []
    # Linear weight works through n=5.
    for n in range(1, 6):
        lin = linear_weight_poly(n)
        found.append(
            {
                "n": n,
                "d": 1,
                "kind": "linear_weight",
                "poly": lin["poly"],
                "M": 1 << n,
                "compact_dim": compact_dim(n, 1),
                "grolmusz_binary_dim": grolmusz_binary_dim(n, 1),
                "status": "explicit",
            }
        )
    # Classical BBR for n=2..16.
    for n in range(2, 17):
        bbr = bbr_poly(n)
        if bbr and is_weak_or_poly(bbr["poly"], n):
            d = max(bbr["d"], poly_degree(bbr["poly"]))
            found.append(
                {
                    "n": n,
                    "d": d,
                    "kind": "bbr_symmetric",
                    "poly": bbr["poly"],
                    "a": bbr["a"],
                    "b": bbr["b"],
                    "M": 1 << n,
                    "compact_dim": compact_dim(n, d),
                    "grolmusz_binary_dim": grolmusz_binary_dim(n, d),
                    "status": "explicit",
                }
            )
    # Low-degree search: try d=2,3,4 for n up to 12, short timeouts.
    cache_path = ART / "weak_or_polynomials.json"
    searched = []
    for d, n_lo, n_hi, sec in [(2, 6, 11, 4), (3, 8, 12, 3), (4, 12, 13, 3)]:
        for n in range(n_lo, n_hi + 1):
            # skip if an equal-or-smaller degree already found for this n with same d
            poly, status = cpsat_weak_or_poly(n, d, sec)
            rec = {"n": n, "d": d, "status": status, "found": poly is not None}
            searched.append(rec)
            print("polysearch", rec, flush=True)
            if poly is not None:
                dd = poly_degree(poly)
                found.append(
                    {
                        "n": n,
                        "d": dd,
                        "kind": f"cpsat_deg{d}",
                        "poly": {str(k): v for k, v in poly.items()},
                        "poly_int": poly,
                        "M": 1 << n,
                        "compact_dim": compact_dim(n, dd),
                        "grolmusz_binary_dim": grolmusz_binary_dim(n, dd),
                        "status": status,
                    }
                )
    # Normalize poly keys to int
    norm = []
    for f in found:
        poly = f.get("poly_int", f["poly"])
        if poly and isinstance(next(iter(poly)), str):
            poly = {int(k): v for k, v in poly.items()}
        item = dict(f)
        item["poly"] = poly
        item.pop("poly_int", None)
        if not is_weak_or_poly(poly, item["n"]):
            raise RuntimeError(f"invalid poly n={item['n']} kind={item['kind']}")
        norm.append(item)
    serial = []
    for item in norm:
        serial.append(
            {
                **{k: v for k, v in item.items() if k != "poly"},
                "poly": {str(k): v for k, v in item["poly"].items()},
            }
        )
    cache_path.write_text(json.dumps({"polynomials": serial, "searched": searched}, indent=2) + "\n")
    return norm, searched


def best_for_dim(polys, m, kinds=None):
    best = None
    for p in polys:
        if kinds is not None and p["kind"] not in kinds and not any(p["kind"].startswith(k) for k in kinds):
            continue
        if p["compact_dim"] <= m:
            score = (p["M"], -p["compact_dim"], -p["d"])
            if best is None or score > best[0]:
                best = (score, p)
    return None if best is None else best[1]


def serialize_family(name, U, V, meta):
    ok, msg = verify_mv_family(U, V)
    if not ok:
        raise RuntimeError(f"{name} failed verification: {msg}")
    fac = factorization_from_mv(U, V)
    M = len(U)
    for i in range(M):
        for j in range(M):
            if fac["A"][i][j] * fac["B"][i][j] != (1 if i == j else 0):
                raise RuntimeError(f"{name} factorization is not identity")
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


def save_json(path: Path, obj):
    path.write_text(json.dumps(obj, indent=2) + "\n")


def construct_poly_family(p, m):
    U, V, dim = compact_mv_from_poly(p["n"], p["poly"], p["d"])
    if dim != p["compact_dim"]:
        raise RuntimeError("dimension mismatch")
    return pad_family(U, V, m)


def cpsat_mv(m, M, seconds, symmetric=False):
    from ortools.sat.python import cp_model

    model = cp_model.CpModel()
    U = [[model.NewIntVar(0, 5, f"u_{i}_{k}") for k in range(m)] for i in range(M)]
    V = U if symmetric else [[model.NewIntVar(0, 5, f"v_{i}_{k}") for k in range(m)] for i in range(M)]
    def lin_dot(row_u, row_v):
        terms = []
        for k in range(m):
            prod = model.NewIntVar(0, 25, f"p_{row_u[0].Name()}_{k}_{row_v[0].Name()}")
            model.AddMultiplicationEquality(prod, [row_u[k], row_v[k]])
            terms.append(prod)
        return sum(terms)

    for i in range(M):
        diag = lin_dot(U[i], V[i])
        q = model.NewIntVar(0, 5 * m, f"qd_{i}")
        model.Add(diag == 6 * q)
        for j in range(M):
            if i == j:
                continue
            s = lin_dot(U[i], V[j])
            r = model.NewIntVar(1, 5, f"r_{i}_{j}")
            q2 = model.NewIntVar(0, 5 * m, f"q_{i}_{j}")
            model.Add(s == 6 * q2 + r)
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = float(seconds)
    solver.parameters.num_search_workers = 4
    status = solver.Solve(model)
    name = solver.StatusName(status)
    if status not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        return None, None, name
    UU = [[solver.Value(U[i][k]) for k in range(m)] for i in range(M)]
    VV = [[solver.Value(V[i][k]) for k in range(m)] for i in range(M)]
    return UU, VV, name


def parse_cpp_family(text):
    lines = [ln.strip() for ln in text.splitlines() if ln.strip()]
    fam = None
    sym_best = None
    for i, ln in enumerate(lines):
        if ln.startswith("SYM_BEST "):
            parts = ln.split()
            sym_best = int(parts[1])
        if ln.startswith("FOUND "):
            _, Ms, ms = ln.split()
            M = int(Ms)
            U, V = [], []
            for row in lines[i + 1 : i + 1 + M]:
                left, right = row.split("|")
                U.append([int(x) for x in left.split()])
                V.append([int(x) for x in right.split()])
            fam = (U, V)
    return fam, sym_best


def structured_attempts(m, rng):
    found = []
    alphabet_sets = [[0, 1, 3, 4], [0, 1, 5], [0, 2, 3], [0, 3], [1, 3, 5], list(range(6))]
    for alph in alphabet_sets:
        U, V = [], []
        for _try in range(800):
            u = [rng.choice(alph) for _ in range(m)]
            v = [rng.choice(alph) for _ in range(m)]
            if ip_mod(u, v) != 0:
                continue
            ok = True
            for uu, vv in zip(U, V):
                if ip_mod(uu, v) == 0 or ip_mod(u, vv) == 0:
                    ok = False
                    break
            if ok:
                U.append(u)
                V.append(v)
        if len(U) >= 2 and verify_mv_family(U, V)[0]:
            found.append((f"greedy_alph_{''.join(map(str, alph))}", U, V))
    for _ in range(300):
        base = [rng.randrange(6) for _ in range(m)]
        vecs = [base[s:] + base[:s] for s in range(m)]
        clique = []
        for v in vecs:
            if sum(x * x for x in v) % 6 != 0:
                continue
            if all(ip_mod(v, w) != 0 for w in clique):
                clique.append(v)
        if len(clique) >= 2 and verify_mv_family(clique, clique)[0]:
            found.append(("circulant_sym", clique, clique))
    return found


def phase_table():
    t_start = time.time()
    print("discovering polynomials", flush=True)
    polys, searched = discover_polynomials()

    table_rows = []
    witnesses = []
    for m in TABLE_MS:
        bbr = best_for_dim(polys, m, kinds=["bbr_symmetric", "linear_weight"])
        # linear is included in the classical small-n baseline; also a BBR-only number
        bbr_only = best_for_dim(polys, m, kinds=["bbr_symmetric"])
        best_poly = best_for_dim(polys, m, kinds=None)
        row = {
            "m": m,
            "M_BBR_compact": 0 if bbr_only is None else bbr_only["M"],
            "BBR_construction": None
            if bbr_only is None
            else {k: bbr_only[k] for k in ("n", "d", "kind", "compact_dim", "grolmusz_binary_dim", "M")},
            "M_linear_or_BBR": 0 if bbr is None else bbr["M"],
            "M_best_lowdegree_compact": 0 if best_poly is None else best_poly["M"],
            "best_poly_construction": None
            if best_poly is None
            else {k: best_poly[k] for k in ("n", "d", "kind", "compact_dim", "grolmusz_binary_dim", "M")},
            "upper_trivial_6m": 6 ** m,
            "upper_DGY": dgy_bound(m),
            "upper_DH13": dh13_bound(m),
            "upper_min": min(6 ** m, dgy_bound(m), dh13_bound(m)),
        }
        table_rows.append(row)
        print("table", row["m"], row["M_BBR_compact"], row["M_best_lowdegree_compact"], flush=True)
        if best_poly is not None:
            U, V = construct_poly_family(best_poly, m)
            payload = serialize_family(
                f"poly_compact_m{m}",
                U,
                V,
                {"construction": row["best_poly_construction"], "source": "compact_from_weak_or"},
            )
            witnesses.append(payload)
            save_json(ART / f"poly_compact_m{m}.json", payload)
        if bbr_only is not None:
            U, V = construct_poly_family(bbr_only, m)
            payload = serialize_family(
                f"bbr_compact_m{m}",
                U,
                V,
                {"construction": row["BBR_construction"], "source": "classical_bbr_compact"},
            )
            witnesses.append(payload)
            save_json(ART / f"bbr_compact_m{m}.json", payload)

    save_json(ART / "benchmark_table.json", table_rows)
    print("table elapsed", round(time.time() - t_start, 2), flush=True)
    return polys, table_rows, witnesses


def phase_hunt(polys=None):
    t_start = time.time()
    rng = random.Random(20261221)
    subprocess.check_call(
        ["g++", "-O3", "-std=c++17", str(OUT / "search_mv.cpp"), "-o", str(OUT / "search_mv")]
    )
    if polys is None:
        cache = json.loads((ART / "weak_or_polynomials.json").read_text())
        polys = []
        for item in cache["polynomials"]:
            p = dict(item)
            p["poly"] = {int(k): v for k, v in item["poly"].items()}
            polys.append(p)

    hunt_results = []
    best_found = {}
    exe = OUT / "search_mv"
    for m in HUNT_MS:
        base = best_for_dim(polys, m, kinds=None)
        base_M = 0 if base is None else base["M"]
        print(f"hunt m={m} baseline M={base_M}", flush=True)
        local_best = {"M": base_M, "payload": None, "method": "baseline_construction"}
        # reload baseline payload if present
        pth = ART / f"poly_compact_m{m}.json"
        if pth.exists():
            local_best["payload"] = json.loads(pth.read_text())

        for name, U, V in structured_attempts(m, rng):
            if len(U) > local_best["M"]:
                payload = serialize_family(f"hunt_m{m}_{name}", U, V, {"method": name})
                local_best = {"M": len(U), "payload": payload, "method": name}

        if m <= 6:
            proc = subprocess.run(
                [str(exe), "sym", str(m), "0", "12345", "7000"],
                capture_output=True,
                text=True,
                timeout=15,
            )
            fam, sym_best = parse_cpp_family(proc.stdout)
            print("  sym", sym_best, flush=True)
            if fam and len(fam[0]) > local_best["M"]:
                payload = serialize_family(
                    f"hunt_m{m}_sym", fam[0], fam[1], {"method": "symmetric_clique"}
                )
                local_best = {"M": len(fam[0]), "payload": payload, "method": "symmetric_clique"}
            local_best["sym_best"] = sym_best

        target = local_best["M"] + 1
        slice_s = 12 if m <= 10 else 8
        print(f"  cpsat target {target}", flush=True)
        UU, VV, st = cpsat_mv(m, target, slice_s, symmetric=False)
        print("  cpsat", st, flush=True)
        if UU is not None:
            payload = serialize_family(f"hunt_m{m}_cpsat", UU, VV, {"method": "cpsat", "status": st})
            local_best = {"M": target, "payload": payload, "method": "cpsat"}
            for extra in (1, 3, 7):
                UU2, VV2, st2 = cpsat_mv(m, local_best["M"] + extra, 5, symmetric=False)
                print("  cpsat extra", extra, st2, flush=True)
                if UU2 is None:
                    break
                payload = serialize_family(
                    f"hunt_m{m}_cpsat", UU2, VV2, {"method": "cpsat", "status": st2}
                )
                local_best = {"M": len(UU2), "payload": payload, "method": "cpsat"}

        for Mtry in (local_best["M"] + 1, local_best["M"] + 4):
            proc = subprocess.run(
                [str(exe), "asym", str(m), str(Mtry), str(1000 + m * 10 + Mtry), "4000"],
                capture_output=True,
                text=True,
                timeout=10,
            )
            fam, _ = parse_cpp_family(proc.stdout)
            if fam and len(fam[0]) > local_best["M"]:
                payload = serialize_family(
                    f"hunt_m{m}_cpp", fam[0], fam[1], {"method": "cpp_local_search"}
                )
                local_best = {"M": len(fam[0]), "payload": payload, "method": "cpp_local_search"}

        if local_best["payload"] is not None:
            save_json(ART / f"best_m{m}.json", local_best["payload"])
        hunt_results.append(
            {
                "m": m,
                "baseline_M": base_M,
                "best_M": local_best["M"],
                "method": local_best["method"],
                "beat_baseline": local_best["M"] > base_M,
                "sym_best": local_best.get("sym_best"),
                "logM_over_m": (math.log(local_best["M"]) / m) if local_best["M"] else None,
            }
        )
        best_found[m] = local_best
        print("  hunt", hunt_results[-1], flush=True)

    save_json(ART / "hunt_results.json", hunt_results)

    tensor_rows = []
    for m in HUNT_MS:
        payload = best_found[m]["payload"]
        if payload is None:
            continue
        U, V = payload["U"], payload["V"]
        row = {
            "m": m,
            "M": payload["M"],
            "offdiag_S": family_inner_product_set(U, V),
            "units_only": units_only(U, V),
            "naive_tensor_ok": False,
            "tensor_M": payload["M"] ** 2,
            "tensor_dim": m * m,
        }
        if payload["M"] <= 36:
            TU, TV = tensor_families(U, V, U, V)
            ok, msg = verify_mv_family(TU, TV)
            row["naive_tensor_ok"] = bool(ok)
            row["naive_tensor_msg"] = msg
        else:
            bad = 0
            checked = 0
            M = payload["M"]
            lim = min(M, 10)
            for i in range(lim):
                for j in range(lim):
                    for k in range(lim):
                        for l in range(lim):
                            if i == k and j == l:
                                continue
                            checked += 1
                            if (ip_mod(U[i], V[k]) * ip_mod(U[j], V[l])) % 6 == 0:
                                bad += 1
            row["sample_tensor_offdiag_zeros"] = bad
            row["sample_checked"] = checked
            row["naive_tensor_ok"] = bad == 0
        tensor_rows.append(row)
        print("tensor", {k: row[k] for k in row if k != "naive_tensor_msg"}, flush=True)
    save_json(ART / "tensor_checks.json", tensor_rows)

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
        if "U" in data and "V" in data:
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
    table_rows = json.loads((ART / "benchmark_table.json").read_text())
    save_json(
        ART / "index.json",
        {"witnesses": index, "table": table_rows, "hunt": hunt_results, "tensor": tensor_rows},
    )
    print("hunt elapsed", round(time.time() - t_start, 2), "witnesses", len(index), flush=True)


def main():
    phase = sys.argv[1] if len(sys.argv) > 1 else "all"
    if phase in ("table", "all"):
        polys, _, _ = phase_table()
    else:
        polys = None
    if phase in ("hunt", "all"):
        phase_hunt(polys if phase == "all" else None)


if __name__ == "__main__":
    main()
