"""Shared scan helpers for Wave 7B."""
from __future__ import annotations

from pathlib import Path
import json
import time

from engine_client import run_batch
from families import alternating, bits, load_instance, lowmask, monomials_upto

ROOT = Path(__file__).resolve().parent
ART = ROOT / "artifacts"


def char_specs(n: int, weight2: bool, weight2_limit: int | None = None) -> list[str]:
    specs = [
        "unw",
        f"char {(1 << n) - 1}",
        f"char {alternating(n)}",
        f"char {lowmask(n, 6)}",
    ]
    for i in range(n):
        specs.append(f"char {1 << i}")
    if weight2:
        count = 0
        for i in range(n):
            for j in range(i + 1, n):
                specs.append(f"char {(1 << i) | (1 << j)}")
                count += 1
                if weight2_limit is not None and count >= weight2_limit:
                    break
            if weight2_limit is not None and count >= weight2_limit:
                break
    out = []
    seen = set()
    for spec in specs:
        if spec not in seen:
            seen.add(spec)
            out.append(spec)
    return out


def weight_specs(n: int) -> list[str]:
    specs = []
    # Degree-1 F3 weights, including the character 1+x_i and the vanishing weight 1+2x_i.
    for i in range(min(n, 6)):
        coeffs = [0] * n
        coeffs[i] = 1
        specs.append("lin 1 " + " ".join(map(str, coeffs)))
        coeffs[i] = 2
        specs.append("lin 1 " + " ".join(map(str, coeffs)))
    specs.append("lin 1 " + " ".join(["1"] * n))
    specs.append("lin 2 " + " ".join(["1"] * n))
    specs.append("lin 0 " + " ".join(["1"] * n))
    specs.append("lin 1 " + " ".join(["2"] * n))
    # Degree-2 F3 weights.
    specs.append("wpoly 2 1 0 1 3")  # 1 + x0 x1
    e2_terms = ["1 0"]
    for i in range(n):
        for j in range(i + 1, n):
            e2_terms.append(f"1 {(1 << i) | (1 << j)}")
    specs.append(f"wpoly {len(e2_terms)} " + " ".join(e2_terms))
    dick = ["1 0"]
    for i in range(n // 2):
        dick.append(f"1 {(1 << (2 * i)) | (1 << (2 * i + 1))}")
    specs.append(f"wpoly {len(dick)} " + " ".join(dick))
    # Quadratic phases (-1)^{r(x)}.
    specs.append("phase 1 3")  # x0 x1
    specs.append("phase " + str(n // 2) + " " + " ".join(str((1 << (2 * i)) | (1 << (2 * i + 1))) for i in range(n // 2)))
    e2_phase = []
    for i in range(n):
        for j in range(i + 1, n):
            e2_phase.append(str((1 << i) | (1 << j)))
    specs.append(f"phase {len(e2_phase)} " + " ".join(e2_phase))
    # Characters of F3-degree 1 and 2, for comparison.
    specs.append("char 1")
    specs.append("char 3")
    specs.append(f"char {(1 << n) - 1}")
    out = []
    seen = set()
    for spec in specs:
        if spec not in seen:
            seen.add(spec)
            out.append(spec)
    return out


def slim_row(row: dict, keep_coeff: bool) -> dict:
    rec = {k: row[k] for k in ("spec", "kind", "alpha", "rank", "dimker", "delta", "pivot")}
    if "f" in row:
        rec["f"] = row["f"]
        rec["profile"] = row.get("profile", [])
    if keep_coeff and "fcoeff" in row:
        rec["fcoeff"] = row["fcoeff"]
    if keep_coeff and "c" in row:
        rec["c"] = row["c"]
        rec["dual_sum"] = row.get("dual_sum")
    elif "c" in row:
        rec["dual_sum"] = row.get("dual_sum")
        rec["has_dual"] = True
    return rec


def scan_jobs(jobs: list[tuple], deadline: float, out_path: Path) -> dict:
    results = []
    for name, K, specs, keep_dual in jobs:
        if time.time() > deadline:
            results.append({"name": name, "K": K, "skipped": "deadline"})
            print(f"SKIP {name} K={K}", flush=True)
            continue
        q = load_instance(name)
        n = len(q).bit_length() - 1
        t0 = time.time()
        timeout = max(20, int(deadline - time.time()))
        try:
            batch = run_batch(n, K, bits(q), specs, dump=1, timeout=timeout)
        except Exception as exc:
            results.append({"name": name, "K": K, "error": str(exc)})
            print(f"ERR {name} K={K} {exc}", flush=True)
            out_path.write_text(json.dumps({"results": results}) + "\n")
            continue
        rows = []
        failing = []
        rescued = []
        for row in batch["rows"]:
            keep = row["pivot"] == 0 or (keep_dual and row["pivot"] == 1)
            rows.append(slim_row(row, keep_coeff=keep))
            if row["pivot"] == 0:
                failing.append(row["spec"])
            else:
                rescued.append(row["spec"])
        rec = {
            "name": name,
            "N": n,
            "K": K,
            "M": batch["eval"]["M"],
            "rankE": batch["eval"]["rankE"],
            "o_gt": batch["eval"]["o_gt"],
            "zeros": batch["eval"]["zeros"],
            "nfail": len(failing),
            "nrescue": len(rescued),
            "failing": failing,
            "rescued": rescued,
            "rows": rows,
            "seconds": round(time.time() - t0, 3),
        }
        results.append(rec)
        out_path.write_text(json.dumps({"results": results}) + "\n")
        print(
            f"{name:22s} K={K} M={rec['M']} o_gt={rec['o_gt']} fail={rec['nfail']} "
            f"rescue={rec['nrescue']} t={rec['seconds']:.1f}s",
            flush=True,
        )
    payload = {"results": results}
    out_path.write_text(json.dumps(payload) + "\n")
    return payload


def monomial_degree(n: int, K: int, coeff: list[int]) -> int:
    cols = monomials_upto(n, K)
    deg = 0
    for mask, c in zip(cols, coeff):
        if c:
            deg = max(deg, mask.bit_count())
    return deg
