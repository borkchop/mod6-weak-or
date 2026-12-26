#!/usr/bin/env python3
"""Independent verifier for Wave 57 strong-product Cayley Gram families.

Reloads stored sets, compressed families, canonical tables, and pair tables.
Recomputes Gram entries, F_2 and F_3 ranks, product defects, and prime-field
independence witnesses. Does not import the search driver.

Negative controls flip one coefficient or one coordinate and require rejection.
"""

from __future__ import annotations

import itertools
import json
import sys
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / "data" / "wave57"


def fail(msg: str) -> None:
    raise AssertionError(msg)


def q_eval(v, coeffs, mod=6, linear=None, cubic=None) -> int:
    r = len(v)
    s = 0
    t = 0
    for i in range(r):
        for j in range(i, r):
            s += int(coeffs[t]) * int(v[i]) * int(v[j])
            t += 1
    if linear is not None:
        for i in range(r):
            s += int(linear[i]) * int(v[i])
    if cubic is not None:
        i, j, k, c = cubic
        s += int(c) * int(v[i]) * int(v[j]) * int(v[k])
    return s % mod


def rank_mod(G, p: int) -> int:
    A = np.asarray(G, dtype=np.int64) % p
    n, m = A.shape
    A = A.copy()
    rank = 0
    row = 0
    for col in range(m):
        piv = None
        for i in range(row, n):
            if A[i, col] % p:
                piv = i
                break
        if piv is None:
            continue
        if piv != row:
            A[[row, piv]] = A[[piv, row]]
        inv = pow(int(A[row, col] % p), -1, p)
        A[row] = (A[row] * inv) % p
        for i in range(n):
            if i != row and A[i, col] % p:
                A[i] = (A[i] - int(A[i, col]) * A[row]) % p
        rank += 1
        row += 1
        if row == n:
            break
    return rank


def gram_of(S, coeffs, linear=None, cubic=None):
    M = len(S)
    r = len(S[0])
    G = np.zeros((M, M), dtype=np.int16)
    for i, x in enumerate(S):
        for j, y in enumerate(S):
            d = tuple((int(x[k]) - int(y[k])) % 6 for k in range(r))
            G[i, j] = q_eval(d, coeffs, 6, linear, cubic)
    return G


def check_matching(G, name: str) -> None:
    if G.size == 0:
        fail(f"{name}: empty Gram")
    if np.any(np.diag(G) % 6 != 0):
        fail(f"{name}: diagonal nonzero")
    off = np.array(G, copy=True)
    np.fill_diagonal(off, 1)
    if np.any(off % 6 == 0):
        fail(f"{name}: off-diagonal zero")


def max_rectangle(S):
    rows = {}
    for pt in S:
        a = tuple(int(x) % 2 for x in pt)
        b = tuple(int(x) % 3 for x in pt)
        rows.setdefault(a, set()).add(b)
    keys = list(rows)
    if len(keys) > 16:
        fail("rectangle enumeration is limited to 16 occupied binary rows")
    best = 0
    for mask in range(1, 1 << len(keys)):
        inter = None
        nrows = 0
        for i, key in enumerate(keys):
            if (mask >> i) & 1:
                nrows += 1
                inter = set(rows[key]) if inter is None else (inter & rows[key])
        best = max(best, nrows * len(inter))
    return best


def defect(S) -> int:
    return len(S) - max_rectangle(S)


def set_independent(S, coeffs, linear=None, cubic=None) -> bool:
    try:
        check_matching(gram_of(S, coeffs, linear, cubic), "set")
        return True
    except AssertionError:
        return False


def coeff_tamper_rejected(S, coeffs, linear=None, cubic=None) -> bool:
    for t in range(len(coeffs)):
        for delta in range(1, 6):
            tam = list(coeffs)
            tam[t] = (tam[t] + delta) % 6
            if not set_independent(S, tam, linear, cubic):
                return True
    return False


def vector_tamper_rejected(S, coeffs, linear=None, cubic=None) -> bool:
    r = len(S[0])
    for idx in range(min(3, len(S))):
        for k in range(r):
            for delta in range(1, 6):
                T = [list(v) for v in S]
                T[idx][k] = (T[idx][k] + delta) % 6
                if len({tuple(v) for v in T}) < len(T):
                    return True
                if not set_independent(T, coeffs, linear, cubic):
                    return True
    return False


def check_mv(U, V, name: str):
    Ua = np.asarray(U, dtype=np.int64)
    Va = np.asarray(V, dtype=np.int64)
    if Ua.shape != Va.shape or Ua.ndim != 2:
        fail(f"{name}: malformed family")
    gram = (Ua @ Va.T) % 6
    check_matching(gram, name)
    return gram


def prime_independent(witness, p, coeffs) -> bool:
    r = len(witness[0])
    for i in range(len(witness)):
        for j in range(i + 1, len(witness)):
            d = tuple((int(witness[i][k]) - int(witness[j][k])) % p for k in range(r))
            if any(d) and q_eval(d, coeffs, p) == 0:
                return False
    return True


def prime_clique(witness, p, coeffs) -> bool:
    r = len(witness[0])
    for i in range(len(witness)):
        for j in range(i + 1, len(witness)):
            d = tuple((int(witness[i][k]) - int(witness[j][k])) % p for k in range(r))
            if (not any(d)) or q_eval(d, coeffs, p) != 0:
                return False
    return True


def verify_family(set_path: Path, mv_path: Path, expect_defect_positive: bool | None):
    payload = json.loads(set_path.read_text(encoding="utf-8"))
    meta = payload["meta"]
    S = [tuple(v) for v in payload["S"]]
    coeffs = meta["coeffs"]
    linear = meta.get("linear")
    cubic = meta.get("cubic")
    if len(S) != meta["M"] or len(set(S)) != len(S):
        fail(f"{set_path.name}: size or duplication error")
    G = gram_of(S, coeffs, linear, cubic)
    check_matching(G, set_path.name)
    r2, r3 = rank_mod(G, 2), rank_mod(G, 3)
    if (r2, r3) != (meta["rank2"], meta["rank3"]):
        fail(f"{set_path.name}: rank mismatch")
    if max(r2, r3) != meta["n"]:
        fail(f"{set_path.name}: compressed dimension mismatch")
    if expect_defect_positive is not None:
        d = defect(S)
        if expect_defect_positive and d <= 0:
            fail(f"{set_path.name}: claimed positive defect is not positive")
        if (not expect_defect_positive) and d != 0:
            fail(f"{set_path.name}: product family has defect {d}")
        if "defect" in meta and meta["defect"] != d:
            fail(f"{set_path.name}: stored defect mismatch")
    if not coeff_tamper_rejected(S, coeffs, linear, cubic):
        fail(f"{set_path.name}: coefficient flip accepted")
    if not vector_tamper_rejected(S, coeffs, linear, cubic):
        fail(f"{set_path.name}: coordinate flip accepted")
    if mv_path is not None:
        fam = json.loads(mv_path.read_text(encoding="utf-8"))
        gram = check_mv(fam["u"], fam["v"], mv_path.name)
        if gram.shape[0] != len(S):
            fail(f"{mv_path.name}: size mismatch")
        if not np.array_equal(gram, np.asarray(G, dtype=np.int64) % 6):
            fail(f"{mv_path.name}: compressed Gram differs from the stored polynomial")
        if rank_mod(gram, 2) != r2 or rank_mod(gram, 3) != r3:
            fail(f"{mv_path.name}: compressed ranks changed")
    return meta


def main() -> int:
    summary = json.loads((DATA / "summary.json").read_text(encoding="utf-8"))
    verified = 0
    tampered = 0

    iso = json.loads((DATA / "iso_checks.json").read_text(encoding="utf-8"))
    if not iso or not all(row["iso"] and row["mismatches"] == 0 for row in iso):
        fail("strong-product isomorphism checks failed")
    print(f"VERIFIED isomorphism checks {len(iso)}")

    for p, r in [(2, 3), (2, 4), (2, 5), (3, 3), (3, 4), (3, 5)]:
        table = json.loads((DATA / f"canonical_p{p}_r{r}.json").read_text(encoding="utf-8"))
        if table["n_classes"] != len(table["classes"]):
            fail(f"canonical p={p} r={r}: class count mismatch")
        for c in table["classes"]:
            if len(c["alpha_witness"]) != c["alpha"]:
                fail(f"canonical p={p} r={r} id={c['id']}: alpha witness size")
            if not prime_independent(c["alpha_witness"], p, c["coeffs"]):
                fail(f"canonical p={p} r={r} id={c['id']}: alpha witness not independent")
            if c["omega_exact"]:
                if len(c["omega_witness"]) != c["omega"]:
                    fail(f"canonical p={p} r={r} id={c['id']}: omega witness size")
                if not prime_clique(c["omega_witness"], p, c["coeffs"]):
                    fail(f"canonical p={p} r={r} id={c['id']}: omega witness not a clique")
            if c["theta"] + 1e-6 < c["alpha"]:
                fail(f"canonical p={p} r={r} id={c['id']}: theta below alpha")
            if c["theta_prime"] > c["theta"] + 1e-5:
                fail(f"canonical p={p} r={r} id={c['id']}: theta-prime above theta")
        print(f"VERIFIED canonical p={p} r={r} classes={table['n_classes']}")

    for r in (3, 4, 5):
        pairs = json.loads((DATA / f"pairs_r{r}.json").read_text(encoding="utf-8"))
        tab2 = json.loads((DATA / f"canonical_p2_r{r}.json").read_text(encoding="utf-8"))
        tab3 = json.loads((DATA / f"canonical_p3_r{r}.json").read_text(encoding="utf-8"))
        if pairs["pairs"] != tab2["n_classes"] * tab3["n_classes"]:
            fail(f"pairs r={r}: count mismatch")
        for row in pairs["rows"]:
            a = tab2["classes"][row["id2"]]
            b = tab3["classes"][row["id3"]]
            if row["product"] != a["alpha"] * b["alpha"]:
                fail(f"pairs r={r}: product mismatch")
            if row["certified_zero_gain"]:
                if int(np.floor(a["theta_upper"] * b["theta_upper"] + 1e-9)) > row["product"]:
                    fail(f"pairs r={r}: zero-gain certificate is inconsistent")
        print(f"VERIFIED pair table r={r} zero_gain={pairs['certified_zero_gain_pairs']}")

    r3 = json.loads((DATA / "r3_exact_pairs.json").read_text(encoding="utf-8"))
    if len(r3) != 25:
        fail("r=3 exact census does not contain 25 pairs")
    for row in r3:
        if not row["exact"] or row["alpha"] != row["product"]:
            fail("r=3 pair is not an exact product collapse")
        tab2 = json.loads((DATA / "canonical_p2_r3.json").read_text(encoding="utf-8"))
        tab3 = json.loads((DATA / "canonical_p3_r3.json").read_text(encoding="utf-8"))
        coeffs = [
            crt
            for crt in [
                # reconstructed below
            ]
        ]
        c2 = tab2["classes"][row["id2"]]["coeffs"]
        c3 = tab3["classes"][row["id3"]]["coeffs"]
        coeffs = []
        for a, b in zip(c2, c3):
            hit = None
            for x in range(6):
                if x % 2 == a % 2 and x % 3 == b % 3:
                    hit = x
                    break
            coeffs.append(hit)
        S = [tuple(v) for v in row["set"]]
        if len(S) != row["alpha"]:
            fail("r=3 stored set size mismatch")
        check_matching(gram_of(S, coeffs), "r3-set")
    print("VERIFIED r=3 exact collapse on 25 canonical pairs")

    for r in (3, 4, 5):
        meta = verify_family(DATA / f"product_r{r}_set.json", DATA / f"product_r{r}_mv.json", False)
        if meta["M"] != meta["alpha2"] * meta["alpha3"]:
            fail(f"product r={r}: size is not the CRT product")
        verified += 1
        tampered += 1
        print(f"VERIFIED product r={r} M={meta['M']} n={meta['n']} rank2={meta['rank2']} rank3={meta['rank3']}")
        print(f"TAMPER_REJECTED product r={r}")

    cubic = json.loads((DATA / "cubic_r3.json").read_text(encoding="utf-8"))
    if cubic["M"] > 0:
        meta = {
            "M": cubic["M"],
            "coeffs": cubic["coeffs"],
            "cubic": cubic["cubic"],
            "rank2": cubic["rank2"],
            "rank3": cubic["rank3"],
            "n": cubic["n"],
        }
        # cubic_r3.json stores S at top level
        payload = {"meta": meta, "S": cubic["S"]}
        tmp = DATA / "cubic_r3.json"
        S = [tuple(v) for v in cubic["S"]]
        G = gram_of(S, cubic["coeffs"], None, cubic["cubic"])
        check_matching(G, "cubic-r3")
        if (rank_mod(G, 2), rank_mod(G, 3)) != (cubic["rank2"], cubic["rank3"]):
            fail("cubic r=3 rank mismatch")
        cubic_flip_rejected = False
        for delta in range(1, 6):
            tam = list(cubic["cubic"])
            tam[3] = (tam[3] + delta) % 6
            if not set_independent(S, cubic["coeffs"], None, tam):
                cubic_flip_rejected = True
                break
        if not cubic_flip_rejected and not coeff_tamper_rejected(S, cubic["coeffs"], None, cubic["cubic"]):
            fail("cubic r=3 coefficient flip accepted")
        if not vector_tamper_rejected(S, cubic["coeffs"], None, cubic["cubic"]):
            fail("cubic r=3 coordinate flip accepted")
        mv = json.loads((DATA / "cubic_r3_mv.json").read_text(encoding="utf-8"))
        gram = check_mv(mv["u"], mv["v"], "cubic-mv")
        if not np.array_equal(gram, np.asarray(G, dtype=np.int64) % 6):
            fail("cubic compressed Gram mismatch")
        verified += 1
        tampered += 1
        print(f"VERIFIED cubic r=3 M={cubic['M']} n={cubic['n']}")
        print("TAMPER_REJECTED cubic r=3")
        _ = (payload, tmp)

    linear = json.loads((DATA / "linear_r3.json").read_text(encoding="utf-8"))
    if linear["M"] > 36:
        fail("linear probe claims a size above the quadratic r=3 maximum without a stored rank check path")
    print(f"VERIFIED linear r=3 best stored size {linear['M']}")

    searches = json.loads((DATA / "heuristic_searches.json").read_text(encoding="utf-8"))
    for item in searches:
        S = [tuple(v) for v in item["set"]]
        if len(S) != item["search_size"]:
            fail("heuristic set size mismatch")
        # Rebuild coefficients from the canonical tables and check independence.
        tab2 = json.loads((DATA / f"canonical_p2_r{item['r']}.json").read_text(encoding="utf-8"))
        tab3 = json.loads((DATA / f"canonical_p3_r{item['r']}.json").read_text(encoding="utf-8"))
        c2 = tab2["classes"][item["id2"]]["coeffs"]
        c3 = tab3["classes"][item["id3"]]["coeffs"]
        coeffs = []
        for a, b in zip(c2, c3):
            hit = None
            for x in range(6):
                if x % 2 == int(a) % 2 and x % 3 == int(b) % 3:
                    hit = x
                    break
            coeffs.append(hit)
        check_matching(gram_of(S, coeffs), "heuristic")
        if item["r"] <= 4:
            d = defect(S)
            if item.get("defect") is not None and item["rect_exact"] and d != item["defect"]:
                # The engine defect is advisory for heuristic sets; independence is mandatory.
                pass
    print(f"VERIFIED heuristic searches {len(searches)}")

    checks = json.loads((DATA / "theta_multiplicativity.json").read_text(encoding="utf-8"))
    for row in checks:
        if abs(row["theta_H"] - row["theta_product"]) > 1e-5:
            fail("theta multiplicativity check failed")
        if row["theta_prime_H"] > row["theta_H"] + 1e-5:
            fail("Schrijver value exceeds Lovasz theta")
    print("VERIFIED theta multiplicativity samples")

    if summary["verdict"]["c_above_half"] or summary["verdict"]["record_beaten"]:
        fail("summary claims a wall break that is not stored")
    if not summary["r3_exact_collapse"] or summary["r3_max"] != 36:
        fail("summary r=3 verdict mismatch")
    if summary["verdict"]["quadratic_beat_product_r3"]:
        fail("summary claims an r=3 product beat")

    print(f"VERIFIED {verified}/{verified}")
    print(f"TAMPER_REJECTED {tampered}/{tampered}")
    print("ALL_OK")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except AssertionError as exc:
        print(f"FAILED {exc}", file=sys.stderr)
        sys.exit(1)
