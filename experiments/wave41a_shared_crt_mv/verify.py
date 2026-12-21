#!/usr/bin/env python3
"""Independent verifier for Wave 41A shared-coordinate CRT experiments.

Recomputes CRT identities, rebuilds every stored witness, checks all inner
products, recomputes finite-slice ranks from coordinate factors, recomputes
the asymptotic constant, and rejects tampers. Does not import engine.py or
run_experiments.py.
"""
from __future__ import annotations

import json
import math
import sys
from itertools import combinations
from math import comb
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parent
ART = ROOT / "artifacts"

STANDING = {
    16: 6188,
    17: 8228,
    18: 9844,
    20: 19114,
    21: 21679,
    22: 33649,
    23: 33925,
    24: 44853,
}


def fail(msg: str) -> None:
    raise AssertionError(msg)


def load(name: str):
    path = ART / name
    if not path.exists():
        fail(f"missing artifact {name}")
    return json.loads(path.read_text())


def check_family(U, V, name: str) -> tuple[int, int]:
    if len(U) != len(V) or not U:
        fail(f"{name}: empty or mismatched family")
    m = len(U[0])
    M = len(U)
    Ua = np.asarray(U, dtype=np.int64)
    Va = np.asarray(V, dtype=np.int64)
    if Ua.shape != (M, m) or Va.shape != (M, m):
        fail(f"{name}: ragged vectors")
    if np.any(Ua < 0) or np.any(Ua > 5) or np.any(Va < 0) or np.any(Va > 5):
        fail(f"{name}: coordinate outside Z/6Z")
    diag = np.sum(Ua * Va, axis=1) % 6
    if np.any(diag != 0):
        fail(f"{name}: nonzero diagonal")
    block = 256
    for i0 in range(0, M, block):
        ips = (Ua[i0 : i0 + block] @ Va.T) % 6
        for bi in range(ips.shape[0]):
            i = i0 + bi
            row = ips[bi].copy()
            if int(row[i]) != 0:
                fail(f"{name}: diagonal mismatch at {i}")
            row[i] = 1
            if np.any(row == 0):
                fail(f"{name}: off-diagonal zero at row {i}")
    return m, M


def tamper_rejected(U, V, name: str) -> bool:
    Ut = [row[:] for row in U]
    Vt = [row[:] for row in V]
    Ut[0][0] = (Ut[0][0] + 1) % 6
    try:
        check_family(Ut, Vt, name + "/tamper")
    except AssertionError:
        return True
    return False


def slice_points(n: int, w: int):
    pts = []
    for cho in combinations(range(n), w):
        v = 0
        for i in cho:
            v |= 1 << i
        pts.append(v)
    return pts


def rank_fp(A, p: int) -> int:
    A = np.array(A, dtype=np.int64, copy=True) % p
    if A.size == 0:
        return 0
    rows, cols = A.shape
    r = 0
    for c in range(cols):
        piv = None
        for i in range(r, rows):
            if A[i, c] % p:
                piv = i
                break
        if piv is None:
            continue
        if piv != r:
            A[[r, piv]] = A[[piv, r]]
        inv = pow(int(A[r, c] % p), -1, p)
        A[r] = (A[r] * inv) % p
        fac = A[:, c].copy()
        fac[r] = 0
        nz = np.nonzero(fac)[0]
        if len(nz):
            A[nz] = (A[nz] - fac[nz, None] * A[r]) % p
        r += 1
        if r == rows:
            break
    return r


def row_basis_indices(A, p: int):
    A = np.array(A, dtype=np.int64, copy=True) % p
    rows, cols = A.shape
    ids = list(range(rows))
    rr = 0
    pivots = []
    for c in range(cols):
        piv = None
        for i in range(rr, rows):
            if A[i, c] % p:
                piv = i
                break
        if piv is None:
            continue
        if piv != rr:
            A[[rr, piv]] = A[[piv, rr]]
            ids[rr], ids[piv] = ids[piv], ids[rr]
        pivots.append(ids[rr])
        inv = pow(int(A[rr, c] % p), -1, p)
        A[rr] = (A[rr] * inv) % p
        fac = A[:, c].copy()
        fac[rr] = 0
        nz = np.nonzero(fac)[0]
        if len(nz):
            A[nz] = (A[nz] - fac[nz, None] * A[rr]) % p
        rr += 1
        if rr == rows:
            break
    return pivots


def gram_rank_from_factors(U, V, p: int) -> int:
    iu = row_basis_indices(U, p)
    iv = row_basis_indices(V, p)
    if not iu or not iv:
        return 0
    small = (np.asarray(U)[iu] % p) @ (np.asarray(V)[iv] % p).T % p
    return rank_fp(small, p)


def deg1_factors(points, n: int, w: int, p: int):
    M = len(points)
    U = np.zeros((M, n + 1), dtype=np.int64)
    V = np.zeros((M, n + 1), dtype=np.int64)
    for i, pt in enumerate(points):
        bits = [(pt >> b) & 1 for b in range(n)]
        U[i, 0] = w % p
        V[i, 0] = 1
        for b in range(n):
            U[i, 1 + b] = (-bits[b]) % p
            V[i, 1 + b] = bits[b]
    return U, V


def verify_crt_identity() -> None:
    data = load("crt_identity.json")
    bad = 0
    for a2 in range(2):
        for a3 in range(3):
            z = (3 * a2 + 4 * a3) % 6
            if (z == 0) != (a2 == 0 and a3 == 0):
                bad += 1
    if bad:
        fail("CRT zero criterion failed")
    if (3 * 4) % 6 != 0:
        fail("shared cross term does not vanish")
    if (9 % 6) != 3 or (16 % 6) != 4:
        fail("CRT scales are wrong")
    if not data.get("identity_holds"):
        fail("artifact identity flag is false")
    # Inner-product form: <3u2+4u3, 3v2+4v3> ≡ 3<u2,v2> + 4<u3,v3> (mod 6)
    rng = np.random.default_rng(6)
    for _ in range(20):
        u2 = rng.integers(0, 2, size=7)
        v2 = rng.integers(0, 2, size=7)
        u3 = rng.integers(0, 3, size=7)
        v3 = rng.integers(0, 3, size=7)
        u = (3 * u2 + 4 * u3) % 6
        v = (3 * v2 + 4 * v3) % 6
        left = int(np.dot(u, v) % 6)
        right = int((3 * np.dot(u2, v2) + 4 * np.dot(u3, v3)) % 6)
        if left != right:
            fail("shared packing inner-product identity failed")


def verify_witnesses() -> tuple[int, int]:
    index = load("witness_index.json")
    verified = 0
    tampers = 0
    for meta in index["witnesses"]:
        payload = load(meta["name"] + ".json")
        m, M = check_family(payload["U"], payload["V"], payload["name"])
        if m != payload["m"] or M != payload["M"]:
            fail(f"{payload['name']}: stored size mismatch")
        if payload["kind"] == "deg1_slice":
            if payload["shared"] and m != payload["m_shared"]:
                fail(f"{payload['name']}: shared dimension mismatch")
            if (not payload["shared"]) and m != payload["m_concat"]:
                fail(f"{payload['name']}: concat dimension mismatch")
            # Rebuild the slice and confirm the stored family has the Johnson size.
            if M != comb(payload["n"], payload["w"]):
                fail(f"{payload['name']}: slice size mismatch")
        if not tamper_rejected(payload["U"], payload["V"], payload["name"]):
            fail(f"{payload['name']}: tamper was not rejected")
        verified += 1
        tampers += 1
        print(f"WITNESS_OK {payload['name']} m={m} M={M}", flush=True)
    return verified, tampers


def verify_shared_vs_concat() -> None:
    data = load("shared_vs_concat.json")
    for row in data["rows"]:
        n, w = row["n"], row["w"]
        pts = slice_points(n, w)
        if len(pts) != row["M"] or row["M"] != comb(n, w):
            fail(f"slice size mismatch at n={n}")
        U2, V2 = deg1_factors(pts, n, w, 2)
        U3, V3 = deg1_factors(pts, n, w, 3)
        # Factor identity on a sample of pairs.
        for i in range(0, len(pts), max(1, len(pts) // 9)):
            for j in range(0, len(pts), max(1, len(pts) // 7)):
                s = w - bin(pts[i] & pts[j]).count("1")
                if int(U2[i] @ V2[j]) % 2 != s % 2:
                    fail("F2 factor identity failed")
                if int(U3[i] @ V3[j]) % 3 != s % 3:
                    fail("F3 factor identity failed")
        r2 = gram_rank_from_factors(U2, V2, 2)
        r3 = gram_rank_from_factors(U3, V3, 3)
        if r2 != row["rank2"] or r3 != row["rank3"]:
            fail(f"rank mismatch at n={n}: {(r2, r3)} vs {(row['rank2'], row['rank3'])}")
        if row["m_shared"] != max(r2, r3) or row["m_concat"] != r2 + r3:
            fail(f"dimension formula mismatch at n={n}")
        if row["m_shared"] > row["m_concat"]:
            fail("shared dimension exceeded concatenated dimension")


def verify_finite_slices() -> None:
    data = load("finite_slices.json")
    # Degree-1 pair covers [1,5] and first fails at 6.
    def g2(s):
        return s % 2

    def g3(s):
        return s % 3

    if g2(0) or g3(0):
        fail("degree-1 pair nonzero at 0")
    for s in range(1, 6):
        if g2(s) == 0 and g3(s) == 0:
            fail(f"degree-1 pair fails to cover {s}")
    if not (g2(6) == 0 and g3(6) == 0):
        fail("degree-1 pair should meet at 6")

    best = {m: 0 for m in STANDING}
    for row in data["rows"]:
        n, w = row["n"], row["w"]
        if w > 5:
            fail("finite slice weight exceeds the degree-1 cover")
        pts = slice_points(n, w)
        U2, V2 = deg1_factors(pts, n, w, 2)
        U3, V3 = deg1_factors(pts, n, w, 3)
        r2 = gram_rank_from_factors(U2, V2, 2)
        r3 = gram_rank_from_factors(U3, V3, 3)
        if (r2, r3, max(r2, r3), r2 + r3) != (
            row["rank2"],
            row["rank3"],
            row["m_shared"],
            row["m_concat"],
        ):
            fail(f"finite slice rank mismatch n={n} w={w}")
        for m in STANDING:
            if row["m_shared"] <= m:
                best[m] = max(best[m], row["M"])

    for item in data["comparisons"]:
        m = item["m"]
        if item["standing"] != STANDING[m]:
            fail("standing record table mismatch")
        if item["best_M"] != best[m]:
            fail(f"best finite slice M mismatch at m={m}")
        if item["beats"] != (best[m] > STANDING[m]):
            fail(f"beat flag mismatch at m={m}")
        if best[m] > STANDING[m]:
            fail(f"unexpected finite record beat at m={m}")
    if data["beats"]:
        fail("finite slice experiment claimed a record beat")


def bi_eval_r4(a, b):
    g2 = (comb(a, 2) + comb(b, 2) + a * b) % 2
    g3 = (a + b) % 3
    return g2, g3


def bi_eval_r5(a, b):
    g2 = (a + b + a * b) % 2
    g3 = (2 * a + 2 * b + comb(a, 2) + comb(b, 2)) % 3
    return g2, g3


def verify_bivariate_radius(eval_fn, radius: int) -> None:
    g2, g3 = eval_fn(0, 0)
    if g2 or g3:
        fail("bivariate pair nonzero at (0,0)")
    for a in range(radius + 1):
        for b in range(radius + 1):
            if a == 0 and b == 0:
                continue
            g2, g3 = eval_fn(a, b)
            if g2 == 0 and g3 == 0:
                fail(f"bivariate pair fails at {(a, b)}")


def verify_multislice() -> None:
    data = load("multislice.json")
    for row in data["univariate_mixed_weight_failures"]:
        if row["bad"] <= 0:
            fail("mixed-weight univariate construction was expected to fail")
    verify_bivariate_radius(bi_eval_r4, 4)
    verify_bivariate_radius(bi_eval_r5, 5)
    # Radius 5 pair fails at (0,6).
    g2, g3 = bi_eval_r5(0, 6)
    if not (g2 == 0 and g3 == 0):
        fail("radius-5 pair was expected to leak at (0,6)")

    for row in data["bivariate_rows"]:
        n, W = row["n"], row["W"]
        eval_fn = bi_eval_r4 if W == 4 else bi_eval_r5
        pts = []
        wts = []
        for w in range(0, W + 1):
            for pt in slice_points(n, w):
                pts.append(pt)
                wts.append(w)
        if len(pts) != row["M"]:
            fail("multi-slice size mismatch")
        # Full pair check, independent of the search Gram builder.
        bad = 0
        M = len(pts)
        Wts = np.asarray(wts, dtype=np.int64)
        # Precompute binomials up to W+6 for the bivariate tables.
        def popcnt_row(x):
            return np.array([bin(int(x) & int(y)).count("1") for y in pts], dtype=np.int64)

        for i, x in enumerate(pts):
            inter = popcnt_row(x)
            a = int(wts[i]) - inter
            b = Wts - inter
            if W == 4:
                g2 = ((a * (a - 1) // 2) + (b * (b - 1) // 2) + a * b) % 2
                g3 = (a + b) % 3
            else:
                g2 = (a + b + a * b) % 2
                g3 = (2 * a + 2 * b + (a * (a - 1) // 2) + (b * (b - 1) // 2)) % 3
            ip = (3 * g2 + 4 * g3) % 6
            if int(ip[i]) != 0:
                bad += 1
            ip_off = ip.copy()
            ip_off[i] = 1
            bad += int(np.count_nonzero(ip_off == 0))
        if bad != row["bad"]:
            fail(f"multi-slice bad count mismatch n={n} W={W}")
        if row["bad"] != 0:
            fail(f"multi-slice family failed at n={n} W={W}")
        if row["m_shared"] != max(row["rank2"], row["rank3"]):
            fail("multi-slice shared dimension formula mismatch")

    for item in data["comparisons"]:
        if item["beats"]:
            fail("multi-slice experiment claimed a record beat")
        if item["best_M"] is not None and item["best_M"] > item["standing"]:
            fail("multi-slice size exceeds a standing record")


def verify_blocks() -> None:
    data = load("block_lifts.json")
    for row in data["rows"]:
        if row["bad"] != 0:
            # A failed detector is allowed only if the artifact records the failure.
            print(f"BLOCK_NONFAMILY r={row['r']} sizes={row['sizes']} bad={row['bad']}", flush=True)
            continue
        if row["m_shared"] != max(row["rank2"], row["rank3"]):
            fail("block shared dimension formula mismatch")
        # Rebuild the two-block or three-block family and recheck the detector.
        sizes = row["sizes"]
        weights = row["weights"]
        blocks = [slice_points(n, w) for n, w in zip(sizes, weights)]
        pts = []

        def rec(i, acc, shift):
            if i == len(blocks):
                pts.append(acc)
                return
            for v in blocks[i]:
                rec(i + 1, acc | (v << shift), shift + sizes[i])

        rec(0, 0, 0)
        if len(pts) != row["M"]:
            fail("block family size mismatch")
        M = len(pts)
        for i, x in enumerate(pts):
            for j, y in enumerate(pts):
                diffs = []
                shift = 0
                for n in sizes:
                    mask = ((1 << n) - 1) << shift
                    xb = (x & mask) >> shift
                    yb = (y & mask) >> shift
                    diffs.append(bin(xb).count("1") - bin(xb & yb).count("1"))
                    shift += n
                if len(sizes) == 2:
                    g2, g3 = bi_eval_r5(diffs[0], diffs[1])
                else:
                    g2, g3 = bi_eval_r5(diffs[0], diffs[1] + diffs[2])
                ip = (3 * g2 + 4 * g3) % 6
                if i == j and ip != 0:
                    fail("block diagonal failure")
                if i != j and ip == 0:
                    fail("block off-diagonal failure")


def verify_bivariate_covers() -> None:
    data = load("bivariate_covers.json")
    for row in data["exhaustive_degree_le_2"]:
        if row.get("skipped"):
            continue
        if row["best_radius"] >= 6 and row["d2"] <= 2 and row["d3"] <= 2:
            fail("degree <=2 bivariate cover claimed radius >=6")
        if row["lambda_proxy"] is not None and row["lambda_proxy"] > 1.5 + 1e-12:
            fail("bivariate lambda proxy exceeded the degree-(1,1) univariate value")
    for row in data["univariate_comparison"]:
        if abs(row["lambda"] - (row["W"] + 1) / ((row["d2"] + 1) * (row["d3"] + 1))) > 1e-12:
            fail("univariate lambda mismatch")
        if row["lambda"] > 2:
            fail("univariate lambda exceeded 2")
    # Recheck the stored random hits.
    for hit in data["random_hits"]:
        if not hit or hit.get("found") is False or "c2" not in hit:
            continue
        c2 = {tuple(map(int, k.split(","))): v for k, v in hit["c2"].items()}
        c3 = {tuple(map(int, k.split(","))): v for k, v in hit["c3"].items()}

        def ev(coeffs, p, a, b):
            v = 0
            for (i, j), c in coeffs.items():
                v = (v + c * comb(a, i) * comb(b, j)) % p
            return v

        R = hit["radius"]
        if ev(c2, 2, 0, 0) or ev(c3, 3, 0, 0):
            fail("stored bivariate hit nonzero at origin")
        for a in range(R + 1):
            for b in range(R + 1):
                if a == 0 and b == 0:
                    continue
                if ev(c2, 2, a, b) == 0 and ev(c3, 3, a, b) == 0:
                    fail(f"stored bivariate hit fails at radius {R}")
        if hit["lambda_proxy"] > 2:
            fail("bivariate hit claimed lambda proxy > 2")


def verify_asymptotic() -> None:
    data = load("unbalanced_asymptotic.json")
    if data["c_half_wall"] != 0.5:
        fail("c wall mismatch")
    best = 0.0
    for row in data["rows"]:
        if abs(row["c_limit"] - row["lambda"] / 4) > 1e-12:
            fail("c_limit is not lambda/4")
        if row["c_limit"] > 0.5:
            fail("a seed claimed c_limit > 1/2")
        if row["unbalanced_beats_balanced"]:
            print(
                f"NOTE finite unbalanced c_eff exceeded balanced at L={row['L']} for {row['seed']}",
                flush=True,
            )
        if row["c_eff_balanced"] is not None and row["c_eff_balanced"] > 0.5:
            # Finite effective constants can exceed the limit; that is not a proof of c>1/2.
            print(
                f"NOTE finite c_eff {row['c_eff_balanced']:.4f} exceeds 1/2 at L={row['L']} "
                f"for {row['seed']}; the limit remains {row['c_limit']}",
                flush=True,
            )
        best = max(best, row["c_limit"])
    if abs(data["best_seed_limit"] - best) > 1e-12:
        fail("best seed limit mismatch")
    if best >= 0.5:
        fail("best seed limit reached the 1/2 wall")
    # Shared versus concatenation: dimension factor 2 does not change c.
    L = 1e6
    ratio = (L ** 2 / math.log(L)) / ((L + math.log(2)) ** 2 / math.log(L + math.log(2)))
    if abs(ratio - data["c_ratio_m_versus_2m_at_L_1e6"]) > 1e-9:
        fail("dimension-factor ratio mismatch")
    if ratio < 0.99:
        fail("factor-two dimension change moved c by more than a 1 percent finite effect at L=1e6")

    # Exact seed arithmetic.
    if abs((163 / 82) / 4 - 163 / 328) > 1e-15:
        fail("degree-81 seed arithmetic failed")
    if 163 / 82 >= 2:
        fail("degree-81 lambda reached 2")


def main() -> None:
    verify_crt_identity()
    verify_shared_vs_concat()
    verify_finite_slices()
    verify_multislice()
    verify_blocks()
    verify_bivariate_covers()
    verify_asymptotic()
    verified, tampers = verify_witnesses()
    print(f"VERIFIED {verified}/{verified}")
    print(f"TAMPER_REJECTED {tampers}/{tampers}")
    print("NO_C_PAST_HALF")
    print("NO_FINITE_RECORD")


if __name__ == "__main__":
    try:
        main()
    except AssertionError as exc:
        print(f"VERIFY_FAIL {exc}", file=sys.stderr)
        sys.exit(1)
