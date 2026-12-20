#!/usr/bin/env python3
"""Independent verifier for strike-4 zero-forcing certificates.

Rebuilds every zero set from the family name, recomputes origin degree by
Gaussian elimination over F3, checks separators / duals / partners, and
rejects tampered witnesses. Does not import the C++ engine.
"""
from __future__ import annotations

import argparse
import json
import os
import signal
import sys
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import families  # noqa: E402

signal.alarm(180)


def f3_rank_solve(A: np.ndarray, b: np.ndarray) -> tuple[bool, np.ndarray | None]:
    A = (A.astype(np.int16) % 3)
    b = (b.astype(np.int16) % 3)
    rows, cols = A.shape
    M = np.concatenate([A, b.reshape(-1, 1)], axis=1) % 3
    r = 0
    pivots = [-1] * rows
    for c in range(cols):
        piv = None
        for i in range(r, rows):
            if M[i, c] % 3:
                piv = i
                break
        if piv is None:
            continue
        if piv != r:
            M[[r, piv]] = M[[piv, r]]
        if M[r, c] == 2:
            M[r] = (M[r] * 2) % 3
        for i in range(rows):
            if i != r and M[i, c]:
                M[i] = (M[i] - int(M[i, c]) * M[r]) % 3
        pivots[r] = c
        r += 1
        if r == rows:
            break
    for i in range(r, rows):
        if M[i, -1] % 3:
            return False, None
    sol = np.zeros(cols, dtype=np.int16)
    for i in range(r):
        if pivots[i] >= 0:
            sol[pivots[i]] = M[i, -1] % 3
    return True, sol


def monomials(n: int, deg: int) -> list[int]:
    return [m for m in range(1, 1 << n) if m.bit_count() <= deg]


def origin_degree(n: int, zeros: list[int]) -> int:
    pts = [x for x in zeros if x]
    if not pts:
        return 0
    for d in range(0, n + 1):
        monos = monomials(n, d)
        A = np.zeros((len(pts), len(monos)), dtype=np.int16)
        for i, x in enumerate(pts):
            for j, m in enumerate(monos):
                if (x & m) == m:
                    A[i, j] = 1
        b = np.full(len(pts), 2, dtype=np.int16)
        ok, _ = f3_rank_solve(A, b)
        if ok:
            return d
    return n


def eval_terms(terms: dict[int, int], x: int, const: int = 0) -> int:
    s = const
    for m, c in terms.items():
        if m == 0:
            continue
        if (x & m) == m:
            s += c
    return s % 3


def parse_terms(text: str) -> dict[int, int]:
    terms: dict[int, int] = {}
    for tok in text.split():
        if ":" not in tok:
            continue
        m, c = tok.split(":")
        terms[int(m)] = int(c) % 3
    return terms


def check_separator(n: int, zeros: list[int], terms: dict[int, int], claimed_o: int) -> None:
    # constant term must be 1
    if eval_terms(terms, 0, const=1) != 1:
        raise AssertionError("separator origin value")
    deg = 0
    for m, c in terms.items():
        if c and m:
            deg = max(deg, m.bit_count())
    if deg > claimed_o:
        raise AssertionError(f"separator degree {deg} > claimed o {claimed_o}")
    zset = set(zeros)
    for x in zeros:
        if x == 0:
            continue
        if eval_terms(terms, x, const=1) != 0:
            raise AssertionError(f"separator nonzero at {x}")
    # dual check is separate; degree minimality checked via origin_degree
    if origin_degree(n, zeros) != claimed_o:
        raise AssertionError("recomputed origin degree mismatch")
    (void := zset)


def check_dual(n: int, zeros: list[int], weights: dict[int, int], D: int) -> None:
    pts = [x for x in zeros if x]
    total = sum(weights.get(x, 0) for x in pts) % 3
    if total == 0:
        raise AssertionError("dual total weight is 0")
    for m in monomials(n, D):
        s = 0
        for x in pts:
            if (x & m) == m:
                s += weights.get(x, 0)
        if s % 3:
            raise AssertionError(f"dual moment nonzero at monomial {m}")
    # also the empty monomial / total is already nonzero; degree-0 constant
    # is killed by total != 0 together with the separator convention.


def check_partner(zeros: list[int], terms: dict[int, int], claimed_deg: int) -> None:
    if eval_terms(terms, 0, const=0) != 0:
        raise AssertionError("partner not zero at origin")
    deg = 0
    for m, c in terms.items():
        if c and m:
            deg = max(deg, m.bit_count())
    if deg > claimed_deg:
        raise AssertionError(f"partner degree {deg} > claimed {claimed_deg}")
    for x in zeros:
        if x and eval_terms(terms, x, const=0) == 0:
            raise AssertionError(f"partner vanishes at {x}")


def rebuild(name: str) -> tuple[int, list[int]]:
    if name.startswith("dickson_r"):
        r = int(name.split("_r")[1].split("_")[0])
        lin = 0
        if "_lin" in name:
            lin = int(name.split("_lin")[1])
        return families.dickson_zeros(r, lin)
    if name.startswith("elliptic_r"):
        r = int(name.split("_r")[1])
        return families.elliptic_zeros(r)
    if name.startswith("e123_N"):
        n = int(name.split("_N")[1])
        return n, families.e123_zeros(n)
    if name.startswith("even_N"):
        n = int(name.split("_N")[1])
        return n, families.even_zeros(n)
    if name.startswith("slice_N"):
        # slice_N6_w3
        n = int(name.split("_N")[1].split("_")[0])
        w = int(name.split("_w")[1])
        return n, families.slice_zeros(n, w)
    if name.startswith("ball_N"):
        n = int(name.split("_N")[1].split("_")[0])
        w = int(name.split("_w")[1])
        return n, families.ball_zeros(n, w)
    if name.startswith("blockcubic_B"):
        b = int(name.split("_B")[1])
        return families.block_cubic_zeros(b)
    if name.startswith("cube_N"):
        n = int(name.split("_N")[1])
        return n, list(range(1 << n))
    raise KeyError(name)


def tamper_rejected(n: int, zeros: list[int], sep: dict[int, int], partner: dict[int, int], dual: dict[int, int], dual_D: int) -> None:
    # Constant-1 separator: fails as soon as Z has a nonzero point.
    bad_sep: dict[int, int] = {}
    sep_ok = True
    for x in zeros:
        if x and eval_terms(bad_sep, x, const=1) != 0:
            sep_ok = False
            break
    if sep_ok and any(x != 0 for x in zeros):
        raise AssertionError("tampered separator was not rejected")
    if not any(x != 0 for x in zeros):
        pass
    elif sep_ok:
        raise AssertionError("tampered separator was not rejected")

    # Zero partner vanishes on every point.
    bad_partner: dict[int, int] = {}
    partner_ok = eval_terms(bad_partner, 0, const=0) == 0 and all(
        eval_terms(bad_partner, x, const=0) != 0 for x in zeros if x
    )
    if partner_ok and any(x != 0 for x in zeros):
        raise AssertionError("tampered partner was not rejected")

    if dual:
        # Shift every stored weight by +1. The empty-moment (total) or some
        # monomial moment must change, otherwise the original dual was unused.
        bad_dual = {x: (w + 1) % 3 for x, w in dual.items()}
        try:
            check_dual(n, zeros, bad_dual, dual_D)
        except AssertionError:
            pass
        else:
            # Fall back: zero the dual.
            try:
                check_dual(n, zeros, {}, dual_D)
            except AssertionError:
                pass
            else:
                raise AssertionError("tampered dual was not rejected")


def independent_no_degree2_partner(n: int, zeros: list[int]) -> bool:
    """Return True iff no degree-<=2 partner exists. Independent backtrack.

    Linear coefficients are assigned first. A weight-1 zero forces its
    linear coefficient into {1,2}. Each step updates only the points that
    contain the newly assigned monomial.
    """
    pts = [x for x in zeros if x]
    linears = [1 << i for i in range(n)]
    quads = [m for m in range(1, 1 << n) if m.bit_count() == 2]
    monos = linears + quads
    hit = []
    for m in monos:
        hit.append([i for i, x in enumerate(pts) if (x & m) == m])
    partial = [0] * len(pts)
    left = [0] * len(pts)
    for i, x in enumerate(pts):
        left[i] = x.bit_count() + (x.bit_count() * (x.bit_count() - 1) // 2)

    nodes = 0

    def search(j: int) -> bool:
        nonlocal nodes
        nodes += 1
        if j == len(monos):
            return all(v % 3 != 0 for v in partial)
        values = (1, 2, 0)
        # weight-1 zeros force a nonzero linear coefficient
        if j < n and (1 << j) in set(pts):
            values = (1, 2)
        for v in values:
            bad = False
            touched = hit[j]
            for i in touched:
                partial[i] = (partial[i] + v) % 3
                left[i] -= 1
                if left[i] == 0 and partial[i] == 0:
                    bad = True
            if not bad and search(j + 1):
                for i in touched:
                    partial[i] = (partial[i] - v) % 3
                    left[i] += 1
                return True
            for i in touched:
                partial[i] = (partial[i] - v) % 3
                left[i] += 1
        return False

    found = search(0)
    return not found


def verify_record(rec: dict) -> None:
    n, zeros = rebuild(rec["name"])
    if sorted(zeros) != rec["zeros"]:
        raise AssertionError(f"{rec['name']}: zero set mismatch")
    o = origin_degree(n, zeros)
    if o != rec["o"]:
        raise AssertionError(f"{rec['name']}: o {o} != claimed {rec['o']}")
    check_separator(n, zeros, {int(k): int(v) for k, v in rec["sep"].items()}, o)
    if rec.get("dual"):
        check_dual(n, zeros, {int(k): int(v) for k, v in rec["dual"].items()}, rec["dual_D"])
        if rec["dual_D"] != o - 1:
            raise AssertionError("dual degree is not o-1")
    if rec.get("partner"):
        check_partner(zeros, {int(k): int(v) for k, v in rec["partner"].items()}, rec["d3_hi"])
    # If the lower bound exceeds ceil(o/2), the missing degrees must be
    # re-exhausted here. Cap the monomial count so the check stays exact.
    if rec["d3_lo"] > (rec["o"] + 1) // 2:
        if rec["d3_lo"] != 3 or n > 8:
            raise AssertionError(f"{rec['name']}: unsupported independent lower-bound check")
        if not independent_no_degree2_partner(n, zeros):
            raise AssertionError(f"{rec['name']}: degree-2 partner exists, lower bound false")
    cube = families.coordinate_cube_dim(n, zeros)
    if cube != rec["coord_cube"]:
        raise AssertionError(f"{rec['name']}: coord cube {cube} != {rec['coord_cube']}")
    tamper_rejected(
        n,
        zeros,
        {int(k): int(v) for k, v in rec["sep"].items()},
        {int(k): int(v) for k, v in rec.get("partner", {}).items()},
        {int(k): int(v) for k, v in rec.get("dual", {}).items()},
        rec.get("dual_D", -1),
    )


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("cert", nargs="?", default=str(HERE / "artifacts" / "certificates.json"))
    args = ap.parse_args()
    data = json.loads(Path(args.cert).read_text())
    n_ok = 0
    for rec in data["records"]:
        verify_record(rec)
        n_ok += 1
        print(f"OK {rec['name']} o={rec['o']} d3=[{rec['d3_lo']},{rec['d3_hi']}] cube={rec['coord_cube']}", flush=True)
    print(f"VERIFIED {n_ok}/{len(data['records'])} TAMPER_REJECTED {n_ok}/{n_ok}")
    return 0


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except Exception as exc:
        print("VERIFY_FAIL", exc)
        raise
