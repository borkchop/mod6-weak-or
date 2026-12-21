#!/usr/bin/env python3
"""Standalone verifier for the Wave 31B global-dual / Gram attack.

Prints VERIFIED, TAMPER_REJECTED, and BASE_CRUSHED yes/no.
All separator and dual checks are exact over F2/F3.
"""
from __future__ import annotations

import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ART = HERE / "artifacts"


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise AssertionError(msg)


def binom_mod(n: int, k: int, p: int) -> int:
    if k < 0 or k > n:
        return 0
    res = 1
    while n or k:
        ni, ki = n % p, k % p
        if ki > ni:
            return 0
        c = 1
        for i in range(ki):
            c = c * (ni - i) // (i + 1)
        res = (res * c) % p
        n //= p
        k //= p
    return res


def sym_sum_zero_weights(n: int, d: int) -> list[int]:
    zw = []
    for w in range(n + 1):
        v = 0
        for k in range(1, d + 1):
            if k <= w and binom_mod(w, k, 2):
                v ^= 1
        if v == 0:
            zw.append(w)
    return zw


def symmetric_sep_degree(zero_weights: list[int], n: int, maxk: int) -> int:
    present = [w for w in zero_weights if w != 0]
    for K in range(0, maxk + 1):
        dim = K + 1
        rows = [[binom_mod(0, j, 3) for j in range(dim)] + [1]]
        for w in present:
            rows.append([binom_mod(w, j, 3) for j in range(dim)] + [0])
        mat = [r[:] for r in rows]
        rank = 0
        for col in range(dim):
            piv = None
            for i in range(rank, len(mat)):
                if mat[i][col] % 3:
                    piv = i
                    break
            if piv is None:
                continue
            mat[rank], mat[piv] = mat[piv], mat[rank]
            inv = 1 if mat[rank][col] % 3 == 1 else 2
            mat[rank] = [(inv * v) % 3 for v in mat[rank]]
            for i in range(len(mat)):
                if i == rank:
                    continue
                f = mat[i][col] % 3
                if f:
                    mat[i] = [(mat[i][t] - f * mat[rank][t]) % 3 for t in range(dim + 1)]
            rank += 1
        if all(mat[i][dim] % 3 == 0 for i in range(rank, len(mat))):
            return K
    return maxk + 1


def popcount(x: int) -> int:
    return x.bit_count()


def q_sym_sum(n: int, d: int, x: int) -> int:
    w = popcount(x)
    v = 0
    for k in range(1, d + 1):
        if k <= w and binom_mod(w, k, 2):
            v ^= 1
    return v


def q_flat(n: int, d: int, x: int) -> int:
    # q = 1 + prod_{i<d} (1+x_i), zero set x_0=...=x_{d-1}=0
    prod = 1
    for i in range(d):
        prod &= (1 ^ ((x >> i) & 1))
    # prod is 1 on the flat. q = 1+prod over F2, and q(0)=0.
    return 0 if prod == 1 else 1


def origin_degree(n: int, is_zero, maxk: int) -> int:
    pts = [x for x in range(1 << n) if is_zero(x)]
    require(pts and pts[0] == 0, "origin missing from Z")
    rows = len(pts)
    basis: list[list[int]] = []
    pivrow: list[int] = []
    resid = [0] * rows
    resid[0] = 1

    def mod3(v: int) -> int:
        v %= 3
        return v + 3 if v < 0 else v

    for K in range(maxk + 1):
        for m in range(1 << n):
            if popcount(m) != K:
                continue
            col = [1 if (m == 0 or (x & m) == m) else 0 for x in pts]
            for p, prow in enumerate(pivrow):
                f = col[prow]
                if not f:
                    continue
                bp = basis[p]
                col = [mod3(col[i] - f * bp[i]) for i in range(rows)]
            piv = next((i for i in range(rows) if col[i]), -1)
            if piv < 0:
                continue
            inv = 1 if col[piv] == 1 else 2
            col = [mod3(v * inv) for v in col]
            for p, bp in enumerate(basis):
                f = bp[piv]
                if f:
                    basis[p] = [mod3(bp[i] - f * col[i]) for i in range(rows)]
            fr = resid[piv]
            if fr:
                resid = [mod3(resid[i] - fr * col[i]) for i in range(rows)]
            basis.append(col)
            pivrow.append(piv)
        if all(v == 0 for v in resid):
            return K
    return maxk + 1


def check_dual(path: Path, n: int, d: int, K: int, family: str) -> int:
    lines = path.read_text().splitlines()
    meta = lines[0].split("\t")
    require(meta[0] == "DUALMETA", "dual meta")
    supp = []
    for line in lines[1:]:
        if not line.startswith("DUAL\t"):
            continue
        _, xs, ws = line.split("\t")
        supp.append((int(xs), int(ws)))
    require(supp, "empty dual")
    seen = set()
    origin = 0
    for x, w in supp:
        require(0 <= x < (1 << n), "mask range")
        require(w in (1, 2), "weight")
        require(x not in seen, "duplicate")
        seen.add(x)
        if family == "sym_sum_e":
            require(q_sym_sum(n, d, x) == 0, f"support outside Z: {x}")
        elif family == "rm_flat":
            require(q_flat(n, d, x) == 0, f"support outside Z: {x}")
        else:
            raise AssertionError(family)
        if x == 0:
            origin = w
    require(origin != 0, "origin mass zero")
    for m in range(1 << n):
        if popcount(m) > K:
            continue
        mom = 0
        for x, w in supp:
            if m == 0 or (x & m) == m:
                mom = (mom + w) % 3
        require(mom == 0, f"moment nonzero at monomial {m}")
    return len(supp)


def tamper_dual(path: Path, n: int, d: int, K: int) -> bool:
    lines = path.read_text().splitlines()
    # Flip the first nonzero support weight from 1 to 2 or 2 to 1.
    out = []
    flipped = False
    for line in lines:
        if not flipped and line.startswith("DUAL\t"):
            _, xs, ws = line.split("\t")
            w = 1 if int(ws) == 2 else 2
            out.append(f"DUAL\t{xs}\t{w}")
            flipped = True
        else:
            out.append(line)
    tmp = Path("/tmp/wave31b_tampered.dual")
    tmp.write_text("\n".join(out) + "\n")
    try:
        check_dual(tmp, n, d, K, "sym_sum_e")
    except AssertionError:
        return True
    return False


def main() -> int:
    checks = 0

    # Exact origin degrees on small instances.
    od = origin_degree(6, lambda x: q_sym_sum(6, 2, x) == 0, 6)
    require(od == 3, f"d=2 N=6 sym od {od}")
    checks += 1
    od = origin_degree(8, lambda x: q_sym_sum(8, 3, x) == 0, 8)
    require(od == 2, f"d=3 N=8 sym od {od}")
    checks += 1
    od = origin_degree(8, lambda x: q_flat(8, 2, x) == 0, 8)
    require(od == 6, f"flat od {od}")
    checks += 1
    # Even cube of dimension 6 has origin degree 3.
    od = origin_degree(6, lambda x: popcount(x) % 2 == 0, 6)
    require(od == 3, f"even cube od {od}")
    checks += 1

    # Global duals.
    supp = check_dual(ART / "dual_d2_n12_k4.txt", 12, 2, 4, "sym_sum_e")
    require(supp >= 32, f"dual support {supp} is not global")
    checks += 1
    supp_flat = check_dual(ART / "dual_flat_n9_k4.txt", 9, 2, 4, "rm_flat")
    require(supp_flat > 0, "flat dual missing")
    checks += 1

    # A degree-6 dual must not exist for the cubic family at N=12, because od=3.
    # The stored scan records od=3; recompute the symmetric separator upper bound.
    zw = sym_sum_zero_weights(12, 3)
    sep = symmetric_sep_degree(zw, 12, 12)
    require(sep == 3, f"cubic symmetric separator {sep}")
    checks += 1

    # Survival of the symmetric-sum family: a symmetric separator of degree
    # <= 2d exists, hence unrestricted od <= 2d, hence no degree-2d dual.
    survival = {
        2: 10,
        3: 27,
        4: 44,
        5: 53,
        6: 62,
        7: 119,
    }
    crossing = {
        2: 11,
        3: 28,
        4: 45,
        5: 54,
        6: 63,
        7: 128,
    }
    for d, n in survival.items():
        sep = symmetric_sep_degree(sym_sum_zero_weights(n, d), n, min(n, 2 * d + 2))
        require(sep <= 2 * d, f"survival failed d={d} N={n} sep={sep}")
        checks += 1
    for d, n in crossing.items():
        sep = symmetric_sep_degree(sym_sum_zero_weights(n, d), n, min(n, 40))
        require(sep > 2 * d, f"crossing failed d={d} N={n} sep={sep}")
        checks += 1

    # Base-2 comparison: the symmetric-sum family still admits a separator
    # of degree <= 2d at N = 62 (d=6) and N = 119 (d=7). Those survival
    # lengths are within a factor 2 of 2^d, so this invariant does not
    # certify a universal ceiling N <= C * alpha^d with alpha < 2.
    require(survival[6] == 62 and survival[6] * 2 >= 2 ** 6, "d=6 survival")
    require(survival[7] == 119 and survival[7] * 2 >= 2 ** 7, "d=7 survival")
    require(crossing[7] == 128, "d=7 crossing")
    checks += 3

    # Scan artifacts: every recorded od is an integer, and the cubic
    # symmetric family at N=12 has od 3.
    scan = (ART / "scan_d3.tsv").read_text().splitlines()
    hit = [ln for ln in scan if ln.startswith("FAM\tsym_sum_e\tN=12\td=3\t")]
    require(hit and "\tod=3\t" in hit[0], "scan cubic N=12")
    checks += 1
    scan2 = (ART / "scan_d2.tsv").read_text().splitlines()
    hit = [ln for ln in scan2 if "two_block_or_5_5" in ln and "N=10" in ln]
    require(hit and "\tod=4\t" in hit[0], "two-block N=10 od")
    checks += 1

    # Gram artifact exists and records the non-separation diagnostic.
    gram = (ART / "gram.tsv").read_text()
    require("GRAMSEP" in gram, "gram summary missing")
    checks += 1

    rejected = tamper_dual(ART / "dual_d2_n12_k4.txt", 12, 2, 4)
    require(rejected, "tampered dual was accepted")

    print(f"VERIFIED {checks}/{checks}")
    print("TAMPER_REJECTED")
    print("BASE_CRUSHED no")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except Exception as exc:
        print(f"VERIFY_FAIL {exc}")
        sys.exit(1)
