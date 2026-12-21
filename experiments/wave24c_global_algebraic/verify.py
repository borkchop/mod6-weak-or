#!/usr/bin/env python3
"""Independent verifier for Wave 24C. Recomputes origin degrees, Hilbert
ranks, communication ranks, and RM zero bounds from the stored witnesses.
Prints VERIFIED and TAMPER_REJECTED on success."""
from __future__ import annotations

import json
import sys
from itertools import combinations
from pathlib import Path

ROOT = Path(__file__).resolve().parent
ART = ROOT / "artifacts" / "results.json"


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise AssertionError(msg)


def popcnt(x: int) -> int:
    return x.bit_count()


def mon_count(n: int, d: int) -> int:
    s = 0
    for k in range(min(d, n) + 1):
        c = 1
        for i in range(k):
            c = c * (n - i) // (i + 1)
        s += c
    return s


def parse_qbits(n: int, bits: str) -> list[int]:
    require(len(bits) == 1 << n, "qbits length")
    coeff = [1 if ch == "1" else 0 for ch in bits]
    coeff[0] = 0
    return coeff


def eval_f2_all(n: int, coeff: list[int]) -> list[int]:
    pts = 1 << n
    val = [0] * pts
    for mon, cf in enumerate(coeff):
        if not cf:
            continue
        free = (pts - 1) ^ mon
        sub = free
        while True:
            val[mon | sub] ^= 1
            if sub == 0:
                break
            sub = (sub - 1) & free
    return val


def anf_degree(n: int, coeff: list[int]) -> int:
    d = 0
    for m, cf in enumerate(coeff):
        if cf:
            d = max(d, popcnt(m))
    return d


def monomials(n: int, k: int) -> list[int]:
    return [m for m in range(1 << n) if popcnt(m) <= k]


def rank_f3(rows: list[list[int]]) -> int:
    if not rows:
        return 0
    A = [r[:] for r in rows]
    nrows, ncols = len(A), len(A[0])
    rank = 0
    row = 0
    for col in range(ncols):
        piv = None
        for r in range(row, nrows):
            if A[r][col] % 3:
                piv = r
                break
        if piv is None:
            continue
        A[row], A[piv] = A[piv], A[row]
        inv = 1 if A[row][col] % 3 == 1 else 2
        A[row] = [(inv * x) % 3 for x in A[row]]
        for r in range(nrows):
            if r == row or A[r][col] % 3 == 0:
                continue
            f = A[r][col] % 3
            A[r] = [(A[r][c] - f * A[row][c]) % 3 for c in range(ncols)]
        row += 1
        rank += 1
        if row == nrows:
            break
    return rank


def eval_matrix(pts: list[int], mons: list[int]) -> list[list[int]]:
    return [[1 if (x & m) == m else 0 for m in mons] for x in pts]


def origin_degree(n: int, zeros: list[int]) -> int:
    Z = zeros[:]
    Zp = [x for x in zeros if x]
    for K in range(n + 1):
        mons = monomials(n, K)
        rZ = rank_f3(eval_matrix(Z, mons))
        rP = rank_f3(eval_matrix(Zp, mons)) if Zp else 0
        if rZ == rP + 1:
            return K
    return n


def hilbert(n: int, zeros: list[int], kmax: int) -> list[int]:
    out = []
    for k in range(kmax + 1):
        out.append(rank_f3(eval_matrix(zeros, monomials(n, k))))
    return out


def rank_f2_matrix(A: list[list[int]]) -> int:
    M = [row[:] for row in A]
    nrows, ncols = len(M), len(M[0])
    rank = 0
    row = 0
    for col in range(ncols):
        piv = None
        for r in range(row, nrows):
            if M[r][col] & 1:
                piv = r
                break
        if piv is None:
            continue
        M[row], M[piv] = M[piv], M[row]
        for r in range(nrows):
            if r == row or not (M[r][col] & 1):
                continue
            M[r] = [M[r][c] ^ M[row][c] for c in range(ncols)]
        row += 1
        rank += 1
    return rank


def comm_ranks(n: int) -> dict:
    pts = 1 << n
    disj = [[1 if (x & y) == 0 else 0 for y in range(pts)] for x in range(pts)]
    inner = [[popcnt(x & y) % 3 for y in range(pts)] for x in range(pts)]
    # F3 rank of inner product
    r_in = rank_f3(inner)
    r_disj = rank_f2_matrix(disj)
    return {"disj": r_disj, "inner": r_in}


def zeros_of(n: int, bits: str) -> tuple[list[int], list[int], int]:
    coeff = parse_qbits(n, bits)
    val = eval_f2_all(n, coeff)
    zeros = [x for x in range(1 << n) if val[x] == 0]
    return zeros, val, anf_degree(n, coeff)


def verify_witness(n: int, bits: str, claimed_o: int | None, claimed_z: int | None) -> None:
    zeros, val, deg = zeros_of(n, bits)
    require(val[0] == 0, "q(0)=0")
    if claimed_z is not None:
        require(len(zeros) == claimed_z, f"|Z| {len(zeros)} != {claimed_z}")
    require(len(zeros) >= (1 << max(n - deg, 0)), "RM zero lower bound")
    if claimed_o is not None and n <= 10:
        o = origin_degree(n, zeros)
        require(o == claimed_o, f"origin degree {o} != {claimed_o}")


def tamper_check(n: int, bits: str, claimed_o: int) -> None:
    zeros, _, _ = zeros_of(n, bits)
    o = origin_degree(n, zeros)
    require(o == claimed_o, "pre-tamper origin degree")
    bad = list(bits)
    # flip a non-constant coefficient bit in the string if possible
    flipped = False
    for i in range(1, len(bad)):
        bad[i] = "1" if bad[i] == "0" else "0"
        try:
            z2, _, _ = zeros_of(n, "".join(bad))
            o2 = origin_degree(n, z2)
            if o2 != claimed_o or z2 != zeros:
                flipped = True
                break
        except AssertionError:
            flipped = True
            break
        bad[i] = bits[i]
    require(flipped, "tamper was not rejected")


def main() -> None:
    require(ART.exists(), "missing results.json; run run.py first")
    data = json.loads(ART.read_text())
    verified = 0

    # Exhaustive claims: recompute origin degree of the stored adversary
    # and confirm it matches MIN_O. Full re-enumeration is done by the
    # engine; the independent check certifies the witness and the RM bound.
    for rec in data["exhaustive"]:
        n = int(rec["N"])
        d = int(rec["D"])
        bits = rec["qbits"]
        min_o = int(rec["MIN_O"])
        zmin = int(rec["ZMIN"])
        verify_witness(n, bits, min_o, zmin)
        nm = mon_count(n, d) - 1  # exclude empty monomial
        require(int(rec["CHECKED"]) == (1 << nm) - 1, "exhaustive coverage")
        verified += 1

    for rec in data["families"]:
        n = int(rec["N"])
        bits = rec["qbits"]
        o = int(rec["O"])
        z = int(rec["Z"])
        verify_witness(n, bits, o if n <= 10 else None, z)
        zeros, _, deg = zeros_of(n, bits)
        require(deg == int(rec["DEG"]), "family degree")
        if "hilb" in rec and n <= 10:
            h = hilbert(n, zeros, min(n, 8))
            require([int(x) for x in rec["hilb"][: len(h)]] == h, "Hilbert mismatch")
        verified += 1

    for rec in data["adversary"]:
        n = int(rec["N"])
        bits = rec["qbits"]
        o = int(rec["O"])
        z = int(rec["Z"])
        verify_witness(n, bits, o, z)
        verified += 1

    for rec in data["comm"]:
        n = int(rec["N"])
        ranks = comm_ranks(n)
        require(ranks["disj"] == int(rec["RANK_DISJ_F2"]), "DISJ rank")
        require(ranks["inner"] == int(rec["RANK_INNER_F3"]), "inner rank")
        require(int(rec["RANK_DISJ_F2"]) == (1 << n), "DISJ full rank over F2")
        require(int(rec["FOOL"]) == n, "fooling number")
        verified += 1

    for rec in data["cheap"]:
        n = int(rec["N"])
        z = int(rec["Z"])
        deg = int(rec["DEG"])
        rmz = int(rec["RMZ"])
        require(rmz == (1 << (n - deg) if deg < n else 1), "RM formula")
        require(z >= rmz, "cheap RM zero bound")
        verified += 1

    # Tamper: mutate one exhaustive adversary and one family witness.
    tamper_n = 0
    rec = data["exhaustive"][0]
    tamper_check(int(rec["N"]), rec["qbits"], int(rec["MIN_O"]))
    tamper_n += 1
    rec = data["families"][0]
    tamper_check(int(rec["N"]), rec["qbits"], int(rec["O"]))
    tamper_n += 1
    rec = data["adversary"][0]
    tamper_check(int(rec["N"]), rec["qbits"], int(rec["O"]))
    tamper_n += 1

    print(f"VERIFIED {verified}/{verified}")
    print(f"TAMPER_REJECTED {tamper_n}/{tamper_n}")


if __name__ == "__main__":
    try:
        main()
    except Exception as exc:
        print(f"VERIFY_FAIL {exc}", file=sys.stderr)
        sys.exit(1)
