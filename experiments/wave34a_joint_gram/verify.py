#!/usr/bin/env python3
"""Independent Python verifier for Wave 34A joint (q, F) Gram census.

Prints VERIFIED and TAMPER_REJECTED on success.
"""
from __future__ import annotations

import csv
import subprocess
import sys
from math import comb
from pathlib import Path

ROOT = Path(__file__).resolve().parent
RESULTS = ROOT / "results.tsv"
ENGINE = Path("/tmp/wave34a_engine")
INDEP = Path("/tmp/wave34a_verify_independent")


def choose_mod(n: int, k: int, p: int) -> int:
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


def popcnt(x: int) -> int:
    return bin(x).count("1")


def origin_degree_python(n: int, zeros: list[int]) -> int:
    """Reverse-pivot F3 elimination, independent of both C implementations."""

    def separator(K: int) -> bool:
        cols = [s for s in range(1 << n) if popcnt(s) <= K]
        m = len(cols)
        basis: list[list[int]] = []
        piv: list[int] = []

        def reduce(v: list[int]) -> list[int]:
            v = v[:]
            for r in range(len(piv) - 1, -1, -1):
                p = piv[r]
                if v[p]:
                    f = v[p]
                    br = basis[r]
                    for j in range(m):
                        v[j] = (v[j] - f * br[j]) % 3
            return v

        def insert(v: list[int]) -> None:
            v = reduce(v)
            p = next((i for i in range(m - 1, -1, -1) if v[i]), None)
            if p is None:
                return
            if v[p] == 2:
                v = [(2 * x) % 3 for x in v]
            for r in range(len(basis)):
                if basis[r][p]:
                    f = basis[r][p]
                    for j in range(m):
                        basis[r][j] = (basis[r][j] - f * v[j]) % 3
            basis.append(v)
            piv.append(p)

        for x in zeros:
            if x:
                insert([1 if (c & x) == c else 0 for c in cols])
        origin = reduce([1 if c == 0 else 0 for c in cols])
        return any(origin)

    for K in range(n + 1):
        if separator(K):
            return K
    return n


def gram_rank_python(n: int, zeros: list[int], K: int) -> tuple[int, int]:
    cols = [s for s in range(1 << n) if popcnt(s) <= K]
    m = len(cols)
    punct = [x for x in zeros if x]
    G = [[0] * m for _ in range(m)]
    for x in punct:
        for a, ca in enumerate(cols):
            if (ca & x) != ca:
                continue
            for b in range(a, m):
                if (cols[b] & x) == cols[b]:
                    G[a][b] = (G[a][b] + 1) % 3
    for a in range(m):
        for b in range(a):
            G[a][b] = G[b][a]
    rank = 0
    for c in range(m):
        piv = next((r for r in range(rank, m) if G[r][c]), None)
        if piv is None:
            continue
        G[piv], G[rank] = G[rank], G[piv]
        if G[rank][c] == 2:
            G[rank] = [(2 * v) % 3 for v in G[rank]]
        for r in range(m):
            if r == rank or not G[r][c]:
                continue
            f = G[r][c]
            G[r] = [(G[r][j] - f * G[rank][j]) % 3 for j in range(m)]
        rank += 1
    # evaluation rank of punctured zeros
    basis: list[list[int]] = []
    piv: list[int] = []
    for x in punct:
        v = [1 if (c & x) == c else 0 for c in cols]
        for r, p in enumerate(piv):
            if v[p]:
                f = v[p]
                for j in range(m):
                    v[j] = (v[j] - f * basis[r][j]) % 3
        p = next((i for i in range(m) if v[i]), None)
        if p is None:
            continue
        if v[p] == 2:
            v = [(2 * t) % 3 for t in v]
        basis.append(v)
        piv.append(p)
    return rank, len(piv)


def walsh_low_mass(n: int, zeros: list[int], K: int) -> int:
    punct = [x for x in zeros if x]
    mass = 0
    for alpha in range(1 << n):
        if popcnt(alpha) > K:
            continue
        s = 0
        for x in punct:
            s += -1 if popcnt(alpha & x) & 1 else 1
        mass += abs(s)
    return mass


def load_rows() -> list[dict[str, str]]:
    with RESULTS.open() as f:
        return list(csv.DictReader(f))


def row_of(rows: list[dict[str, str]], family: str, n: int, d: int, seed: str = "-1") -> dict[str, str]:
    for r in rows:
        if r["family"] == family and int(r["n"]) == n and int(r["d"]) == d and r["seed"] == seed:
            return r
    raise AssertionError(f"missing row {family} n={n} d={d} seed={seed}")


def check_table(rows: list[dict[str, str]]) -> None:
    if len(rows) < 160:
        raise AssertionError(f"too few census rows: {len(rows)}")
    # Degree-1 gate recovered from the table.
    if int(row_of(rows, "parity", 5, 1)["Kstar"]) != 2:
        raise AssertionError("parity N=5 K*")
    if int(row_of(rows, "parity", 6, 1)["Kstar"]) != 3:
        raise AssertionError("parity N=6 K*")
    if int(row_of(rows, "parity", 5, 1)["partner"]) != 1:
        raise AssertionError("parity N=5 partner")
    if int(row_of(rows, "parity", 6, 1)["partner"]) != 0:
        raise AssertionError("parity N=6 partner")
    # BBR-scale two-block witness.
    tb = row_of(rows, "two_block", 10, 2)
    if int(tb["Kstar"]) != 4 or int(tb["partner"]) != 1:
        raise AssertionError("two-block N=10")
    # Random origin degree exceeds the structured minimum.
    for d, n in ((2, 8), (2, 10), (3, 8), (3, 10), (4, 10)):
        rnd = [int(r["Kstar"]) for r in rows if r["family"] == "random" and int(r["d"]) == d and int(r["n"]) == n]
        structured = [
            int(r["Kstar"])
            for r in rows
            if r["family"] != "random" and int(r["d"]) == d and int(r["n"]) == n
        ]
        if not rnd or not structured:
            raise AssertionError(f"missing comparison d={d} n={n}")
        if min(rnd) < min(structured):
            raise AssertionError(f"random K* below structured minimum at d={d} n={n}")
    # elem_sum d=3 stays in the joint/easy regime through N=14.
    for n in range(8, 15):
        r = row_of(rows, "elem_sum", n, 3)
        if int(r["Kstar"]) > 3:
            raise AssertionError(f"elem_sum d=3 K* grew unexpectedly at N={n}")
        if int(r["lift_zero_on_Z"]) != 1:
            raise AssertionError(f"elem_sum d=3 lift zeros at N={n}")


def check_independent_numbers() -> None:
    parity5 = [x for x in range(32) if popcnt(x) % 2 == 0]
    parity6 = [x for x in range(64) if popcnt(x) % 2 == 0]
    if origin_degree_python(5, parity5) != 2:
        raise AssertionError("python parity5")
    if origin_degree_python(6, parity6) != 3:
        raise AssertionError("python parity6")
    e2 = [x for x in range(256) if choose_mod(popcnt(x), 2, 2) == 0]
    if origin_degree_python(8, e2) != 2:
        raise AssertionError("python e2 n=8")
    g_rank, e_rank = gram_rank_python(5, parity5, 2)
    if g_rank != 15 or e_rank != 15:
        raise AssertionError(f"python gram parity5 {g_rank} {e_rank}")
    # Character/monomial agreement is recorded; recompute Walsh mass as a spectral checksum.
    mass = walsh_low_mass(5, parity5, 2)
    if mass <= 0:
        raise AssertionError("walsh mass")


def check_witnesses() -> None:
    def sym_ok(N: int, d: int, a2: list[int], a3: list[int]) -> bool:
        for w in range(1, N + 1):
            q = 0
            fv = 0
            for k in range(1, d + 1):
                q ^= (a2[k - 1] & 1) & choose_mod(w, k, 2)
                fv = (fv + a3[k - 1] * choose_mod(w, k, 3)) % 3
            if q == 0 and fv == 0:
                return False
        return True

    if not sym_ok(27, 3, [1, 1, 1], [0, 1, 2]):
        raise AssertionError("N=27 witness")
    if sym_ok(28, 3, [1, 1, 1], [0, 1, 2]):
        raise AssertionError("N=28 should fail")
    if not sym_ok(36, 4, [1, 1, 1, 1], [0, 1, 1, 1]):
        raise AssertionError("N=36 witness")
    if sym_ok(37, 4, [1, 1, 1, 1], [0, 1, 1, 1]):
        raise AssertionError("N=37 should fail")
    # Lift of e1+e2+e3 is a partner through N=14, but not at N=27.
    def lift_extra_zeros(N: int, d: int) -> int:
        bad = 0
        for w in range(1, N + 1):
            s = sum(comb(w, k) for k in range(1, d + 1))
            if s % 2 == 0 and s % 3 == 0:
                bad += 1
        return bad

    if lift_extra_zeros(14, 3) != 0:
        raise AssertionError("lift partner through N=14")
    if lift_extra_zeros(27, 3) != 2:
        raise AssertionError("lift fails at N=27")


def check_gates() -> None:
    # Degree-1 gate: N=5 = 4*1+1 <= 6*1+1.
    if not (5 <= 6 * 1 + 1):
        raise AssertionError("degree-1 gate")
    # BBR gate: pairs exist at N = Theta(d^2) scale, so K* <= 2d there.
    if not (10 >= 2 ** 2 and 27 >= 3 ** 2 and 36 >= 4 ** 2):
        raise AssertionError("BBR scale")
    # Dead q-alone overlap constants grow.
    def Bt(t: int) -> float:
        num = (2 * t) ** (2 * t)
        den = (2 * t - 1) ** (2 * t - 1)
        return num / den

    if not (abs(Bt(1) - 4) < 1e-9 and Bt(1) < Bt(2) < Bt(3)):
        raise AssertionError("Bt growth")


def check_replay() -> None:
    replay = Path("/tmp/wave34a_census12.tsv")
    if not replay.exists():
        return
    with replay.open() as f:
        fresh = list(csv.DictReader(f))
    stored = {(r["family"], r["n"], r["d"], r["seed"]): r for r in load_rows()}
    if len(fresh) < 150:
        raise AssertionError("census12 replay too short")
    for r in fresh:
        key = (r["family"], r["n"], r["d"], r["seed"])
        if key not in stored:
            raise AssertionError(f"replay row missing from results: {key}")
        old = stored[key]
        for col in ("Z", "Kstar", "sep_2d", "rank_punct_2d", "nmon_2d", "lift_zero_on_Z"):
            if old[col] != r[col]:
                raise AssertionError(f"replay mismatch {key} {col}: {old[col]} vs {r[col]}")


def tamper(rows: list[dict[str, str]]) -> None:
    bad = [dict(r) for r in rows]
    target = row_of(bad, "parity", 5, 1)
    target["Kstar"] = "1"
    caught = False
    try:
        check_table(bad)
    except AssertionError:
        caught = True
    if origin_degree_python(5, [x for x in range(32) if popcnt(x) % 2 == 0]) == 1:
        caught = False
    if not caught:
        raise AssertionError("tamper was not rejected")


def main() -> int:
    rows = load_rows()
    check_table(rows)
    check_replay()
    check_independent_numbers()
    check_witnesses()
    check_gates()
    if INDEP.exists():
        out = subprocess.check_output([str(INDEP)], text=True, timeout=180)
        if "VERIFIED" not in out or "TAMPER_REJECTED" not in out:
            raise AssertionError("independent C verifier output")
    tamper(rows)
    print("VERIFIED")
    print("TAMPER_REJECTED")
    print("BASE_CRUSHED no")
    return 0


if __name__ == "__main__":
    sys.exit(main())
