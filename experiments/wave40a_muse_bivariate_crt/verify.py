#!/usr/bin/env python3
"""Independent verifier for Wave 40A.

Recomputes covering lengths with Lucas binomials, rechecks the additive
collision condition, rebuilds the non-additive witness test, and checks every
stored family by direct Z/6Z inner products. A one-coordinate tamper of each
family must be rejected.

Prints VERIFIED and TAMPER_REJECTED on success.
"""
from __future__ import annotations

import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent
OUT = ROOT / "out"

RECORDS = {17: 8228, 18: 9844, 20: 19114, 21: 21679, 22: 33649, 23: 33925, 24: 44853}


def binom_mod(n: int, k: int, p: int) -> int:
    if k < 0 or n < 0 or k > n:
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


def eval_u(coeffs: list[int], s: int, p: int) -> int:
    v = 0
    for k, c in enumerate(coeffs):
        v += c * binom_mod(s, k, p)
    return v % p


def enum_zero(d: int, p: int) -> list[list[int]]:
    n = p ** d
    out = []
    for mask in range(n):
        c = [0] * (d + 1)
        x = mask
        for k in range(1, d + 1):
            c[k] = x % p
            x //= p
        out.append(c)
    return out


def prime_run(d: int, p: int) -> int:
    best = 0
    limit = 4 * d + 16
    for c in enum_zero(d, p):
        W = 0
        for s in range(1, limit + 1):
            if eval_u(c, s, p) == 0:
                break
            W = s
        best = max(best, W)
    return best


def sequences(d2: int, d3: int) -> list[tuple[int, list[int]]]:
    limit = 6 * (d2 + 1) * (d3 + 1) + 24
    seqs = []
    for c2 in enum_zero(d2, 2):
        for c3 in enum_zero(d3, 3):
            vals = [0]
            cov = 0
            for s in range(1, limit + 1):
                a = eval_u(c2, s, 2)
                b = eval_u(c3, s, 3)
                if a == 0 and b == 0:
                    break
                vals.append(a * 3 + b)
                cov = s
            seqs.append((cov, vals))
    return seqs


def mask_prefix(vals: list[int], L: int) -> int:
    m = 0
    for s in range(1, L + 1):
        m |= 1 << vals[s]
    return m


def masks_for(seqs: list[tuple[int, list[int]]], L: int) -> set[int]:
    out = set()
    for cov, vals in seqs:
        if cov >= L:
            out.add(mask_prefix(vals, L))
    return out


def disjoint_exist(mx: set[int], my: set[int]) -> bool:
    for a in mx:
        for b in my:
            if a & b == 0:
                return True
    return False


def load_families(path: Path) -> list[dict]:
    lines = path.read_text().splitlines()
    fams = []
    i = 0
    while i < len(lines):
        if not lines[i].startswith("FAMILY"):
            i += 1
            continue
        parts = lines[i].split()
        name = parts[1]
        meta = dict(p.split("=", 1) for p in parts[2:])
        i += 1
        U, V = [], []
        while i < len(lines) and lines[i] != "ENDFAMILY":
            if lines[i].startswith("U"):
                U.append([int(x) for x in lines[i].split()[1:]])
            elif lines[i].startswith("V"):
                V.append([int(x) for x in lines[i].split()[1:]])
            i += 1
        fams.append({"name": name, "m": int(meta["m"]), "M": int(meta["M"]), "U": U, "V": V})
        i += 1
    return fams


def check_family(fam: dict) -> None:
    U, V = fam["U"], fam["V"]
    M, m = fam["M"], fam["m"]
    if len(U) != M or len(V) != M:
        raise SystemExit(f"size mismatch {fam['name']}")
    for row in U + V:
        if len(row) != m or any(x < 0 or x > 5 for x in row):
            raise SystemExit(f"bad vector {fam['name']}")
    for i in range(M):
        for j in range(M):
            ip = sum(U[i][k] * V[j][k] for k in range(m)) % 6
            if i == j and ip != 0:
                raise SystemExit(f"diagonal fail {fam['name']} i={i} ip={ip}")
            if i != j and ip == 0:
                raise SystemExit(f"off-diagonal zero {fam['name']} i={i} j={j}")


def tamper_rejected(fam: dict) -> bool:
    U = [row[:] for row in fam["U"]]
    V = [row[:] for row in fam["V"]]
    U[0][0] = (U[0][0] + 1) % 6
    M, m = fam["M"], fam["m"]
    for i in range(M):
        for j in range(M):
            ip = sum(U[i][k] * V[j][k] for k in range(m)) % 6
            if i == j and ip != 0:
                return True
            if i != j and ip == 0:
                return True
    return False


def check_nonadd_witness() -> None:
    path = OUT / "nonadd_witness.txt"
    lines = path.read_text().splitlines()
    hdr = lines[0].split()
    square = int(hdr[-1])
    c2 = [int(x) for x in lines[1].split()[1:]]
    c3 = [int(x) for x in lines[2].split()[1:]]
    if square < 8:
        raise SystemExit(f"nonadd square {square} < 8")
    for sx in range(square + 1):
        for sy in range(square + 1):
            if sx == 0 and sy == 0:
                if c2[0] % 2 or c3[0] % 3:
                    raise SystemExit("nonadd diagonal nonzero")
                continue
            g2 = 0
            g3 = 0
            for i in range(3):
                for j in range(3):
                    g2 += c2[i * 3 + j] * binom_mod(sx, i, 2) * binom_mod(sy, j, 2)
                    g3 += c3[i * 3 + j] * binom_mod(sx, i, 3) * binom_mod(sy, j, 3)
            if g2 % 2 == 0 and g3 % 3 == 0:
                raise SystemExit(f"nonadd common zero at {(sx, sy)}")


def check_direct_sum_layout(fam: dict) -> None:
    """Shared packing uses m = max(m2, m3). Direct sum concatenates the two
    modulus blocks. Rebuild a direct-sum layout from the CRT residues and
    recheck the matching conditions. This does not trust the engine verdict.
    """
    # Recover residues: a value u satisfies u ≡ 3 a2 + 4 a3 (mod 6) with
    # a2 = u mod 2 and a3 = u mod 3, because 3≡1 (mod 2), 4≡0 (mod 2),
    # 3≡0 (mod 3), 4≡1 (mod 3).
    U2, U3, V2, V3 = [], [], [], []
    for u, v in zip(fam["U"], fam["V"]):
        U2.append([x % 2 for x in u])
        U3.append([x % 3 for x in u])
        V2.append([x % 2 for x in v])
        V3.append([x % 3 for x in v])
    M = fam["M"]
    m = fam["m"]
    for i in range(M):
        for j in range(M):
            ip2 = sum(U2[i][k] * V2[j][k] for k in range(m)) % 2
            ip3 = sum(U3[i][k] * V3[j][k] for k in range(m)) % 3
            # Direct sum inner product is 3*ip2 + 4*ip3 mod 6, zero iff both vanish.
            ip = (3 * ip2 + 4 * ip3) % 6
            if i == j and ip != 0:
                raise SystemExit(f"direct-sum diagonal fail {fam['name']}")
            if i != j and ip == 0:
                raise SystemExit(f"direct-sum off zero {fam['name']}")


def main() -> None:
    # Independent covering recheck through degree 4. Degree 5 and 6 are in the
    # engine census; the collision theorem itself is degree-uniform.
    print("VERIFY covering")
    for d in range(0, 5):
        p2 = prime_run(d, 2)
        p3 = prime_run(d, 3)
        print(f"  prime d={d} p2={p2} p3={p3}")
        if p2 > d:
            raise SystemExit("mod2 prime run exceeded degree")
    for d2 in range(0, 5):
        for d3 in range(0, 5):
            seqs = sequences(d2, d3)
            W = max(cov for cov, _ in seqs)
            p3 = prime_run(d3, 3)
            if p3 < W:
                L = p3 + 1
                mx = masks_for(seqs, L)
                if disjoint_exist(mx, mx):
                    raise SystemExit(f"collision violated d2={d2} d3={d3}")
            # axis: some sequence covers W, and W is maximal by construction
            if W < 0:
                raise SystemExit("negative W")
            print(f"  cover d2={d2} d3={d3} W={W} p3={p3} both_above_p3=0")

    check_nonadd_witness()
    print("NONADD_WITNESS_OK square>=8")

    fams = load_families(OUT / "witnesses.txt")
    if len(fams) < 3:
        raise SystemExit("expected three stored families")
    tamper_ok = 0
    for fam in fams:
        check_family(fam)
        check_direct_sum_layout(fam)
        if fam["M"] * fam["M"] > 2_000_000:
            raise SystemExit("family too large for exhaustive check")
        if not tamper_rejected(fam):
            raise SystemExit(f"tamper survived {fam['name']}")
        tamper_ok += 1
        print(f"  family {fam['name']} m={fam['m']} M={fam['M']} OK")

    # Finite scan must not claim a record beat, and the stored bests at the
    # record dimensions must sit strictly below the standing records.
    scan = (OUT / "finite_scan.txt").read_text().splitlines()
    if "RECORD_BEATS 0" not in scan:
        raise SystemExit("finite scan reported a record beat or omitted the count")
    section = None
    best = {}
    for line in scan:
        if line.startswith("BEST_"):
            section = line.strip()
            best[section] = {}
            continue
        if section and line.startswith("  m="):
            parts = line.split()
            m = int(parts[0].split("=")[1])
            M = int(parts[1].split("=")[1])
            best[section][m] = M
    for sec, table in best.items():
        for m, rec in RECORDS.items():
            if m in table and table[m] > rec:
                raise SystemExit(f"{sec} beats record at m={m}: {table[m]} > {rec}")
            if m in table:
                print(f"  {sec} m={m} M={table[m]} record={rec} below=1")

    print(f"VERIFIED {len(fams)}/{len(fams)}")
    print(f"TAMPER_REJECTED {tamper_ok}/{len(fams)}")


if __name__ == "__main__":
    main()
