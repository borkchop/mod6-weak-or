#!/usr/bin/env python3
"""Standalone tamper-checked verifier for Wave 15C f_12 witnesses.

Loads every generator in data/wave15c/witnesses.json. Each code is a list of
columns in F_2^N (bit i of a column is row i). A code passes only when
rank_{F_2}(G) = N and every nonzero codeword has Hamming weight not divisible
by 12. Tamper tests must be rejected. No Lean, no external solver.
"""

from __future__ import annotations

import json
import sys
from pathlib import Path


MOD = 12
ROOT = Path(__file__).resolve().parents[1]
DEFAULT_JSON = ROOT / "data" / "wave15c" / "witnesses.json"


def rank_f2(n: int, cols: list[int]) -> int:
    mask = (1 << n) - 1
    basis: list[int] = []
    for c in cols:
        x = c & mask
        for b in basis:
            piv = b & -b
            if x & piv:
                x ^= b
        if not x:
            continue
        piv = x & -x
        basis = [b ^ x if (b & piv) else b for b in basis]
        basis.append(x)
    return len(basis)


def weight(msg: int, cols: list[int]) -> int:
    return sum((msg & c).bit_count() & 1 for c in cols)


def failures(n: int, cols: list[int]) -> list[str]:
    reasons: list[str] = []
    if n < 1 or n > 24:
        reasons.append(f"N={n} out of range")
        return reasons
    if rank_f2(n, cols) != n:
        reasons.append(f"rank {rank_f2(n, cols)} != {n}")
    bad = 0
    for m in range(1, 1 << n):
        if weight(m, cols) % MOD == 0:
            bad += 1
            if bad >= 3:
                break
    if bad:
        reasons.append(f"bad_weights>={bad}")
    return reasons


def ok_code(n: int, cols: list[int]) -> bool:
    return not failures(n, cols)


def load_codes(path: Path) -> list[dict]:
    data = json.loads(path.read_text())
    codes = data["codes"] if isinstance(data, dict) else data
    if not isinstance(codes, list) or not codes:
        raise SystemExit(f"no codes in {path}")
    return codes


def block_decomposition(n: int, cols: list[int]) -> list[tuple[int, list[int]]]:
    """Split a direct sum into blocks on disjoint sets of message bits."""
    parent = list(range(n))

    def find(i: int) -> int:
        while parent[i] != i:
            parent[i] = parent[parent[i]]
            i = parent[i]
        return i

    def union(i: int, j: int) -> None:
        ri, rj = find(i), find(j)
        if ri != rj:
            parent[rj] = ri

    for c in cols:
        bits = [i for i in range(n) if (c >> i) & 1]
        for b in bits[1:]:
            union(bits[0], b)
    groups: dict[int, list[int]] = {}
    for c in cols:
        bits = [i for i in range(n) if (c >> i) & 1]
        if not bits:
            continue
        groups.setdefault(find(bits[0]), []).append(c)
    blocks = []
    for root, group in groups.items():
        bits = [i for i in range(n) if find(i) == root]
        if not bits:
            continue
        local = []
        index = {b: k for k, b in enumerate(bits)}
        for c in group:
            v = 0
            x = c
            while x:
                b = (x & -x).bit_length() - 1
                v |= 1 << index[b]
                x &= x - 1
            local.append(v)
        blocks.append((len(bits), local))
    return blocks


def sums_avoid(blocks: list[tuple[int, list[int]]]) -> bool:
    weight_sets: list[list[int]] = []
    for dim, local in blocks:
        if dim > 16:
            return False
        seen: set[int] = set()
        for m in range(1, 1 << dim):
            w = weight(m, local)
            if w % MOD == 0:
                return False
            seen.add(w)
        if not seen:
            return False
        weight_sets.append(sorted(seen))
    radix = [len(ws) + 1 for ws in weight_sets]
    total = 1
    for r in radix:
        total *= r
        if total > 2_000_000:
            return False
    for t in range(total):
        x = t
        acc = 0
        any_nz = False
        for ws, r in zip(weight_sets, radix):
            d = x % r
            x //= r
            if d:
                any_nz = True
                acc += ws[d - 1]
        if any_nz and acc % MOD == 0:
            return False
    return True


def main() -> int:
    path = Path(sys.argv[1]) if len(sys.argv) > 1 else DEFAULT_JSON
    codes = load_codes(path)
    verified = 0
    for i, code in enumerate(codes):
        n = int(code["N"])
        cols = [int(c) for c in code["columns"]]
        if int(code["length"]) != len(cols):
            print(f"FAIL {i} length field {code['length']} != {len(cols)}")
            continue
        reasons = failures(n, cols)
        if reasons:
            print(f"FAIL {i} N={n} len={len(cols)} {reasons} {code.get('construction')}")
            continue
        verified += 1
        print(f"OK N={n} length={len(cols)} rank={n} bad=0  {code.get('construction')}")
    print(f"VERIFIED {verified}/{len(codes)}")
    if verified != len(codes):
        return 1

    tamper_ok = 0
    tamper_total = 0
    for code in codes:
        n = int(code["N"])
        cols = [int(c) for c in code["columns"]]
        mutants = [
            [1] * len(cols),  # rank collapses to 1
            [1 << i for i in range(n)],  # identity, weight 12 is present
            [cols[0] ^ 1] + cols[1:],  # single-bit tamper of column 0
        ]
        for mutant in mutants:
            tamper_total += 1
            if not ok_code(n, mutant):
                tamper_ok += 1
            else:
                print(f"TAMPER_MISSED N={n}")
    print(f"TAMPER_REJECTED {tamper_ok}/{tamper_total}")

    # BBR identity: length N works exactly for N < 12, and I_12 has weight 12.
    bbr_ok = True
    for n in range(1, 12):
        ident = [1 << i for i in range(n)]
        if not ok_code(n, ident):
            bbr_ok = False
    if ok_code(12, [1 << i for i in range(12)]):
        bbr_ok = False
    print("BBR_SANITY_OK" if bbr_ok else "BBR_SANITY_FAIL")

    gate_ok = True
    for code in codes:
        n = int(code["N"])
        cols = [int(c) for c in code["columns"]]
        blocks = block_decomposition(n, cols)
        dims = sorted(dim for dim, _ in blocks)
        if sum(dims) != n or not sums_avoid(blocks):
            gate_ok = False
            print(f"B_SUM_GATE_FAIL N={n} dims={dims}")
    print("B_SUM_GATE_OK" if gate_ok else "B_SUM_GATE_FAIL")
    return 0 if tamper_ok == tamper_total and bbr_ok and gate_ok else 1


if __name__ == "__main__":
    sys.exit(main())
