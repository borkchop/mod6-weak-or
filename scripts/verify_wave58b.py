#!/usr/bin/env python3
"""Independent pure-Python verifier for Wave 58B witnesses.

Reloads every stored family and recomputes all M^2 inner products with
Python integers. Does not import the C++ engine, the SA driver, the CP-SAT
repair module, or the lifting module. Each witness is then tampered in two
ways and both tampers must fail.
"""

from __future__ import annotations

import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / "data" / "wave58b"
SEEDS = DATA / "seeds"
WITNESS = DATA / "witnesses"
SUMMARY = DATA / "summary.json"

COMPARE = {
    4: 50,
    5: 66,
    6: 126,
    7: 196,
    8: 270,
    9: 387,
    10: 605,
    11: 957,
    12: 1211,
    13: 2158,
    16: 6188,
}


def fail(msg: str) -> None:
    raise AssertionError(msg)


def load_txt(path: Path) -> tuple[int, list[list[int]], list[list[int]]]:
    lines = path.read_text(encoding="utf-8").strip().splitlines()
    if not lines:
        fail(f"{path.name}: empty")
    n, m = map(int, lines[0].split())
    if len(lines) != 1 + 2 * m:
        fail(f"{path.name}: expected {1 + 2 * m} lines, got {len(lines)}")
    u = [list(map(int, lines[1 + i].split())) for i in range(m)]
    v = [list(map(int, lines[1 + m + i].split())) for i in range(m)]
    return n, u, v


def ip_mod(a: list[int], b: list[int]) -> int:
    return sum(int(x) * int(y) for x, y in zip(a, b)) % 6


def check_family(u, v, name: str, expect_n: int | None = None, expect_m: int | None = None):
    if len(u) != len(v) or not u:
        fail(f"{name}: empty or mismatched family")
    m = len(u)
    n = len(u[0])
    if expect_n is not None and n != expect_n:
        fail(f"{name}: n={n} != {expect_n}")
    if expect_m is not None and m != expect_m:
        fail(f"{name}: M={m} != {expect_m}")
    for i in range(m):
        if len(u[i]) != n or len(v[i]) != n:
            fail(f"{name}: ragged vector at {i}")
        if any(x < 0 or x > 5 for x in u[i] + v[i]):
            fail(f"{name}: coordinate outside Z/6Z at {i}")
        if ip_mod(u[i], v[i]) != 0:
            fail(f"{name}: diagonal nonzero at {i}")
    for i in range(m):
        for j in range(m):
            if i == j:
                continue
            if ip_mod(u[i], v[j]) == 0:
                fail(f"{name}: off-diagonal zero at ({i},{j})")
    return n, m


def tamper_rejected(u, v, name: str) -> None:
    # Tamper 1: break a diagonal by changing u[0][0].
    tu = [row[:] for row in u]
    tv = [row[:] for row in v]
    tu[0][0] = (tu[0][0] + 1) % 6
    try:
        check_family(tu, tv, name + "/tamper_diag")
        fail(f"{name}: diagonal tamper was accepted")
    except AssertionError as exc:
        if "tamper was accepted" in str(exc):
            raise
    # Tamper 2: force an off-diagonal zero if the family has M>=2.
    if len(u) >= 2:
        tu = [row[:] for row in u]
        tv = [row[:] for row in v]
        # Replace v[1] by v[0]; then u[0]·v[1] equals the diagonal of pair 0.
        tv[1] = tv[0][:]
        try:
            check_family(tu, tv, name + "/tamper_off")
            fail(f"{name}: off-diagonal tamper was accepted")
        except AssertionError as exc:
            if "tamper was accepted" in str(exc):
                raise


def verify_path(path: Path, expect_n=None, expect_m=None) -> tuple[int, int]:
    n, u, v = load_txt(path)
    check_family(u, v, path.name, expect_n, expect_m)
    tamper_rejected(u, v, path.name)
    print(f"VERIFIED {path.name} n={n} M={len(u)} TAMPER_REJECTED")
    return n, len(u)


def main() -> int:
    checked = 0
    seed_expect = {
        "compare_n4.txt": (4, 50),
        "compare_n5.txt": (5, 60),
        "compare_n6.txt": (6, 126),
        "main_n4_M35.txt": (4, 35),
        "main_n5_M59.txt": (5, 59),
        "main_n6_M124.txt": (6, 124),
        "main_n7_M196.txt": (7, 196),
        "main_n8_M266.txt": (8, 266),
        "main_n9_M387.txt": (9, 387),
        "main_n10_M605.txt": (10, 605),
        "main_n11_M957.txt": (11, 957),
        "main_n12_M1211.txt": (12, 1211),
        "main_n13_M2158.txt": (13, 2158),
    }
    for name, (n, m) in seed_expect.items():
        verify_path(SEEDS / name, n, m)
        checked += 1

    if WITNESS.exists():
        for path in sorted(WITNESS.glob("*.txt")):
            verify_path(path)
            checked += 1

    # Negative control: a one-pair family with a forced off-diagonal collision
    # after duplication must be rejected by the checker itself.
    n, u, v = load_txt(SEEDS / "compare_n6.txt")
    dup_u = [u[0][:], u[0][:]]
    dup_v = [v[0][:], v[0][:]]
    try:
        check_family(dup_u, dup_v, "negative_duplicate")
        fail("duplicate negative control was accepted")
    except AssertionError as exc:
        if "accepted" in str(exc):
            raise
        print("NEGATIVE_CONTROL duplicate_pair REJECTED")

    if SUMMARY.exists():
        summary = json.loads(SUMMARY.read_text(encoding="utf-8"))
        if summary.get("c_above_half"):
            fail("summary claims c>1/2; verifier requires a stored witness beating the curve")
        hits = summary.get("hits") or []
        for hit in hits:
            n = int(hit["n"])
            m = int(hit["M"])
            curve = COMPARE.get(n)
            if curve is None or m <= curve:
                fail(f"hit {hit} does not beat the comparison curve")
            w = hit.get("witness")
            if not w:
                fail(f"hit {hit} has no witness path")
            verify_path(ROOT / w, n, m)

    print(f"ALL_OK checked={checked}")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except Exception as exc:
        print(f"FAIL {exc}")
        sys.exit(1)
