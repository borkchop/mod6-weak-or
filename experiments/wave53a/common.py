"""Shared matching-vector helpers for Wave 53A. Not imported by the verifier."""

from __future__ import annotations

from typing import Iterable, Sequence


CANONICAL_S = frozenset({1, 3, 4})
UNITS = frozenset({1, 5})
NONZERO = frozenset({1, 2, 3, 4, 5})


def ip(u: Sequence[int], v: Sequence[int]) -> int:
    return sum(a * b for a, b in zip(u, v)) % 6


def crt_pair(x: int) -> tuple[int, int]:
    return x % 2, x % 3


def family_sset(U, V) -> set[int]:
    s = set()
    for i, u in enumerate(U):
        for j, v in enumerate(V):
            if i == j:
                continue
            s.add(ip(u, v))
    return s


def check_mv(U, V, S: Iterable[int] | None = None) -> tuple[bool, str]:
    if len(U) != len(V) or not U:
        return False, "empty"
    m = len(U[0])
    if len({tuple(u) for u in U}) != len(U) or len({tuple(v) for v in V}) != len(V):
        return False, "duplicate"
    allowed = None if S is None else set(S)
    for i, (u, v) in enumerate(zip(U, V)):
        if len(u) != m or len(v) != m:
            return False, "shape"
        if any(c < 0 or c > 5 for c in u) or any(c < 0 or c > 5 for c in v):
            return False, "alphabet"
        if ip(u, v) != 0:
            return False, f"diagonal {i}"
    for i in range(len(U)):
        for j in range(len(V)):
            if i == j:
                continue
            val = ip(U[i], V[j])
            if val == 0:
                return False, f"offdiag {i},{j}"
            if allowed is not None and val not in allowed:
                return False, f"S-set {i},{j}={val}"
    return True, "ok"


def alphabet_of(U, V) -> list[int]:
    coords = set()
    for row in list(U) + list(V):
        coords.update(row)
    return sorted(coords)


def is_binary(U, V) -> bool:
    return all(c in (0, 1) for row in list(U) + list(V) for c in row)


def save_family_txt(path, U, V) -> None:
    m = len(U[0])
    with open(path, "w", encoding="utf-8") as fh:
        fh.write(f"{m} {len(U)}\n")
        for row in U:
            fh.write(" ".join(str(x) for x in row) + "\n")
        for row in V:
            fh.write(" ".join(str(x) for x in row) + "\n")


def load_family_txt(path):
    with open(path, encoding="utf-8") as fh:
        m, M = map(int, fh.readline().split())
        U = [list(map(int, fh.readline().split())) for _ in range(M)]
        V = [list(map(int, fh.readline().split())) for _ in range(M)]
    return m, U, V
