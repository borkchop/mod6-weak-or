#!/usr/bin/env python3
"""CRT, concatenation, Kronecker, and shared-support lifts of Z/6Z MV families."""

from __future__ import annotations

from typing import Iterable, Sequence


def ip(u: Sequence[int], v: Sequence[int]) -> int:
    return sum(a * b for a, b in zip(u, v)) % 6


def check_mv(U, V, S: Iterable[int] | None = None) -> tuple[bool, str]:
    if len(U) != len(V) or not U:
        return False, "empty"
    n = len(U[0])
    if len({tuple(u) for u in U}) != len(U) or len({tuple(v) for v in V}) != len(V):
        return False, "duplicate"
    allowed = None if S is None else set(S)
    for i, (u, v) in enumerate(zip(U, V)):
        if len(u) != n or len(v) != n:
            return False, "shape"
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
                return False, f"S {i},{j}={val}"
    return True, "ok"


def family_S(U, V) -> list[int]:
    s = set()
    for i in range(len(U)):
        for j in range(len(V)):
            if i != j:
                s.add(ip(U[i], V[j]))
    return sorted(s)


def concat(U1, V1, U2, V2):
    U, V = [], []
    for u1, v1 in zip(U1, V1):
        for u2, v2 in zip(U2, V2):
            U.append(list(u1) + list(u2))
            V.append(list(v1) + list(v2))
    ok, msg = check_mv(U, V)
    return {"U": U, "V": V, "M": len(U), "n": len(U[0]), "ok": ok, "msg": msg, "S": family_S(U, V) if ok else []}


def kronecker(U1, V1, U2, V2):
    U, V = [], []
    for u1, v1 in zip(U1, V1):
        for u2, v2 in zip(U2, V2):
            U.append([(a * b) % 6 for a in u1 for b in u2])
            V.append([(a * b) % 6 for a in v1 for b in v2])
    ok, msg = check_mv(U, V)
    return {"U": U, "V": V, "M": len(U), "n": len(U[0]) if U else 0, "ok": ok, "msg": msg}


def crt_lift_coord(a2: int, a3: int) -> int:
    for x in range(6):
        if x % 2 == a2 % 2 and x % 3 == a3 % 3:
            return x
    raise RuntimeError("crt")


def crt_product(U2, V2, U3, V3):
    """Coordinatewise CRT of a mod-2 family and a mod-3 family of equal dimension."""
    if not U2 or not U3 or len(U2[0]) != len(U3[0]):
        return {"ok": False, "msg": "dim", "M": 0, "n": 0, "U": [], "V": []}
    U, V = [], []
    seen_u, seen_v = set(), set()
    for u2, v2 in zip(U2, V2):
        for u3, v3 in zip(U3, V3):
            u = [crt_lift_coord(a, b) for a, b in zip(u2, u3)]
            v = [crt_lift_coord(a, b) for a, b in zip(v2, v3)]
            tu, tv = tuple(u), tuple(v)
            if tu in seen_u or tv in seen_v:
                continue
            if ip(u, v) != 0:
                continue
            if any(ip(u, vv) == 0 for vv in V) or any(ip(uu, v) == 0 for uu in U):
                continue
            U.append(u)
            V.append(v)
            seen_u.add(tu)
            seen_v.add(tv)
    ok, msg = check_mv(U, V) if U else (False, "empty")
    return {"U": U, "V": V, "M": len(U), "n": len(U[0]) if U else 0, "ok": ok, "msg": msg}


def shared_support_concat(U1, V1, U2, V2, share: int):
    """Concatenate two families while overlapping the last `share` coordinates of
    the first block with the first `share` coordinates of the second.

    Inner products add on the private parts and add the two shared contributions.
    """
    if share <= 0:
        return concat(U1, V1, U2, V2)
    n1, n2 = len(U1[0]), len(U2[0])
    if share > n1 or share > n2:
        return {"ok": False, "msg": "share", "M": 0, "n": 0, "U": [], "V": []}
    U, V = [], []
    for u1, v1 in zip(U1, V1):
        for u2, v2 in zip(U2, V2):
            u_shared = [(u1[n1 - share + k] + u2[k]) % 6 for k in range(share)]
            v_shared = [(v1[n1 - share + k] + v2[k]) % 6 for k in range(share)]
            u = list(u1[: n1 - share]) + u_shared + list(u2[share:])
            v = list(v1[: n1 - share]) + v_shared + list(v2[share:])
            U.append(u)
            V.append(v)
    # Drop duplicate vectors greedily while keeping a matching subfamily.
    UU, VV = [], []
    seen_u, seen_v = set(), set()
    for u, v in zip(U, V):
        tu, tv = tuple(u), tuple(v)
        if tu in seen_u or tv in seen_v:
            continue
        if ip(u, v) != 0:
            continue
        if any(ip(u, vv) == 0 for vv in VV) or any(ip(uu, v) == 0 for uu in UU):
            continue
        UU.append(u)
        VV.append(v)
        seen_u.add(tu)
        seen_v.add(tv)
    ok, msg = check_mv(UU, VV) if UU else (False, "empty")
    return {
        "U": UU,
        "V": VV,
        "M": len(UU),
        "n": (n1 + n2 - share),
        "ok": ok,
        "msg": msg,
        "S": family_S(UU, VV) if ok else [],
    }


def sum_free(S: Iterable[int]) -> bool:
    S = list(S)
    return all((a + b) % 6 != 0 for a in S for b in S)


def product_closed_nonzero(S: Iterable[int]) -> bool:
    S = set(S)
    return all((a * b) % 6 in S and (a * b) % 6 != 0 for a in S for b in S)
