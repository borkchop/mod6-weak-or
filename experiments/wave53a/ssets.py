"""S-set and lifting analysis for Z/6Z matching vectors."""

from __future__ import annotations

import itertools
from typing import Iterable

from common import CANONICAL_S, ip


def all_ssets() -> list[frozenset[int]]:
    elems = [1, 2, 3, 4, 5]
    out = []
    for r in range(1, 6):
        for comb in itertools.combinations(elems, r):
            out.append(frozenset(comb))
    return out


def canonical_set_z6() -> frozenset[int]:
    """DGY Definition 10: nonzero s with s in {0,1} mod each prime divisor."""
    s = []
    for x in range(1, 6):
        if (x % 2) in (0, 1) and (x % 3) in (0, 1):
            s.append(x)
    return frozenset(s)


def decoding_poly_degree(S: Iterable[int]) -> int:
    """prod_{s in S} (X - s) vanishes on S and is nonzero at 0, degree |S|."""
    return len(list(S))


def crt_lift_ok(S: Iterable[int]) -> dict:
    """An S-family lifts through CRT only under the matching conditions already
    encoded by S. Record the mod-2 and mod-3 images of S.
    """
    S = set(S)
    return {
        "S": sorted(S),
        "mod2": sorted({x % 2 for x in S}),
        "mod3": sorted({x % 3 for x in S}),
        "contains_even": any(x % 2 == 0 for x in S),
        "contains_multiple_of_3": any(x % 3 == 0 for x in S),
        "units_only": S <= {1, 5},
        "sum_free": all((a + b) % 6 != 0 for a in S for b in S),
        "product_closed_nonzero": all((a * b) % 6 != 0 for a in S for b in S),
        "canonical": S == set(CANONICAL_S),
        "decoding_degree": decoding_poly_degree(S),
    }


def tensor_obstruction_example() -> dict:
    """2 * 3 = 0 mod 6, so a tensor product of families whose S-sets contain
    2 and 3 can produce a zero off-diagonal inner product.
    """
    return {
        "left_residues": [2, 3],
        "product": (2 * 3) % 6,
        "consequence": "tensoring over Z/6Z preserves matching only when every product of admissible off-diagonal residues is nonzero",
    }


def direct_sum_obstruction_example() -> dict:
    return {
        "residues": [2, 4],
        "sum": (2 + 4) % 6,
        "consequence": "concatenating two families adds residues, and 2+4=0 mod 6",
    }


def family_respects_S(U, V, S) -> bool:
    S = set(S)
    for i, u in enumerate(U):
        if ip(u, V[i]) != 0:
            return False
        for j, v in enumerate(V):
            if i != j and ip(u, v) not in S:
                return False
    return True


def analyze_all_ssets() -> list[dict]:
    rows = []
    for S in all_ssets():
        row = crt_lift_ok(S)
        # Weak-OR lift: a Boolean weak-OR polynomial of degree d induces an
        # MV family whose off-diagonal values are the nonzero values of that
        # polynomial. The repository pipeline converts covering length into
        # c = lambda/4. |S| changes the decoder degree, not the covering
        # constant. Canonical |S|=3 is the Grolmusz set.
        row["grolmusz_pipeline"] = True  # any nonempty S subset of nonzero residues
        row["weakOR_degree_from_S_alone"] = None
        row["note"] = (
            "S determines the decoder prod(X-s) of degree |S| on the family; "
            "it does not by itself give a Boolean weak-OR degree o(sqrt(N)). "
            "The BBR/Grolmusz lift uses a covering polynomial whose nonzero "
            "values land in S."
        )
        rows.append(row)
    return rows
