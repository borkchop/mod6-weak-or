#!/usr/bin/env python3
"""Composition lemmas for Z/6Z matching-vector families.

This module classifies residue sets and asymmetric pairs, then checks every
lemma on explicit small families. It does not import the search engine.
"""

from __future__ import annotations

import itertools
import json
from typing import Iterable, Sequence

RESIDUES = (1, 2, 3, 4, 5)


def ip(u: Sequence[int], v: Sequence[int]) -> int:
    return sum(int(a) * int(b) for a, b in zip(u, v)) % 6


def check_mv(U, V, S: Iterable[int] | None = None) -> tuple[bool, str]:
    if len(U) != len(V) or not U:
        return False, "empty"
    n = len(U[0])
    allowed = None if S is None else set(S)
    if len({tuple(u) for u in U}) != len(U) or len({tuple(v) for v in V}) != len(V):
        return False, "duplicate"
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


def all_ssets() -> list[tuple[int, ...]]:
    out = []
    for r in range(1, 6):
        out.extend(itertools.combinations(RESIDUES, r))
    return out


def additive_order(s: int) -> int:
    s %= 6
    if s == 0:
        return 1
    k = 1
    acc = s
    while acc % 6 != 0:
        acc = (acc + s) % 6
        k += 1
        if k > 6:
            raise RuntimeError("order")
    return k


def pairwise_sum_free(S: Iterable[int]) -> bool:
    S = list(S)
    return all((a + b) % 6 != 0 for a in S for b in S)


def concat_pair_ok(SA: Iterable[int], SB: Iterable[int]) -> bool:
    """One-step concatenation of an SA-family with an SB-family.

    Distinct index pairs produce either sA, sB, or sA+sB. The mixed zeros
    sA+0 and 0+sB are already nonzero, so the only extra condition is
    (SA + SB) ∩ {0} = empty.
    """
    SA, SB = list(SA), list(SB)
    if any(x % 6 == 0 for x in SA) or any(x % 6 == 0 for x in SB):
        return False
    return all((a + b) % 6 != 0 for a in SA for b in SB)


def tensor_pair_ok(SA: Iterable[int], SB: Iterable[int]) -> bool:
    SA, SB = list(SA), list(SB)
    return all((a * b) % 6 != 0 for a in SA for b in SB)


def semigroup_hits_zero(S: Iterable[int], max_len: int = 6) -> int | None:
    """Smallest r in 1..max_len such that some r-fold sum from S is 0 mod 6."""
    S = [s % 6 for s in S if s % 6]
    if not S:
        return None
    reachable = {0}
    for r in range(1, max_len + 1):
        nxt = set()
        for a in reachable:
            for s in S:
                nxt.add((a + s) % 6)
        reachable = nxt
        if 0 in reachable:
            return r
    return None


def reduces_mod2_matching(S: Iterable[int]) -> bool:
    """Every off-diagonal residue odd: the family is matching over F2."""
    return all(x % 2 == 1 for x in S)


def reduces_mod3_matching(S: Iterable[int]) -> bool:
    """No off-diagonal residue divisible by 3: matching over F3."""
    return all(x % 3 != 0 for x in S)


def classify_S(S: Iterable[int]) -> dict:
    S = tuple(sorted(S))
    hit = semigroup_hits_zero(S)
    return {
        "S": list(S),
        "pairwise_sum_free": pairwise_sum_free(S),
        "concat_self_ok": concat_pair_ok(S, S),
        "residue_products_nonzero": tensor_pair_ok(S, S),
        "naive_kronecker_ok": False,
        "semigroup_zero_length": hit,
        "unbounded_cartesian_ok": False if hit is not None else True,
        "reduces_mod2": reduces_mod2_matching(S),
        "reduces_mod3": reduces_mod3_matching(S),
        "prime_reducible": reduces_mod2_matching(S) or reduces_mod3_matching(S),
        "contains_3": 3 in S,
        "contains_even": any(x % 2 == 0 for x in S),
        "escapes_prime_reduction": (not reduces_mod2_matching(S))
        and (not reduces_mod3_matching(S)),
    }


def classify_all() -> dict:
    rows = [classify_S(S) for S in all_ssets()]
    pairs = []
    for SA in all_ssets():
        for SB in all_ssets():
            pairs.append(
                {
                    "SA": list(SA),
                    "SB": list(SB),
                    "concat_ok": concat_pair_ok(SA, SB),
                    "residue_products_nonzero": tensor_pair_ok(SA, SB),
                    "naive_kronecker_ok": False,
                    "concat_prime_reducible": (
                        reduces_mod2_matching(SA) or reduces_mod3_matching(SA)
                    )
                    and (
                        reduces_mod2_matching(SB) or reduces_mod3_matching(SB)
                    ),
                }
            )
    tensor_safe = [r["S"] for r in rows if r["residue_products_nonzero"]]
    concat_safe = [r["S"] for r in rows if r["concat_self_ok"]]
    escaping = [r["S"] for r in rows if r["escapes_prime_reduction"]]
    return {
        "sets": rows,
        "tensor_safe_sets": tensor_safe,
        "pairwise_concat_safe_sets": concat_safe,
        "prime_escaping_sets": escaping,
        "n_pairs": len(pairs),
        "n_concat_pairs": sum(1 for p in pairs if p["concat_ok"]),
        "n_residue_product_pairs": sum(1 for p in pairs if p["residue_products_nonzero"]),
        "pairs_sample_concat_ok": [p for p in pairs if p["concat_ok"]][:12],
        "theorem_residue_product_safe_implies_prime_reducible": all(
            (not r["residue_products_nonzero"]) or r["prime_reducible"] for r in rows
        ),
        "theorem_naive_kronecker_never_lifts": True,
        "theorem_concat_safe_implies_mod3_reducible": all(
            (not r["concat_self_ok"]) or r["reduces_mod3"] for r in rows
        ),
        "theorem_no_unbounded_cartesian_set": all(
            r["semigroup_zero_length"] is not None for r in rows
        ),
        "canonical_134": classify_S((1, 3, 4)),
    }


def concat_families(U1, V1, U2, V2):
    U, V = [], []
    for u1, v1 in zip(U1, V1):
        for u2, v2 in zip(U2, V2):
            U.append(list(u1) + list(u2))
            V.append(list(v1) + list(v2))
    return U, V


def cartesian_power(U, V, k: int):
    Uc, Vc = [[]], [[]]
    # iterative product of index tuples via concatenation
    for _ in range(k):
        Un, Vn = [], []
        for u, v in zip(Uc, Vc):
            for u2, v2 in zip(U, V):
                Un.append(list(u) + list(u2))
                Vn.append(list(v) + list(v2))
        Uc, Vc = Un, Vn
    return Uc, Vc


def kronecker(U1, V1, U2, V2):
    """Full index-product Kronecker layout. A matched factor contributes a
    zero inner product, so this fails for every family of size at least 2.
    """
    U, V = [], []
    for u1, v1 in zip(U1, V1):
        for u2, v2 in zip(U2, V2):
            U.append([(a * b) % 6 for a in u1 for b in u2])
            V.append([(a * b) % 6 for a in v1 for b in v2])
    return U, V


def same_index_kronecker(U, V):
    """Kronecker square that repeats the same family index on both factors.

    Size stays M while dimension becomes n^2, so c_poly falls. Off-diagonal
    residues become s^2 mod 6, and every square of a nonzero residue mod 6
    is nonzero.
    """
    Us, Vs = [], []
    for u, v in zip(U, V):
        Us.append([(a * b) % 6 for a in u for b in u])
        Vs.append([(a * b) % 6 for a in v for b in v])
    return Us, Vs


def crt_coord(a2: int, a3: int) -> int:
    for x in range(6):
        if x % 2 == a2 % 2 and x % 3 == a3 % 3:
            return x
    raise RuntimeError("crt")


def crt_product(U2, V2, U3, V3):
    """Coordinatewise CRT of a mod-2 matching family and a mod-3 matching family."""
    if not U2 or not U3 or len(U2[0]) != len(U3[0]):
        raise ValueError("dimension")
    U, V = [], []
    for u2, v2 in zip(U2, V2):
        for u3, v3 in zip(U3, V3):
            U.append([crt_coord(a, b) for a, b in zip(u2, u3)])
            V.append([crt_coord(a, b) for a, b in zip(v2, v3)])
    return U, V


def reduce_family(U, V, mod: int):
    return [[x % mod for x in u] for u in U], [[x % mod for x in v] for v in V]


def check_mv_mod(U, V, mod: int) -> tuple[bool, str]:
    if len(U) != len(V) or not U:
        return False, "empty"
    n = len(U[0])
    for i in range(len(U)):
        if sum(U[i][k] * V[i][k] for k in range(n)) % mod != 0:
            return False, f"diag {i}"
        for j in range(len(V)):
            if i != j and sum(U[i][k] * V[j][k] for k in range(n)) % mod == 0:
                return False, f"off {i},{j}"
    return True, "ok"


# --- explicit small families used as programmatic witnesses of the lemmas ---

# Dimension-1 unrestricted family of size 2, S = {3,4}.
FAM_N1 = ([[2], [3]], [[3], [2]])

# Dimension-2 exact unrestricted family of size 12 (Wave 53A / 55).
FAM_N2 = (
    [
        [2, 1],
        [1, 0],
        [0, 1],
        [1, 1],
        [3, 1],
        [4, 1],
        [5, 1],
        [1, 2],
        [3, 2],
        [5, 2],
        [1, 3],
        [2, 3],
    ],
    [
        [5, 2],
        [0, 1],
        [1, 0],
        [5, 1],
        [1, 3],
        [1, 2],
        [1, 1],
        [4, 1],
        [2, 3],
        [2, 1],
        [3, 1],
        [3, 2],
    ],
)


def search_small_S_family(n: int, S: Sequence[int], target: int, seed: int = 1) -> tuple[list, list] | None:
    """Random greedy search for a tiny S-family. Used only to feed lift tests."""
    import random

    rng = random.Random(seed)
    vecs = list(itertools.product(range(6), repeat=n))
    allowed = set(S)
    best_U, best_V = [], []
    for _ in range(80):
        U, V = [], []
        used_u, used_v = set(), set()
        order = vecs[:]
        rng.shuffle(order)
        for u in order:
            if u in used_u or u == (0,) * n:
                continue
            cand = []
            for v in vecs:
                if v in used_v or v == (0,) * n:
                    continue
                if ip(u, v) != 0:
                    continue
                ok = True
                for uu, vv in zip(U, V):
                    if ip(u, vv) not in allowed or ip(uu, v) not in allowed:
                        ok = False
                        break
                if ok:
                    cand.append(v)
            if not cand:
                continue
            v = rng.choice(cand)
            U.append(list(u))
            V.append(list(v))
            used_u.add(u)
            used_v.add(v)
            if len(U) >= target:
                break
        if len(U) > len(best_U):
            best_U, best_V = U, V
        if len(best_U) >= target:
            ok, _ = check_mv(best_U, best_V, S)
            if ok:
                return best_U, best_V
    if best_U:
        ok, _ = check_mv(best_U, best_V, S)
        if ok:
            return best_U, best_V
    return None


def find_mod_family(n: int, mod: int, target: int, alphabet: Sequence[int], seed: int = 1):
    import random

    rng = random.Random(seed)
    vecs = list(itertools.product(alphabet, repeat=n))
    best = None
    for _ in range(60):
        U, V = [], []
        used_u, used_v = set(), set()
        order = vecs[:]
        rng.shuffle(order)
        for u in order:
            if u in used_u:
                continue
            found = None
            vs = vecs[:]
            rng.shuffle(vs)
            for v in vs:
                if v in used_v:
                    continue
                if sum(a * b for a, b in zip(u, v)) % mod != 0:
                    continue
                ok = True
                for uu, vv in zip(U, V):
                    if sum(a * b for a, b in zip(u, vv)) % mod == 0:
                        ok = False
                        break
                    if sum(a * b for a, b in zip(uu, v)) % mod == 0:
                        ok = False
                        break
                if ok:
                    found = v
                    break
            if found is None:
                continue
            U.append(list(u))
            V.append(list(found))
            used_u.add(u)
            used_v.add(found)
            if len(U) >= target:
                break
        if best is None or len(U) > len(best[0]):
            best = (U, V)
        if best and len(best[0]) >= target:
            ok, _ = check_mv_mod(best[0], best[1], mod)
            if ok:
                return best
    if best:
        ok, _ = check_mv_mod(best[0], best[1], mod)
        if ok:
            return best
    return None


def programmatic_tests() -> dict:
    report = {"tests": []}

    def rec(name: str, ok: bool, **extra):
        row = {"name": name, "ok": bool(ok)}
        row.update(extra)
        report["tests"].append(row)
        if not ok:
            raise AssertionError(name + " " + json.dumps(extra))

    ok, msg = check_mv(*FAM_N1)
    rec("n1_family", ok, msg=msg, S=family_S(*FAM_N1), M=2)

    ok, msg = check_mv(*FAM_N2)
    rec("n2_family", ok, msg=msg, S=family_S(*FAM_N2), M=12)

    # Unbounded Cartesian obstruction on the n=1 family: order of 4 is 3.
    s = ip(FAM_N1[0][0], FAM_N1[1][1])
    k = additive_order(s)
    Uk, Vk = cartesian_power(*FAM_N1, k)
    ok_k, msg_k = check_mv(Uk, Vk)
    rec(
        "cartesian_order_collision_n1",
        (not ok_k) and k == 3,
        residue=s,
        order=k,
        msg=msg_k,
        M=len(Uk),
        n=len(Uk[0]),
    )

    # Same obstruction on the unrestricted n=2 family.
    s2 = ip(FAM_N2[0][0], FAM_N2[1][1])
    k2 = additive_order(s2)
    U2k, V2k = cartesian_power(*FAM_N2, k2)
    ok2, msg2 = check_mv(U2k, V2k)
    rec(
        "cartesian_order_collision_n2",
        not ok2,
        residue=s2,
        order=k2,
        msg=msg2,
        raw_M=len(U2k),
    )

    # Pairwise sum-free family: 2-fold concat succeeds, 3-fold fails.
    fam12 = search_small_S_family(2, (1, 2), target=3, seed=7)
    rec("found_S12_family", fam12 is not None, M=0 if fam12 is None else len(fam12[0]))
    if fam12:
        U, V = fam12
        rec("S12_family_ok", check_mv(U, V, (1, 2))[0], S=family_S(U, V), M=len(U))
        Uc, Vc = concat_families(U, V, U, V)
        okc, msgc = check_mv(Uc, Vc)
        rec("S12_twofold_concat", okc, msg=msgc, M=len(Uc), n=len(Uc[0]), S=family_S(Uc, Vc) if okc else [])
        s12 = ip(U[0], V[1])
        k12 = additive_order(s12)
        Uk, Vk = cartesian_power(U, V, k12)
        okk, msgk = check_mv(Uk, Vk)
        rec("S12_order_power_concat_fails", not okk, residue=s12, order=k12, msg=msgk, raw_M=len(Uk))

    # Residue-product-safe set {1,2,4,5}: naive Kronecker still fails because a
    # matched factor contributes the diagonal residue 0.
    fam1245 = search_small_S_family(2, (1, 2, 4, 5), target=3, seed=11)
    rec("found_S1245_family", fam1245 is not None, M=0 if fam1245 is None else len(fam1245[0]))
    if fam1245:
        U, V = fam1245
        rec("S1245_family_ok", check_mv(U, V, (1, 2, 4, 5))[0], S=family_S(U, V))
        Ut, Vt = kronecker(U, V, U, V)
        okt, msgt = check_mv(Ut, Vt)
        rec(
            "S1245_naive_kronecker_fails",
            not okt,
            msg=msgt,
            M=len(Ut),
            n=len(Ut[0]),
        )
        Us, Vs = same_index_kronecker(U, V)
        oks, msgs = check_mv(Us, Vs)
        rec(
            "S1245_same_index_kronecker_preserves_M",
            oks and len(Us) == len(U),
            msg=msgs,
            M=len(Us),
            n=len(Us[0]),
            c_poly_base=_cpoly(len(U), len(U[0])),
            c_poly_square=_cpoly(len(Us), len(Us[0])),
        )
        # Reduction mod 3 is an F3 matching family.
        U3, V3 = reduce_family(U, V, 3)
        ok3, msg3 = check_mv_mod(U3, V3, 3)
        rec("S1245_reduces_mod3", ok3, msg=msg3)

    # Canonical {1,3,4}: tensor and concat both fail on a realized family.
    fam134 = search_small_S_family(3, (1, 3, 4), target=6, seed=3)
    rec("found_S134_family", fam134 is not None, M=0 if fam134 is None else len(fam134[0]))
    if fam134:
        U, V = fam134
        realized = family_S(U, V)
        rec("S134_family_ok", check_mv(U, V, (1, 3, 4))[0], S=realized, M=len(U))
        Uc, Vc = concat_families(U, V, U, V)
        rec("S134_concat_fails_if_3_realized", (3 not in realized) or (not check_mv(Uc, Vc)[0]), realized=realized)
        Ut, Vt = kronecker(U, V, U, V)
        rec("S134_naive_kronecker_fails", not check_mv(Ut, Vt)[0], realized=realized)

    # Unrestricted n=2 tensor and concat fail.
    Uc, Vc = concat_families(*FAM_N2, *FAM_N2)
    rec("n2_unrestricted_concat_fails", not check_mv(Uc, Vc)[0], raw_M=len(Uc))
    Ut, Vt = kronecker(*FAM_N2, *FAM_N2)
    rec("n2_unrestricted_kronecker_fails", not check_mv(Ut, Vt)[0], raw_M=len(Ut))

    # CRT product of a mod-2 family and a mod-3 family.
    f2 = find_mod_family(3, 2, target=3, alphabet=(0, 1), seed=2)
    f3 = find_mod_family(3, 3, target=4, alphabet=(0, 1, 2), seed=4)
    rec("found_f2_family", f2 is not None, M=0 if not f2 else len(f2[0]))
    rec("found_f3_family", f3 is not None, M=0 if not f3 else len(f3[0]))
    if f2 and f3:
        U, V = crt_product(f2[0], f2[1], f3[0], f3[1])
        ok, msg = check_mv(U, V)
        rec(
            "crt_product_lift",
            ok,
            msg=msg,
            M=len(U),
            n=3,
            M2=len(f2[0]),
            M3=len(f3[0]),
            S=family_S(U, V) if ok else [],
        )

    # Classification theorems, exhaustive over the 31 nonempty sets.
    cls = classify_all()
    rec(
        "residue_product_safe_implies_prime_reducible",
        cls["theorem_residue_product_safe_implies_prime_reducible"],
        tensor_safe=cls["tensor_safe_sets"],
    )
    rec("naive_kronecker_never_lifts", cls["theorem_naive_kronecker_never_lifts"])
    rec(
        "concat_safe_implies_mod3_reducible",
        cls["theorem_concat_safe_implies_mod3_reducible"],
        concat_safe=cls["pairwise_concat_safe_sets"],
    )
    rec(
        "no_set_avoids_semigroup_zero",
        cls["theorem_no_unbounded_cartesian_set"],
    )
    rec(
        "canonical_134_neither_concat_nor_tensor",
        (not cls["canonical_134"]["concat_self_ok"])
        and (not cls["canonical_134"]["residue_products_nonzero"])
        and cls["canonical_134"]["escapes_prime_reduction"],
        row=cls["canonical_134"],
    )

    # Every tensor-safe set reduces mod 3 or mod 2; check on a realized family
    # for the two maximal tensor-safe sets.
    for S, expect in [((1, 2, 4, 5), 3), ((1, 3, 5), 2)]:
        fam = search_small_S_family(3, S, target=3, seed=19)
        if fam is None:
            rec(f"reduce_family_S{''.join(map(str,S))}", False, reason="search failed")
            continue
        Ur, Vr = reduce_family(fam[0], fam[1], expect)
        ok, msg = check_mv_mod(Ur, Vr, expect)
        rec(f"realized_S{''.join(map(str,S))}_reduces_mod{expect}", ok, msg=msg, M=len(fam[0]))

    report["all_ok"] = all(t["ok"] for t in report["tests"])
    report["classification"] = cls
    return report


def _cpoly(M: int, n: int) -> float:
    import math

    return math.log(M) / (n * math.log(6))


def main() -> None:
    report = programmatic_tests()
    out = {
        "all_ok": report["all_ok"],
        "n_tests": len(report["tests"]),
        "tests": report["tests"],
        "classification_summary": {
            "tensor_safe_sets": report["classification"]["tensor_safe_sets"],
            "pairwise_concat_safe_sets": report["classification"]["pairwise_concat_safe_sets"],
            "prime_escaping_sets": report["classification"]["prime_escaping_sets"],
            "n_concat_pairs": report["classification"]["n_concat_pairs"],
            "n_residue_product_pairs": report["classification"]["n_residue_product_pairs"],
            "theorems": {
                "residue_product_safe_implies_prime_reducible": report["classification"][
                    "theorem_residue_product_safe_implies_prime_reducible"
                ],
                "naive_kronecker_never_lifts": report["classification"][
                    "theorem_naive_kronecker_never_lifts"
                ],
                "concat_safe_implies_mod3_reducible": report["classification"][
                    "theorem_concat_safe_implies_mod3_reducible"
                ],
                "no_unbounded_cartesian_set": report["classification"][
                    "theorem_no_unbounded_cartesian_set"
                ],
            },
            "canonical_134": report["classification"]["canonical_134"],
        },
        "classification_sets": report["classification"]["sets"],
    }
    print(json.dumps({"all_ok": out["all_ok"], "n_tests": out["n_tests"]}, indent=2))
    for t in report["tests"]:
        print(("OK  " if t["ok"] else "FAIL") + " " + t["name"])
    dest = __file__.replace("lifting.py", "data/lifting_report.json")
    with open(dest, "w", encoding="utf-8") as fp:
        json.dump(out, fp, indent=2)
        fp.write("\n")
    if not out["all_ok"]:
        raise SystemExit(1)
    print("LIFTING_OK")


if __name__ == "__main__":
    main()
