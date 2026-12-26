#!/usr/bin/env python3
"""Standalone tamper-checked verifier for Wave 18A matching-vector witnesses."""
from __future__ import annotations

import json
import math
import sys
from math import comb
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
ART = ROOT / "experiments" / "wave18a" / "artifacts"


def ip_mod(u, v, mod):
    return sum(int(a) * int(b) for a, b in zip(u, v)) % mod


def verify_family(U, V, mod, S=None):
    if len(U) != len(V) or not U:
        return False, "empty or mismatched"
    m = len(U[0])
    L = len(U)
    for i in range(L):
        if len(U[i]) != m or len(V[i]) != m:
            return False, "ragged dimension"
        for j in range(L):
            val = ip_mod(U[i], V[j], mod)
            if i == j and val != 0:
                return False, f"diagonal ({i},{j}) = {val}"
            if i != j and val == 0:
                return False, f"off-diagonal ({i},{j}) = 0"
            if i != j and S is not None and val not in S:
                return False, f"off-diagonal ({i},{j}) = {val} outside S"
    return True, "ok"


def ratio(L, m):
    return math.log(L) / math.sqrt(m * math.log(m))


def eval_sym(coeffs, w, mod):
    s = 0
    for k, c in enumerate(coeffs):
        s += int(c) * comb(w, k)
    return s % mod


def bbr_degree(n):
    best = None
    for a in range(1, 12):
        for b in range(1, 8):
            if (1 << a) * (3 ** b) <= n:
                continue
            d = max((1 << a) - 1, (3 ** b) - 1)
            if best is None or d < best:
                best = d
    return best


def compact_dim(n, d):
    return sum(comb(n, k) for k in range(d + 1))


def classical_best(m):
    """Best explicit classical family fitting in dimension m: linear weight for n<=5, else BBR."""
    best_L, best = 1, {"n": 0, "d": 0, "dim": 0, "kind": "none"}
    for n in range(1, 6):
        dim = n + 1  # constant + linear monomials; linear weight works for n<=5
        # compact linear family uses monomials of degree <=1, dimension n+1? 
        # weight polynomial has degree 1, monomials: empty optional. Inner product of indicators
        # needs the linear coordinates only if the constant term is 0. Dimension n is enough
        # for P(x)=wt(x), but the standard compact map uses degree<=1 including the empty monomial
        # only when the polynomial has a constant. wt has no constant, so dimension n works.
        # Use dimension n for the linear family and compact_dim for BBR.
        if n <= m and (1 << n) > best_L:
            best_L, best = 1 << n, {"n": n, "d": 1, "dim": n, "kind": "linear"}
    for n in range(2, 36):
        d = bbr_degree(n)
        dim = compact_dim(n, d)
        if dim <= m and (1 << n) > best_L:
            best_L, best = 1 << n, {"n": n, "d": d, "dim": dim, "kind": "bbr"}
    return best_L, best


def tamper_rejected(U, V, mod, S):
    Ut = [list(row) for row in U]
    Ut[0][0] = (Ut[0][0] + 1) % mod
    ok, _ = verify_family(Ut, V, mod, S)
    return not ok


def recheck_symmetric_max(mod, d, claimed_n, S=None):
    """Exhaustive recheck that some degree-d symmetric polynomial reaches claimed_n,
    and that the stored claim is not exceeded, among zero-constant polynomials."""
    from itertools import product
    best = 0
    ranges = [range(mod)] * d
    for rest in product(*ranges):
        coeffs = (0,) + rest
        n = 0
        for w in range(1, claimed_n + 3):
            v = eval_sym(coeffs, w, mod)
            if v == 0 or (S is not None and v not in S):
                break
            n = w
        if n > best:
            best = n
    return best


def main():
    index = json.loads((ART / "index.json").read_text())
    names = index["families"]
    verified = 0
    tamper = 0
    print("family modulus L m ratio_ln classical_L classical_ratio beats_classical")
    for name in names:
        rec = json.loads((ART / f"{name}.json").read_text())
        S = rec.get("meta", {}).get("S")
        Sset = set(S) if S else None
        ok, msg = verify_family(rec["U"], rec["V"], rec["modulus"], Sset)
        if not ok:
            print(f"FAIL {name}: {msg}")
            return 1
        if rec["L"] != len(rec["U"]) or rec["m"] != len(rec["U"][0]):
            print(f"FAIL {name}: stored L/m mismatch")
            return 1
        verified += 1
        if not tamper_rejected(rec["U"], rec["V"], rec["modulus"], Sset):
            print(f"FAIL {name}: tamper was not rejected")
            return 1
        tamper += 1
        if rec["modulus"] == 6:
            cL, cinfo = classical_best(rec["m"])
            r = ratio(rec["L"], rec["m"])
            cr = ratio(cL, rec["m"]) if cL > 1 else 0.0
            print(f"{name} 6 {rec['L']} {rec['m']} {r:.6f} {cL} {cr:.6f} {rec['L'] > cL}")
        else:
            r = ratio(rec["L"], rec["m"])
            print(f"{name} {rec['modulus']} {rec['L']} {rec['m']} {r:.6f} n/a n/a n/a")

    # polynomial certificates: re-evaluate every weight, and recheck symmetric maxima for mod 6 d<=4
    cert = json.loads((ART / "polynomial_certificates.json").read_text())
    for mod, key in [(6, "mod6_full_cube_max_n"), (12, "mod12_full_cube_max_n"), (18, "mod18_full_cube_max_n")]:
        for d, row in cert["certs"][key].items():
            for w in range(1, row["max_n"] + 1):
                if eval_sym(row["coeffs"], w, mod) == 0:
                    print(f"FAIL certificate mod {mod} d {d} weight {w}")
                    return 1
            if eval_sym(row["coeffs"], row["max_n"] + 1, mod) != 0:
                print(f"FAIL certificate mod {mod} d {d} does not fail at next weight")
                return 1
    for d, row in cert["certs"]["mod6_s134_full_cube_max_n"].items():
        for w in range(1, row["max_n"] + 1):
            v = eval_sym(row["coeffs"], w, 6)
            if v not in (1, 3, 4):
                print(f"FAIL s134 certificate d {d} weight {w} value {v}")
                return 1

    for d in range(1, 5):
        claimed = cert["certs"]["mod6_full_cube_max_n"][str(d)]["max_n"]
        got = recheck_symmetric_max(6, d, claimed)
        if got != claimed:
            print(f"FAIL symmetric max recheck d={d}: claimed {claimed} got {got}")
            return 1
        print(f"symmetric_max_recheck mod6 d={d} max_n={got}")

    # gadget identity on S={1,3,4}
    S = [0, 1, 3, 4]
    for a in S:
        for b in S:
            f = (a + b + 5 * a * b) % 6
            if a == 0 and b == 0:
                if f != 0:
                    print("FAIL gadget diagonal")
                    return 1
            elif f not in (1, 3, 4):
                print(f"FAIL gadget ({a},{b})={f}")
                return 1
    print("gadget a+b+5ab closed on {1,3,4}")

    m68 = json.loads((ART / "m68_lift_tests.json").read_text())
    if not m68["verified"] or m68["offdiag"] != [1, 2, 3, 4, 5]:
        print("FAIL m68 record")
        return 1
    if m68["degree2_same_lift_is_mv"]:
        print("FAIL m68 degree-2 lift record claims success")
        return 1
    if m68["bilinear_gadgets_on_full_residue_set"] != 0:
        print("FAIL m68 bilinear gadget count")
        return 1

    print(f"VERIFIED {verified}/{len(names)}")
    print(f"TAMPER_REJECTED {tamper}/{len(names)}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
