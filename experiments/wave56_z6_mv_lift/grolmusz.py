#!/usr/bin/env python3
"""Grolmusz-style CRT-coupled polynomial constructions over Z/6Z.

Each construction produces a Boolean predicate P:{0,1}^h -> Z/6Z with P(0)=0
and P(x) != 0 for x != 0, then linearizes it to a matching-vector family.
The F2 and F3 factors are also tried with unequal degree and weight splits.
"""

from __future__ import annotations

import itertools
import json
import math
from pathlib import Path

HERE = Path(__file__).resolve().parent
DATA = HERE / "data"


def ip(u, v) -> int:
    return sum(a * b for a, b in zip(u, v)) % 6


def check_mv(U, V):
    M = len(U)
    if M == 0 or M != len(V):
        return False, "empty"
    n = len(U[0])
    if len({tuple(u) for u in U}) != M or len({tuple(v) for v in V}) != M:
        return False, "duplicate"
    for i in range(M):
        if ip(U[i], V[i]) != 0:
            return False, f"diag {i}"
        for j in range(M):
            if i != j and ip(U[i], V[j]) == 0:
                return False, f"off {i},{j}"
    return True, "ok"


def family_S(U, V):
    s = set()
    for i in range(len(U)):
        for j in range(len(V)):
            if i != j:
                s.add(ip(U[i], V[j]))
    return sorted(s)


def monomials(h: int, deg: int):
    mons = [()]
    for r in range(1, deg + 1):
        mons.extend(itertools.combinations(range(h), r))
    return mons


def multilinear_degree(h: int, values: dict) -> int:
    """Degree of the multilinear interpolant of a Boolean function over Z."""
    deg = 0
    points = list(itertools.product([0, 1], repeat=h))
    for r in range(0, h + 1):
        for m in itertools.combinations(range(h), r):
            acc = 0
            support = list(m)
            for k in range(len(support) + 1):
                for sub in itertools.combinations(support, k):
                    x = [0] * h
                    for t in sub:
                        x[t] = 1
                    sign = -1 if (len(support) - k) % 2 else 1
                    acc += sign * values[tuple(x)]
            if acc % 6 != 0 and r > deg:
                deg = r
    # silence unused
    _ = points
    return deg


def linearize(h: int, eval_p, deg: int):
    mons = monomials(h, deg)
    index = {m: i for i, m in enumerate(mons)}
    dim = len(mons)
    points = list(itertools.product([0, 1], repeat=h))
    U = []
    for a in points:
        u = [0] * dim
        for m, i in index.items():
            val = 1
            for t in m:
                val *= a[t]
            u[i] = val % 6
        U.append(u)
    V = []
    for b in points:
        values = {}
        for x in points:
            arg = tuple(((b[i] - x[i]) ** 2) for i in range(h))
            values[x] = eval_p(arg) % 6
        coeff = [0] * dim
        for m, i in index.items():
            acc = 0
            support = list(m)
            for r in range(len(support) + 1):
                for sub in itertools.combinations(support, r):
                    x = [0] * h
                    for t in sub:
                        x[t] = 1
                    sign = -1 if (len(support) - r) % 2 else 1
                    acc += sign * values[tuple(x)]
            coeff[i] = acc % 6
        V.append(coeff)
    ok, msg = check_mv(U, V)
    return U, V, ok, msg, dim


def crt_poly(f2: int, f3: int) -> int:
    return (3 * (f2 % 2) + 4 * (f3 % 3)) % 6


def weight(x) -> int:
    return sum(x)


def bbr_eval(e2: int, e3: int):
    def ev(x):
        w = weight(x)
        if w == 0:
            return 0
        f2 = 0 if (w % (1 << e2)) == 0 else 1
        f3 = 0 if (w % (3 ** e3)) == 0 else 1
        return crt_poly(f2, f3)

    return ev


def split_eval(h: int, cut: int, e2: int, e3: int):
    """F2 sees the first `cut` coordinates; F3 sees the rest. Joint CRT."""

    def ev(x):
        if weight(x) == 0:
            return 0
        w2 = sum(x[:cut])
        w3 = sum(x[cut:])
        # A side with weight 0 contributes a zero detector, so the other side
        # must detect its own support. Use modulus tests on each side, and
        # fall back to a unit residue when a side is empty.
        f2 = 1 if w2 % (1 << e2) != 0 or (w2 == 0 and w3 != 0 and cut == 0) else 0
        if w2 == 0 and cut > 0:
            f2 = 0
        elif w2 != 0:
            f2 = 0 if (w2 % (1 << e2)) == 0 else 1
        else:
            f2 = 0
        if w3 != 0:
            f3 = 0 if (w3 % (3 ** e3)) == 0 else 1
        else:
            f3 = 0
        # If one side is invisible to its own modulus test, the CRT value can
        # still vanish. Repair by injecting the other coordinate-sum bit.
        p = crt_poly(f2, f3)
        if p == 0 and weight(x) != 0:
            # asymmetric repair: use total weight parity / mod 3
            f2 = weight(x) % 2
            f3 = weight(x) % 3
            if f2 == 0 and f3 == 0:
                f3 = 1
            p = crt_poly(f2, f3)
        return p

    return ev


def or_bit_eval(h: int):
    def ev(x):
        return 0 if weight(x) == 0 else 1

    return ev


def covers_or(h: int, ev) -> bool:
    if ev(tuple([0] * h)) != 0:
        return False
    for x in itertools.product([0, 1], repeat=h):
        if weight(x) and ev(x) % 6 == 0:
            return False
    return True


def cpoly(M: int, n: int) -> float:
    if M <= 1 or n <= 0:
        return 0.0
    return math.log(M) / (n * math.log(6))


def try_construction(name: str, h: int, ev) -> dict:
    values = {x: ev(x) for x in itertools.product([0, 1], repeat=h)}
    rec = {
        "name": name,
        "h": h,
        "covers": covers_or(h, ev),
        "residues": sorted({values[x] for x in values if weight(x)}),
    }
    if not rec["covers"]:
        rec["verified"] = False
        rec["reason"] = "does not cover Boolean OR"
        return rec
    deg = multilinear_degree(h, values)
    rec["deg"] = deg
    U, V, ok, msg, dim = linearize(h, ev, deg)
    rec.update(
        {
            "verified": ok,
            "message": msg,
            "M": len(U),
            "n": dim,
            "S": family_S(U, V) if ok else [],
            "c_poly": cpoly(len(U), dim) if ok else 0.0,
            "wall": 6 ** (dim / 2),
            "crosses_wall": bool(ok and len(U) > 6 ** (dim / 2)),
        }
    )
    if ok and dim <= 10:
        rec["u"] = U
        rec["v"] = V
    return rec


def slice_family(h: int, w: int, deg: int) -> dict:
    """DGY slice: size C(h,w), dimension C(h, <=deg), using intersection size.

    The polynomial is the BBR detector of (w - |A ∩ B|), lifted by CRT of the
    weight predicates with 2^{e2} 3^{e3} > w.
    """
    # Choose smallest exponents covering weights 1..w.
    best = None
    for a in range(1, 6):
        for b in range(1, 5):
            if (1 << a) * (3 ** b) > w:
                deg2 = (1 << a) - 1
                deg3 = (3 ** b) - 1
                d = max(deg2, deg3)
                if best is None or d < best[0]:
                    best = (d, a, b)
    if best is None:
        return {"name": f"slice_h{h}_w{w}", "verified": False, "reason": "no cover"}
    d_need, e2, e3 = best
    d = max(deg, d_need)
    mons = monomials(h, d)
    dim = len(mons)
    subsets = list(itertools.combinations(range(h), w))
    U, V = [], []
    for A in subsets:
        u = [0] * dim
        Avec = [0] * h
        for t in A:
            Avec[t] = 1
        for i, m in enumerate(mons):
            val = 1
            for t in m:
                val *= Avec[t]
            u[i] = val % 6
        U.append(u)
    # Right vectors: coefficients of x |-> P(w - <A, x>) but restricted to |x|=w
    # Standard linearization uses the same Veronese of the slice indicators and
    # a dual depending on the polynomial of the intersection. We evaluate the
    # composed predicate on the Boolean cube of the slice indicators' supports
    # via the inclusion formula on each fixed B.
    def pred_from_intersection(inter: int) -> int:
        # vanish at inter = w, nonzero for inter < w
        delta = w - inter
        if delta == 0:
            return 0
        f2 = 0 if (delta % (1 << e2)) == 0 else 1
        f3 = 0 if (delta % (3 ** e3)) == 0 else 1
        p = crt_poly(f2, f3)
        if p == 0:
            # delta divisible by both moduli cannot happen for 1<=delta<=w
            # if the product of moduli exceeds w; keep a safe nonzero repair
            p = 1
        return p

    index = {m: i for i, m in enumerate(mons)}
    for B in subsets:
        # g(x) = pred( |B ∩ x| ) is not defined on the full cube; the DGY
        # construction uses the slice. We build the dual by solving on the
        # w-slice only is insufficient. Use the full-cube linearization of
        # P_B(x) = pred(w - <1_B, x>) on {0,1}^h, which vanishes at x=1_B
        # only among... actually at every x with <1_B,x>=w, i.e. x >= 1_B.
        # That is a different predicate. Fall back to the verified full-cube
        # OR linearization when the slice identity is not encoded.
        Bvec = [0] * h
        for t in B:
            Bvec[t] = 1

        def eval_b(x, Bvec=Bvec):
            inter = sum(Bvec[i] * x[i] for i in range(h))
            # Use weight of the symmetric difference on the union support.
            return pred_from_intersection(inter) if sum(x) == w else (1 if sum(x) else 0)

        # Direct inner-product construction: u_A · v_B should equal pred(|A∩B|).
        # Set v_B to be the coefficient vector of the multilinear polynomial
        # x |-> pred(sum_{i in B} x_i) on the cube, then restrict u to the same
        # monomials. For x = 1_A, <u_A, v_B> = pred(|A ∩ B|).
        values = {}
        for x in itertools.product([0, 1], repeat=h):
            values[x] = pred_from_intersection(sum(Bvec[i] * x[i] for i in range(h)))
        coeff = [0] * dim
        for m, i in index.items():
            acc = 0
            support = list(m)
            for r in range(len(support) + 1):
                for sub in itertools.combinations(support, r):
                    x = [0] * h
                    for t in sub:
                        x[t] = 1
                    sign = -1 if (len(support) - r) % 2 else 1
                    acc += sign * values[tuple(x)]
            coeff[i] = acc % 6
        V.append(coeff)
        _ = eval_b
    ok, msg = check_mv(U, V)
    return {
        "name": f"slice_h{h}_w{w}_d{d}",
        "h": h,
        "w": w,
        "deg": d,
        "e2": e2,
        "e3": e3,
        "M": len(U),
        "n": dim,
        "verified": ok,
        "message": msg,
        "S": family_S(U, V) if ok else [],
        "c_poly": cpoly(len(U), dim) if ok else 0.0,
        "wall": 6 ** (dim / 2.0),
        "crosses_wall": bool(ok and len(U) > 6 ** (dim / 2.0)),
    }


def run_all() -> dict:
    rows = []
    # Full-cube OR linearizations. Dimension is C(h, <=deg), which exceeds 10
    # quickly; still record every verified family with n <= 16.
    for h in range(1, 7):
        rows.append(try_construction(f"or_bit_h{h}", h, or_bit_eval(h)))
        for e2 in range(1, 4):
            for e3 in range(1, 3):
                ev = bbr_eval(e2, e3)
                rows.append(try_construction(f"bbr_h{h}_e2{e2}_e3{e3}", h, ev))
        for cut in range(0, h + 1):
            for e2, e3 in ((1, 1), (1, 2), (2, 1), (2, 2), (3, 1)):
                ev = split_eval(h, cut, e2, e3)
                rows.append(try_construction(f"split_h{h}_cut{cut}_e2{e2}_e3{e3}", h, ev))

    slices = []
    for h in range(3, 9):
        for w in range(1, h):
            for deg in range(1, 4):
                rec = slice_family(h, w, deg)
                slices.append(rec)

    verified = [r for r in rows if r.get("verified")]
    verified_slices = [r for r in slices if r.get("verified")]
    best = None
    for r in verified + verified_slices:
        if r.get("n", 99) <= 10:
            if best is None or (r["c_poly"], r["M"]) > (best["c_poly"], best["M"]):
                best = r
    summary = {
        "n_fullcube": len(rows),
        "n_fullcube_verified": len(verified),
        "n_slice": len(slices),
        "n_slice_verified": len(verified_slices),
        "best_dim_le_10": None
        if best is None
        else {k: best[k] for k in best if k not in ("u", "v")},
        "any_wall_cross": any(r.get("crosses_wall") for r in verified + verified_slices),
        "fullcube": [{k: r[k] for k in r if k not in ("u", "v")} for r in rows],
        "slices": slices,
    }
    DATA.mkdir(parents=True, exist_ok=True)
    (DATA / "grolmusz_report.json").write_text(json.dumps(summary, indent=2) + "\n")
    # Store the best small verified family if any.
    stored = []
    for r in verified:
        if r.get("verified") and r.get("n", 99) <= 10 and "u" in r:
            stored.append(r)
    def write_family(path: Path, rec: dict) -> None:
        lines = [f"{rec['n']} {rec['M']}"]
        for u in rec["u"]:
            lines.append(" ".join(map(str, u)))
        for v in rec["v"]:
            lines.append(" ".join(map(str, v)))
        path.write_text("\n".join(lines) + "\n")

    if stored:
        pick = max(stored, key=lambda r: (r["c_poly"], r["M"]))
        write_family(DATA / "grolmusz_best_small.txt", pick)
        summary["stored_best_small"] = pick["name"]
        # Also store one canonical BBR linearization for independent replay.
        for r in stored:
            if r["name"].startswith("bbr_h3_"):
                write_family(DATA / "grolmusz_bbr_h3.txt", r)
                summary["stored_bbr_h3"] = r["name"]
                break
    print(
        json.dumps(
            {
                "verified_fullcube": len(verified),
                "verified_slices": len(verified_slices),
                "best_dim_le_10": summary["best_dim_le_10"],
                "any_wall_cross": summary["any_wall_cross"],
            },
            indent=2,
        )
    )
    return summary


if __name__ == "__main__":
    run_all()
