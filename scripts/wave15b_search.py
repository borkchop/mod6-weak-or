#!/usr/bin/env python3
"""Wave 15B: exact Grolmusz baseline and algebraic square-orbit MV families over Z/6Z."""

from __future__ import annotations

import json
import math
import time
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "data" / "wave15b_witnesses.json"
T0 = time.time()
DEADLINE = 170.0  # stay inside the 3-minute script cap


def elapsed() -> float:
    return time.time() - T0


# ---------------------------------------------------------------------------
# Grolmusz / Yekhanin canonical S={1,3,4} polynomial family
# ---------------------------------------------------------------------------

def crt_coeff(c2: int, c3: int) -> int:
    """Unique c in {0,...,5} with c ≡ c2 (mod 2) and c ≡ c3 (mod 3)."""
    for c in range(6):
        if c % 2 == c2 % 2 and c % 3 == c3 % 3:
            return c
    raise RuntimeError("CRT failure")


def elementary_coeffs_mod_p(w: int, modulus: int, p: int) -> list[int]:
    """Coefficients c_k mod p of the symmetric multilinear polynomial with
    f(b) = 0 if b ≡ w (mod modulus) else 1, for weights b = 0..w.
    modulus = p^e.  If modulus == 1, f is identically 0.
    """
    c = [0] * (w + 1)
    for b in range(w + 1):
        if modulus == 1:
            target = 0
        else:
            target = 0 if (b % modulus) == (w % modulus) else 1
        acc = 0
        for k in range(b):
            acc = (acc + c[k] * math.comb(b, k)) % p
        # binom(b,b)=1
        c[b] = (target - acc) % p
    # verify
    for b in range(w + 1):
        val = 0
        for k in range(b + 1):
            val = (val + c[k] * math.comb(b, k)) % p
        target = 0 if modulus == 1 or (b % modulus) == (w % modulus) else 1
        if val != target:
            raise RuntimeError(f"poly mismatch p={p} b={b} val={val} target={target}")
    return c


def grolmusz_instance(h: int, w: int, e2: int, e3: int) -> dict | None:
    if not (1 <= w <= h):
        return None
    m2 = 2 ** e2
    m3 = 3 ** e3
    if m2 * m3 <= w:
        return None
    c2 = elementary_coeffs_mod_p(w, m2, 2)
    c3 = elementary_coeffs_mod_p(w, m3, 3)
    coeffs = [crt_coeff(c2[k], c3[k]) for k in range(w + 1)]
    # verify combined values lie in {0,1,3,4} and vanish only at b=w
    for b in range(w + 1):
        val = 0
        for k in range(b + 1):
            val = (val + coeffs[k] * math.comb(b, k)) % 6
        if b == w:
            if val != 0:
                return None
        else:
            if val not in (1, 3, 4):
                return None
    dim = 0
    for k, ck in enumerate(coeffs):
        if ck % 6 != 0:
            dim += math.comb(h, k)
    if dim <= 0:
        return None
    return {
        "h": h,
        "w": w,
        "e2": e2,
        "e3": e3,
        "L": math.comb(h, w),
        "dim": dim,
        "coeffs": coeffs,
    }


def grolmusz_table(classic_only: bool) -> dict[int, dict]:
    best: dict[int, dict] = {}
    # dimension budget 64; h cannot exceed 64 when any positive-degree term appears,
    # but degree-0-only families have dim 1.  h up to 70 covers dim<=64 for positive degree.
    for e2 in range(0, 7):
        for e3 in range(0, 5):
            if classic_only and (e2 < 1 or e3 < 1):
                continue
            for w in range(1, 48):
                if classic_only:
                    if (2 ** e2) ** 2 <= w or (3 ** e3) ** 2 <= w:
                        continue
                if 2 ** e2 * 3 ** e3 <= w:
                    continue
                # find max h with dim(h) <= 64, but dim depends on h and coeffs.
                # coeffs independent of h.  Scan h downward from a safe bound.
                # First compute coeffs via a dummy h.
                probe = grolmusz_instance(w, w, e2, e3)
                if probe is None:
                    continue
                coeffs = probe["coeffs"]
                for h in range(w, 80):
                    dim = 0
                    for k, ck in enumerate(coeffs):
                        if ck % 6 != 0 and k <= h:
                            dim += math.comb(h, k)
                    if dim > 64:
                        break
                    L = math.comb(h, w)
                    for m in range(max(dim, 1), 65):
                        prev = best.get(m)
                        if prev is None or L > prev["L"] or (L == prev["L"] and dim < prev["dim"]):
                            best[m] = {
                                "L": L,
                                "dim": dim,
                                "h": h,
                                "w": w,
                                "e2": e2,
                                "e3": e3,
                                "coeffs": coeffs,
                            }
    return best


# ---------------------------------------------------------------------------
# Square-orbit families: nonnegative integer vectors of fixed squared norm
# ---------------------------------------------------------------------------

def square_partitions(m0: int, max_support: int) -> list[tuple[int, ...]]:
    roots = list(range(1, int(math.isqrt(m0)) + 1))
    out: list[tuple[int, ...]] = []

    def rec(remain: int, max_i: int, cur: list[int]) -> None:
        if remain == 0:
            if cur:
                out.append(tuple(cur))
            return
        if len(cur) >= max_support:
            return
        for i in range(max_i, -1, -1):
            sq = roots[i] * roots[i]
            if sq <= remain:
                cur.append(roots[i])
                rec(remain - sq, i, cur)
                cur.pop()

    rec(m0, len(roots) - 1, [])
    return out


def pattern_count(pattern: tuple[int, ...], N: int) -> int:
    s = len(pattern)
    if s > N or s == 0:
        return 0
    c = Counter(pattern)
    res = math.comb(N, s)
    res *= math.factorial(s)
    for mult in c.values():
        res //= math.factorial(mult)
    return res


def achievable_dots(p: tuple[int, ...], q: tuple[int, ...]) -> set[int]:
    """All inner products of two placements of value-patterns p and q on a
    universe large enough for every overlap type, excluding the identical
    placement when p and q are the same multiset and the vectors coincide.
    """
    p = tuple(sorted(p, reverse=True))
    q = tuple(sorted(q, reverse=True))
    s = len(p)
    dots: set[int] = set()
    used = [False] * s
    assign = [-1] * len(q)

    def rec(i: int, acc: int) -> None:
        if i == len(q):
            # Reconstruct B's values on A's support.
            vals = [0] * s
            placed_out = 0
            for qi, slot in enumerate(assign):
                if slot == s:
                    placed_out += 1
                else:
                    vals[slot] = q[qi]
            same = placed_out == 0 and tuple(vals) == p
            if not same:
                dots.add(acc)
            return
        prev = -1
        if i and q[i] == q[i - 1]:
            prev = assign[i - 1]
        # OUT is slot s; require nondecreasing slot among equal values.
        if s >= prev:
            assign[i] = s
            rec(i + 1, acc)
        for j in range(s):
            if used[j]:
                continue
            if j < prev:
                continue
            used[j] = True
            assign[i] = j
            rec(i + 1, acc + q[i] * p[j])
            used[j] = False
        assign[i] = -1

    rec(0, 0)
    return dots


def pair_safe(p: tuple[int, ...], q: tuple[int, ...], m0_p: int, m0_q: int) -> bool:
    """Check both directions of the lifted inner product for every overlap."""
    dots = achievable_dots(p, q)
    for d in dots:
        if (m0_q - d) % 6 == 0:
            return False
        if (m0_p - d) % 6 == 0:
            return False
    return True


def shell_norm(pattern: tuple[int, ...]) -> int:
    return sum(v * v for v in pattern)


def precompute_compat(
    patterns_by_m0: dict[int, list[tuple[int, ...]]],
) -> dict[tuple[tuple[int, int, tuple[int, ...]], tuple[int, int, tuple[int, ...]]], bool]:
    items: list[tuple[int, tuple[int, ...]]] = []
    for m0, pats in patterns_by_m0.items():
        for pat in pats:
            items.append((m0, pat))
    compat: dict[tuple, bool] = {}
    n = len(items)
    for i in range(n):
        for j in range(i, n):
            a, b = items[i], items[j]
            ok = pair_safe(a[1], b[1], a[0], b[0])
            compat[(a, b)] = ok
            compat[(b, a)] = ok
        if i % 5 == 0:
            print(f"  compat {i+1}/{n} elapsed={elapsed():.1f}s", flush=True)
        if elapsed() > DEADLINE:
            break
    return compat


def best_orbit_family(
    N: int,
    patterns_by_m0: dict[int, list[tuple[int, ...]]],
    compat: dict,
) -> dict:
    """Greedy maximum-count compatible set of patterns, plus each singleton."""
    candidates: list[tuple[int, int, tuple[int, ...]]] = []
    for m0, pats in patterns_by_m0.items():
        for pat in pats:
            key_self = ((m0, pat), (m0, pat))
            if key_self not in compat:
                continue
            cnt = pattern_count(pat, N)
            if cnt:
                candidates.append((cnt, m0, pat))
    candidates.sort(reverse=True)

    best_L = 0
    best_set: list[tuple[int, tuple[int, ...]]] = []

    for cnt, m0, pat in candidates:
        if cnt > best_L:
            best_L = cnt
            best_set = [(m0, pat)]

    seeds = candidates[: min(8, len(candidates))]
    for seed in seeds:
        chosen = [(seed[1], seed[2])]
        total = seed[0]
        for cnt, m0, pat in candidates:
            if (m0, pat) in chosen:
                continue
            ok = True
            for m1, p1 in chosen:
                key = ((m0, pat), (m1, p1))
                if not compat.get(key, False):
                    ok = False
                    break
            if ok:
                chosen.append((m0, pat))
                total += cnt
        if total > best_L:
            best_L = total
            best_set = list(chosen)
    return {"L": best_L, "patterns": best_set}


def known_elementary_L(N: int) -> int:
    """Yekhanin Lemma 5.10: all nonnegative integer vectors with ||w||^2 = m0 < 6.
    The largest shell for N>=1 is m0=5 once N>=1 (checked by caller via max).
    """
    best = 0
    for m0 in range(1, 6):
        total = 0
        for pat in square_partitions(m0, N):
            total += pattern_count(pat, N)
        if total > best:
            best = total
    return best


def generate_vectors(patterns: list[tuple[int, tuple[int, ...]]], N: int) -> list[list[int]]:
    vecs: list[list[int]] = []

    def rec(pat: tuple[int, ...], start: int, chosen: list[int], values: list[int]) -> None:
        if len(chosen) == len(pat):
            w = [0] * N
            # assign values to positions; identical values must not double-count
            # We generate combinations of positions, then assign the sorted pattern
            # in every distinct value arrangement.
            return
        return

    # Generate by choosing positions for each distinct value, in order.
    for m0, pat in patterns:
        c = Counter(pat)
        values = sorted(c.keys(), reverse=True)

        def place(vi: int, avail: list[int], w: list[int]) -> None:
            if vi == len(values):
                vecs.append(w[:])
                return
            val = values[vi]
            mult = c[val]
            # combinations of mult positions from avail
            def comb(start_i: int, left: int, picked: list[int]) -> None:
                if left == 0:
                    ww = w[:]
                    for pos in picked:
                        ww[pos] = val
                    rest = [a for a in avail if a not in picked]
                    place(vi + 1, rest, ww)
                    return
                for idx in range(start_i, len(avail) - left + 1):
                    picked.append(avail[idx])
                    comb(idx + 1, left - 1, picked)
                    picked.pop()

            comb(0, mult, [])

        place(0, list(range(N)), [0] * N)
    return vecs


def lift_family(ws: list[list[int]]) -> tuple[list[list[int]], list[list[int]]]:
    U = []
    V = []
    for w in ws:
        m0 = sum(x * x for x in w)
        u = [1 % 6] + [(-x) % 6 for x in w]
        v = [m0 % 6] + [x % 6 for x in w]
        U.append(u)
        V.append(v)
    return U, V


def main() -> None:
    print("computing Grolmusz tables...", flush=True)
    classic = grolmusz_table(classic_only=True)
    optimized = grolmusz_table(classic_only=False)
    for m in range(6, 65):
        if m not in classic:
            classic[m] = {"L": 0, "dim": m, "h": 0, "w": 0, "e2": 0, "e3": 0, "coeffs": []}
        if m not in optimized:
            optimized[m] = classic[m]

    print("enumerating square partitions...", flush=True)
    max_support = 8
    patterns_by_m0: dict[int, list[tuple[int, ...]]] = {}
    for m0 in range(1, 49):
        if elapsed() > DEADLINE:
            break
        pats = square_partitions(m0, max_support)
        # keep only patterns that are self-safe; unsafe patterns cannot be used alone
        safe = []
        for pat in pats:
            if pair_safe(pat, pat, m0, m0):
                safe.append(pat)
        if safe:
            patterns_by_m0[m0] = safe

    # Cross-m0 safety cache is computed on demand inside best_orbit_family.
    # Prefilter: a pattern must be self-safe (already).

    print("precomputing same-norm compatibility...", flush=True)
    compat: dict = {}
    for m0, pats in patterns_by_m0.items():
        for i, a in enumerate(pats):
            for b in pats[i:]:
                ok = pair_safe(a, b, m0, m0)
                compat[((m0, a), (m0, b))] = ok
                compat[((m0, b), (m0, a))] = ok
        if elapsed() > DEADLINE:
            print(f"deadline during compat at m0={m0}", flush=True)
            break
    # Cross-norm checks only among the globally largest self-safe patterns.
    top: list[tuple[int, tuple[int, ...]]] = []
    for m0, pats in patterns_by_m0.items():
        for pat in pats:
            top.append((m0, pat))
    top.sort(key=lambda mp: (len(mp[1]), shell_norm(mp[1])), reverse=True)
    top = top[:18]
    for i, a in enumerate(top):
        for b in top[i:]:
            key = (a, b)
            if key in compat:
                continue
            ok = pair_safe(a[1], b[1], a[0], b[0])
            compat[(a, b)] = ok
            compat[(b, a)] = ok
        if elapsed() > DEADLINE:
            break
    table = {}
    print("selecting families for N=5..63...", flush=True)
    for N in range(5, 64):
        if elapsed() > DEADLINE:
            print(f"deadline at N={N}", flush=True)
            break
        elem = known_elementary_L(N)
        orbit = best_orbit_family(N, patterns_by_m0, compat)
        m = N + 1
        g = classic.get(m, {"L": 0})
        go = optimized.get(m, {"L": 0})
        table[str(m)] = {
            "N": N,
            "L_grolmusz_classic": g["L"],
            "grolmusz_classic_params": {k: g[k] for k in ("h", "w", "e2", "e3", "dim", "L") if k in g},
            "L_grolmusz_optimized": go["L"],
            "L_elementary_known": elem,
            "L_orbit": orbit["L"],
            "orbit_patterns": [
                {"m0": m0, "pattern": list(pat), "count": pattern_count(pat, N)}
                for m0, pat in orbit["patterns"]
            ],
            "beats_grolmusz_classic": orbit["L"] > g["L"],
            "beats_elementary_known": orbit["L"] > elem,
        }
        print(
            f"m={m:2d} Grolmusz={g['L']:6d} opt={go['L']:6d} elem={elem:8d} orbit={orbit['L']:8d} "
            f"pats={table[str(m)]['orbit_patterns']}",
            flush=True,
        )

    # Explicit witnesses for m where L is small enough to store and exhaustively check.
    witnesses = []
    for m in range(6, 65):
        row = table.get(str(m))
        if row is None:
            continue
        N = m - 1
        pats = [(p["m0"], tuple(p["pattern"])) for p in row["orbit_patterns"]]
        if row["L_orbit"] <= 0 or row["L_orbit"] > 1800:
            continue
        ws = generate_vectors(pats, N)
        if len(ws) != row["L_orbit"]:
            raise RuntimeError(f"generator count {len(ws)} != {row['L_orbit']} at m={m}")
        U, V = lift_family(ws)
        witnesses.append(
            {
                "name": f"square-orbit-m{m}",
                "m": m,
                "L": len(U),
                "construction": "square-orbit",
                "patterns": row["orbit_patterns"],
                "U": U,
                "V": V,
            }
        )

    # One explicit Grolmusz family for the baseline, at the largest classic instance with L<=400.
    g_wit = None
    for m in range(64, 5, -1):
        g = classic.get(m)
        if g and 1 < g["L"] <= 400:
            g_wit = g
            g_m = m
            break
    if g_wit is not None:
        U, V = build_grolmusz_vectors(g_wit)
        witnesses.append(
            {
                "name": f"grolmusz-classic-m{g_m}",
                "m": g_wit["dim"],
                "L": g_wit["L"],
                "construction": "grolmusz-classic",
                "params": {k: g_wit[k] for k in ("h", "w", "e2", "e3", "dim", "L", "coeffs")},
                "U": U,
                "V": V,
            }
        )

    payload = {
        "modulus": 6,
        "table": table,
        "witnesses": witnesses,
        "notes": {
            "dimension_convention": "orbit families live in (Z/6Z)^{N+1} with N=m-1",
            "grolmusz": "Yekhanin canonical S={1,3,4} polynomial family; classic requires both primes and p^e > sqrt(w)",
        },
    }
    OUT.parent.mkdir(parents=True, exist_ok=True)
    OUT.write_text(json.dumps(payload))
    print(f"wrote {OUT} witnesses={len(witnesses)} elapsed={elapsed():.1f}s", flush=True)


def build_grolmusz_vectors(g: dict) -> tuple[list[list[int]], list[list[int]]]:
    """Explicit coefficient / evaluation vectors for the canonical family."""
    h, w = g["h"], g["w"]
    coeffs = g["coeffs"]
    # monomials: all subsets of [h] of size k with coeffs[k] != 0
    monomials: list[tuple[int, ...]] = [()]
    # rebuild monomial list in a fixed order: by size then lexicographic
    mons: list[tuple[int, ...]] = []
    for k, ck in enumerate(coeffs):
        if ck % 6 == 0:
            continue
        # all k-subsets
        def rec(start: int, left: int, cur: list[int]) -> None:
            if left == 0:
                mons.append(tuple(cur))
                return
            for x in range(start, h - left + 1):
                cur.append(x)
                rec(x + 1, left - 1, cur)
                cur.pop()

        rec(0, k, [])
    # index
    mon_index = {mon: i for i, mon in enumerate(mons)}
    dim = len(mons)
    # all w-subsets
    subsets: list[tuple[int, ...]] = []

    def recs(start: int, left: int, cur: list[int]) -> None:
        if left == 0:
            subsets.append(tuple(cur))
            return
        for x in range(start, h - left + 1):
            cur.append(x)
            recs(x + 1, left - 1, cur)
            cur.pop()

    recs(0, w, [])
    U = []
    V = []
    for T in subsets:
        u = [0] * dim
        v = [0] * dim
        Tset = set(T)
        for mon, i in mon_index.items():
            # coefficient of this monomial in f_T: coeffs[k] if mon subset T else 0
            if set(mon).issubset(Tset):
                u[i] = coeffs[len(mon)] % 6
            # evaluation of monomial at indicator of T
            v[i] = 1 if set(mon).issubset(Tset) else 0
        U.append(u)
        V.append(v)
    return U, V


if __name__ == "__main__":
    main()
