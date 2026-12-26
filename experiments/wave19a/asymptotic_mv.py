#!/usr/bin/env python3
"""Optimized Z/6Z matching-vector construction and constant accounting.

The Barrington-Beigel-Rudich polynomial of period t = 2^a * 3^b, with t > n,
vanishes modulo 6 on {0,1,...,n} only at 0.  Strings of length n over an
alphabet of size s then give a matching-vector family of size s^n whose
ambient dimension is the Grolmusz block count

    m = sum_{k=0}^{d} binom(n, k) * s^k,

with d = max(2^a - 1, 3^b - 1).

Choosing s = n and t just above n recovers the Grolmusz order.  Choosing
s = floor(n^{1/2}) and balancing the prime-power periods drives the constant
in exp(c (log m)^2 / log log m) up to any value below 1/4, which is the
constant already obtained for the underlying set systems by Kutin (2002).
Grolmusz's implicit constant for r = 2 prime factors is 1/24.
"""
from __future__ import annotations

import json
import math
from itertools import combinations, product
from typing import Dict, List, Sequence, Tuple

MOD = 6


def binom_mod_table(limit: int) -> List[List[int]]:
    C = [[0] * (limit + 1) for _ in range(limit + 1)]
    for n in range(limit + 1):
        C[n][0] = 1
        for k in range(1, n + 1):
            C[n][k] = C[n - 1][k - 1] + C[n - 1][k]
    return C


def g_poly(weight: int, k: int, C: List[List[int]]) -> int:
    """sum_{i=1}^{k-1} (-1)^{i+1} binom(weight, i)."""
    s = 0
    up = min(weight, k - 1)
    for i in range(1, up + 1):
        term = C[weight][i]
        s += term if (i % 2 == 1) else -term
    return s


def bbr_value(weight: int, a: int, b: int, C: List[List[int]]) -> int:
    """Integer whose residue mod 6 is the BBR OR-polynomial at this weight."""
    g2 = g_poly(weight, 1 << a, C) % 2
    g3 = g_poly(weight, 3 ** b, C) % 3
    # CRT: x = 3*(g2) + 4*(g3) mod 6, since 3==1 mod 2 and 4==1 mod 3.
    return (3 * g2 + 4 * g3) % 6


def choose_period(n: int) -> Tuple[int, int, int, int]:
    """Small degree BBR parameters with 2^a * 3^b > n."""
    best = None
    for a in range(1, 12):
        for b in range(1, 8):
            t = (1 << a) * (3 ** b)
            if t <= n:
                continue
            d = max((1 << a) - 1, (3 ** b) - 1)
            cand = (d, t, a, b)
            if best is None or cand < best:
                best = cand
    assert best is not None
    return best


def dimension(n: int, d: int, s: int) -> int:
    total = 0
    for k in range(0, min(d, n) + 1):
        total += math.comb(n, k) * (s ** k)
    return total


def c_eff(M: int, m: int) -> float:
    return (math.log(M) * math.log(math.log(m))) / (math.log(m) ** 2)


def theoretical_table() -> List[dict]:
    rows = []
    for n in (16, 36, 64, 100, 144, 196, 256):
        d, t, a, b = choose_period(n)
        for label, s in (("grolmusz_alphabet_n", n), ("optimized_sqrt", max(2, int(math.sqrt(n))))):
            m = dimension(n, d, s)
            # M = s^n overflows float; compute log M.
            logM = n * math.log(s)
            logm = math.log(m)
            # c_eff from logs
            ce = (logM * math.log(logm)) / (logm ** 2) if logm > 1 else None
            rows.append({
                "n": n,
                "s": s,
                "label": label,
                "t": t,
                "d": d,
                "a": a,
                "b": b,
                "log_M": logM,
                "log_m": logm,
                "c_eff": ce,
                "dimension": m if m < 10**18 else None,
            })
    return rows


def build_small_family(n: int, s: int) -> dict:
    """Explicit family for tiny parameters, returned as raw vectors."""
    d, t, a, b = choose_period(n)
    C = binom_mod_table(max(n, t, 3 ** b, 1 << a) + 2)
    # coordinates: (subset mask, assignment tuple)
    coords: List[Tuple[Tuple[int, ...], Tuple[int, ...]]] = []
    for k in range(0, min(d, n) + 1):
        for S in combinations(range(n), k):
            for alpha in product(range(s), repeat=k):
                coords.append((S, alpha))
    # coefficient of a degree-k monomial in Q(z) = P(1-z).
    # P depends only on weight, so the multilinear expansion is symmetric.
    # Recover coefficients by evaluating the univariate BBR polynomial through
    # the agreement indicator: Q on a boolean agreement vector of weight w
    # equals P at disagreement count n-w.
    # We store, for each coordinate (S, alpha), the coefficient of the
    # monomial prod_{i in S} z_i, which is the same for every alpha because
    # the block indicator sums to the monomial.
    # Coefficient extraction: P(x) = sum_k c_k e_k(x) with e_k the elementary
    # symmetric polynomial.  Q(z) = P(1-z).
    # Direct evaluation is safer than coefficient extraction: build u, v so
    # that <u_x, v_y> = P(disagreements).
    strings = list(product(range(s), repeat=n))
    # Precompute P on every disagreement count.
    P = [bbr_value(w, a, b, C) for w in range(n + 1)]
    if P[0] != 0 or any(P[w] == 0 for w in range(1, n + 1)):
        raise RuntimeError(f"BBR polynomial failed for n={n}: {P}")

    # Vector encoding:
    # u_x[(S, alpha)] = 1 if x|_S == alpha else 0
    # v_y is chosen so the inner product counts the monomial contributions.
    # Because summing alpha of u_x[(S,alpha)] * 1_{y|_S==alpha} equals
    # 1_{x|_S == y|_S}, the inner product against the coefficient vector
    # reproduces sum_S c_S 1_{x and y agree on S}.
    #
    # Instead of expanding Q, evaluate by the identity
    #   sum_{S: x,y agree on S} c_S = P(n - agree).
    # We realize this by putting on v_y the coefficient c_S on EVERY alpha,
    # and on u_x the indicator.  Then
    #   <u_x, v_y> = sum_S c_S * 1_{x|_S = y|_S} * (number of alpha? no).
    # If v carries c_S on the single coordinate alpha = y|_S and 0 elsewhere,
    # then <u_x, v_y> = sum_S c_S 1_{x|_S = y|_S}.
    #
    # Coefficients c_S = c_{|S|} come from the Newton expansion of the
    # univariate polynomial p(w) = P(n-w) in the basis binom(w, k).
    # p(w) = sum_k c_k binom(w, k), and c_k is the coefficient of each
    # degree-k monomial.
    # Compute c_k by forward differences: c_k = sum_{j=0}^k (-1)^{k-j} binom(k,j) p(j)
    # but only if p is a polynomial of degree <= d, which the BBR construction is
    # on the agreement weight.  Verify by reconstruction.
    def p_agree(w: int) -> int:
        return P[n - w]

    coeff = [0] * (min(d, n) + 1)
    # Solve lower-triangular system p(w) = sum_{k=0}^w c_k binom(w,k) for w=0..d.
    for w in range(0, min(d, n) + 1):
        acc = p_agree(w)
        for k in range(w):
            acc -= coeff[k] * C[w][k]
        coeff[w] = acc  # binom(w,w)=1
    # Check reconstruction on all agreement weights, modulo 6.
    for w in range(n + 1):
        recon = 0
        for k in range(0, min(d, n) + 1):
            if k <= w:
                recon += coeff[k] * C[w][k]
        if recon % 6 != p_agree(w) % 6:
            raise RuntimeError(f"coefficient reconstruction failed at w={w}: {recon} vs {p_agree(w)}")

    U = []
    V = []
    for x in strings:
        u = []
        for S, alpha in coords:
            u.append(1 if tuple(x[i] for i in S) == alpha else 0)
        U.append(u)
    for y in strings:
        v = []
        for S, alpha in coords:
            if tuple(y[i] for i in S) == alpha:
                v.append(coeff[len(S)] % 6)
            else:
                v.append(0)
        V.append(v)
    return {
        "n": n,
        "s": s,
        "d": d,
        "t": t,
        "a": a,
        "b": b,
        "M": len(strings),
        "m": len(coords),
        "P": P,
        "coeff": coeff,
        "U": U,
        "V": V,
    }


def verify_family(U, V) -> bool:
    M = len(U)
    m = len(U[0])
    for i in range(M):
        for j in range(M):
            val = sum(U[i][k] * V[j][k] for k in range(m)) % 6
            if i == j and val != 0:
                return False
            if i != j and val == 0:
                return False
    return True


def rank_mod(mat, p: int) -> int:
    A = [[int(x) % p for x in row] for row in mat]
    if not A:
        return 0
    rows, cols = len(A), len(A[0])
    r = 0
    for c in range(cols):
        piv = None
        for i in range(r, rows):
            if A[i][c] % p:
                piv = i
                break
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        inv = pow(A[r][c], -1, p)
        A[r] = [(x * inv) % p for x in A[r]]
        for i in range(rows):
            if i != r and A[i][c]:
                f = A[i][c]
                A[i] = [(A[i][j] - f * A[r][j]) % p for j in range(cols)]
        r += 1
        if r == rows:
            break
    return r


def gram_ranks(U, V) -> Dict[str, int]:
    M = len(U)
    m = len(U[0])
    G = [[sum(U[i][k] * V[j][k] for k in range(m)) % 6 for j in range(M)] for i in range(M)]
    return {
        "gram_rank_F2": rank_mod([[x % 2 for x in row] for row in G], 2),
        "gram_rank_F3": rank_mod([[x % 3 for x in row] for row in G], 3),
    }


def main() -> None:
    table = theoretical_table()
    print("ASYMPTOTIC_TABLE")
    for row in table:
        print(
            f"n={row['n']:3d} s={row['s']:3d} {row['label']:22s} "
            f"d={row['d']:3d} t={row['t']:4d} c_eff={row['c_eff']:.4f} logm={row['log_m']:.2f}"
        )
    # Finite explicit checks.  Keep M^2 * m small enough for a direct scan.
    checks = []
    for n, s in ((3, 2), (4, 2), (3, 3)):
        fam = build_small_family(n, s)
        ok = verify_family(fam["U"], fam["V"])
        ranks = gram_ranks(fam["U"], fam["V"])
        rec = {
            "n": n,
            "s": s,
            "M": fam["M"],
            "m": fam["m"],
            "d": fam["d"],
            "t": fam["t"],
            "verified": ok,
            **ranks,
            "effective_dim": max(ranks["gram_rank_F2"], ranks["gram_rank_F3"]),
        }
        checks.append(rec)
        print("EXPLICIT", rec)
        if not ok:
            raise SystemExit("explicit family failed")
    out = {
        "grolmusz_constant_r2": "1/24",
        "grolmusz_constant_formula": "1/(2^r * p_r * r^{r-1}) with r=2, p_r=3",
        "kutin_constant_r2": "any c < 1/4",
        "optimized_target": "any c < 1/4",
        "table": table,
        "explicit_checks": checks,
    }
    with open("experiments/wave19a/artifacts/asymptotic.json", "w") as f:
        json.dump(out, f, indent=2)
    print("WROTE experiments/wave19a/artifacts/asymptotic.json")


if __name__ == "__main__":
    main()
