"""Labeled asymmetric Grolmusz families over Z/6Z.

Two coordinate models are implemented.

Factored model. F2 coordinates depend only on F2-labels and F3 coordinates
depend only on F3-labels. The inner product is a CRT combination of a
function of the F2-agreement count t2 and a function of the F3-agreement
count t3. Same-support pairs can hold one agreement count at w while the
other drops, so each field polynomial must vanish at w and be nonzero at
every smaller agreement count. That strict predicate has binomial degree w.

Raw model. Coordinates are Z/6Z-labeled monomials. The joint agreement
count t6 equals w only on the diagonal, so the classical CRT covering
polynomials of degrees A = 2^a - 1 and B = 3^b - 1 apply unchanged.
"""

from __future__ import annotations

import itertools
import math
from collections import defaultdict
from typing import Callable, Iterable

import numpy as np

Labeling = tuple[int, ...]
Support = tuple[int, ...]
Index = tuple[Support, Labeling]
Constraint = Callable[[Labeling], bool]


def comb(n: int, k: int) -> int:
    if k < 0 or k > n:
        return 0
    return math.comb(n, k)


def binom_inversion(values: list[int], p: int) -> list[int]:
    coeffs = []
    for k in range(len(values)):
        acc = 0
        for i in range(k + 1):
            sign = -1 if (k - i) % 2 else 1
            acc += sign * comb(k, i) * values[i]
        coeffs.append(acc % p)
    while len(coeffs) > 1 and coeffs[-1] == 0:
        coeffs.pop()
    return coeffs


def binom_eval(coeffs: list[int], t: int, p: int) -> int:
    acc = 0
    for k, c in enumerate(coeffs):
        if c and k <= t:
            acc += c * comb(t, k)
    return acc % p


def covering_exponents(A: int, B: int) -> tuple[int, int]:
    a = int(round(math.log2(A + 1)))
    if (1 << a) - 1 != A:
        raise ValueError(f"A={A} is not of the form 2^a - 1")
    b = 0
    p = 1
    while p - 1 < B:
        b += 1
        p *= 3
    if p - 1 != B:
        raise ValueError(f"B={B} is not of the form 3^b - 1")
    return a, b


def crt_value(f2: int, f3: int) -> int:
    return (3 * (f2 % 2) + 4 * (f3 % 3)) % 6


def modulus_polynomials(w: int, A: int, B: int) -> dict:
    """Classical BBR predicates: f_p(t) = 0 iff (w - t) == 0 (mod p^e)."""
    a, b = covering_exponents(A, B)
    mod2 = 1 << a
    mod3 = 3 ** b
    f2_vals = [0 if (w - t) % mod2 == 0 else 1 for t in range(w + 1)]
    f3_vals = [0 if (w - t) % mod3 == 0 else 1 for t in range(w + 1)]
    c2 = binom_inversion(f2_vals, 2)
    c3 = binom_inversion(f3_vals, 3)
    if len(c2) - 1 > A or len(c3) - 1 > B:
        raise RuntimeError("modulus interpolant exceeds the requested degree")
    return {
        "kind": "modulus",
        "w": w,
        "A": A,
        "B": B,
        "a": a,
        "b": b,
        "mod2": mod2,
        "mod3": mod3,
        "modulus": mod2 * mod3,
        "f2_vals": f2_vals,
        "f3_vals": f3_vals,
        "c2": c2,
        "c3": c3,
        "deg2": len(c2) - 1,
        "deg3": len(c3) - 1,
    }


def strict_polynomials(w: int) -> dict:
    """f_p(t) = 0 iff t == w, realized by 1 - binom(t, w) over F_p."""
    f2_vals = [0 if t == w else 1 for t in range(w + 1)]
    f3_vals = [0 if t == w else 1 for t in range(w + 1)]
    c2 = binom_inversion(f2_vals, 2)
    c3 = binom_inversion(f3_vals, 3)
    if (len(c2) - 1 != w or len(c3) - 1 != w) and w > 0:
        raise RuntimeError(f"strict interpolant degree is not {w}")
    return {
        "kind": "strict",
        "w": w,
        "A": w,
        "B": w,
        "f2_vals": f2_vals,
        "f3_vals": f3_vals,
        "c2": c2,
        "c3": c3,
        "deg2": len(c2) - 1,
        "deg3": len(c3) - 1,
    }


def factored_type_certificate(w: int, f2_vals: list[int], f3_vals: list[int]) -> dict:
    """Check every realizable independent-agreement type."""
    diag = crt_value(f2_vals[w], f3_vals[w])
    bad = []
    residues = set()
    same = 0
    mixed = 0
    for t2 in range(w + 1):
        for t3 in range(w + 1):
            if t2 == w and t3 == w:
                continue
            same += 1
            val = crt_value(f2_vals[t2], f3_vals[t3])
            residues.add(val)
            if val == 0:
                bad.append({"kind": "same_support", "t2": t2, "t3": t3})
    for s in range(w):
        for t2 in range(s + 1):
            for t3 in range(s + 1):
                mixed += 1
                val = crt_value(f2_vals[t2], f3_vals[t3])
                residues.add(val)
                if val == 0:
                    bad.append({"kind": "mixed_support", "s": s, "t2": t2, "t3": t3})
    residues.discard(0)
    return {
        "diagonal": diag,
        "ok": diag == 0 and not bad,
        "n_bad": len(bad),
        "bad": bad[:8],
        "same_support_types": same,
        "mixed_support_types": mixed,
        "residues": sorted(residues),
        "canonical_S": set(residues) <= {1, 3, 4},
    }


def raw_type_certificate(w: int, f2_vals: list[int], f3_vals: list[int]) -> dict:
    """Joint agreement t6 equals w on the diagonal and is at most w-1 otherwise."""
    diag = crt_value(f2_vals[w], f3_vals[w])
    bad = []
    residues = set()
    for t in range(w):
        val = crt_value(f2_vals[t], f3_vals[t])
        residues.add(val)
        if val == 0:
            bad.append({"t6": t, "ip": val})
    residues.discard(0)
    return {
        "diagonal": diag,
        "ok": diag == 0 and not bad,
        "n_bad": len(bad),
        "bad": bad,
        "residues": sorted(residues),
        "canonical_S": set(residues) <= {1, 3, 4},
    }


def search_factored_agreement_polynomials(w: int, A: int, B: int) -> dict:
    """Exhaustive search over agreement-count polynomials of degrees <= A, B."""
    hits = 0
    example = None
    checked = 0
    for c2 in itertools.product(range(2), repeat=A + 1):
        f2 = [binom_eval(list(c2), t, 2) for t in range(w + 1)]
        if f2[w] % 2 != 0:
            continue
        for c3 in itertools.product(range(3), repeat=B + 1):
            checked += 1
            f3 = [binom_eval(list(c3), t, 3) for t in range(w + 1)]
            if f3[w] % 3 != 0:
                continue
            cert = factored_type_certificate(w, f2, f3)
            if cert["ok"]:
                hits += 1
                if example is None:
                    example = {"c2": list(c2), "c3": list(c3), "f2": f2, "f3": f3}
    return {"w": w, "A": A, "B": B, "checked": checked, "hits": hits, "example": example}


def unconstrained(_lab: Labeling) -> bool:
    return True


def separable_constraint(lab: Labeling) -> bool:
    """sum phi == 0 (mod 2) and sum phi^2 == 0 (mod 3). These two tests
    depend on opposite CRT components, so the pair is separable."""
    return (sum(lab) % 2 == 0) and (sum((x * x) % 3 for x in lab) % 3 == 0)


def coupled_product_constraint(lab: Labeling) -> bool:
    """Nonseparable: sum_x phi2(x) * phi3(x) == 0 (mod 3)."""
    return sum((x % 2) * (x % 3) for x in lab) % 3 == 0


def coupled_balance_constraint(lab: Labeling) -> bool:
    """Nonseparable: the F2-label sum and the F3-label sum have equal parity."""
    s2 = sum(x % 2 for x in lab) % 2
    s3 = sum((x % 3) % 2 for x in lab) % 2
    return s2 == s3


def locked01_constraint(lab: Labeling) -> bool:
    """Alphabet {0,1}: each label is determined by either field component."""
    return all(x in (0, 1) for x in lab)


CONSTRAINTS: dict[str, Constraint] = {
    "unconstrained": unconstrained,
    "separable": separable_constraint,
    "coupled_product": coupled_product_constraint,
    "coupled_balance": coupled_balance_constraint,
    "locked01": locked01_constraint,
}


def count_labelings(w: int, name: str) -> int:
    if name == "unconstrained":
        return 6 ** w
    if name == "separable":
        dp: dict[tuple[int, int], int] = {(0, 0): 1}
        for _ in range(w):
            nd: dict[tuple[int, int], int] = defaultdict(int)
            for (a, b), c in dp.items():
                for ph in range(6):
                    nd[((a + ph) % 2, (b + (ph * ph) % 3) % 3)] += c
            dp = nd
        return int(dp[(0, 0)])
    if name == "coupled_product":
        dp3 = [1, 0, 0]
        for _ in range(w):
            nd = [0, 0, 0]
            for s, c in enumerate(dp3):
                for ph in range(6):
                    nd[(s + (ph % 2) * (ph % 3)) % 3] += c
            dp3 = nd
        return int(dp3[0])
    if name == "locked01":
        return 2 ** w
    if name == "coupled_balance":
        dp2: dict[tuple[int, int], int] = {(0, 0): 1}
        for _ in range(w):
            nd = defaultdict(int)
            for (a, b), c in dp2.items():
                for ph in range(6):
                    nd[((a + (ph % 2)) % 2, (b + ((ph % 3) % 2)) % 2)] += c
            dp2 = nd
        return int(dp2[(0, 0)] + dp2[(1, 1)])
    raise KeyError(name)


def iter_labelings(w: int, name: str) -> Iterable[Labeling]:
    pred = CONSTRAINTS[name]
    for lab in itertools.product(range(6), repeat=w):
        if pred(lab):
            yield lab


def family_size(m: int, w: int, constraint: str) -> int:
    if w < 1 or w > m:
        return 0
    return comb(m, w) * count_labelings(w, constraint)


def factored_dimension(m: int, A: int, B: int) -> dict:
    n2 = sum(comb(m, j) * (2 ** j) for j in range(A + 1))
    n3 = sum(comb(m, j) * (3 ** j) for j in range(B + 1))
    return {"n2": n2, "n3": n3, "n": n2 + n3}


def raw_dimension(m: int, A: int, B: int) -> dict:
    n2 = sum(comb(m, j) * (6 ** j) for j in range(A + 1))
    n3 = sum(comb(m, j) * (6 ** j) for j in range(B + 1))
    return {"n2": n2, "n3": n3, "n": n2 + n3}


def unlabeled_dimension(m: int, D: int) -> int:
    return sum(comb(m, j) for j in range(D + 1))


def _coords(m: int, D: int, q: int) -> dict:
    index = {}
    for k in range(D + 1):
        for S in itertools.combinations(range(m), k):
            for alpha in itertools.product(range(q), repeat=k):
                index[(S, alpha)] = len(index)
    return index


def _pad(coeffs: list[int], D: int) -> list[int]:
    return list(coeffs) + [0] * (D + 1 - len(coeffs))


def build_factored_family(m: int, w: int, A: int, B: int, constraint: str, poly: dict):
    c2 = _pad(poly["c2"], A)
    c3 = _pad(poly["c3"], B)
    idx2 = _coords(m, A, 2)
    idx3 = _coords(m, B, 3)
    n2, n3 = len(idx2), len(idx3)
    n = n2 + n3
    indices: list[Index] = []
    rows_u = []
    rows_v = []
    for X in itertools.combinations(range(m), w):
        for lab in iter_labelings(w, constraint):
            lab2 = tuple(x % 2 for x in lab)
            lab3 = tuple(x % 3 for x in lab)
            u = np.zeros(n, dtype=np.int16)
            v = np.zeros(n, dtype=np.int16)
            u[idx2[((), ())]] = 1
            v[idx2[((), ())]] = (3 * (c2[0] % 2)) % 6
            u[n2 + idx3[((), ())]] = 1
            v[n2 + idx3[((), ())]] = (4 * (c3[0] % 3)) % 6
            for k in range(1, A + 1):
                ck = c2[k] % 2
                for chosen in itertools.combinations(range(w), k):
                    S = tuple(X[i] for i in chosen)
                    alpha = tuple(lab2[i] for i in chosen)
                    j = idx2[(S, alpha)]
                    u[j] = 1
                    v[j] = (3 * ck) % 6
            for k in range(1, B + 1):
                ck = c3[k] % 3
                for chosen in itertools.combinations(range(w), k):
                    S = tuple(X[i] for i in chosen)
                    alpha = tuple(lab3[i] for i in chosen)
                    j = n2 + idx3[(S, alpha)]
                    u[j] = 1
                    v[j] = (4 * ck) % 6
            indices.append((X, lab))
            rows_u.append(u)
            rows_v.append(v)
    U = np.vstack(rows_u)
    V = np.vstack(rows_v)
    return indices, U, V


def build_raw_family(m: int, w: int, A: int, B: int, constraint: str, poly: dict):
    c2 = _pad(poly["c2"], A)
    c3 = _pad(poly["c3"], B)
    idx2 = _coords(m, A, 6)
    idx3 = _coords(m, B, 6)
    n2, n3 = len(idx2), len(idx3)
    n = n2 + n3
    indices: list[Index] = []
    rows_u = []
    rows_v = []
    for X in itertools.combinations(range(m), w):
        for lab in iter_labelings(w, constraint):
            u = np.zeros(n, dtype=np.int16)
            v = np.zeros(n, dtype=np.int16)
            u[idx2[((), ())]] = 1
            v[idx2[((), ())]] = (3 * (c2[0] % 2)) % 6
            u[n2 + idx3[((), ())]] = 1
            v[n2 + idx3[((), ())]] = (4 * (c3[0] % 3)) % 6
            for k in range(1, A + 1):
                ck = c2[k] % 2
                for chosen in itertools.combinations(range(w), k):
                    S = tuple(X[i] for i in chosen)
                    alpha = tuple(lab[i] for i in chosen)
                    j = idx2[(S, alpha)]
                    u[j] = 1
                    v[j] = (3 * ck) % 6
            for k in range(1, B + 1):
                ck = c3[k] % 3
                for chosen in itertools.combinations(range(w), k):
                    S = tuple(X[i] for i in chosen)
                    alpha = tuple(lab[i] for i in chosen)
                    j = n2 + idx3[(S, alpha)]
                    u[j] = 1
                    v[j] = (4 * ck) % 6
            indices.append((X, lab))
            rows_u.append(u)
            rows_v.append(v)
    U = np.vstack(rows_u)
    V = np.vstack(rows_v)
    return indices, U, V


def agreement_factored(Xi, li, Xj, lj) -> tuple[int, int, int]:
    mi = dict(zip(Xi, li))
    mj = dict(zip(Xj, lj))
    inter = set(Xi) & set(Xj)
    t2 = t3 = 0
    for x in inter:
        if mi[x] % 2 == mj[x] % 2:
            t2 += 1
        if mi[x] % 3 == mj[x] % 3:
            t3 += 1
    return len(inter), t2, t3


def agreement_raw(Xi, li, Xj, lj) -> int:
    mi = dict(zip(Xi, li))
    mj = dict(zip(Xj, lj))
    return sum(1 for x in set(Xi) & set(Xj) if mi[x] == mj[x])


def check_explicit_family(indices, U, V, poly: dict, model: str, full_linearization: bool) -> dict:
    """Check every ordered pair by a blocked Gram product.

    The Gram scan sees every mixed pair and every same-support pair. When
    full_linearization is set, the same pairs are also compared with the
    predicted CRT value.
    """
    M = len(indices)
    if M == 0:
        return {"ok": False, "reason": "empty"}
    if len({row.tobytes() for row in U}) != M or len({row.tobytes() for row in V}) != M:
        return {"ok": False, "reason": "duplicate left or right vector"}
    realized = set()
    block = 512
    for i0 in range(0, M, block):
        i1 = min(M, i0 + block)
        gram = (U[i0:i1].astype(np.int32) @ V.T.astype(np.int32)) % 6
        diag = gram[np.arange(i1 - i0), np.arange(i0, i1)]
        if np.any(diag != 0):
            bad_i = i0 + int(np.flatnonzero(diag != 0)[0])
            return {"ok": False, "reason": "diagonal", "i": bad_i}
        off = gram.copy()
        off[np.arange(i1 - i0), np.arange(i0, i1)] = 1
        if np.any(off == 0):
            loc = np.argwhere(off == 0)[0]
            i = i0 + int(loc[0])
            j = int(loc[1])
            return {
                "ok": False,
                "reason": "off-diagonal zero",
                "i": i,
                "j": j,
                "same_support": indices[i][0] == indices[j][0],
            }
        realized.update(int(x) for x in np.unique(off))
        if full_linearization:
            for bi, i in enumerate(range(i0, i1)):
                for j in range(M):
                    if model == "factored":
                        _s, t2, t3 = agreement_factored(
                            indices[i][0], indices[i][1], indices[j][0], indices[j][1]
                        )
                        pred = crt_value(poly["f2_vals"][t2], poly["f3_vals"][t3])
                    else:
                        t6 = agreement_raw(indices[i][0], indices[i][1], indices[j][0], indices[j][1])
                        pred = crt_value(poly["f2_vals"][t6], poly["f3_vals"][t6])
                    if int(gram[bi, j]) != pred:
                        return {
                            "ok": False,
                            "reason": "linearization mismatch",
                            "i": i,
                            "j": j,
                            "ip": int(gram[bi, j]),
                            "pred": pred,
                        }
    realized.discard(1)  # placeholder written on the diagonal of `off`
    # The diagonal placeholder can hide a genuine off-diagonal residue 1 only
    # if no off-diagonal entry equals 1. Recompute the residue set from the
    # Gram diagonal exclusion directly.
    realized = set()
    same_support_pairs = 0
    # Count same-support pairs from the index list; the Gram scan already
    # checked them.
    from collections import Counter
    support_counts = Counter(idx[0] for idx in indices)
    for c in support_counts.values():
        same_support_pairs += c * (c - 1)
    mixed_pairs = M * (M - 1) - same_support_pairs
    for i0 in range(0, M, block):
        i1 = min(M, i0 + block)
        gram = (U[i0:i1].astype(np.int32) @ V.T.astype(np.int32)) % 6
        gram[np.arange(i1 - i0), np.arange(i0, i1)] = -1
        realized.update(int(x) for x in np.unique(gram) if int(x) >= 0)
    return {
        "ok": True,
        "M": M,
        "n": int(U.shape[1]),
        "same_support_pairs": same_support_pairs,
        "mixed_pairs": mixed_pairs,
        "pairs_checked": M * M,
        "residues": sorted(realized),
        "canonical_S": realized <= {1, 3, 4},
        "general_nonzero": realized <= {1, 2, 3, 4, 5},
    }


def gf_rank(mat: np.ndarray, p: int) -> int:
    a = np.array(mat, dtype=np.int64) % p
    if a.size == 0:
        return 0
    rows, cols = a.shape
    rank = 0
    row = 0
    for col in range(cols):
        pivot = None
        for r in range(row, rows):
            if a[r, col] % p:
                pivot = r
                break
        if pivot is None:
            continue
        if pivot != row:
            a[[row, pivot]] = a[[pivot, row]]
        inv = pow(int(a[row, col]), -1, p)
        a[row] = (a[row] * inv) % p
        colvec = a[:, col].copy()
        for r in range(rows):
            if r != row and colvec[r]:
                a[r] = (a[r] - colvec[r] * a[row]) % p
        rank += 1
        row += 1
        if row == rows:
            break
    return rank


def rank_report(U: np.ndarray, V: np.ndarray) -> dict:
    stacked = np.vstack([U, V])
    used = np.any(stacked != 0, axis=0)
    stacked_used = stacked[:, used]
    r2 = gf_rank(stacked_used, 2)
    r3 = gf_rank(stacked_used, 3)
    return {
        "n": int(U.shape[1]),
        "n_used": int(used.sum()),
        "rank_f2_stacked": r2,
        "rank_f3_stacked": r3,
        "rank_lower_bound_n": max(r2, r3),
    }


def negative_control(U: np.ndarray, V: np.ndarray) -> dict:
    """Perturb one left entry in a column that pairs nontrivially with V[0]."""
    Ut = np.array(U, copy=True)
    col = None
    for j in range(V.shape[1]):
        if int(V[0, j]) % 6 != 0:
            col = j
            break
    if col is None:
        return {"rejected": False, "reason": "no nonzero partner coordinate"}
    Ut[0, col] = (int(Ut[0, col]) + 1) % 6
    gram = (Ut.astype(np.int32) @ V.T.astype(np.int32)) % 6
    diag_bad = bool(np.any(np.diag(gram) != 0))
    off = gram.copy()
    np.fill_diagonal(off, 1)
    off_bad = bool(np.any(off == 0))
    return {
        "rejected": diag_bad or off_bad,
        "diag_bad": diag_bad,
        "off_bad": off_bad,
        "column": col,
    }


def slice_covers(w: int, D: int) -> bool:
    if w <= 0 or D < 0:
        return False
    a = 0
    while (1 << (a + 1)) - 1 <= D:
        a += 1
    b = 0
    p = 1
    while p * 3 - 1 <= D:
        b += 1
        p *= 3
    if a == 0 and b == 0:
        return False
    mod2 = (1 << a) if a else 1
    mod3 = (3 ** b) if b else 1
    return mod2 * mod3 > w


def best_slice_baseline(n: int, h_max: int = 260, d_max: int = 28) -> dict:
    best = {"M": 0, "h": 0, "w": 0, "D": 0, "n_slice": 0}
    for h in range(1, min(h_max, n) + 1):
        dim = 1
        for D in range(0, min(d_max, h) + 1):
            if D > 0:
                dim += comb(h, D)
            if dim > n:
                break
            for w in range(1, h + 1):
                if slice_covers(w, D):
                    M = comb(h, w)
                    if M > best["M"]:
                        best = {"M": int(M), "h": h, "w": w, "D": D, "n_slice": dim}
    return best


def log_binom(n: int, k: int) -> float:
    if k < 0 or k > n:
        return float("-inf")
    return math.lgamma(n + 1) - math.lgamma(k + 1) - math.lgamma(n - k + 1)


def log_sum_labeled(m: int, D: int, q: int) -> float:
    logs = [log_binom(m, j) + j * math.log(q) for j in range(0, D + 1)]
    mlog = max(logs)
    return mlog + math.log(sum(math.exp(x - mlog) for x in logs))


def log_add(log_x: float, log_y: float) -> float:
    mlog = max(log_x, log_y)
    return mlog + math.log(math.exp(log_x - mlog) + math.exp(log_y - mlog))


def repo_c_from_logs(log_M: float, log_n: float) -> float:
    if log_n <= 1.0:
        return float("nan")
    return log_M * math.log(log_n) / (log_n ** 2)


def repo_c(log_M: float, n: float) -> float:
    if n <= math.e:
        return float("nan")
    return repo_c_from_logs(log_M, math.log(n))


def literal_ratio_from_logs(log_M: float, log_n: float) -> float:
    # log(M) / sqrt(n log n) underflows to 0 once n is large.
    log_ratio = math.log(log_M) - 0.5 * (log_n + math.log(log_n))
    if log_ratio < -700:
        return 0.0
    return math.exp(log_ratio)


def literal_ratio(log_M: float, n: float) -> float:
    return literal_ratio_from_logs(log_M, math.log(n))


def asymptotic_tables(pairs: list[tuple[int, int]] | None = None) -> dict:
    """Balanced covering parameters: degree max(2^a-1, 3^b-1), weight 2^a 3^b - 1."""
    if pairs is None:
        pairs = [(2, 2), (3, 2), (4, 3), (5, 3), (6, 4), (8, 5)]
    raw_rows = []
    fact_rows = []
    lock_rows = []
    for a, b in pairs:
        A = (1 << a) - 1
        B = (3 ** b) - 1
        D = max(A, B)
        mod = (1 << a) * (3 ** b)
        w = mod - 1
        h = D ** 3
        if w >= h:
            continue
        log_n_unlab = log_sum_labeled(h, D, 1)
        log_M_unlab = log_binom(h, w)
        log_M_lab = log_M_unlab + w * math.log(6)
        log_n_raw = log_add(log_sum_labeled(h, A, 6), log_sum_labeled(h, B, 6))
        log_n_fact = log_add(log_sum_labeled(h, w, 2), log_sum_labeled(h, w, 3))
        log_n_lock = log_add(log_sum_labeled(h, A, 2), log_sum_labeled(h, B, 3))
        log_M_lock = log_M_unlab + w * math.log(2)
        raw_rows.append({
            "a": a,
            "b": b,
            "D": D,
            "A": A,
            "B": B,
            "h": h,
            "w": w,
            "log_n_unlabeled": log_n_unlab,
            "log_n_raw": log_n_raw,
            "log_M_unlabeled": log_M_unlab,
            "log_M_labeled": log_M_lab,
            "c_unlabeled": repo_c_from_logs(log_M_unlab, log_n_unlab),
            "c_raw": repo_c_from_logs(log_M_lab, log_n_raw),
            "c_raw_optimistic_unlabeled_dim": repo_c_from_logs(log_M_lab, log_n_unlab),
            "literal_raw": literal_ratio_from_logs(log_M_lab, log_n_raw),
            "entropy_over_slice_logM": (w * math.log(6)) / log_M_unlab,
        })
        fact_rows.append({
            "a": a,
            "b": b,
            "h": h,
            "w": w,
            "log_n_factored_strict": log_n_fact,
            "log_M_labeled": log_M_lab,
            "c_factored_strict": repo_c_from_logs(log_M_lab, log_n_fact),
            "log_M_over_log_n": log_M_lab / log_n_fact,
            "literal_factored": literal_ratio_from_logs(log_M_lab, log_n_fact),
        })
        lock_rows.append({
            "a": a,
            "b": b,
            "h": h,
            "w": w,
            "log_n_locked": log_n_lock,
            "log_M_locked": log_M_lock,
            "c_locked": repo_c_from_logs(log_M_lock, log_n_lock),
            "c_unlabeled": repo_c_from_logs(log_M_unlab, log_n_unlab),
        })
    return {"raw": raw_rows, "factored_strict": fact_rows, "locked01": lock_rows}
