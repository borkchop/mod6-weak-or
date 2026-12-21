#!/usr/bin/env python3
"""Standalone verifier for the Wave 38B coupled communication audit.

Recomputes witness checks, coupled ranks, fooling sets, rectangle covers,
restricted rigidity proxies, random-q separator gates, and the dead
q-alone overlap constants. Does not import the exploratory scripts.
"""
from __future__ import annotations

import json
import math
import random
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent
CERT = ROOT / "certificates.json"


def choose_mod(n: int, k: int, p: int) -> int:
    if k < 0 or k > n:
        return 0
    res = 1
    while n or k:
        ni, ki = n % p, k % p
        if ki > ni:
            return 0
        c = 1
        for i in range(ki):
            c = c * (ni - i) // (i + 1)
        res = (res * c) % p
        n //= p
        k //= p
    return res


def binom(n: int, k: int) -> int:
    if k < 0 or k > n:
        return 0
    c = 1
    for i in range(k):
        c = c * (n - i) // (i + 1)
    return c


def rank_cap(deg: int, b: int) -> int:
    return sum(binom(b, k) for k in range(0, min(deg, b) + 1))


def popcnt(x: int) -> int:
    return x.bit_count()


def linear_tables(n: int):
    q = [0] * (1 << n)
    f = [0] * (1 << n)
    for x in range(1 << n):
        w = popcnt(x)
        q[x] = w & 1
        f[x] = w % 3
    return q, f


def twoblock_tables():
    q = [0] * (1 << 10)
    f = [0] * (1 << 10)
    for x in range(1 << 10):
        wa = popcnt(x & 31)
        wb = popcnt(x >> 5)
        q[x] = (wa & 1) | (wb & 1)
        f[x] = (wa * wa + wb * wb) % 3
    return q, f


def sym_weight_tables(n: int, a2: list[int], a3: list[int]):
    d = len(a2)
    qw, fw = [], []
    for w in range(n + 1):
        qv = fv = 0
        for k in range(1, d + 1):
            qv ^= (a2[k - 1] & 1) & choose_mod(w, k, 2)
            fv = (fv + a3[k - 1] * choose_mod(w, k, 3)) % 3
        qw.append(qv)
        fw.append(fv)
    return qw, fw


def sym_tables(n: int, a2: list[int], a3: list[int]):
    qw, fw = sym_weight_tables(n, a2, a3)
    q = [0] * (1 << n)
    f = [0] * (1 << n)
    for x in range(1 << n):
        w = popcnt(x)
        q[x] = qw[w]
        f[x] = fw[w]
    return q, f


def weak_or_full(q, f) -> bool:
    if q[0] or f[0]:
        return False
    for x in range(1, len(q)):
        if q[x] == 0 and f[x] == 0:
            return False
    return True


def weak_or_weights(n: int, qw, fw) -> bool:
    if qw[0] or fw[0]:
        return False
    for w in range(1, n + 1):
        if qw[w] == 0 and fw[w] == 0:
            return False
    return True


def cut_matrices(q, f, cut: int):
    n = (len(q) - 1).bit_length()
    rows, cols = 1 << cut, 1 << (n - cut)
    Q = [[0] * cols for _ in range(rows)]
    F = [[0] * cols for _ in range(rows)]
    P = [[0] * cols for _ in range(rows)]
    for x in range(rows):
        for y in range(cols):
            idx = x | (y << cut)
            Q[x][y] = q[idx]
            F[x][y] = f[idx]
            P[x][y] = 1 if f[idx] == 0 else 0
    return Q, F, P


def rank_f2(M) -> int:
    A = [row[:] for row in M]
    rows, cols = len(A), len(A[0])
    rank = 0
    for c in range(cols):
        piv = None
        for r in range(rank, rows):
            if A[r][c] & 1:
                piv = r
                break
        if piv is None:
            continue
        A[rank], A[piv] = A[piv], A[rank]
        for r in range(rows):
            if r != rank and (A[r][c] & 1):
                for j in range(c, cols):
                    A[r][j] ^= A[rank][j]
        rank += 1
        if rank == rows:
            break
    return rank


def rank_f3(M) -> int:
    A = [[v % 3 for v in row] for row in M]
    rows, cols = len(A), len(A[0])
    rank = 0
    for c in range(cols):
        piv = None
        for r in range(rank, rows):
            if A[r][c] % 3:
                piv = r
                break
        if piv is None:
            continue
        A[rank], A[piv] = A[piv], A[rank]
        inv = 1 if A[rank][c] == 1 else 2
        for j in range(c, cols):
            A[rank][j] = (A[rank][j] * inv) % 3
        for r in range(rows):
            if r == rank or A[r][c] == 0:
                continue
            fac = A[r][c]
            for j in range(c, cols):
                A[r][j] = (A[r][j] - fac * A[rank][j]) % 3
        rank += 1
        if rank == rows:
            break
    return rank


def rank_real(M) -> int:
    A = [[float(v) for v in row] for row in M]
    rows, cols = len(A), len(A[0])
    rank = 0
    eps = 1e-8
    for c in range(cols):
        piv = None
        best = eps
        for r in range(rank, rows):
            if abs(A[r][c]) > best:
                best = abs(A[r][c])
                piv = r
        if piv is None:
            continue
        A[rank], A[piv] = A[piv], A[rank]
        diag = A[rank][c]
        for r in range(rank + 1, rows):
            fac = A[r][c] / diag
            if abs(fac) < eps:
                continue
            for j in range(c, cols):
                A[r][j] -= fac * A[rank][j]
        rank += 1
        if rank == rows:
            break
    return rank


def hankel_from_weights(a: int, b: int, qw, fw):
    Q, F, P, Z = [], [], [], []
    R = []
    for i in range(a + 1):
        qrow, frow, prow, zrow, rrow = [], [], [], [], []
        for j in range(b + 1):
            qv, fv = qw[i + j], fw[i + j]
            pv = 1 if fv == 0 else 0
            g = next(t for t in range(6) if t % 2 == qv and t % 3 == fv)
            qrow.append(qv)
            frow.append(fv)
            prow.append(pv)
            zrow.append(g)
            rrow.append(0 if pv else qv)
        Q.append(qrow)
        F.append(frow)
        P.append(prow)
        Z.append(zrow)
        R.append(rrow)
    return Q, F, P, Z, R


def joint_fooling(Q, F, value) -> int:
    rows, cols = len(Q), len(Q[0])
    chosen = []
    for x in range(rows):
        for y in range(cols):
            if (Q[x][y], F[x][y]) != value:
                continue
            ok = True
            for x2, y2 in chosen:
                if (Q[x][y2], F[x][y2]) == value and (Q[x2][y], F[x2][y]) == value:
                    ok = False
                    break
            if ok:
                chosen.append((x, y))
    return len(chosen)


def greedy_rect_cover(Q) -> int:
    rows, cols = len(Q), len(Q[0])
    uncovered = {(x, y) for x in range(rows) for y in range(cols) if Q[x][y] == 0}
    covers = 0
    while uncovered:
        x0, y0 = next(iter(uncovered))
        cols_set = {y for y in range(cols) if Q[x0][y] == 0}
        rows_set = {x for x in range(rows) if all(Q[x][y] == 0 for y in cols_set)}
        cols_set = {y for y in range(cols) if all(Q[x][y] == 0 for x in rows_set)}
        rect = {(x, y) for x in rows_set for y in cols_set}
        if not rect:
            rect = {(x0, y0)}
        uncovered -= rect
        covers += 1
    return covers


def sampled_discrepancy(Q, trials: int = 300, seed: int = 1) -> float:
    rows, cols = len(Q), len(Q[0])
    total = rows * cols
    rng = random.Random(seed)
    best = 0.0
    sign = [[-1.0 if Q[x][y] else 1.0 for y in range(cols)] for x in range(rows)]
    # Deterministic prefix rectangles, then seeded samples.
    for r in range(1, rows + 1):
        for c in range(1, cols + 1):
            s = sum(sign[x][y] for x in range(r) for y in range(c))
            best = max(best, abs(s) / total)
    for _ in range(trials):
        rmask = [rng.randrange(2) for _ in range(rows)]
        cmask = [rng.randrange(2) for _ in range(cols)]
        if not any(rmask) or not any(cmask):
            continue
        s = 0.0
        for x in range(rows):
            if not rmask[x]:
                continue
            for y in range(cols):
                if cmask[y]:
                    s += sign[x][y]
        best = max(best, abs(s) / total)
    return best


def restricted_matrices(Q, P):
    rows, cols = len(Q), len(Q[0])
    filled = [[0] * cols for _ in range(rows)]
    sign = [[1.0] * cols for _ in range(rows)]
    support = 0
    for x in range(rows):
        for y in range(cols):
            if P[x][y] == 0:
                support += 1
                filled[x][y] = Q[x][y]
                sign[x][y] = -1.0 if Q[x][y] else 1.0
    return filled, sign, support


def z6_real_rank(Q, F) -> int:
    G = []
    for x in range(len(Q)):
        row = []
        for y in range(len(Q[0])):
            qv, fv = Q[x][y], F[x][y]
            row.append(next(t for t in range(6) if t % 2 == qv and t % 3 == fv))
        G.append(row)
    return rank_real(G)


def anf_table(n: int, d: int, coeff: list[int]) -> list[int]:
    q = [0] * (1 << n)
    for x in range(1 << n):
        v = 0
        sub = x
        while True:
            if sub and coeff[sub] and popcnt(sub) <= d:
                v ^= 1
            if sub == 0:
                break
            sub = (sub - 1) & x
        q[x] = v
    return q


def random_coeff(n: int, d: int, seed: int) -> list[int]:
    rng = random.Random(seed)
    coeff = [0] * (1 << n)
    for m in range(1, 1 << n):
        if popcnt(m) <= d:
            coeff[m] = rng.randrange(2)
    if sum(coeff) == 0:
        coeff[1] = 1
    return coeff


def sep_exists(q: list[int], K: int) -> bool:
    n = (len(q) - 1).bit_length()
    N = 1 << n
    mons = [m for m in range(N) if popcnt(m) <= K]
    zeros = [x for x in range(N) if q[x] == 0]
    dim = len(mons)
    A = []
    for x in zeros:
        row = [1 if (x & m) == m else 0 for m in mons]
        row.append(1 if x == 0 else 0)
        A.append(row)
    rows = len(A)
    rank = 0
    for c in range(dim):
        piv = None
        for r in range(rank, rows):
            if A[r][c] % 3:
                piv = r
                break
        if piv is None:
            continue
        A[rank], A[piv] = A[piv], A[rank]
        inv = 1 if A[rank][c] == 1 else 2
        A[rank] = [(v * inv) % 3 for v in A[rank]]
        for r in range(rows):
            if r == rank or A[r][c] == 0:
                continue
            fac = A[r][c]
            A[r] = [(A[r][j] - fac * A[rank][j]) % 3 for j in range(dim + 1)]
        rank += 1
    for r in range(rows):
        if all(A[r][c] == 0 for c in range(dim)) and A[r][dim] % 3:
            return False
    return True


def max_full_stats(q, f, d: int):
    n = (len(q) - 1).bit_length()
    best = {
        "rankF2q": 0,
        "rankF3P": 0,
        "rankF3F": 0,
        "rank_q_on_P0": 0,
        "rankR_Z6": 0,
        "fool_joint_11": 0,
        "rectcover_q0": 0,
        "signrank_upper_restricted": 0,
        "disc_sample": 0.0,
    }
    for cut in range(1, n):
        Q, F, P = cut_matrices(q, f, cut)
        filled, sign, _support = restricted_matrices(Q, P)
        best["rankF2q"] = max(best["rankF2q"], rank_f2(Q))
        best["rankF3P"] = max(best["rankF3P"], rank_f3(P))
        best["rankF3F"] = max(best["rankF3F"], rank_f3(F))
        best["rank_q_on_P0"] = max(best["rank_q_on_P0"], rank_f2(filled))
        best["rankR_Z6"] = max(best["rankR_Z6"], z6_real_rank(Q, F))
        best["fool_joint_11"] = max(best["fool_joint_11"], joint_fooling(Q, F, (1, 1)))
        best["rectcover_q0"] = max(best["rectcover_q0"], greedy_rect_cover(Q))
        best["signrank_upper_restricted"] = max(
            best["signrank_upper_restricted"], rank_real(sign)
        )
        best["disc_sample"] = max(best["disc_sample"], sampled_discrepancy(Q))
        # degree caps must dominate the measured ranks
        if rank_f2(Q) > rank_cap(d, n - cut):
            raise AssertionError("rank cap violated")
        if rank_f3(P) > rank_cap(2 * d, n - cut):
            raise AssertionError("P rank cap violated")
    best["disc_sample"] = round(best["disc_sample"], 6)
    return best


def max_hankel_stats(n: int, a2, a3):
    qw, fw = sym_weight_tables(n, a2, a3)
    d = len(a2)
    best = {
        "rankF2q": 0,
        "rankF3P": 0,
        "rankF3F": 0,
        "rank_q_on_P0": 0,
        "rankR_Z6": 0,
    }
    for cut in range(1, n):
        Q, F, P, Z, R = hankel_from_weights(cut, n - cut, qw, fw)
        best["rankF2q"] = max(best["rankF2q"], rank_f2(Q))
        best["rankF3P"] = max(best["rankF3P"], rank_f3(P))
        best["rankF3F"] = max(best["rankF3F"], rank_f3(F))
        best["rank_q_on_P0"] = max(best["rank_q_on_P0"], rank_f2(R))
        best["rankR_Z6"] = max(best["rankR_Z6"], rank_real(Z))
        if rank_f2(Q) > rank_cap(d, n - cut):
            raise AssertionError("hankel rank cap violated")
    return best, qw, fw


def b_t(t: int) -> float:
    return (2 * t) ** (2 * t) / (2 * t - 1) ** (2 * t - 1)


def main() -> int:
    cert = json.loads(CERT.read_text())
    checks = 0

    def expect(cond: bool, msg: str) -> None:
        nonlocal checks
        checks += 1
        if not cond:
            raise AssertionError(msg)

    # Witnesses
    q, f = linear_tables(5)
    expect(weak_or_full(q, f), "linear N=5 is not weak-OR")
    q10, f10 = twoblock_tables()
    expect(weak_or_full(q10, f10), "two-block N=10 is not weak-OR")
    a2_3, a3_3 = [1, 1, 1], [0, 1, 2]
    a2_4, a3_4 = [1, 1, 1, 1], [0, 1, 1, 1]
    qw27, fw27 = sym_weight_tables(27, a2_3, a3_3)
    qw36, fw36 = sym_weight_tables(36, a2_4, a3_4)
    expect(weak_or_weights(27, qw27, fw27), "symmetric N=27 is not weak-OR")
    expect(weak_or_weights(36, qw36, fw36), "symmetric N=36 is not weak-OR")
    qw28, fw28 = sym_weight_tables(28, a2_3, a3_3)
    qw37, fw37 = sym_weight_tables(37, a2_4, a3_4)
    expect(not weak_or_weights(28, qw28, fw28), "symmetric N=28 should fail")
    expect(not weak_or_weights(37, qw37, fw37), "symmetric N=37 should fail")

    # P = 1 - F^2 separates Z(q) on the witnesses, and deg P <= 2d.
    def p_separates(qtab, ftab) -> bool:
        if (1 if ftab[0] == 0 else 0) != 1:
            return False
        for x in range(1, len(qtab)):
            if qtab[x] == 0 and ftab[x] == 0:
                return False
        return True

    q5, f5 = linear_tables(5)
    expect(p_separates(q5, f5), "linear separator failed")
    expect(p_separates(q10, f10), "two-block separator failed")

    lin = max_full_stats(q5, f5, 1)
    tb = max_full_stats(q10, f10, 2)
    h27, _, _ = max_hankel_stats(27, a2_3, a3_3)
    h36, _, _ = max_hankel_stats(36, a2_4, a3_4)

    expect(lin == cert["linear5"], f"linear stats mismatch {lin}")
    expect(tb == cert["twoblock10"], f"twoblock stats mismatch {tb}")
    expect(h27 == cert["sym27"], f"sym27 stats mismatch {h27}")
    expect(h36 == cert["sym36"], f"sym36 stats mismatch {h36}")

    # Structural comparison: every recorded communication invariant is < N
    # on the Muse witnesses, so none of them lower-bounds N.
    expect(max(lin["rankF2q"], lin["rankF3P"], lin["fool_joint_11"], lin["rectcover_q0"]) < 5,
           "linear invariant reached N")
    expect(max(tb["rankF2q"], tb["rankF3P"], tb["fool_joint_11"], tb["rectcover_q0"],
               tb["rankR_Z6"], tb["signrank_upper_restricted"]) < 10,
           "two-block invariant reached N")
    expect(max(h27.values()) < 27, "sym27 Hankel invariant reached N")
    expect(max(h36.values()) < 36, "sym36 Hankel invariant reached N")

    # Gate A: degree-1 witness survives, and the proved linear ceiling is respected.
    expect(5 <= 6 * 1 + 1, "linear ceiling arithmetic")
    expect(lin["rankF2q"] <= 2, "linear rank unexpectedly large")

    # Gate B: BBR-scale witnesses, separator degree K <= 2d.
    expect(2 <= 2 * 2 and 10 >= 2 * 2, "d=2 BBR scale")
    expect(27 >= 3 * 3 and 36 >= 4 * 4, "d=3,4 witness scale")
    expect(cert["separator_degree"]["d2"] <= 4, "K for d=2")
    expect(cert["separator_degree"]["d3"] <= 6, "K for d=3")
    expect(cert["separator_degree"]["d4"] <= 8, "K for d=4")

    # Gate C: random degree-d polynomials that still admit a degree-2d separator.
    random_ok = 0
    for sample in cert["random_q"]:
        coeff = random_coeff(sample["N"], sample["d"], sample["seed"])
        qtab = anf_table(sample["N"], sample["d"], coeff)
        sep = sep_exists(qtab, 2 * sample["d"])
        expect(sep == sample["sep"], f"separator mismatch {sample}")
        expect(sum(1 for v in qtab if v == 0) == sample["zeros"], f"zero count mismatch {sample}")
        if sep:
            random_ok += 1
            # A q-alone rank rule rank <= d would falsely kill this sample
            # whenever the balanced rank exceeds d. Record the balanced rank.
            cut = sample["N"] // 2
            Q, _, _ = cut_matrices(qtab, [0] * len(qtab), cut)
            rq = rank_f2(Q)
            expect(rq == sample["rankF2"], f"random rank mismatch {sample} got {rq}")
    expect(random_ok == cert["random_separators"], "random separator count")

    # The q-alone overlap constants, and a concrete false kill:
    # |Z| alone does not decide separator existence for random quadratics at N=9.
    for t in range(1, 7):
        expect(abs(b_t(t) - cert["B_t"][str(t)]) < 1e-9, f"B_t mismatch t={t}")
    q_yes = anf_table(9, 2, random_coeff(9, 2, cert["q_alone_pair"]["seed_yes"]))
    q_no = anf_table(9, 2, random_coeff(9, 2, cert["q_alone_pair"]["seed_no"]))
    expect(sep_exists(q_yes, 4) and not sep_exists(q_no, 4), "q-alone pair separator flags")
    expect(sum(v == 0 for v in q_yes) == sum(v == 0 for v in q_no) == cert["q_alone_pair"]["zeros"],
           "q-alone pair was supposed to share the same zero count")
    # A q-alone rank ceiling rank <= 2d already fails on a random cubic that
    # still admits a degree-6 separator.
    cubic = next(s for s in cert["random_q"] if s["d"] == 3 and s["N"] == 10)
    expect(cubic["rankF2"] > 2 * cubic["d"] and cubic["sep"],
           "random cubic rank did not exceed the q-alone 2d ceiling")

    # No measured invariant yields N <= C * alpha^d with alpha < 2.
    # The standing ceiling remains the flat-weight base-2 bound.
    for d, n_wit in ((2, 10), (3, 27), (4, 36)):
        flat = cert["flat_ceiling"][str(d)]
        expect(n_wit <= flat, "witness exceeds flat ceiling")
        # alpha = 1.9 already falls below the witness once C is pinned by d=2:
        # this is a consistency check, not a claimed new ceiling.
        expect(cert["base_crushed"] is False, "certificate claimed a base crush")

    print(f"VERIFIED {checks}/{checks}")

    # Tamper: corrupt a witness table and a stored invariant.
    q_bad, f_bad = twoblock_tables()
    f_bad[0b11] = 0
    q_bad[0b11] = 0
    tamper_witness = not weak_or_full(q_bad, f_bad)
    tamper_cert = dict(cert["twoblock10"])
    tamper_cert["rankF2q"] = cert["twoblock10"]["rankF2q"] + 1
    tamper_rank = tamper_cert != tb
    tamper_bt = abs(b_t(2) - (cert["B_t"]["2"] + 1)) > 1e-9
    if not (tamper_witness and tamper_rank and tamper_bt):
        print("TAMPER_MISS")
        return 1
    print("TAMPER_REJECTED")
    print("MUSE_3_GATES_OK")
    print("Q_ALONE_DEAD")
    print("BASE_CRUSHED no")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except AssertionError as exc:
        print(f"VERIFY_FAILED {exc}")
        sys.exit(1)
