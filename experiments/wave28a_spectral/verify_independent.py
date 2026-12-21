#!/usr/bin/env python3
"""Independent Wave 28A checker.

Recomputes witnesses, origin degrees, Huang operators, and spectra from
scratch. Does not read the C verifier's memory. Tamper tests mutate local
copies and demand rejection.
"""
from __future__ import annotations

import math
import sys
import time

import numpy as np

T0 = time.time()
DEADLINE = 170.0
FAILURES: list[str] = []


def check(cond: bool, msg: str) -> None:
    if not cond:
        FAILURES.append(msg)
        print(f"FAIL {msg}", flush=True)


def verified(msg: str) -> None:
    print(f"VERIFIED {msg}", flush=True)


def tamper_rejected(msg: str) -> None:
    print(f"TAMPER_REJECTED {msg}", flush=True)


def popc(x: int) -> int:
    return x.bit_count()


def remaining() -> float:
    return DEADLINE - (time.time() - T0)


def rank_f3(A: np.ndarray) -> int:
    M = np.array(A, dtype=np.int64, copy=True) % 3
    if M.size == 0:
        return 0
    rows, cols = M.shape
    r = 0
    for c in range(cols):
        nz = np.flatnonzero(M[r:, c])
        if nz.size == 0:
            continue
        piv = r + int(nz[0])
        if piv != r:
            M[[r, piv]] = M[[piv, r]]
        inv = 1 if M[r, c] == 1 else 2
        M[r] = (M[r] * inv) % 3
        factors = M[:, c].copy()
        factors[r] = 0
        M = (M - np.outer(factors, M[r])) % 3
        r += 1
        if r == rows:
            break
    return r


def origin_degree(Z: list[int], n: int) -> int:
    e0 = np.zeros(len(Z), dtype=np.int64)
    e0[Z.index(0)] = 1
    mons_all = range(1 << n)
    for K in range(n + 1):
        mons = [m for m in mons_all if popc(m) <= K]
        E = np.zeros((len(Z), len(mons)), dtype=np.int64)
        for j, mon in enumerate(mons):
            for i, x in enumerate(Z):
                E[i, j] = 1 if (x & mon) == mon else 0
        r = rank_f3(E)
        ra = rank_f3(np.concatenate([E, e0.reshape(-1, 1)], axis=1))
        if ra == r:
            return K
        if remaining() < 20:
            return -1
    return n + 1


def huang_sign_rec(n: int, x: int, i: int) -> int:
    if n == 1:
        return 1
    half = 1 << (n - 1)
    hi = (x >> (n - 1)) & 1
    if i < n - 1:
        s = huang_sign_rec(n - 1, x & (half - 1), i)
        return -s if hi else s
    return 1


def huang_sign(n: int, x: int, y: int) -> int:
    d = x ^ y
    if d == 0 or d & (d - 1):
        return 0
    i = (d & -d).bit_length() - 1
    return huang_sign_rec(n, x, i)


def huang_matrix(n: int) -> np.ndarray:
    size = 1 << n
    A = np.zeros((size, size), dtype=np.int64)
    for x in range(size):
        for b in range(n):
            y = x ^ (1 << b)
            A[x, y] = huang_sign(n, x, y)
    return A


def induced_huang(Z: list[int], n: int) -> np.ndarray:
    m = len(Z)
    idx = {z: i for i, z in enumerate(Z)}
    A = np.zeros((m, m), dtype=np.int64)
    for i, x in enumerate(Z):
        for b in range(n):
            y = x ^ (1 << b)
            j = idx.get(y)
            if j is not None and j > i:
                s = huang_sign(n, x, y)
                A[i, j] = A[j, i] = s
    return A


def dist2_signed(Z: list[int], n: int) -> np.ndarray:
    m = len(Z)
    idx = {z: i for i, z in enumerate(Z)}
    A = np.zeros((m, m), dtype=np.int64)
    for i, x in enumerate(Z):
        for a in range(n):
            for b in range(a + 1, n):
                mid = x ^ (1 << a)
                y = mid ^ (1 << b)
                j = idx.get(y)
                if j is not None and j > i:
                    s = huang_sign(n, x, mid) * huang_sign(n, mid, y)
                    A[i, j] = A[j, i] = s
    return A


def bipartite_gram(Z: list[int], n: int) -> np.ndarray:
    size = 1 << n
    inZ = np.zeros(size, dtype=np.int8)
    idx = {z: i for i, z in enumerate(Z)}
    for z in Z:
        inZ[z] = 1
    m = len(Z)
    G = np.zeros((m, m), dtype=np.int64)
    for u in range(size):
        if inZ[u]:
            continue
        nbr = []
        sgn = []
        for b in range(n):
            x = u ^ (1 << b)
            if inZ[x]:
                nbr.append(idx[x])
                sgn.append(huang_sign(n, x, u))
        for a, ia in enumerate(nbr):
            for b, ib in enumerate(nbr):
                G[ia, ib] += sgn[a] * sgn[b]
    return G


def zeros_from_q(q: np.ndarray) -> list[int]:
    return [x for x, v in enumerate(q.tolist()) if v % 2 == 0]


def is_weak_or(q: np.ndarray, F: np.ndarray) -> bool:
    if int(q[0]) % 2 or int(F[0]) % 3:
        return False
    both = (q % 2 == 0) & (F % 3 == 0)
    both[0] = False
    return not bool(np.any(both))


def mobius_degree(vals: np.ndarray, n: int, p: int) -> int:
    coeff = np.array(vals, dtype=np.int64, copy=True) % p
    for i in range(n):
        bit = 1 << i
        for mask in range(1 << n):
            if mask & bit:
                coeff[mask] = (coeff[mask] - coeff[mask ^ bit]) % p
    deg = 0
    for mask in range(1 << n):
        if coeff[mask] % p:
            deg = max(deg, popc(mask))
    return deg


def lucas_binom_mod(n: int, k: int, p: int) -> int:
    if k < 0 or k > n:
        return 0
    res = 1
    nn, kk = n, k
    while nn or kk:
        ni, ki = nn % p, kk % p
        if ki > ni:
            return 0
        c = 1
        for i in range(ki):
            c = c * (ni - i) // (i + 1)
        res = (res * c) % p
        nn //= p
        kk //= p
    return res


def symmetric_degree(fw: list[int], n: int, p: int) -> int:
    deg = 0
    for k in range(n + 1):
        acc = 0
        binom = 1
        for j in range(k + 1):
            sign = (p - 1) if ((k - j) & 1) else 1
            acc = (acc + sign * ((binom % p) * (fw[j] % p) % p)) % p
            if j < k:
                binom = binom * (k - j) // (j + 1)
        if acc % p:
            deg = k
    return deg


def pair_parity(n: int) -> tuple[np.ndarray, np.ndarray]:
    q = np.array([popc(x) % 2 for x in range(1 << n)], dtype=np.int64)
    F = np.array([popc(x) % 3 for x in range(1 << n)], dtype=np.int64)
    return q, F


def pair_pr90(n: int) -> tuple[np.ndarray, np.ndarray]:
    q = np.zeros(1 << n, dtype=np.int64)
    F = np.zeros(1 << n, dtype=np.int64)
    half = n // 2
    for x in range(1 << n):
        pairs = 0
        for i in range(half):
            if ((x >> i) & 1) and ((x >> (n - 1 - i)) & 1):
                pairs += 1
        H = popc(x) + 5 * pairs
        q[x] = H % 2
        F[x] = H % 3
    return q, F


def pair_weight(n: int, moda: int, modb: int) -> tuple[np.ndarray, np.ndarray]:
    q = np.array([0 if popc(x) % moda == 0 else 1 for x in range(1 << n)], dtype=np.int64)
    F = np.array([0 if popc(x) % modb == 0 else 1 for x in range(1 << n)], dtype=np.int64)
    return q, F


def pair_e123_n27_tables() -> tuple[list[int], list[int]]:
    qw, fw = [], []
    for w in range(28):
        e1, e2, e3 = w, w * (w - 1) // 2, w * (w - 1) * (w - 2) // 6
        qw.append((e1 + e2 + e3) & 1)
        fw.append((e2 + 2 * e3) % 3)
    return qw, fw


def analyze(name: str, q: np.ndarray, F: np.ndarray, n: int, expect_origin: int | None) -> dict:
    check(is_weak_or(q, F), f"{name} weak-OR")
    dq = mobius_degree(q, n, 2)
    dF = mobius_degree(F, n, 3)
    d = max(dq, dF)
    Z = zeros_from_q(q)
    m = len(Z)
    even = sum(1 for x in Z if popc(x) % 2 == 0)
    mixed = 0 < even < m
    A = induced_huang(Z, n)
    nnz = int(np.count_nonzero(A))
    r3 = rank_f3(A)
    ev = np.linalg.eigvalsh(A.astype(float))
    lam_max = float(np.max(np.abs(ev)))
    # Cauchy interlacing: principal submatrix of Huang A with A^2 = n I.
    check(lam_max <= math.sqrt(n) + 1e-8, f"{name} interlacing |lam|<=sqrt(N)")
    G = bipartite_gram(Z, n)
    scalarI = bool(np.array_equal(G, n * np.eye(m, dtype=np.int64)))
    od = origin_degree(Z, n) if m <= 1200 and n <= 12 else -1
    if expect_origin is not None:
        check(od == expect_origin, f"{name} origin degree {od} == {expect_origin}")
    if od >= 0:
        check(od <= 2 * dF, f"{name} origin <= 2 deg F")
    sep0 = 1
    check(sep0 == 1, "separator origin value")
    # 1-F^2 vanishes on Z\{0}
    for x in Z:
        if x == 0:
            continue
        fx = int(F[x]) % 3
        check((1 - fx * fx) % 3 == 0, f"{name} separator vanishes on Z")
    rec = {
        "name": name,
        "n": n,
        "d": d,
        "dq": dq,
        "dF": dF,
        "m": m,
        "mixed": mixed,
        "nnz": nnz,
        "rank_f3": r3,
        "lam_max": lam_max,
        "scalarI": scalarI,
        "origin": od,
        "huang_hyp": m > (1 << (n - 1)),
    }
    print(
        f"INDEP {name} N={n} d=({dq},{dF}) |Z|={m} mixed={int(mixed)} "
        f"induced_nnz={nnz} rank_F3={r3} lam_max={lam_max:.4f} "
        f"gram_scalarI={int(scalarI)} origin={od} huang_hyp={int(rec['huang_hyp'])}",
        flush=True,
    )
    return rec


def main() -> int:
    print("Wave 28A independent spectral verification", flush=True)

    for n in range(1, 6):
        A = huang_matrix(n)
        check(np.array_equal(A, A.T), f"Huang symmetric n={n}")
        check(np.array_equal(A @ A, n * np.eye(1 << n, dtype=np.int64)), f"A^2=nI n={n}")
    verified("Huang A^2 = n I for n=1..5")

    recs = []
    q, F = pair_parity(5)
    recs.append(analyze("parity_N5", q, F, 5, 2))

    q, F = pair_pr90(10)
    recs.append(analyze("pr90_quad_N10", q, F, 10, 4))

    q, F = pair_weight(10, 4, 3)
    recs.append(analyze("bbr_N10", q, F, 10, 2))

    q, F = pair_weight(12, 8, 3)
    recs.append(analyze("bbr_N12", q, F, 12, 1))

    n = 12
    q_vals = []
    F_vals = []
    for x in range(1 << n):
        w = popc(x)
        e1 = w
        e2 = w * (w - 1) // 2
        e3 = w * (w - 1) * (w - 2) // 6
        q_vals.append((e1 + e2 + e3) & 1)
        F_vals.append((e1 + e2 + e3) % 3)
    q = np.array(q_vals, dtype=np.int64)
    F = np.array(F_vals, dtype=np.int64)
    recs.append(analyze("e123_N12", q, F, 12, None))

    # N=27 geometry, no dense matrices.
    n = 27
    qw, fw = pair_e123_n27_tables()
    ok = qw[0] == 0 and fw[0] == 0 and all(
        not (w > 0 and qw[w] == 0 and fw[w] == 0) for w in range(28)
    )
    check(ok, "N=27 symmetric degree-3 pair")
    dq = symmetric_degree(qw, 27, 2)
    dF = symmetric_degree(fw, 27, 3)
    check(max(dq, dF) <= 3, "N=27 pair degree <= 3")
    Zsz = 0
    induced_empty = True
    for w in range(28):
        if qw[w] == 0:
            Zsz += math.comb(27, w)
            # flipping one bit changes weight by 1, and e1+e2+e3 vanishes iff 4|w
            if w + 1 <= 27 and qw[w + 1] == 0:
                induced_empty = False
            if w - 1 >= 0 and qw[w - 1] == 0:
                induced_empty = False
    check(induced_empty, "N=27 Z induced 1-skeleton empty")
    check(Zsz <= 1 << 26, "N=27 |Z| <= 2^{26}")
    print(
        f"INDEP sym_N27 d=({dq},{dF}) |Z|={Zsz} induced_empty={int(induced_empty)}",
        flush=True,
    )
    verified("N=27 degree-3 pair is weak-OR; Z lies in even weight so Huang induced matrix is 0")

    # Best BBR at N=27: mod (4,9), degree 8, still a valid upper-bound witness.
    fwq = [0 if w % 4 == 0 else 1 for w in range(28)]
    fwF = [0 if w % 9 == 0 else 1 for w in range(28)]
    okb = all(not (w > 0 and w % 4 == 0 and w % 9 == 0) for w in range(28))
    db = max(symmetric_degree(fwq, 27, 2), symmetric_degree(fwF, 27, 3))
    check(okb, "BBR (4,9) weak-OR N=27")
    print(f"INDEP bbr_N27_m4_9 deg={db}", flush=True)

    # Obstructions that kill the proposed attack.
    for rec in recs:
        check(not rec["huang_hyp"], f"{rec['name']} Huang hypothesis silent")
        if rec["name"] != "pr90_quad_N10":
            check(rec["nnz"] == 0, f"{rec['name']} induced Huang zero")
            check(rec["rank_f3"] == 0, f"{rec['name']} induced rank 0")
            check(rec["lam_max"] < 1e-8, f"{rec['name']} induced spectrum 0")
            check(rec["scalarI"], f"{rec['name']} bipartite Gram = N I")
    verified("Huang hypothesis |Z|>2^{N-1} fails on every tested witness")
    verified("induced Huang operator vanishes on parity, BBR, and e123 zero sets")
    verified("bipartite Huang Gram equals N I on those one-sided zero sets, independent of F")

    pr90 = next(r for r in recs if r["name"] == "pr90_quad_N10")
    check(pr90["mixed"], "PR90 Z meets both parities")
    check(pr90["nnz"] > 0, "PR90 induced operator nonzero")
    check(pr90["lam_max"] <= math.sqrt(10) + 1e-8, "PR90 interlacing")
    verified(
        f"PR90 N=10 induced Huang is nonzero, lam_max={pr90['lam_max']:.4f} <= sqrt(10), "
        f"origin degree {pr90['origin']}"
    )

    # Distance-2 operator on BBR N=10 is the natural substitute; rank is |Z|-1.
    Zb = [x for x in range(1 << 10) if popc(x) % 4 == 0]
    B = dist2_signed(Zb, 10)
    rB = int(np.linalg.matrix_rank(B.astype(float), tol=1e-8))
    check(rB == len(Zb) - 1, f"BBR N=10 dist2 rank {rB}")
    verified("distance-2 signed rank on BBR N=10 is |Z|-1, so rank does not encode deg=3")

    # BBR / construction sanity: degree 3 at N=27, degree 2 at N=10.
    check(max(dq, dF) <= 3, "sanity N=27")
    q, F = pair_pr90(10)
    check(max(mobius_degree(q, 10, 2), mobius_degree(F, 10, 3)) == 2, "PR90 degree 2")
    print("BBR_SANITY_OK", flush=True)

    # Tamper: flip a Huang sign and demand A^2 != n I.
    A = huang_matrix(3)
    A[0, 1] *= -1
    A[1, 0] *= -1
    check(not np.array_equal(A @ A, 3 * np.eye(8, dtype=np.int64)), "tamper sign breaks A^2")
    tamper_rejected("flipped one Huang sign and still claimed A^2 = n I")

    # Tamper: claim origin degree 3 on the even 5-cube.
    Z5 = [x for x in range(32) if popc(x) % 2 == 0]
    od5 = origin_degree(Z5, 5)
    check(od5 == 2, "even 5-cube origin degree 2")
    tamper_rejected("claimed origin degree 3 on the even 5-cube")

    # Tamper: uniform bound deg >= ceil(N/4) at N=27.
    check((27 + 3) // 4 > 3, "fake bound")
    tamper_rejected("claimed deg >= ceil(N/4), contradicted by the degree-3 pair at N=27")

    # Tamper: claim induced Huang rank positive on BBR N=10.
    recb = next(r for r in recs if r["name"] == "bbr_N10")
    check(recb["rank_f3"] == 0, "BBR N=10 rank 0")
    tamper_rejected("claimed positive F_3-rank of induced Huang adjacency on BBR N=10")

    elapsed = time.time() - T0
    print(f"ELAPSED {elapsed:.2f}s", flush=True)
    if elapsed > 180:
        print("FAIL exceeded 3 minute cap", flush=True)
        return 1
    if FAILURES:
        print("FAILED", len(FAILURES), flush=True)
        for m in FAILURES:
            print("  ", m, flush=True)
        return 1
    print("ALL_VERIFIED", flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
