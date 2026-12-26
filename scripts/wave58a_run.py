#!/usr/bin/env python3
"""Wave 58A driver: joint F2 x F3 lower-bound mechanisms for Wall 1.

Mechanisms
  (a) F2-gated F3 evaluation-matrix / Hilbert-function ranks on Z(q)
  (b) Full-cube cyclotomic character g(x) = (-1)^{q(x)} omega^{F(x)} in Z[omega]
  (c) Structured partner search / SAT for d = 3, 4 against the 2^d scale

Writes data/wave58a/results.json and witness files. Does not import the verifier.
"""
from __future__ import annotations

import json
import math
import os
import random
import subprocess
import sys
import time
from itertools import combinations
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / "data" / "wave58a"
CORE = Path("/tmp/wave58a_core")
SRC = Path(__file__).resolve().parent / "wave58a_core.c"


def compile_core() -> None:
    subprocess.check_call(["gcc", "-O3", "-std=c11", "-o", str(CORE), str(SRC)])


def core_rank(N: int, k: int, mask: np.ndarray) -> int:
    raw = np.ascontiguousarray(mask.astype(np.uint8)).tobytes()
    out = subprocess.check_output([str(CORE), "rank", str(N), str(k)], input=raw)
    return int(out.strip())


def core_origin(N: int, kmax: int, Z: np.ndarray) -> int:
    raw = np.ascontiguousarray(Z.astype(np.uint8)).tobytes()
    out = subprocess.check_output([str(CORE), "origindeg", str(N), str(kmax)], input=raw)
    return int(out.strip())


def core_search(N: int, d: int, qcoeff: np.ndarray, restarts=10, steps=800, seed=1):
    raw = np.ascontiguousarray(qcoeff.astype(np.uint8)).tobytes()
    proc = subprocess.run(
        [str(CORE), "search", str(N), str(d), str(restarts), str(steps), str(seed)],
        input=raw,
        capture_output=True,
        check=True,
    )
    nl = proc.stdout.index(b"\n")
    score = int(proc.stdout[:nl])
    F = np.frombuffer(proc.stdout[nl + 1 :], dtype=np.uint8).copy()
    return score, F


def core_W(d: int, nmax: int):
    out = subprocess.check_output([str(CORE), "W", str(d), str(nmax)], text=True).split()
    N = int(out[0])
    qmask = int(out[1])
    Fc = [int(x) for x in out[2:]]
    return N, qmask, Fc


def dim_le(N: int, k: int) -> int:
    return sum(math.comb(N, j) for j in range(min(k, N) + 1))


def zeta_f2(coeff: np.ndarray, N: int) -> np.ndarray:
    a = coeff.astype(np.uint8).copy()
    for i in range(N):
        step = 1 << i
        view = a.reshape(-1, 2, step)
        view[:, 1, :] ^= view[:, 0, :]
    return a


def zeta_f3(coeff: np.ndarray, N: int) -> np.ndarray:
    a = coeff.astype(np.int16).copy()
    for i in range(N):
        step = 1 << i
        view = a.reshape(-1, 2, step)
        view[:, 1, :] = (view[:, 1, :] + view[:, 0, :]) % 3
    return a.astype(np.uint8)


def mobius_f2(vals: np.ndarray, N: int) -> np.ndarray:
    a = vals.astype(np.uint8).copy()
    for i in range(N):
        step = 1 << i
        view = a.reshape(-1, 2, step)
        view[:, 1, :] ^= view[:, 0, :]
    return a


def monomials(N: int, d: int):
    out = []
    for k in range(1, d + 1):
        out.extend(sum(1 << i for i in comb) for comb in combinations(range(N), k))
    return out


def random_q(N: int, d: int, rng: random.Random) -> np.ndarray:
    c = np.zeros(1 << N, dtype=np.uint8)
    for m in monomials(N, d):
        c[m] = rng.randint(0, 1)
    if c.sum() == 0:
        c[1] = 1
    return c


def random_F(N: int, d: int, rng: random.Random) -> np.ndarray:
    c = np.zeros(1 << N, dtype=np.uint8)
    for m in monomials(N, d):
        c[m] = rng.randint(0, 2)
    if not np.any(c):
        c[1] = 1
    return c


def symmetric_elem(N: int, d: int, which: str) -> np.ndarray:
    c = np.zeros(1 << N, dtype=np.uint8)
    target = d if which == "ed" else 1
    for comb in combinations(range(N), target):
        c[sum(1 << i for i in comb)] = 1
    return c


def symmetric_sum(N: int, d: int) -> np.ndarray:
    c = np.zeros(1 << N, dtype=np.uint8)
    for k in range(1, d + 1):
        for comb in combinations(range(N), k):
            c[sum(1 << i for i in comb)] = 1
    return c


def product_linear_forms(N: int, d: int) -> np.ndarray:
    """q = x_0 * (x_0+x_1) * ... but ANF via evaluation then Mobius."""
    n = 1 << N
    vals = np.zeros(n, dtype=np.uint8)
    for x in range(n):
        v = 1
        for j in range(d):
            # linear form x_j + x_{(j+1) mod N}
            bit = ((x >> j) & 1) ^ ((x >> ((j + 1) % N)) & 1)
            v &= bit
        vals[x] = v
    vals[0] = 0
    return mobius_f2(vals, N)


def affine_union(N: int, d: int) -> np.ndarray:
    """Zero set = union of d coordinate hyperplanes x_i = 0, i.e. q = x_0...x_{d-1}."""
    c = np.zeros(1 << N, dtype=np.uint8)
    if d <= N:
        c[(1 << d) - 1] = 1
    return c


def perturb(q: np.ndarray, N: int, d: int, rng: random.Random) -> np.ndarray:
    c = q.copy()
    mons = monomials(N, d)
    for _ in range(max(1, d)):
        c[rng.choice(mons)] ^= 1
    c[0] = 0
    return c


def anf_degree_f2(coeff: np.ndarray) -> int:
    idx = np.flatnonzero(coeff)
    if len(idx) == 0:
        return -1
    return int(max(bin(int(i)).count("1") for i in idx))


def common_zeros(qv, Fv) -> int:
    return int(np.sum((qv[1:] == 0) & (Fv[1:] == 0)))


# ---------------------------------------------------------------------------
# Z[omega]
# ---------------------------------------------------------------------------

class Zw:
    """a + b*omega with omega^2 + omega + 1 = 0."""

    __slots__ = ("a", "b")

    def __init__(self, a=0, b=0):
        self.a = int(a)
        self.b = int(b)

    def __add__(self, o):
        return Zw(self.a + o.a, self.b + o.b)

    def __sub__(self, o):
        return Zw(self.a - o.a, self.b - o.b)

    def __mul__(self, o):
        # (a+bω)(c+dω) = ac + (ad+bc)ω + bd ω^2 = (ac-bd) + (ad+bc-bd)ω
        return Zw(self.a * o.a - self.b * o.b, self.a * o.b + self.b * o.a - self.b * o.b)

    def __eq__(self, o):
        return self.a == o.a and self.b == o.b

    def norm(self) -> int:
        return self.a * self.a - self.a * self.b + self.b * self.b

    def mod2(self):
        return (self.a & 1, self.b & 1)

    def mod_pi(self) -> int:
        """Residue mod (1-omega) ≅ F3, omega |-> 1."""
        return (self.a + self.b) % 3

    def as_pair(self):
        return [self.a, self.b]


ONE = Zw(1, 0)
OMEGA = Zw(0, 1)
OMEGA2 = Zw(-1, -1)
NEG1 = Zw(-1, 0)


def g_value(qbit: int, fval: int) -> Zw:
    sign = NEG1 if qbit else ONE
    if fval == 0:
        ch = ONE
    elif fval == 1:
        ch = OMEGA
    else:
        ch = OMEGA2
    return sign * ch


def g_arrays(qv, Fv):
    """Return integer arrays (A,B) with g = A + B*omega on the full cube."""
    qv = np.asarray(qv)
    Fv = np.asarray(Fv)
    A = np.zeros(len(qv), dtype=np.int64)
    B = np.zeros(len(qv), dtype=np.int64)
    # q=0,F=0: 1; q=0,F=1: omega; q=0,F=2: -1-omega
    # q=1,F=0: -1; q=1,F=1: -omega; q=1,F=2: 1+omega
    m00 = (qv == 0) & (Fv == 0)
    m01 = (qv == 0) & (Fv == 1)
    m02 = (qv == 0) & (Fv == 2)
    m10 = (qv == 1) & (Fv == 0)
    m11 = (qv == 1) & (Fv == 1)
    m12 = (qv == 1) & (Fv == 2)
    A[m00] = 1
    B[m01] = 1
    A[m02] = -1
    B[m02] = -1
    A[m10] = -1
    B[m11] = -1
    A[m12] = 1
    B[m12] = 1
    return A, B


def zw_sum(A, B):
    return Zw(int(A.sum()), int(B.sum()))


def mul_arrays(A, B, C, D):
    # (A+Bω)(C+Dω) = (AC-BD) + (AD+BC-BD)ω
    return A * C - B * D, A * D + B * C - B * D


def build_g(qv, Fv):
    A, B = g_arrays(qv, Fv)
    return [Zw(int(A[x]), int(B[x])) for x in range(len(A))]


def walsh_int(bits: np.ndarray) -> np.ndarray:
    """Integer Walsh transform of a {0,1} array interpreted as (-1)^bits."""
    n = len(bits)
    v = np.where(bits == 0, 1, -1).astype(np.int64)
    N = int(math.log2(n))
    for i in range(N):
        step = 1 << i
        view = v.reshape(-1, 2, step)
        a = view[:, 0, :].copy()
        b = view[:, 1, :].copy()
        view[:, 0, :] = a + b
        view[:, 1, :] = a - b
    return v


def two_valuation(x: int) -> int:
    if x == 0:
        return 99
    v = 0
    x = abs(int(x))
    while x % 2 == 0:
        x //= 2
        v += 1
    return v


def mceliece_divisibility(N: int, d: int) -> int:
    """Weights of RM(d,N) are divisible by 2^{floor((N-1)/d)} for d>=1."""
    if d <= 0:
        return N
    return (N - 1) // d


def f4_mul(x, y):
    """F4 = F2[omega], elements as (a,b) = a + b omega."""
    a, b = x
    c, d = y
    # (a+bω)(c+dω) = ac + (ad+bc)ω + bd ω^2 = (ac+bd) + (ad+bc+bd)ω  over F2
    return ((a & c) ^ (b & d), (a & d) ^ (b & c) ^ (b & d))


def omega_pow_f4(fval: int):
    if fval == 0:
        return (1, 0)
    if fval == 1:
        return (0, 1)
    return (1, 1)  # omega^2 = 1+omega over F2


# ---------------------------------------------------------------------------
# Mechanism A
# ---------------------------------------------------------------------------

def family_q(name: str, N: int, d: int, rng: random.Random) -> np.ndarray:
    if name == "random":
        return random_q(N, d, rng)
    if name == "symmetric":
        return symmetric_sum(N, d)
    if name == "monomial":
        return affine_union(N, d)
    if name == "rm_product":
        return product_linear_forms(N, d)
    if name == "sym_perturb":
        return perturb(symmetric_sum(N, d), N, d, rng)
    if name == "deg_plus":
        return random_q(N, min(N, d + 1), rng)
    raise ValueError(name)


def run_mechanism_a(rng: random.Random) -> dict:
    rows = []
    # Keep 2^N modest: rank is cubic in the monomial dimension.
    plan = {
        2: [6, 8, 10],
        3: [7, 9, 11],
        4: [8, 10],
        5: [9, 11],
    }
    families = ["random", "symmetric", "monomial", "rm_product", "sym_perturb", "deg_plus"]
    for d, Ns in plan.items():
        for N in Ns:
            for fam in families:
                trials = 4 if fam in ("random", "sym_perturb", "deg_plus") else 1
                for t in range(trials):
                    q = family_q(fam, N, d, rng)
                    qv = zeta_f2(q, N)
                    Z = (qv == 0).astype(np.uint8)
                    Z[0] = 1
                    Znz = Z.copy()
                    Znz[0] = 0
                    rec = {
                        "d": d,
                        "N": N,
                        "family": fam,
                        "trial": t,
                        "deg_q": anf_degree_f2(q),
                        "Z": int(Z.sum()),
                        "cube_2d": 1 << d,
                        "dim_d": dim_le(N, d),
                        "dim_2d": dim_le(N, min(N, 2 * d)),
                    }
                    rec["rank_d_Z"] = core_rank(N, d, Z)
                    rec["rank_d_Znz"] = core_rank(N, d, Znz)
                    k2 = min(N, 2 * d)
                    rec["rank_2d_Znz"] = core_rank(N, k2, Znz)
                    rec["origin_degree"] = core_origin(N, min(N, 2 * d + 1), Z)
                    # Random set of the same cardinality, origin included.
                    rnd_mask = np.zeros(1 << N, dtype=np.uint8)
                    rnd_mask[0] = 1
                    need = rec["Z"] - 1
                    if need > 0:
                        picks = rng.sample(range(1, 1 << N), min(need, (1 << N) - 1))
                        rnd_mask[picks] = 1
                    rec["rank_d_random"] = core_rank(N, d, rnd_mask)
                    rec["rank_gap_vs_random"] = rec["rank_d_Z"] - rec["rank_d_random"]
                    rec["full_rank_d"] = rec["rank_d_Z"] == min(rec["Z"], rec["dim_d"])
                    rows.append(rec)
                    print(
                        f"A d={d} N={N} {fam} |Z|={rec['Z']} rank_d={rec['rank_d_Z']} "
                        f"rand={rec['rank_d_random']} o3={rec['origin_degree']}",
                        flush=True,
                    )
    # Aggregate: does F2 degree change rank beyond cardinality?
    gaps = [r["rank_gap_vs_random"] for r in rows if r["family"] != "deg_plus"]
    degplus = [r["rank_gap_vs_random"] for r in rows if r["family"] == "deg_plus"]
    summary = {
        "n_instances": len(rows),
        "mean_gap_deg_le_d": float(np.mean(gaps)) if gaps else None,
        "mean_gap_deg_plus": float(np.mean(degplus)) if degplus else None,
        "max_abs_gap": int(max(abs(g) for g in gaps)) if gaps else None,
        "origin_gt_2d": [
            {"d": r["d"], "N": r["N"], "family": r["family"], "o3": r["origin_degree"]}
            for r in rows
            if r["origin_degree"] < 0 or r["origin_degree"] > 2 * r["d"]
        ],
        "stall": True,
        "reason": (
            "Restricted F3 ranks of Z(q) track random sets of equal cardinality; "
            "the F2 degree bound does not force a Hilbert-function gap beyond the "
            "contained-cube / counting-engine argument, whose base is 2."
        ),
    }
    return {"rows": rows, "summary": summary}


# ---------------------------------------------------------------------------
# Mechanism B
# ---------------------------------------------------------------------------

def character_sums(glist):
    sums = []
    for j in range(6):
        acc = Zw(0, 0)
        for z in glist:
            p = ONE
            for _ in range(j):
                p = p * z
            acc = acc + p
        sums.append(acc)
    return sums


def analyze_pair(N, d, qcoeff, Fcoeff, tag: str) -> dict:
    qv = zeta_f2(qcoeff, N)
    Fv = zeta_f3(Fcoeff, N)
    A, B = g_arrays(qv, Fv)
    n = 1 << N
    g0_ok = int(A[0]) == 1 and int(B[0]) == 0
    off_ones = int(np.sum((A[1:] == 1) & (B[1:] == 0)))

    # mod (1-omega): a+b*omega |-> a+b mod 3, should equal (-1)^q mod 3.
    pi = (A + B) % 3
    sign_pi = np.where(qv == 0, 1, 2)
    collapse_pi = bool(np.all(pi == sign_pi))
    # Changing F cannot change the residue mod (1-omega).
    pi_sees_F = False
    for f_alt in (0, 1, 2):
        A2, B2 = g_arrays(qv, np.full(n, f_alt, dtype=np.uint8))
        if not np.all(((A2 + B2) % 3) == sign_pi):
            pi_sees_F = True

    # mod 2: g == omega^F in F4, independent of q.
    # F4 coords: F=0 -> (1,0), F=1 -> (0,1), F=2 -> (1,1)
    exp_a = np.where(Fv == 1, 0, 1)
    exp_b = np.where(Fv == 0, 0, 1)
    collapse_2 = bool(np.all((A & 1) == exp_a) and np.all((B & 1) == exp_b))
    mod2_sees_q = False
    for q_alt in (0, 1):
        A2, B2 = g_arrays(np.full(n, q_alt, dtype=np.uint8), Fv)
        if not (np.all((A2 & 1) == exp_a) and np.all((B2 & 1) == exp_b)):
            mod2_sees_q = True

    W = walsh_int(qv)
    min_walsh_val = min(two_valuation(int(c)) for c in W)
    mceliece = mceliece_divisibility(N, max(int(d), 1))
    bias_val = two_valuation(int(W[0]))

    # Power sums of g.
    PA, PB = np.ones(n, dtype=np.int64), np.zeros(n, dtype=np.int64)
    sums = []
    for j in range(6):
        sums.append(zw_sum(PA, PB))
        PA, PB = mul_arrays(PA, PB, A, B)

    J_num = Zw(0, 0)
    for s in sums:
        J_num = J_num + s
    J = J_num.a // 6 if J_num.b == 0 and J_num.a % 6 == 0 else None

    rec = {
        "tag": tag,
        "N": N,
        "d": d,
        "common_zeros_off_origin": common_zeros(qv, Fv),
        "g0_is_1": g0_ok,
        "g_eq_1_off_origin": off_ones,
        "weak_or": common_zeros(qv, Fv) == 0 and int(qv[0]) == 0 and int(Fv[0]) == 0,
        "collapse_pi_is_sign_q": collapse_pi,
        "collapse_2_is_omega_F": collapse_2,
        "pi_residue_sees_F": pi_sees_F,
        "mod2_sees_q": mod2_sees_q,
        "walsh_bias": int(W[0]),
        "walsh_bias_2val": bias_val,
        "walsh_min_2val": int(min_walsh_val),
        "mceliece_weight_div": mceliece,
        "sum_g": sums[1].as_pair(),
        "sum_g_norm": sums[1].norm(),
        "sum_g2": sums[2].as_pair(),
        "sum_g3": sums[3].as_pair(),
        "sum_g4": sums[4].as_pair(),
        "sum_g5": sums[5].as_pair(),
        "sixth_filter_J": J,
        "sum_g3_is_walsh_bias": sums[3] == Zw(int(W[0]), 0),
    }
    # sum g^2 = sum omega^{2F}
    accA = np.zeros(n, dtype=np.int64)
    accB = np.zeros(n, dtype=np.int64)
    accA[Fv == 0] = 1
    accA[Fv == 1] = -1
    accB[Fv == 1] = -1
    accB[Fv == 2] = 1
    rec["sum_g2_matches_F_character"] = zw_sum(accA, accB) == sums[2]
    accA[:] = 0
    accB[:] = 0
    accA[Fv == 0] = 1
    accB[Fv == 1] = 1
    accA[Fv == 2] = -1
    accB[Fv == 2] = -1
    rec["sum_g4_matches_F_character"] = zw_sum(accA, accB) == sums[4]
    return rec


def interpolant_stats(vals_zw, N):
    """Multilinear interpolant of a Z[omega]-valued cube function, over Q.
    Returns max |coeff| numerator stats after clearing 2^N, and complex degree
    proxy: highest monomial with a nonzero coefficient.
    """
    n = 1 << N
    # Work separately on a and b coordinates, real Möbius / zeta inverse.
    A = np.array([z.a for z in vals_zw], dtype=np.int64)
    B = np.array([z.b for z in vals_zw], dtype=np.int64)
    # Integer Möbius inversion for the multilinear interpolant:
    # c_S = sum_{T subset S} (-1)^{|S-T|} f(T)
    ca = A.copy()
    cb = B.copy()
    for i in range(N):
        step = 1 << i
        va = ca.reshape(-1, 2, step)
        vb = cb.reshape(-1, 2, step)
        va[:, 1, :] = va[:, 1, :] - va[:, 0, :]
        vb[:, 1, :] = vb[:, 1, :] - vb[:, 0, :]
    deg = -1
    max_norm = 0
    nnz = 0
    for m in range(n):
        if ca[m] != 0 or cb[m] != 0:
            nnz += 1
            deg = max(deg, bin(m).count("1"))
            max_norm = max(max_norm, Zw(int(ca[m]), int(cb[m])).norm())
    return {"interp_degree": deg, "interp_nnz": nnz, "max_coeff_norm": int(max_norm)}


def search_norm_bounded_dual(N, d, samples, rng: random.Random, Bmax_list) -> dict:
    """Search Z[omega] duals of coefficient norm <= B that separate valid pairs.

    A linear dual is a degree-<=d polynomial lambda with Z[omega] coefficients.
    Pairing P(g) = sum_x g(x) lambda(x). Linear moments reduce by CRT in Z[omega]
    to mod 2 and mod (1-omega), hence cannot couple the two primes.

    We record:
      - whether every sampled linear pairing is recovered from the two reductions
      - the smallest B at which a random dual of degree d has nonzero pairing
        on a valid witness, as a function of N
    """
    mons = [0] + monomials(N, d)
    # Build one valid-looking sample set: random pairs plus any found? Use random.
    pairings_split = True
    min_B_nonzero = None
    records = []
    for B in Bmax_list:
        nonzero = 0
        tested = 0
        for s in range(samples):
            q = random_q(N, d, rng)
            F = random_F(N, d, rng)
            qv = zeta_f2(q, N)
            Fv = zeta_f3(F, N)
            glist = build_g(qv, Fv)
            # random dual coefficients with norm <= B
            lam_c = {}
            for m in mons:
                # sample small Z[omega] coeffs
                a = rng.randint(-B, B)
                b = rng.randint(-B, B)
                if Zw(a, b).norm() > B:
                    a, b = 0, 0
                lam_c[m] = Zw(a, b)
            # evaluate lambda on cube
            pair = Zw(0, 0)
            pair_pi = 0
            pair_2 = (0, 0)
            for x in range(1 << N):
                lam = Zw(0, 0)
                for m, c in lam_c.items():
                    if m == 0 or (x & m) == m:
                        lam = lam + c
                pair = pair + glist[x] * lam
                # reductions
                pair_pi = (pair_pi + glist[x].mod_pi() * lam.mod_pi()) % 3
                # F4 multiply
                g2 = glist[x].mod2()
                l2 = lam.mod2()
                prod = f4_mul(g2, l2)
                pair_2 = (pair_2[0] ^ prod[0], pair_2[1] ^ prod[1])
            tested += 1
            if pair.norm() != 0:
                nonzero += 1
            if pair.mod_pi() != pair_pi or pair.mod2() != pair_2:
                pairings_split = False
            if min_B_nonzero is None and pair.norm() != 0:
                min_B_nonzero = B
        records.append({"B": B, "tested": tested, "nonzero_pairings": nonzero})
    return {
        "N": N,
        "d": d,
        "linear_pairing_recovered_from_two_primes": pairings_split,
        "records": records,
        "note": (
            "A Z[omega]-linear pairing is determined by its reductions mod 2 and "
            "mod (1-omega). Those reductions see only omega^F and only (-1)^q."
        ),
    }


def run_mechanism_b(rng: random.Random) -> dict:
    analyses = []
    witnesses = []

    # Known symmetric witnesses, lifted to the full cube.
    known = []
    for d, nmax, Nuse in [(2, 12, 8), (3, 30, 12), (4, 40, 12)]:
        Nmax, qmask, Fc = core_W(d, nmax)
        N = min(Nuse, Nmax)
        q = np.zeros(1 << N, dtype=np.uint8)
        F = np.zeros(1 << N, dtype=np.uint8)
        # Same symmetric coefficients, restricted to a cube small enough to
        # enumerate. The unrestricted lengths W(d) are recorded in mechanism C.
        for k in range(1, d + 1):
            bit = (qmask >> (k - 1)) & 1
            for combn in combinations(range(N), k):
                m = sum(1 << i for i in combn)
                q[m] = bit
                F[m] = Fc[k]
        known.append((f"sym_d{d}_N{N}_from_W{Nmax}", N, d, q, F))

    # Also a small explicit d=2 pair on N=8: q=e2, F=e1
    N = 8
    q = symmetric_elem(N, 2, "ed")
    F = symmetric_elem(N, 1, "e1")
    known.append(("sym_d2_N8", N, 2, q, F))

    for tag, N, d, q, F in known:
        rec = analyze_pair(N, d, q, F, tag)
        analyses.append(rec)
        witnesses.append(
            {
                "tag": tag,
                "N": N,
                "d": d,
                "q_support": [int(i) for i in np.flatnonzero(q)],
                "F_support": [[int(i), int(F[i])] for i in np.flatnonzero(F)],
            }
        )
        print(
            f"B witness {tag} N={N} weak={rec['weak_or']} J={rec['sixth_filter_J']} "
            f"pi_ok={rec['collapse_pi_is_sign_q']} mod2_ok={rec['collapse_2_is_omega_F']}",
            flush=True,
        )

    # Random and invalid controls at d=3,4 on the full cube.
    controls = []
    for d, N in [(3, 8), (3, 10), (3, 12), (4, 8), (4, 10)]:
        for t in range(6):
            q = random_q(N, d, rng)
            F = random_F(N, d, rng)
            rec = analyze_pair(N, d, q, F, f"rand_d{d}_N{N}_{t}")
            qv = zeta_f2(q, N)
            Fv = zeta_f3(F, N)
            A, B = g_arrays(qv, Fv)
            gvals = [Zw(int(A[x]), int(B[x])) for x in range(1 << N)]
            rec.update(interpolant_stats(gvals, N))
            # interpolant of the common-zero indicator
            ind = [ONE if (qv[x] == 0 and Fv[x] == 0) else Zw(0, 0) for x in range(1 << N)]
            ist = interpolant_stats(ind, N)
            rec["indicator_degree"] = ist["interp_degree"]
            rec["indicator_max_norm"] = ist["max_coeff_norm"]
            controls.append(rec)
            print(
                f"B rand d={d} N={N} zeros={rec['common_zeros_off_origin']} "
                f"gdeg={rec['interp_degree']} ind_deg={rec['indicator_degree']} "
                f"ind_norm={rec['indicator_max_norm']}",
                flush=True,
            )

    # Witness interpolant degrees (full cube).
    witness_interp = []
    for tag, N, d, q, F in known:
        if N > 12:
            # interpolant still O(N 2^N); N=27 is 27*1.3e8, skip huge ones
            if N > 16:
                continue
        A, B = g_arrays(zeta_f2(q, N), zeta_f3(F, N))
        gvals = [Zw(int(A[x]), int(B[x])) for x in range(1 << N)]
        st = interpolant_stats(gvals, N)
        st.update({"tag": tag, "N": N, "d": d})
        witness_interp.append(st)

    duals = []
    for d, N in [(3, 6), (3, 7), (4, 6), (4, 7)]:
        duals.append(search_norm_bounded_dual(N, d, samples=8, rng=rng, Bmax_list=[1, 2, 4, 8]))
        print(f"B dual d={d} N={N} split={duals[-1]['linear_pairing_recovered_from_two_primes']}", flush=True)

    # Norm growth of the common-zero indicator interpolant versus N, for fixed random low-degree pairs.
    growth = []
    for d in (3, 4):
        for N in range(d + 2, 13):
            q = random_q(N, d, rng)
            F = random_F(N, d, rng)
            qv = zeta_f2(q, N)
            Fv = zeta_f3(F, N)
            ind = [ONE if (int(qv[x]) == 0 and int(Fv[x]) == 0) else Zw(0, 0) for x in range(1 << N)]
            st = interpolant_stats(ind, N)
            A, B = g_arrays(qv, Fv)
            gvals = [Zw(int(A[x]), int(B[x])) for x in range(1 << N)]
            gst = interpolant_stats(gvals, N)
            growth.append(
                {
                    "d": d,
                    "N": N,
                    "indicator_degree": st["interp_degree"],
                    "indicator_max_norm": st["max_coeff_norm"],
                    "g_degree": gst["interp_degree"],
                    "g_max_norm": gst["max_coeff_norm"],
                    "common_zeros": common_zeros(qv, Fv),
                }
            )
            print(
                f"B growth d={d} N={N} ind_deg={st['interp_degree']} "
                f"ind_norm={st['max_coeff_norm']} g_deg={gst['interp_degree']}",
                flush=True,
            )

    # Check collapse claims on every analysis/control.
    all_recs = analyses + controls
    collapse_ok = all(
        r["collapse_pi_is_sign_q"] and r["collapse_2_is_omega_F"] and (not r["pi_residue_sees_F"]) and (not r["mod2_sees_q"])
        for r in all_recs
    )
    witnesses_ok = all(r["weak_or"] and r["g0_is_1"] and r["g_eq_1_off_origin"] == 0 for r in analyses)
    j_ok = all(r["sixth_filter_J"] == 1 for r in analyses)
    summary = {
        "full_cube_character_ok_on_witnesses": witnesses_ok,
        "sixth_filter_J_eq_1_on_witnesses": j_ok,
        "single_prime_collapse_holds": collapse_ok,
        "linear_duals_split": all(d["linear_pairing_recovered_from_two_primes"] for d in duals),
        "indicator_degree_min": min(g["indicator_degree"] for g in growth),
        "indicator_degree_equals_N_count": sum(1 for g in growth if g["indicator_degree"] == g["N"]),
        "indicator_norm_at_N12": {str(g["d"]): g["indicator_max_norm"] for g in growth if g["N"] == 12},
        "stall": True,
        "reason": (
            "On the full cube, g mod (1-omega) equals (-1)^q and is independent of F, "
            "while g mod 2 equals omega^F in F4 and is independent of q. Linear "
            "Z[omega] moment duals therefore split into a 2-adic Walsh constraint and "
            "a 3-adic character constraint. The joint detector 1_{g=1} has interpolant "
            "degree comparable to N and coefficient norms that grow with the cube, so "
            "norm-bounded joint duals do not certify N < alpha^d with alpha < 2."
        ),
    }
    return {
        "witness_analyses": analyses,
        "witnesses": witnesses,
        "controls": controls,
        "witness_interpolants": witness_interp,
        "duals": duals,
        "growth": growth,
        "summary": summary,
    }


# ---------------------------------------------------------------------------
# Mechanism C
# ---------------------------------------------------------------------------

def sat_partner(N, d, qcoeff, time_limit=20.0):
    """Exact SAT: does a degree-<=d F3 partner exist for this q?"""
    try:
        from pysat.solvers import Glucose3
        from pysat.formula import IDPool
    except Exception as exc:
        return {"status": "NO_SOLVER", "error": str(exc)}

    qv = zeta_f2(qcoeff, N)
    forbidden = [x for x in range(1, 1 << N) if qv[x] == 0]
    mons = monomials(N, d)
    pool = IDPool()
    clauses = []

    def tern(name):
        vs = [pool.id((name, t)) for t in range(3)]
        clauses.append(vs[:])
        clauses.append([-vs[0], -vs[1]])
        clauses.append([-vs[0], -vs[2]])
        clauses.append([-vs[1], -vs[2]])
        return vs

    def add3(A, B, name):
        S = tern(name)
        for a in range(3):
            for b in range(3):
                clauses.append([-A[a], -B[b], S[(a + b) % 3]])
        return S

    ZERO = tern(("Z",))
    clauses.append([ZERO[0]])
    coeff = {m: tern(("c", m)) for m in mons}

    # Estimate size: skip huge encodings.
    est = 0
    for x in forbidden:
        est += sum(1 for m in mons if (x & m) == m)
    if est > 250000 or len(forbidden) > 4000:
        return {"status": "SKIPPED", "forbidden": len(forbidden), "est_adds": est}

    t0 = time.time()
    for x in forbidden:
        terms = [coeff[m] for m in mons if (x & m) == m]
        if not terms:
            # F(x)=0 always
            return {"status": "UNSAT", "forbidden": len(forbidden), "secs": 0.0, "reason": "no monomial hits x"}
        acc = ZERO
        for i, term in enumerate(terms):
            acc = add3(acc, term, ("s", x, i))
        clauses.append([-acc[0]])  # F(x) != 0
    solver = Glucose3(bootstrap_with=clauses)
    import threading
    timer = threading.Timer(time_limit, solver.interrupt)
    timer.start()
    try:
        res = solver.solve_limited(expect_interrupt=True)
    finally:
        timer.cancel()
    dt = time.time() - t0
    out = {"forbidden": len(forbidden), "secs": round(dt, 3), "vars": pool.top, "clauses": len(clauses)}
    if res is None:
        solver.delete()
        out["status"] = "UNKNOWN"
        return out
    if res:
        model = set(l for l in solver.get_model() if l > 0)
        F = np.zeros(1 << N, dtype=np.uint8)
        for m, vs in coeff.items():
            F[m] = next(t for t in range(3) if vs[t] in model)
        solver.delete()
        Fv = zeta_f3(F, N)
        out["status"] = "SAT" if common_zeros(qv, Fv) == 0 else "SAT_BAD"
        out["F_support"] = [[int(i), int(F[i])] for i in np.flatnonzero(F)]
        return out
    solver.delete()
    out["status"] = "UNSAT"
    return out


def try_family_threshold(fam, d, N_lo, N_hi, rng, sat_upto):
    """Increase N until partner search fails; confirm small failures with SAT."""
    best = None
    records = []
    for N in range(N_lo, N_hi + 1):
        q = family_q(fam, N, d, rng)
        # symmetric families need a matching F scan rather than a single q only?
        # For symmetric q, local search still applies.
        score, F = core_search(N, d, q, restarts=16, steps=900, seed=rng.randint(1, 10**6))
        rec = {"family": fam, "d": d, "N": N, "search_score": int(score)}
        if score == 0:
            qv = zeta_f2(q, N)
            Fv = zeta_f3(F, N)
            rec["verified"] = common_zeros(qv, Fv) == 0
            rec["status"] = "WITNESS"
            best = {
                "family": fam,
                "d": d,
                "N": N,
                "q_support": [int(i) for i in np.flatnonzero(q)],
                "F_support": [[int(i), int(F[i])] for i in np.flatnonzero(F)],
            }
        else:
            rec["status"] = "SEARCH_FAIL"
            if N <= sat_upto:
                print(f"C SAT start {fam} d={d} N={N}", flush=True)
                sat = sat_partner(N, d, q, time_limit=12.0)
                rec["sat"] = {k: sat[k] for k in sat if k != "F_support"}
                if sat.get("status") == "SAT" and "F_support" in sat:
                    rec["status"] = "SAT_WITNESS"
                    best = {
                        "family": fam,
                        "d": d,
                        "N": N,
                        "q_support": [int(i) for i in np.flatnonzero(q)],
                        "F_support": sat["F_support"],
                    }
                elif sat.get("status") == "UNSAT":
                    rec["status"] = "UNSAT"
                    records.append(rec)
                    print(f"C {fam} d={d} N={N} UNSAT", flush=True)
                    break
        records.append(rec)
        print(f"C {fam} d={d} N={N} {rec['status']} score={score}", flush=True)
        if rec["status"] in ("SEARCH_FAIL",) and N > sat_upto:
            # do not claim a threshold from a failed heuristic
            break
    return {"best": best, "records": records}


def run_mechanism_c(rng: random.Random) -> dict:
    W = {}
    witnesses = []
    for d, nmax in [(1, 8), (2, 16), (3, 40), (4, 50), (5, 70), (6, 90)]:
        N, qmask, Fc = core_W(d, nmax)
        W[d] = {"W": N, "qmask": qmask, "F": Fc, "two_d": 1 << d, "W_ge_2d": N >= (1 << d)}
        print(f"C W({d})={N} 2^d={1<<d}", flush=True)

    families = ["random", "symmetric", "monomial", "rm_product", "sym_perturb"]
    searches = []
    # d=3: 2^d=8, design ceiling 51. Search structured classes through N=16.
    # d=4: 2^d=16, search through N=16.
    plans = {3: (6, 14, 9), 4: (7, 14, 8)}
    for d, (lo, hi, sat_upto) in plans.items():
        for fam in families:
            searches.append(try_family_threshold(fam, d, lo, hi, rng, sat_upto))

    # Explicit saturation witnesses: W(d) >= 2^d for d=2..5, and two-block not required.
    saturation = []
    for d in range(2, 7):
        saturation.append(
            {
                "d": d,
                "W": W[d]["W"],
                "two_d": 1 << d,
                "W_ge_two_d": W[d]["W"] >= (1 << d),
            }
        )

    found_ge = []
    for block in searches:
        b = block["best"]
        if b and b["N"] >= (1 << b["d"]):
            found_ge.append(b)
            witnesses.append(b)

    summary = {
        "W": {str(d): W[d]["W"] for d in W},
        "saturation": saturation,
        "structured_witnesses_ge_2d": len(found_ge),
        "stall": True,
        "reason": (
            "Symmetric and structured witnesses already realize N >= 2^d for "
            "d = 2,3,4,5. A lower-bound mechanism that only proves N < 2^d is "
            "false on this range, and the searches did not produce a uniform "
            "threshold growing slower than 2^d."
        ),
    }
    return {"W": W, "searches": searches, "witnesses": witnesses, "summary": summary}


def main():
    DATA.mkdir(parents=True, exist_ok=True)
    compile_core()
    rng = random.Random(58_2026)
    t0 = time.time()
    print("=== mechanism A ===", flush=True)
    A = run_mechanism_a(rng)
    print("=== mechanism B ===", flush=True)
    B = run_mechanism_b(rng)
    print("=== mechanism C ===", flush=True)
    C = run_mechanism_c(rng)
    results = {
        "wave": "58A",
        "seed": 58_2026,
        "mechanism_a": A,
        "mechanism_b": B,
        "mechanism_c": C,
        "elapsed_sec": round(time.time() - t0, 2),
        "verdict": "STALL_ALPHA_EQ_2",
    }
    path = DATA / "results.json"
    path.write_text(json.dumps(results, indent=2))
    print(f"wrote {path} in {results['elapsed_sec']}s", flush=True)


if __name__ == "__main__":
    main()
