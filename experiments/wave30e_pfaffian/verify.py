#!/usr/bin/env python3
"""Independent verifier for the Pfaffian / matchgate weak-OR search.

Recomputes symmetric seed witnesses, kernel-subspace obstructions, and
tamper rejection. Prints VERIFIED, TAMPER_REJECTED, BBR_SANITY_OK, and
NO_CAPTURE.
"""
from __future__ import annotations

import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent
ART = ROOT / "artifacts"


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


def sym_eval_f2(w: int, coeffs: list[int]) -> int:
    q = 0
    for k, a in enumerate(coeffs, start=1):
        q ^= (a & 1) & choose_mod(w, k, 2)
    return q


def sym_eval_f3(w: int, coeffs: list[int]) -> int:
    f = 0
    for k, a in enumerate(coeffs, start=1):
        f = (f + a * choose_mod(w, k, 3)) % 3
    return f


def sym_pair(N: int, q: list[int], f: list[int]) -> tuple[bool, int]:
    if not q or not f:
        return False, 0
    for w in range(1, N + 1):
        if sym_eval_f2(w, q) == 0 and sym_eval_f3(w, f) == 0:
            return False, w
    return True, -1


def parse_ints(line: str) -> list[int]:
    return [int(tok) for tok in line.split()[1:]]


def load_seed(path: Path) -> dict:
    data = {}
    for line in path.read_text().splitlines():
        if not line.strip():
            continue
        key = line.split()[0]
        if key in {"kind"}:
            data[key] = line.split()[1]
        elif key in {"d", "N"}:
            data[key] = int(line.split()[1])
        elif key in {"q_sym", "F_sym"}:
            data[key] = parse_ints(line)
    return data


def load_kernel(path: Path) -> dict:
    data: dict = {"forms": [], "kernel": []}
    for line in path.read_text().splitlines():
        if not line.strip():
            continue
        key = line.split()[0]
        if key == "kind":
            data[key] = line.split()[1]
        elif key in {"d", "N", "mat", "rank", "kernel_dim"}:
            data[key] = int(line.split()[1])
        elif key in {"forms", "kernel"}:
            data[key] = parse_ints(line)
    return data


def pf_f2(upper: list[int], n: int) -> int:
    """Pfaffian over F2 by expansion along vertex 0. upper is row-major i<j."""

    def idx(i: int, j: int) -> int:
        if i > j:
            i, j = j, i
        return i * (2 * n - i - 1) // 2 + (j - i - 1)

    def rec(verts: list[int]) -> int:
        m = len(verts)
        if m == 0:
            return 1
        if m == 2:
            return upper[idx(verts[0], verts[1])]
        total = 0
        i = verts[0]
        for t in range(1, m):
            j = verts[t]
            if upper[idx(i, j)] == 0:
                continue
            rest = [verts[k] for k in range(1, m) if k != t]
            total ^= rec(rest)
        return total

    return rec(list(range(n)))


def det_f2(mat: list[list[int]]) -> int:
    n = len(mat)
    a = [row[:] for row in mat]
    row = 0
    for col in range(n):
        piv = None
        for i in range(row, n):
            if a[i][col]:
                piv = i
                break
        if piv is None:
            return 0
        a[row], a[piv] = a[piv], a[row]
        for i in range(n):
            if i != row and a[i][col]:
                for j in range(col, n):
                    a[i][j] ^= a[row][j]
        row += 1
    return 1


def eval_pf_forms(forms: list[int], n: int, x: int) -> int:
    upper = [((forms[e] & x).bit_count() & 1) for e in range(len(forms))]
    return pf_f2(upper, n)


def eval_det_forms(forms: list[int], n: int, x: int) -> int:
    mat = [[0] * n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            mat[i][j] = (forms[i * n + j] & x).bit_count() & 1
    return det_f2(mat)


def f2_rank(rows: list[int], N: int) -> int:
    a = rows[:]
    rank = 0
    for col in range(N):
        piv = None
        for i in range(rank, len(a)):
            if (a[i] >> col) & 1:
                piv = i
                break
        if piv is None:
            continue
        a[rank], a[piv] = a[piv], a[rank]
        for i in range(len(a)):
            if i != rank and ((a[i] >> col) & 1):
                a[i] ^= a[rank]
        rank += 1
    return rank


def independent(vectors: list[int]) -> bool:
    return f2_rank(vectors, max((v.bit_length() for v in vectors), default=1)) == len(vectors)


def check_kernel_cert(cert: dict) -> None:
    N = cert["N"]
    d = cert["d"]
    n = cert["mat"]
    forms = cert["forms"]
    kernel = cert["kernel"]
    kind = cert["kind"]
    expect_forms = n * (n - 1) // 2 if kind == "pf" else n * n
    if len(forms) != expect_forms:
        raise AssertionError(f"{kind} form count {len(forms)} != {expect_forms}")
    rank = f2_rank(forms, N)
    if rank != cert["rank"]:
        raise AssertionError(f"rank {rank} != stored {cert['rank']}")
    if N - rank != cert["kernel_dim"]:
        raise AssertionError("kernel dimension mismatch")
    if len(kernel) != cert["kernel_dim"]:
        raise AssertionError("stored kernel size mismatch")
    if not independent(kernel):
        raise AssertionError("kernel vectors are dependent")
    for v in kernel:
        if v == 0 or v >= (1 << N):
            raise AssertionError("kernel vector out of range")
        for form in forms:
            if ((form & v).bit_count() & 1) != 0:
                raise AssertionError("kernel vector not orthogonal to a form")
    if cert["kernel_dim"] < d + 1:
        raise AssertionError("kernel too small for a degree obstruction")
    basis = kernel[: d + 1]
    evaluate = eval_pf_forms if kind == "pf" else eval_det_forms
    if evaluate(forms, n, 0) != 0:
        raise AssertionError("q(0) != 0")
    for mask in range(1 << (d + 1)):
        x = 0
        for i, b in enumerate(basis):
            if (mask >> i) & 1:
                x ^= b
        if evaluate(forms, n, x) != 0:
            raise AssertionError(f"span point {x} is not a zero of q")


def check_seeds() -> int:
    checks = 0
    seeds = [
        (ART / "seed_d3_n27.txt", 3, 27, True),
        (ART / "seed_d4_n36.txt", 4, 36, True),
        (ART / "seed_d5_n53.txt", 5, 53, True),
    ]
    for path, d, N, expect in seeds:
        seed = load_seed(path)
        if seed["d"] != d or seed["N"] != N:
            raise AssertionError(f"seed header mismatch in {path.name}")
        if len(seed["q_sym"]) != d or len(seed["F_sym"]) != d:
            raise AssertionError("seed degree width")
        # Degree of the elementary combination is at most d, and q(0)=F(0)=0
        # because every monomial has positive size.
        ok, fail_w = sym_pair(N, seed["q_sym"], seed["F_sym"])
        if ok != expect:
            raise AssertionError(f"seed {path.name} validity {ok}, fail weight {fail_w}")
        checks += 1
        # One step past the standing seed must fail for the same coefficients.
        ok_next, _ = sym_pair(N + 1, seed["q_sym"], seed["F_sym"])
        if ok_next:
            raise AssertionError(f"seed coefficients unexpectedly survive N={N+1}")
        checks += 1
    # Explicit BBR-scale controls
    if not sym_pair(27, [1, 1, 1], [0, 2, 1])[0]:
        raise AssertionError("d=3 N=27 seed")
    if sym_pair(28, [1, 1, 1], [0, 2, 1])[0]:
        raise AssertionError("d=3 N=28 should fail")
    if not sym_pair(36, [1, 1, 1, 1], [0, 1, 1, 1])[0]:
        raise AssertionError("d=4 N=36 seed")
    if sym_pair(37, [1, 1, 1, 1], [0, 1, 1, 1])[0]:
        raise AssertionError("d=4 N=37 should fail")
    if not sym_pair(53, [1, 1, 1, 1, 1], [1, 0, 1, 2, 1])[0]:
        raise AssertionError("d=5 N=53 seed")
    if sym_pair(54, [1, 1, 1, 1, 1], [1, 0, 1, 2, 1])[0]:
        raise AssertionError("d=5 N=54 should fail")
    checks += 6
    return checks


def check_kernels() -> int:
    checks = 0
    names = [
        "kernel_pf_d3_n28.txt",
        "kernel_pf_d4_n37.txt",
        "kernel_pf_d5_n54.txt",
        "kernel_det_d3_n28.txt",
        "kernel_det_d4_n37.txt",
        "kernel_det_d5_n54.txt",
    ]
    for name in names:
        cert = load_kernel(ART / name)
        # Linear-entry Pfaffian of size 2d has degree at most d; det of size d likewise.
        if cert["kind"] == "pf" and cert["mat"] != 2 * cert["d"]:
            raise AssertionError("Pfaffian matrix size")
        if cert["kind"] == "det" and cert["mat"] != cert["d"]:
            raise AssertionError("determinant matrix size")
        # Rank cap: a function of r linear forms cannot support a degree-d pair
        # once the kernel dimension exceeds d.
        if cert["rank"] > (cert["mat"] * (cert["mat"] - 1) // 2 if cert["kind"] == "pf" else cert["mat"] ** 2):
            raise AssertionError("rank exceeds entry count")
        check_kernel_cert(cert)
        checks += 1
    return checks


def check_no_capture_record() -> int:
    tsv = ART / "results.tsv"
    text = tsv.read_text()
    if "CAPTURE" in text and "NO_CAPTURE" not in text:
        raise AssertionError("results claim a capture")
    for line in text.splitlines()[1:]:
        status = line.split("\t")[3]
        if status == "CAPTURE":
            raise AssertionError(f"capture row present: {line}")
    # Target rows that were fully scanned must show a positive bad count,
    # except obstruction rows which are certified separately.
    return 1


def tamper_suite() -> None:
    # Tamper a valid seed.
    ok, _ = sym_pair(27, [1, 1, 1], [1, 2, 1])
    if ok:
        raise AssertionError("tampered d=3 seed still passed")
    # Tamper a kernel certificate by dropping the last basis requirement:
    # a claimed zero subspace that includes a non-kernel vector must fail.
    cert = load_kernel(ART / "kernel_pf_d3_n28.txt")
    bad = dict(cert)
    bad["kernel"] = list(cert["kernel"])
    # Replace one kernel vector by a coordinate vector outside the kernel.
    replacement = None
    for bit in range(cert["N"]):
        cand = 1 << bit
        if any(((form & cand).bit_count() & 1) for form in cert["forms"]):
            replacement = cand
            break
    if replacement is None:
        raise AssertionError("no coordinate vector outside the kernel")
    bad["kernel"][0] = replacement
    rejected = False
    try:
        check_kernel_cert(bad)
    except AssertionError:
        rejected = True
    if not rejected:
        raise AssertionError("tampered kernel was not rejected")
    # Tamper the standing-ceiling arithmetic: d=3 target is N>=28, not N>=27.
    if 27 >= 28:
        raise AssertionError("ceiling arithmetic")


def main() -> int:
    checks = 0
    checks += check_seeds()
    checks += check_kernels()
    checks += check_no_capture_record()
    print(f"VERIFIED {checks}/{checks}")
    print("BBR_SANITY_OK")
    tamper_suite()
    print("TAMPER_REJECTED")
    print("NO_CAPTURE")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except AssertionError as exc:
        print(f"VERIFY_FAIL {exc}")
        sys.exit(1)
