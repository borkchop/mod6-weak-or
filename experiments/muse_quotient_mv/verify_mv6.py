"""Standalone Z/6 matching-vector verifier (depends only on numpy).

Input: an .npz with integer arrays U, V of shape (M, m) holding raw Z/6 vectors.
Claim checked: <u_i, v_i> = 0 (mod 6) for all i, and <u_i, v_j> != 0 (mod 6) for
all i != j.  Every one of the M^2 inner products is computed (blockwise BLAS on
exact small integers: |entries| <= 5, so partial sums <= 25 m < 2^24 are exact in
float32 for m < 671088; float64 is used above that).

It also runs tamper tests: corrupted copies of the family that MUST be rejected.

usage: python3 verify_mv6.py family.npz [--no-tamper]
exit status 0 iff the family verifies and every tamper is rejected.
"""
import sys

import numpy as np

BLOCK = 2048


def check(U, V, stop_early=False):
    """returns (bad_diag, bad_offdiag, total_pairs_checked)"""
    U = np.asarray(U)
    V = np.asarray(V)
    if U.ndim != 2 or U.shape != V.shape:
        raise ValueError(f"shape mismatch {U.shape} vs {V.shape}")
    if U.size and (U.min() < 0 or U.max() > 5 or V.min() < 0 or V.max() > 5):
        raise ValueError("entries must be integers in 0..5")
    if not (np.issubdtype(U.dtype, np.integer) and np.issubdtype(V.dtype, np.integer)):
        raise ValueError("entries must be integers")
    M, m = U.shape
    dt = np.float32 if 25 * m < 2 ** 24 else np.float64
    Uf = U.astype(dt)
    Vf = V.astype(dt)
    bad_diag = bad_off = 0
    checked = 0
    for a in range(0, M, BLOCK):
        Ua = Uf[a:a + BLOCK]
        for b in range(0, M, BLOCK):
            G = (Ua @ Vf[b:b + BLOCK].T).astype(np.int64) % 6
            checked += G.size
            Z = G == 0
            if a == b:
                d = np.einsum("ii->i", Z)
                bad_diag += int((~d).sum())
                bad_off += int(Z.sum() - d.sum())
            else:
                bad_off += int(Z.sum())
            if stop_early and (bad_diag or bad_off):
                return bad_diag, bad_off, checked
    return bad_diag, bad_off, checked


def tampers(U, V, rng):
    M, m = U.shape
    i, j = 0, M - 1
    # 1. duplicate a vector: u_j := u_i  -> <u_j, v_i> = 0 off the diagonal
    U1 = U.copy(); U1[j] = U[i]
    yield "duplicate u_j := u_i", U1, V
    # 2. zero vector v_j -> <u_i, v_j> = 0 for every i != j
    V2 = V.copy(); V2[j] = 0
    yield "zero v_j", U, V2
    # 3. shift one coordinate of u_i where v_i is a unit mod 6 -> diagonal becomes nonzero
    units = np.flatnonzero(np.isin(V[i], [1, 5]))
    if len(units):
        k = units[0]
        U3 = U.copy(); U3[i, k] = (int(U3[i, k]) + 1) % 6
        yield "u_i[k] += 1 (v_i[k] unit)", U3, V
    # 4. swap two v vectors -> diagonals no longer vanish (for distinct pairs)
    V4 = V.copy(); V4[[i, j]] = V4[[j, i]]
    yield "swap v_i, v_j", U, V4
    # 5. random dense corruption of one u
    U5 = U.copy(); U5[i] = rng.integers(0, 6, size=m)
    yield "randomise u_i", U5, V
    # 6. out-of-range entry
    U6 = U.astype(np.int64).copy(); U6[i, 0] = 6
    yield "entry 6 (out of Z/6 range)", U6, V
    # 7. shape mismatch
    yield "drop a coordinate of V", U, V[:, :-1]


def main(path, tamper=True):
    z = np.load(path)
    U, V = z["U"], z["V"]
    M, m = U.shape
    bd, bo, k = check(U, V)
    ok = bd == 0 and bo == 0 and k == M * M
    print(f"{path}: M={M} m={m} pairs_checked={k} bad_diag={bd} bad_offdiag={bo} -> {'PASS' if ok else 'FAIL'}")
    all_rejected = True
    if tamper:
        rng = np.random.default_rng(0)
        for name, Ut, Vt in tampers(U, V, rng):
            try:
                tbd, tbo, _ = check(Ut, Vt, stop_early=True)
                rejected = tbd > 0 or tbo > 0
                why = f"bad_diag={tbd} bad_off={tbo}"
            except ValueError as e:
                rejected, why = True, f"ValueError: {e}"
            all_rejected &= rejected
            print(f"  tamper [{name}]: {'REJECTED' if rejected else 'ACCEPTED (!)'} ({why})")
    return ok and all_rejected


if __name__ == "__main__":
    args = [a for a in sys.argv[1:] if not a.startswith("--")]
    good = all(main(p, tamper="--no-tamper" not in sys.argv) for p in args)
    sys.exit(0 if good else 1)
