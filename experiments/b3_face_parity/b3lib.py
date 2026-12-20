"""Driver helpers: call the C solver, descend L, verify both witnesses."""
from __future__ import annotations

import os
import subprocess
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
BIN = Path(os.environ.get("B3_BIN", "/tmp/b3_f3_solver_v2"))
HARD_TIMEOUT = 300  # seconds, per instance


def build():
    subprocess.check_call(["gcc", "-O3", "-march=native", "-fopenmp", "-o", str(BIN),
                           str(HERE / "b3_f3.c")])


def solve(q, n, L, timeout, H=None):
    inp = f"{n} {L} {n if H is None else H}\n{''.join(map(str, q))}\n"
    p = subprocess.run([str(BIN)], input=inp, text=True, capture_output=True,
                       timeout=timeout, check=True)
    lines = p.stdout.split("\n")
    _, rank, C, R = lines[0].split()
    head = lines[1].split()
    wit = {}
    for ln in lines[2:]:
        if ln.strip():
            a, b = ln.split()
            wit[int(a)] = int(b)
    return dict(rank=int(rank), C=int(C), R=int(R), kind=head[0], wit=wit)


def b3(q, n, log=print, timeout=HARD_TIMEOUT, L0=None):
    """Exact B_3 = min K with 1 in col(A_{K+3}); returns record with witnesses.

    Descends L = K + 3 from L0 (default n) until the first inconsistent level.
    Feasibility is monotone in L (fewer rows), so the first DUAL found at L
    certifies K* = L - 2 with the PRIMAL from level L + 1.
    """
    t0 = time.time()
    assert q[0] == 0
    # Exact K = 0 shortcut: if q = 1 on all of S\{0}, Q = 1 - b^2 has degree 2
    # (v_T = -(-1)^|T|), and any weight-2 face (no S-point inside) is a dual for
    # K = -1.  Both are still checked by verify_b3.
    sup = [T for T in range(1, 1 << n) if bin(T).count("1") % 3 == 0 and q[T] == 1]
    if n >= 3 and len(sup) == len([T for T in range(1, 1 << n) if bin(T).count("1") % 3 == 0]):
        v = {T: (-(1 if bin(T).count("1") % 2 == 0 else -1)) % 3 for T in sup}
        return dict(K=0, C=len(sup), rank_K=None, rows_K=None, rank_Km1=None, rows_Km1=None,
                    v=v, w={3: 1}, ranks={}, secs=time.time() - t0)
    L = n if L0 is None else L0
    last_primal, ranks = None, {}
    while L >= 3:
        left = timeout - (time.time() - t0)
        if left <= 0:
            raise subprocess.TimeoutExpired("b3", timeout)
        r = solve(q, n, L, left)
        ranks[L - 3] = r["rank"]
        if r["kind"] == "PRIMAL":
            last_primal = (L, r)
            L -= 1
            continue
        if last_primal is None:  # started too low; restart higher
            raise RuntimeError("L0 below threshold")
        K = L - 2
        return dict(K=K, C=r["C"], rank_K=last_primal[1]["rank"], rows_K=last_primal[1]["R"],
                    rank_Km1=r["rank"], rows_Km1=r["R"], v=last_primal[1]["wit"],
                    w=r["wit"], ranks=ranks, secs=time.time() - t0)
    # L = 2 is always infeasible (degree-1 Q impossible for n >= 2); certify there
    r = solve(q, n, 2, max(1, timeout - (time.time() - t0)))
    assert r["kind"] == "DUAL"
    return dict(K=0, C=r["C"], rank_K=last_primal[1]["rank"], rows_K=last_primal[1]["R"],
                rank_Km1=r["rank"], rows_Km1=r["R"], v=last_primal[1]["wit"], w=r["wit"],
                ranks=ranks, secs=time.time() - t0)
