"""Subprocess wrappers around the Wave 5B F3 engine. Hard 180s cap."""
from __future__ import annotations

from pathlib import Path
import signal
import subprocess
import time

from families import bits

ROOT = Path(__file__).resolve().parent
ENGINE = Path("/tmp/wave5b_engine")
TIMEOUT = 180


class Timeout(Exception):
    pass


def alarm_handler(signum, frame):
    raise Timeout("hard 180s timeout")


def compile_engine() -> None:
    src = ROOT / "engine.cpp"
    subprocess.run(
        ["g++", "-O3", "-std=c++17", "-fopenmp", "-o", str(ENGINE), str(src)],
        check=True,
    )


def run_engine(args, q, timeout=TIMEOUT) -> str:
    qbits = bits(q) if isinstance(q, list) else q
    signal.signal(signal.SIGALRM, alarm_handler)
    signal.alarm(timeout)
    t0 = time.time()
    try:
        p = subprocess.run(
            [str(ENGINE), *args],
            input=qbits,
            text=True,
            capture_output=True,
            timeout=timeout,
        )
    except subprocess.TimeoutExpired as exc:
        raise Timeout(f"engine {args} exceeded {timeout}s") from exc
    finally:
        signal.alarm(0)
    if p.returncode != 0:
        raise RuntimeError(f"engine {args} rc={p.returncode} {p.stderr} t={time.time()-t0:.3f}")
    return p.stdout


def stats(q):
    n = len(q).bit_length() - 1
    line = run_engine(["stats", str(n)], q).strip()
    rec = {}
    for part in line.split():
        k, v = part.split("=")
        rec[k] = int(v)
    return rec


def can_sep(q, K) -> bool:
    n = len(q).bit_length() - 1
    return run_engine(["can", str(n), str(K)], q).strip() == "1"


def exact_o(q, sep_out=False):
    n = len(q).bit_length() - 1
    out = run_engine(["exacto", str(n)], q).splitlines()
    o = int(out[0].split()[0])
    sep = [int(c) for c in out[1].strip()] if sep_out else None
    return (o, sep) if sep_out else o


def extract_dual(q, k):
    n = len(q).bit_length() - 1
    if n > 16:
        raise RuntimeError("dual extraction capped at N<=16")
    out = run_engine(["dual", str(n), str(k)], q)
    supp = []
    for line in out.splitlines()[1:]:
        if not line.strip():
            continue
        x, w = map(int, line.split())
        supp.append((x, w))
    return supp


def sq1(q):
    n = len(q).bit_length() - 1
    out = run_engine(["sq1", str(n)], q).splitlines()
    status = out[0].strip()
    coeff = None
    if status == "SAT" and len(out) > 1:
        coeff = [int(x) for x in out[1].split()]
    return status, coeff


def sq2(q, timeout=TIMEOUT):
    n = len(q).bit_length() - 1
    out = run_engine(["sq2", str(n)], q, timeout=timeout).splitlines()
    status = out[0].split()[0]
    return status, out
