"""Shared Wave 11A helpers: engine, o-maps, and B_D structure."""
from __future__ import annotations

from collections import Counter, defaultdict
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parent
ART = ROOT / "artifacts"
ENGINE = Path("/tmp/wave11a_engine")


def compile_engine() -> None:
    subprocess.run(
        [
            "g++",
            "-O3",
            "-std=c++17",
            "-march=native",
            "-fopenmp",
            "-o",
            str(ENGINE),
            str(ROOT / "engine.cpp"),
        ],
        check=True,
    )


def write_q(path: Path, q: str) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(q)


def run_omap(n: int, qpath: Path, dump: Path | None = None, timeout: int = 60) -> dict:
    cmd = [str(ENGINE), "omap", str(n), str(qpath)]
    if dump is not None:
        dump.parent.mkdir(parents=True, exist_ok=True)
        cmd.append(str(dump))
    p = subprocess.run(cmd, text=True, capture_output=True, timeout=timeout)
    if p.returncode != 0:
        raise RuntimeError(p.stderr or p.stdout)
    lines = [ln for ln in p.stdout.splitlines() if ln.strip()]
    parts = lines[0].split()
    rec = {parts[i]: int(parts[i + 1]) for i in range(0, len(parts), 2)}
    hist = {}
    for tok in lines[1].split()[1:]:
        k, v = tok.split(":")
        hist[int(k)] = int(v)
    d_empty = int(lines[2].split()[1])
    bsize = {}
    for tok in lines[3].split()[1:]:
        k, v = tok.split(":")
        bsize[int(k)] = int(v)
    rec["hist"] = hist
    rec["d_empty"] = d_empty
    rec["bsize"] = bsize
    rec["raw"] = p.stdout
    return rec


def load_dump(path: Path) -> list[tuple[int, int, int]]:
    rows = []
    for line in path.read_text().splitlines()[1:]:
        x, o, wt = map(int, line.split())
        rows.append((x, o, wt))
    return rows


def f2_rank(vecs: list[int]) -> int:
    basis: list[int] = []
    for v in vecs:
        y = v
        for b in basis:
            y = min(y, y ^ b)
        if y:
            basis.append(y)
            basis.sort(reverse=True)
    return len(basis)


def weight_determined(rows: list[tuple[int, int, int]]) -> bool:
    seen: dict[int, int] = {}
    for _, o, wt in rows:
        if wt in seen and seen[wt] != o:
            return False
        seen[wt] = o
    return True


def bset(rows: list[tuple[int, int, int]], n: int, D: int) -> list[int]:
    cap = n - D - 1
    return [x for x, o, _ in rows if o <= cap]


def analyze_B(rows: list[tuple[int, int, int]], n: int, D: int) -> dict:
    B = bset(rows, n, D)
    out = {
        "D": D,
        "size": len(B),
        "has0": int(0 in B),
        "aff_rank": 0,
        "weight_shell": 1,
        "coset": 0,
        "weights": "",
    }
    if not B:
        out["weight_shell"] = 1
        return out
    wts = Counter(x.bit_count() for x in B)
    out["weights"] = ",".join(f"{w}:{wts[w]}" for w in sorted(wts))
    base = 0 if 0 in B else B[0]
    out["aff_rank"] = f2_rank([x ^ base for x in B])
    by_wt: dict[int, list[int]] = defaultdict(list)
    cap = n - D - 1
    for _, o, wt in rows:
        by_wt[wt].append(o)
    shell = True
    for os in by_wt.values():
        flags = [o <= cap for o in os]
        if any(flags) and not all(flags):
            shell = False
            break
    out["weight_shell"] = int(shell)
    if len(B) <= 220:
        S = set(B)
        V = [x ^ base for x in B]
        SV = set(V)
        out["coset"] = int(all((a ^ b) in SV for a in V for b in V))
        out["has0"] = int(0 in S)
    else:
        out["coset"] = -1
    return out


def hist_text(hist: dict[int, int]) -> str:
    return ",".join(f"{k}:{hist[k]}" for k in sorted(hist))


def bsize_text(bsize: dict[int, int], n: int) -> str:
    return ",".join(f"{D}:{bsize[D]}" for D in range(n // 2, n))
