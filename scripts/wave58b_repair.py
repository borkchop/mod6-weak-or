#!/usr/bin/env python3
"""Exact local repair for Wave 58B near-miss matching-vector families.

When simulated annealing leaves at most ten ordered off-diagonal zeros, freeze
the clean core and solve the free pairs with OR-Tools CP-SAT. A feasible
solution with zero bad pairs is a repaired matching-vector family.

This module does not share code with the C++ engine.
"""

from __future__ import annotations

import argparse
from pathlib import Path

from ortools.sat.python import cp_model


def load_txt(path: Path) -> tuple[int, list[list[int]], list[list[int]]]:
    lines = path.read_text(encoding="utf-8").strip().splitlines()
    n, m = map(int, lines[0].split())
    u = [list(map(int, lines[1 + i].split())) for i in range(m)]
    v = [list(map(int, lines[1 + m + i].split())) for i in range(m)]
    return n, u, v


def save_txt(path: Path, u: list[list[int]], v: list[list[int]]) -> None:
    n = len(u[0])
    lines = [f"{n} {len(u)}"]
    for row in u:
        lines.append(" ".join(str(int(x) % 6) for x in row))
    for row in v:
        lines.append(" ".join(str(int(x) % 6) for x in row))
    path.write_text("\n".join(lines) + "\n", encoding="utf-8")


def ip_mod(a: list[int], b: list[int]) -> int:
    return sum(x * y for x, y in zip(a, b)) % 6


def bad_pairs(u: list[list[int]], v: list[list[int]]) -> list[tuple[int, int]]:
    m = len(u)
    out = []
    for i in range(m):
        if ip_mod(u[i], v[i]) != 0:
            out.append((i, i))
        for j in range(m):
            if i != j and ip_mod(u[i], v[j]) == 0:
                out.append((i, j))
    return out


def conflict_indices(pairs: list[tuple[int, int]]) -> list[int]:
    idx = set()
    for i, j in pairs:
        idx.add(i)
        idx.add(j)
    return sorted(idx)


def expand_neighborhood(
    u: list[list[int]],
    v: list[list[int]],
    core: list[int],
    extra: int,
) -> list[int]:
    m = len(u)
    free = set(core)
    if extra <= 0:
        return sorted(free)
    scores = []
    for j in range(m):
        if j in free:
            continue
        hit = 0
        for i in core:
            if ip_mod(u[i], v[j]) == 0 or ip_mod(u[j], v[i]) == 0:
                hit += 2
            elif ip_mod(u[i], v[j]) in (2, 3, 4) or ip_mod(u[j], v[i]) in (2, 3, 4):
                hit += 1
        scores.append((hit, j))
    scores.sort(reverse=True)
    for _, j in scores[:extra]:
        free.add(j)
    return sorted(free)


def _contrib(model, var, coeff: int, tag: str):
    table = [((x * coeff) % 6) for x in range(6)]
    out = model.NewIntVar(0, 5, tag)
    model.AddElement(var, table, out)
    return out


def _dot_mod_var_const(model, left_vars, const_right, n, tag):
    parts = [_contrib(model, left_vars[k], int(const_right[k]), f"{tag}_c{k}") for k in range(n)]
    total = model.NewIntVar(0, 5 * n, f"s_{tag}")
    model.Add(total == sum(parts))
    return total


def _dot_mod_const_var(model, const_left, right_vars, n, tag):
    parts = []
    for k in range(n):
        table = [((int(const_left[k]) * y) % 6) for y in range(6)]
        out = model.NewIntVar(0, 5, f"{tag}_c{k}")
        model.AddElement(right_vars[k], table, out)
        parts.append(out)
    total = model.NewIntVar(0, 5 * n, f"s_{tag}")
    model.Add(total == sum(parts))
    return total


def _dot_mod_vars(model, left, right, n, tag):
    products = []
    for k in range(n):
        p = model.NewIntVar(0, 25, f"p_{tag}_{k}")
        model.AddMultiplicationEquality(p, [left[k], right[k]])
        products.append(p)
    total = model.NewIntVar(0, 25 * n, f"s_{tag}")
    model.Add(total == sum(products))
    return total


def repair_cpsat(
    u: list[list[int]],
    v: list[list[int]],
    free: list[int],
    time_limit_s: float = 12.0,
) -> tuple[str, list[list[int]] | None, list[list[int]] | None]:
    n = len(u[0])
    m = len(u)
    frozen = [i for i in range(m) if i not in set(free)]
    model = cp_model.CpModel()
    Uvar: dict[int, list] = {}
    Vvar: dict[int, list] = {}
    for i in free:
        Uvar[i] = [model.NewIntVar(0, 5, f"u_{i}_{k}") for k in range(n)]
        Vvar[i] = [model.NewIntVar(0, 5, f"v_{i}_{k}") for k in range(n)]
        # Mild warm start: keep the near-miss coordinates as a hint.
        for k in range(n):
            model.AddHint(Uvar[i][k], u[i][k])
            model.AddHint(Vvar[i][k], v[i][k])

    def left_of(i: int):
        return Uvar[i] if i in Uvar else u[i]

    def right_of(i: int):
        return Vvar[i] if i in Vvar else v[i]

    # Diagonals of free pairs.
    for i in free:
        total = _dot_mod_vars(model, Uvar[i], Vvar[i], n, f"diag_{i}")
        model.AddModuloEquality(0, total, 6)

    # Free vs frozen, both orientations.
    for i in free:
        for j in frozen:
            t1 = _dot_mod_var_const(model, Uvar[i], v[j], n, f"fz_uv_{i}_{j}")
            r1 = model.NewIntVar(0, 5, f"r_fz_uv_{i}_{j}")
            model.AddModuloEquality(r1, t1, 6)
            model.Add(r1 != 0)
            t2 = _dot_mod_const_var(model, u[j], Vvar[i], n, f"fz_vu_{j}_{i}")
            r2 = model.NewIntVar(0, 5, f"r_fz_vu_{j}_{i}")
            model.AddModuloEquality(r2, t2, 6)
            model.Add(r2 != 0)

    # Free vs free off-diagonal.
    for a, i in enumerate(free):
        for j in free[a + 1 :]:
            t1 = _dot_mod_vars(model, Uvar[i], Vvar[j], n, f"ff_{i}_{j}")
            r1 = model.NewIntVar(0, 5, f"r_ff_{i}_{j}")
            model.AddModuloEquality(r1, t1, 6)
            model.Add(r1 != 0)
            t2 = _dot_mod_vars(model, Uvar[j], Vvar[i], n, f"ff_{j}_{i}")
            r2 = model.NewIntVar(0, 5, f"r_ff_{j}_{i}")
            model.AddModuloEquality(r2, t2, 6)
            model.Add(r2 != 0)

    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = float(time_limit_s)
    solver.parameters.num_search_workers = 4
    status = solver.Solve(model)
    name = solver.StatusName(status)
    if status not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        return name, None, None
    nu = [row[:] for row in u]
    nv = [row[:] for row in v]
    for i in free:
        nu[i] = [int(solver.Value(Uvar[i][k])) for k in range(n)]
        nv[i] = [int(solver.Value(Vvar[i][k])) for k in range(n)]
    return name, nu, nv


def _restore_diag(u_row, v_row) -> bool:
    n = len(u_row)
    if ip_mod(u_row, v_row) == 0:
        return True
    r = ip_mod(u_row, v_row)
    for k in range(n):
        coef = u_row[k]
        if not coef:
            continue
        for nv in range(6):
            old = v_row[k]
            if (r + (nv - old) * coef) % 6 == 0:
                v_row[k] = nv
                return True
    return ip_mod(u_row, v_row) == 0


def repair_hamming(u, v, rounds: int = 40) -> tuple[list[list[int]], list[list[int]], int]:
    """Exact 1-coordinate manifold descent on the current conflict set."""
    u = [row[:] for row in u]
    v = [row[:] for row in v]
    n = len(u[0])
    m = len(u)

    G = [[ip_mod(u[i], v[j]) for j in range(m)] for i in range(m)]

    def energy() -> int:
        bad = 0
        for i in range(m):
            for j in range(m):
                if i != j and G[i][j] == 0:
                    bad += 1
        return bad

    def refresh_cross(i: int) -> None:
        for j in range(m):
            G[i][j] = ip_mod(u[i], v[j])
            G[j][i] = ip_mod(u[j], v[i])

    best = energy()
    for _ in range(rounds):
        improved = False
        pairs = [(i, j) for i, j in bad_pairs(u, v) if i != j]
        free = conflict_indices(pairs) or list(range(m))
        for i in free:
            for side in (0, 1):
                row = u[i] if side == 0 else v[i]
                for k in range(n):
                    old = row[k]
                    for nv in range(6):
                        if nv == old:
                            continue
                        saved_u = u[i][:]
                        saved_v = v[i][:]
                        row[k] = nv
                        if not _restore_diag(u[i], v[i]):
                            u[i] = saved_u
                            v[i] = saved_v
                            continue
                        refresh_cross(i)
                        e = energy()
                        if e < best:
                            best = e
                            improved = True
                            if best == 0:
                                return u, v, 0
                        else:
                            u[i] = saved_u
                            v[i] = saved_v
                            refresh_cross(i)
                            row = u[i] if side == 0 else v[i]
        if not improved:
            break
    return u, v, best


def repair_file(
    src: Path,
    dst: Path,
    max_bad: int = 10,
    neighborhood: int = 2,
    time_limit_s: float = 12.0,
) -> dict:
    n, u, v = load_txt(src)
    pairs = bad_pairs(u, v)
    rec = {
        "src": str(src),
        "n": n,
        "M": len(u),
        "bad_before": len([p for p in pairs if p[0] != p[1]]),
        "status": "SKIP",
    }
    if rec["bad_before"] == 0 and all(ip_mod(u[i], v[i]) == 0 for i in range(len(u))):
        rec["status"] = "ALREADY_VALID"
        save_txt(dst, u, v)
        return rec
    if rec["bad_before"] > max_bad:
        rec["status"] = "TOO_MANY_BAD"
        return rec
    hu, hv, hbad = repair_hamming(u, v)
    rec["hamming_bad"] = hbad
    if hbad == 0:
        save_txt(dst, hu, hv)
        rec["status"] = "HAMMING"
        rec["saved"] = str(dst)
        rec["repaired"] = True
        rec["bad_after"] = 0
        return rec
    u, v = hu, hv
    pairs = bad_pairs(u, v)
    rec["bad_before"] = len([p for p in pairs if p[0] != p[1]])
    core = conflict_indices(pairs)
    # Grow the free set until CP-SAT is feasible or the neighborhood cap is hit.
    last_status = "SKIP"
    nu = nv = None
    free = core
    for extra in range(0, neighborhood + 1):
        free = expand_neighborhood(u, v, core, extra)
        status, nu, nv = repair_cpsat(u, v, free, time_limit_s=time_limit_s)
        last_status = status
        rec.setdefault("attempts", []).append({"extra": extra, "free": free, "status": status})
        if nu is not None:
            break
        if status == "INFEASIBLE":
            continue
    rec["free"] = free
    rec["status"] = last_status
    if nu is None:
        return rec
    after = bad_pairs(nu, nv)
    rec["bad_after"] = len([p for p in after if p[0] != p[1]])
    if rec["bad_after"] == 0 and all(ip_mod(nu[i], nv[i]) == 0 for i in range(len(nu))):
        save_txt(dst, nu, nv)
        rec["saved"] = str(dst)
        rec["repaired"] = True
    else:
        rec["repaired"] = False
    return rec


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("src")
    ap.add_argument("dst")
    ap.add_argument("--max-bad", type=int, default=10)
    ap.add_argument("--neighborhood", type=int, default=2)
    ap.add_argument("--time", type=float, default=12.0)
    args = ap.parse_args()
    rec = repair_file(
        Path(args.src),
        Path(args.dst),
        max_bad=args.max_bad,
        neighborhood=args.neighborhood,
        time_limit_s=args.time,
    )
    print(rec)


if __name__ == "__main__":
    main()
