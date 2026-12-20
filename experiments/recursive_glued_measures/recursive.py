"""Recursive glued-flat dual measures across derivative slices.

Every combination is an F3 linear combination. Overlapping supports add in
F3. Face parity over F2 is recorded only as a control and is never treated
as an F3 moment constraint. Folding uses active shifts with q(a) = 1.
"""
from collections import defaultdict

from core import active_shifts, derivative, polar_rank, popcount
from exact import best_combination, check_certificate, combine_measures, f2_parity_measure
from flats import alternating_measure, enumerate_linear_zero_flats, flat_dimension


def fold_along_shift(q, a, mu):
    """Push a measure on a derivative slice onto Z(q).

    If D_a q(x) = 0 and q(a) = 1, exactly one of x and x+a is a zero of q.
    Weights that land on the same zero add in F3.
    """
    if q[a] != 1:
        raise ValueError("folding is defined for active shifts")
    folded = defaultdict(int)
    for x, weight in mu.items():
        weight %= 3
        if weight == 0:
            continue
        if q[x] == 0:
            target = x
        elif q[x ^ a] == 0:
            target = x ^ a
        else:
            return None
        folded[target] = (folded[target] + weight) % 3
    return {x: w for x, w in folded.items() if w % 3}


def fold_along_chain(q, shifts, mu):
    """Fold a measure through a chain of derivatives back to Z(q)."""
    current_q = q
    tables = [q]
    for a in shifts:
        current_q = derivative(current_q, a)
        tables.append(current_q)
    folded = mu
    for depth in range(len(shifts), 0, -1):
        a = shifts[depth - 1]
        host = tables[depth - 1]
        folded = fold_along_shift(host, a, folded)
        if folded is None:
            return None
    return folded


def _unique_atoms(atoms, cap):
    unique = []
    seen = set()
    for atom in atoms:
        if not atom or atom.get(0, 0) % 3 == 0:
            continue
        key = tuple(sorted((x, w % 3) for x, w in atom.items() if w % 3))
        if key in seen:
            continue
        seen.add(key)
        unique.append(atom)
        if len(unique) >= cap:
            break
    return unique


def flat_atoms(q, n, flat_cap=800, atom_cap=120):
    atoms = []
    flats = enumerate_linear_zero_flats(q, n, cap=flat_cap)
    # Prefer larger flats first so the atom budget keeps the strongest pieces.
    ranked = sorted(flats, key=lambda span: -len(span))
    for span in ranked:
        if len(span) <= 1:
            continue
        atoms.append(alternating_measure(span))
    return _unique_atoms(atoms, atom_cap), flats


def high_rank_active_shifts(q, n, limit):
    """Control selector: largest polar rank first. Not the default."""
    scored = []
    for a in active_shifts(q):
        scored.append((polar_rank(q, n, a), popcount(a), a))
    scored.sort(reverse=True)
    return [a for _, _, a in scored[:limit]]


def high_origin_active_shifts(q, n, limit, origin_fn):
    """Default selector: largest derivative origin degree first.

    Polar rank is recorded only as a side statistic. On e1+e2+e3 the
    high-rank slices need not be the high-o slices.
    """
    scored = []
    for a in active_shifts(q):
        scored.append((origin_fn(a), polar_rank(q, n, a), popcount(a), a))
    scored.sort(reverse=True)
    return [a for _, _, _, a in scored[:limit]], scored


def derivative_slice_atoms(
    q, n, depth, shift_limit=6, flat_cap=240, atom_cap=120, shift_selector=None
):
    """Folded alternating measures from derivative slices up to `depth`.

    `shift_selector(host, n, limit)` returns the active shifts to expand.
    The default keeps the older high-rank order only when no selector is
    supplied; `run.py` passes a high-o selector.
    """
    if depth <= 0:
        return []
    if shift_selector is None:
        shift_selector = high_rank_active_shifts
    atoms = []
    frontier = [(q, tuple())]
    for _level in range(depth):
        next_frontier = []
        for host, chain in frontier:
            limit = shift_limit if not chain else max(3, shift_limit // 2)
            shifts = shift_selector(host, n, limit)
            for a in shifts:
                child = derivative(host, a)
                next_chain = chain + (a,)
                flats = enumerate_linear_zero_flats(child, n, cap=flat_cap)
                ranked = sorted(flats, key=lambda span: -len(span))
                for span in ranked:
                    if len(span) <= 1:
                        continue
                    mu = alternating_measure(span)
                    folded = fold_along_chain(q, next_chain, mu)
                    if folded is not None:
                        atoms.append(folded)
                next_frontier.append((child, next_chain))
        frontier = next_frontier
    return _unique_atoms(atoms, atom_cap)


def f2_union_control(q, n, flats, cutoff):
    """Control: weight-1 union of zero flats, checked as an F3 measure."""
    points = set()
    for span in flats:
        points.update(span)
    mu = f2_parity_measure(points)
    ok, msg = check_certificate(q, n, cutoff, mu)
    return {
        "support": len(mu),
        "cutoff": cutoff,
        "accepted": ok,
        "message": msg,
    }


def recursive_certificate(q, n, depth, cutoff_max=None, atom_cap=120, shift_selector=None):
    """Build the best verified F3 dual up to the given recursive depth."""
    if cutoff_max is None:
        cutoff_max = n
    base_atoms, flats = flat_atoms(q, n, atom_cap=atom_cap)
    atoms = list(base_atoms)
    slice_counts = {0: len(base_atoms)}
    for level in range(1, depth + 1):
        extra = derivative_slice_atoms(
            q, n, level, atom_cap=atom_cap, shift_selector=shift_selector
        )
        slice_counts[level] = len(extra)
        atoms.extend(extra)
    atoms = _unique_atoms(atoms, atom_cap * (depth + 1))
    cutoff, mu, lam = best_combination(q, n, atoms, cutoff_max)
    result = {
        "depth": depth,
        "atoms": len(atoms),
        "slice_counts": slice_counts,
        "cutoff": cutoff,
        "support": 0 if mu is None else len(mu),
        "mu": mu,
        "lambda": lam,
        "flats": len(flats),
        "verified": False,
        "tamper_rejected": False,
    }
    if mu is not None and cutoff >= 0:
        ok, msg = check_certificate(q, n, cutoff, mu)
        result["verified"] = ok
        result["check_message"] = msg
        if ok:
            tampered = dict(mu)
            tampered[0] = (tampered.get(0, 0) + 1) % 3
            bad, _ = check_certificate(q, n, cutoff, tampered)
            result["tamper_rejected"] = not bad
    # F2 control at the same cutoff the F3 combination achieved, or 0.
    control_cutoff = max(cutoff, 0)
    result["f2_control"] = f2_union_control(q, n, flats[:40], control_cutoff)
    return result


def separator_active_stats(q, separator):
    """Count active shifts and those with P(a) != 0."""
    active = active_shifts(q)
    visible = [a for a in active if separator[a] % 3 != 0]
    return {
        "active": len(active),
        "separator_nonzero_active": len(visible),
        "separator_support": sum(1 for v in separator if v % 3),
    }
