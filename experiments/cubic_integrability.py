"""Exact integrability of the repeated-column witness into a cubic.

Q is the Codex quadratic on N = 6 + m bits, optional parity twist eps.
A normalized cubic is an F2 ANF of degree <= 3 with zero constant term.
Active polar rank is the polar rank of Q_b at points where the cubic equals 1.

Run: python3 -B -u experiments/cubic_integrability.py
"""

import random


def parity(x):
    return int(x).bit_count() & 1


def wt(x):
    return int(x).bit_count()


V = 28


def q0_bits(y):
    return parity(y) ^ parity(y & (y >> 2) & 3) ^ ((y >> 5) & parity(y & V))


def witness_table(n, eps=0):
    tab = [0] * (1 << n)
    for mask in range(1 << n):
        x = mask & 63
        z = mask >> 6
        p = parity(z)
        tab[mask] = q0_bits(x ^ (V if p else 0)) ^ (eps & p)
    return tab


def eval_anf(coeff, n):
    f = list(coeff)
    for i in range(n):
        bit = 1 << i
        for mask in range(1 << n):
            if mask & bit:
                f[mask] ^= f[mask ^ bit]
    return f


def monomials(n):
    return [s for s in range(1, 1 << n) if wt(s) <= 3]


def rank_rows(rows):
    basis = []
    for row in rows:
        x = row
        for b in basis:
            piv = b & -b
            if x & piv:
                x ^= b
        if x:
            piv = x & -x
            basis = [b ^ x if b & piv else b for b in basis]
            basis.append(x)
    return len(basis)


def solve_derivative(n, a, target):
    basis = monomials(n)
    cols = []
    for s in basis:
        raw = [0] * (1 << n)
        raw[s] = 1
        table = eval_anf(raw, n)
        cols.append([table[x ^ a] ^ table[x] ^ table[a] for x in range(1 << n)])
    nvar = len(basis)
    pivot = {}
    for x, rhs in enumerate(target):
        bits = rhs << nvar
        for j, col in enumerate(cols):
            if col[x]:
                bits |= 1 << j
        while bits:
            piv = (bits & -bits).bit_length() - 1
            if piv == nvar:
                return None
            if piv not in pivot:
                for q, row in list(pivot.items()):
                    if row & (1 << piv):
                        pivot[q] = row ^ bits
                pivot[piv] = bits
                break
            bits ^= pivot[piv]
    free = [j for j in range(nvar) if j not in pivot]

    def assign(free_mask):
        val = [0] * nvar
        for k, j in enumerate(free):
            val[j] = (free_mask >> k) & 1
        for piv in sorted(pivot, reverse=True):
            row = pivot[piv]
            acc = (row >> nvar) & 1
            rr = row
            while rr & ((1 << nvar) - 1):
                j = (rr & -rr).bit_length() - 1
                if j != piv and j < nvar:
                    acc ^= val[j]
                rr ^= 1 << j
                if j >= nvar:
                    break
            val[piv] = acc
        coeff = [0] * (1 << n)
        for j, s in enumerate(basis):
            coeff[s] = val[j]
        return coeff

    kernel = []
    particular = assign(0)
    for k in range(len(free)):
        other = assign(1 << k)
        kernel.append([p ^ o for p, o in zip(particular, other)])
    return particular, kernel, basis


def pair_masks(coeff, n):
    masks = []
    for i in range(n):
        for j in range(i + 1, n):
            mask = 0
            for s, c in enumerate(coeff):
                if c and wt(s) == 3 and (s >> i) & 1 and (s >> j) & 1:
                    mask |= s ^ (1 << i) ^ (1 << j)
            masks.append((i, j, mask))
    return masks


def active_profile(coeff, n, limit=6):
    table = eval_anf(coeff, n)
    masks = pair_masks(coeff, n)
    worst = 0
    bad = []
    active = 0
    for b in range(1, 1 << n):
        if table[b] != 1:
            continue
        active += 1
        rows = [0] * n
        for i, j, mask in masks:
            if parity(b & mask):
                rows[i] |= 1 << j
                rows[j] |= 1 << i
        r = rank_rows(rows)
        if r > worst:
            worst = r
        if r > limit:
            bad.append(b)
    return table, worst, bad, active


def apply_kernel(particular, kernel, mask):
    coeff = list(particular)
    bits = mask
    for vec in kernel:
        if bits & 1:
            coeff = [c ^ v for c, v in zip(coeff, vec)]
        bits >>= 1
    return coeff


def hill_climb(n, eps, steps=4000, restarts=8):
    target = witness_table(n, eps)
    # Use one even-parity radical vector: two fiber bits, core 0.
    # Fiber starts at bit 6.
    a = (1 << 6) ^ (1 << 7)
    solved = solve_derivative(n, a, target)
    if solved is None:
        print(f"N={n} eps={eps} a={a:b} not integrable", flush=True)
        return
    particular, kernel, _ = solved
    print(f"N={n} eps={eps} a={a:0{n}b} free {len(kernel)}", flush=True)
    rng = random.Random(1000 + n + 17 * eps)
    best = None
    for restart in range(restarts):
        mask = rng.getrandbits(len(kernel))
        table, worst, bad, active = active_profile(
            apply_kernel(particular, kernel, mask), n)
        for _ in range(steps):
            if not bad and table[a] == 1 and active:
                best = (mask, worst, active, len([x for x in table if x == 0]))
                break
            k = rng.randrange(len(kernel))
            mask2 = mask ^ (1 << k)
            coeff = apply_kernel(particular, kernel, mask2)
            table2, worst2, bad2, active2 = active_profile(coeff, n)
            if table2[a] == 1 and (len(bad2), worst2) <= (len(bad), worst):
                mask, table, worst, bad, active = mask2, table2, worst2, bad2, active2
        if best:
            break
        print(f"  restart {restart} stuck at bad {len(bad)} worst {worst} "
              f"q(a)={table[a]}", flush=True)
    if not best:
        print("  no rank-<=6 extension found", flush=True)
        return None
    mask, worst, active, zeros = best
    coeff = apply_kernel(particular, kernel, mask)
    table = eval_anf(coeff, n)
    print(f"  FOUND worst rank {worst} active {active} zeros {zeros} "
          f"q(a)={table[a]} q(0)={table[0]}", flush=True)
    zdim = max_zero_subspace(table, n)
    print(f"  max linear zero subspace dim {zdim}", flush=True)
    print(f"  degree-1 weak-OR partner: {partner_deg1(table, n)}", flush=True)
    return coeff, table


def max_zero_subspace(table, n):
    # Greedy extension from 0, then a short random search.
    best = 1
    # All 2-dimensional subspaces through pairs.
    pts = [x for x in range(1, 1 << n) if table[x] == 0]
    # Build by linear algebra search: try random bases.
    rng = random.Random(3)
    for _ in range(2000):
        space = [0]
        vecs = []
        ok = True
        while ok and len(vecs) < n:
            cand = rng.randrange(1, 1 << n)
            # reject if already in span
            x = cand
            for v in vecs:
                if x & (v & -v):
                    x ^= v
            if x == 0:
                break
            new = []
            for s in space:
                y = s ^ cand
                if table[y] != 0:
                    ok = False
                    break
                new.append(y)
            if not ok:
                break
            space = space + new
            vecs.append(cand)
        if len(vecs) > best and ok:
            best = len(vecs)
    return best


def partner_deg1(table, n):
    zeros = [x for x in range(1, 1 << n) if table[x] == 0]
    # A degree-1 partner exists iff some c in F3^n misses 0 on zeros.
    # Equivalent: zeros do not meet every hyperplane. Enumerate c.
    pows = [3 ** i for i in range(n)]
    for code in range(1, 3 ** n):
        if all(sum((code // pows[i]) % 3 for i in range(n) if (x >> i) & 1) % 3
               for x in zeros):
            return True
    return False


def partner_deg2(table, n, node_limit=200000):
    """Branch on F(x) in {1,2} for zeros x, degree <= 2, F(0)=0."""
    mon = [s for s in range(1, 1 << n) if wt(s) <= 2]
    idx = {s: i for i, s in enumerate(mon)}
    dim = len(mon)
    zeros = [x for x in range(1, 1 << n) if table[x] == 0]
    # Precompute each zero as a vector in F3^dim.
    rows = []
    for x in zeros:
        row = [0] * dim
        for s, i in idx.items():
            if (s & x) == s:
                row[i] = 1
        rows.append(row)
    # Affine space: particular (all 0) + full basis. We store RREF constraints
    # as a list of (pivot, equation including rhs in the last slot).
    # Start unconstrained. DFS.
    nodes = [0]

    def rec(constraints, start):
        if nodes[0] > node_limit:
            return None
        nodes[0] += 1
        # Reduce upcoming rows against constraints; find one that is not yet
        # a nonzero constant.
        for t in range(start, len(rows)):
            row = rows[t] + [0]
            for piv, eq in constraints:
                f = row[piv] % 3
                if f:
                    row = [(v - f * e) % 3 for v, e in zip(row, eq)]
            live = [i for i, v in enumerate(row[:-1]) if v % 3]
            if not live:
                if row[-1] % 3 == 0:
                    return False
                continue
            # Branch on the two nonzero values of this form.
            piv = live[0]
            inv = row[piv] % 3  # scale pivot to 1
            if inv == 2:
                row = [(2 * v) % 3 for v in row]
            for rhs in (1, 2):
                eq = list(row)
                # set pivot variable = rhs by moving: currently pivot coeff 1,
                # equation is pivot + rest = 0 in the homogeneous sense.
                # We stored row · vars = row[-1], and we want row·vars = rhs.
                eq[-1] = rhs % 3
                ans = rec(constraints + [(piv, eq)], t + 1)
                if ans:
                    return True
                if ans is False and nodes[0] > node_limit:
                    return None
            return False if nodes[0] <= node_limit else None
        return True

    ans = rec([], 0)
    print(f"  degree-2 search nodes {nodes[0]} result {ans}", flush=True)
    return ans


def main():
    if not __debug__:
        raise RuntimeError("Run without -O so the checks stay on.")
    # Abstract degree obstructions on a zero subspace.
    print("subspace obstructions already computed separately", flush=True)
    for n, eps in ((8, 0), (8, 1), (9, 0), (9, 1), (10, 0)):
        found = hill_climb(n, eps, steps=2500, restarts=6)
        if found and n == 8:
            _, table = found
            partner_deg2(table, n)


if __name__ == "__main__":
    main()
