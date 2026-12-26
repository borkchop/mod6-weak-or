#!/usr/bin/env python3
"""Orbit census for C5, the verified commuting Z2, and D5."""
from __future__ import annotations

import json
import os
from collections import Counter

import c5_lib as c
import gf2mat as g

HERE = os.path.dirname(os.path.abspath(__file__))

# Verified commuting involution: sigma0 then sandwich(4958, 4958, 4958).
Z = 4958
J = 29802


def tr(m: int) -> int:
    return g.transpose(m)


def z2(term):
    U, V, W = term
    s = (tr(V), tr(U), tr(W))
    P = Q = R = Z
    return (
        g.mul(g.mul(g.inv(tr(P)), s[0]), tr(Q)),
        g.mul(g.mul(g.inv(tr(Q)), s[1]), tr(R)),
        g.mul(g.mul(P, s[2]), g.inv(R)),
    )


def orbit_under(term, gens):
    seen = {term}
    stack = [term]
    while stack:
        cur = stack.pop()
        for gen in gens:
            nxt = gen(cur)
            if nxt not in seen:
                seen.add(nxt)
                stack.append(nxt)
    return seen


def main():
    # Sample random terms for orbit-size distribution; exact fixed-term counts
    # are exhaustive over the 3375 C5-fixed terms.
    import random

    rng = random.Random(1)
    gens_c5 = [lambda t: c.act_term(t, c.T)]
    gens_z = gens_c5 + [z2]
    gens_d5 = gens_c5 + [lambda t: c.act_term(t, J)]

    def sample(gens, n=4000):
        ctr = Counter()
        for _ in range(n):
            t = (rng.randrange(1, 65536), rng.randrange(1, 65536), rng.randrange(1, 65536))
            ctr[len(orbit_under(t, gens))] += 1
        return dict(sorted(ctr.items()))

    fixed = c.fixed_terms()
    z_fixed = [t for t in fixed if z2(t) == t]
    d5_fixed = [t for t in fixed if c.act_term(t, J) == t]
    # D5 orbits of C5-fixed terms
    d5_sizes = Counter()
    seen = set()
    fixed_set = set(fixed)
    for t in fixed:
        if t in seen:
            continue
        orb = orbit_under(t, gens_d5)
        d5_sizes[len(orb)] += 1
        seen |= orb & fixed_set

    # Verify generators
    probe = (0x8421, 0x1234, 0x00FF)
    report = {
        "z2_matrix": Z,
        "z2_order2": z2(z2(probe)) == probe,
        "z2_commutes": z2(c.act_term(probe)) == c.act_term(z2(probe)),
        "z2_inverts": z2(c.act_term(probe)) == c.act_term(z2(probe), c.TINV),
        "d5_J": J,
        "d5_J_order2": g.mul(J, J) == g.identity(),
        "d5_inverts_T": g.conj(J, g.inv(J), c.T) == c.TINV,
        "c5_fixed_terms": len(fixed),
        "c5_and_z2_fixed_terms": len(z_fixed),
        "c5_and_d5_fixed_terms": len(d5_fixed),
        "d5_orbits_of_c5_fixed_by_size": dict(sorted(d5_sizes.items())),
        "sample_orbit_sizes_c5": sample(gens_c5),
        "sample_orbit_sizes_c5z2": sample(gens_z),
        "sample_orbit_sizes_d5": sample(gens_d5),
        "z2_preserves_c5_fixed_set": all(z2(t) in set(fixed) for t in fixed),
    }
    os.makedirs(os.path.join(HERE, "logs"), exist_ok=True)
    path = os.path.join(HERE, "logs", "orbit_census.json")
    with open(path, "w") as f:
        json.dump(report, f, indent=2)
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
