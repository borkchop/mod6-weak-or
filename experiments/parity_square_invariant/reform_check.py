#!/usr/bin/env python3
"""Check of the identity b(T) = P(T) + (2-|T|) s(T) for every degree-<=2 b with
b(0)=0 (s_i = b({i}), p_ij = b({i,j}), P(T) = sum of p over pairs in T), on
2000 random b at N = 8 over all 256 T.  The tampered formula (coefficient
(1-|T|) instead of (2-|T|)) must fail.  Also checks the graph form on E:
b(T) = -e(T) - C(|T|,2) + (2-|T|) s(T)  (mod 3), with p_ij = +1 on G, -1 off G,
when every p_ij is nonzero."""
import itertools
import random
import signal
import sys
from math import comb


def main():
    signal.alarm(60)
    rng = random.Random(1)
    N = 8
    pairs = list(itertools.combinations(range(N), 2))
    bad_true = bad_tamper = graph_checked = 0
    for it in range(2000):
        a1 = [rng.randrange(3) for _ in range(N)]
        if it % 2:  # build b from a +-1 pair labelling p and s = a1
            a2 = {pr: (rng.choice((1, 2)) - a1[pr[0]] - a1[pr[1]]) % 3 for pr in pairs}
        else:
            a2 = {pr: rng.randrange(3) for pr in pairs}
        b = lambda T: (sum(a1[i] for i in T) + sum(a2[pr] for pr in itertools.combinations(T, 2))) % 3
        s = a1
        p = {pr: b(pr) for pr in pairs}
        for mask in range(1 << N):
            T = [i for i in range(N) if mask >> i & 1]
            P = sum(p[pr] for pr in itertools.combinations(T, 2))
            st = sum(s[i] for i in T)
            if (P + (2 - len(T)) * st - b(T)) % 3:
                bad_true += 1
            if (P + (1 - len(T)) * st - b(T)) % 3 == 0 and st % 3:
                pass
            elif (P + (1 - len(T)) * st - b(T)) % 3:
                bad_tamper += 1
            if all(p[pr] for pr in pairs):
                e = sum(1 for pr in itertools.combinations(T, 2) if p[pr] == 1)
                assert (-e - comb(len(T), 2) + (2 - len(T)) * st - b(T)) % 3 == 0
                graph_checked += 1
    print(f"identity mismatches: {bad_true} (must be 0); tampered-formula mismatches: {bad_tamper} (must be > 0);"
          f" graph-form checks: {graph_checked}")
    assert bad_true == 0 and bad_tamper > 0


if __name__ == "__main__":
    sys.exit(main())
