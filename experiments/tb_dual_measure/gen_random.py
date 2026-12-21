"""Random degree-d F2 polynomials q with q(0)=0 (each monomial of degree
1..d kept with probability 1/2; at least one degree-d monomial)."""
import random, sys
from itertools import combinations
N, d, count, seed = map(int, sys.argv[1:5])
rng = random.Random(seed)
mons = [sum(1 << i for i in c) for k in range(1, d + 1) for c in combinations(range(N), k)]
for _ in range(count):
    while True:
        q = [m for m in mons if rng.random() < 0.5]
        if any(bin(m).count("1") == d for m in q):
            break
    print(" ".join(map(str, q)))
