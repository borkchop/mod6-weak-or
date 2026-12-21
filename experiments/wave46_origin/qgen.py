"""Block-symmetric binary ANF generator.

usage: qgen.py b1,b2,... TERM [TERM ...]
A TERM is a digit string a1a2...am meaning prod_i e_{a_i}(block i) (census notation).
Prints the XOR of the terms as comma-separated hex monomial masks (o3 input format).
"""
import sys
from itertools import combinations
from functools import reduce

blocks = [int(t) for t in sys.argv[1].split(',')]
offs = [sum(blocks[:i]) for i in range(len(blocks))]
acc = set()
for term in sys.argv[2:]:
    a = [int(c) for c in term]
    assert len(a) == len(blocks)
    parts = [[sum(1 << (offs[i] + j) for j in c) for c in combinations(range(blocks[i]), a[i])] for i in range(len(blocks))]
    monos = reduce(lambda xs, ys: [x | y for x in xs for y in ys], parts, [0])
    acc ^= set(monos)
print(','.join('%x' % m for m in sorted(acc, key=lambda m: (bin(m).count('1'), m))) or '-')
