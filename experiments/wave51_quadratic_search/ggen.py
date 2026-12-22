"""Structured binary g (degree <= 2, g(0)=1) for the inverted search at N = 11: writes the non-constant monomial masks
(the constant 1 is implicit) to gfix/<name>.txt for 'sa2 11 2 seed secs fixed:<file>' (F-only annealing, g frozen)."""
import itertools, random, os
HERE = os.path.dirname(os.path.abspath(__file__))
N = 11; rnd = random.Random(3)
def write(name, mons): open(os.path.join(HERE, 'gfix', f'{name}.txt'), 'w').write(' '.join(map(str, sorted(set(mons)))) + '\n')
S = [1 << i for i in range(N)]; P = lambda i, j: (1 << i) | (1 << j)
write('e1+e2', S + [P(i, j) for i, j in itertools.combinations(range(N), 2)])
write('e2', [P(i, j) for i, j in itertools.combinations(range(N), 2)])
write('e1+matching', S + [P(2*i, 2*i+1) for i in range(5)])
write('e1+cycle', S + [P(i, (i+1) % N) for i in range(N)])
# the N=10 witness g, extended by a new variable 10 in three ways
w10 = [1, 2, 4, 8, 18, 20, 32, 36, 48, 64, 65, 96, 128, 264, 384, 514, 520, 528, 768]
write('w10+x10', w10 + [1 << 10]); write('w10+0', w10)
write('w10+x10+edge', w10 + [1 << 10, P(9, 10)])
for t in range(8):
    A = [1 << i for i in range(N) if rnd.random() < 0.7]
    E = [P(i, j) for i, j in itertools.combinations(range(N), 2) if rnd.random() < 0.25]
    write(f'randgraph{t}', A + E)
