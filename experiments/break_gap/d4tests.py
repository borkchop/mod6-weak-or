import itertools, random
from zspack import show
m=4
pts=[v for v in itertools.product(range(3),repeat=m) if any(v)]
proj=[v for v in pts if v[next(i for i in range(m) if v[i])]==1]   # 40 projective points
rng=random.Random(11)
for t in range(4):
    P=rng.sample(proj,37)
    cols=[v if rng.random()<0.5 else tuple((-x)%3 for x in v) for v in P] if t else P
    show("d=4 linear: 37 proj-distinct cols, signs #%d"%t, cols, m, 5)
for t in range(3):
    show("d=4 linear: random 4x37 #%d"%t,[tuple(rng.randrange(3) for _ in range(m)) for _ in range(37)],m,5)
for N in [44,40]:
    show("d=4 linear: 40 proj pts + extra -> N=%d"%N,(proj+proj)[:N],m,5)
