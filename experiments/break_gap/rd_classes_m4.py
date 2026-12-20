# Zero sets for the m = 4 types needed for r_min = 3, 4:
#   A(3,eps): G = y1^2 + y2^2 + eps*y3^2 + y4            (rank 3, independent linear part)
#   B(4,eps,s): G = Q(y + s) - Q(s), Q = y1^2+y2^2+y3^2+eps*y4^2, s in a few representatives
# Output "m mask_hex label" lines for rd_lowrank (duplicate classes possible; harmless).
import itertools
pts=sorted(itertools.product(range(3),repeat=4),key=lambda t:sum(t[k]*3**k for k in range(4)))
def mask(G): return format(sum(1<<i for i,t in enumerate(pts) if G(t)%3==0),'x')
for e in (1,2):
    print(4,mask(lambda t:t[0]**2+t[1]**2+e*t[2]**2+t[3]),f"A3_eps{e}")
for e in (1,2):
    Q=lambda t:t[0]**2+t[1]**2+t[2]**2+e*t[3]**2
    seen=set()
    for s in itertools.product(range(3),repeat=4):
        key=(Q(s)%3, s==(0,0,0,0))
        if key in seen: continue
        seen.add(key)
        print(4,mask(lambda t:Q(tuple(a+b for a,b in zip(t,s)))-Q(s)),f"B4_eps{e}_Qs{Q(s)%3}_s{''.join(map(str,s))}")
