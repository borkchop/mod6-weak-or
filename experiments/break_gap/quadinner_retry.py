import random
import quadinner as qi
rng=random.Random(5)
Qs=None
for t in range(4): Q=[qi.randQ(rng),qi.randQ(rng)]
Qs=Q  # family "random Q1,Q2 #3" (same RNG sequence as quadinner.py)
for restart in range(30):
    bl=qi.search(Qs,random.Random(1000+restart),maxsize=8,tries=200000)
    if len(bl)==5 and qi.verify(Qs,bl):
        print("random #3 KILLED on restart %d: block sizes %s: %s"%(restart,[len(B) for B in bl],bl)); break
else: print("random #3: no 5-block cube found in 30 restarts")
