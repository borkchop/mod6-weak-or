# Unrestricted exact CP-SAT model for a weak-OR pair (q over F2, b over F3), deg q<=dq, deg b<=db, N vars.
# For every x != 0: q(x)=1 or b(x) != 0 (mod 3).  Optional: fix q's zero structure etc.
import sys, itertools, time
from ortools.sat.python import cp_model
N,dq,db,tl=int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]),float(sys.argv[4])
workers=int(sys.argv[5]) if len(sys.argv)>5 else 4
m=cp_model.CpModel()
monq=[T for k in range(1,dq+1) for T in itertools.combinations(range(N),k)]
monb=[T for k in range(1,db+1) for T in itertools.combinations(range(N),k)]
Q={T:m.NewBoolVar("Q%s"%(T,)) for T in monq}
C={T:m.NewIntVar(0,2,"C%s"%(T,)) for T in monb}
for x in range(1,1<<N):
    S=[i for i in range(N) if x>>i&1]
    qt=[Q[T] for T in monq if all(i in S for i in T)]
    bt=[C[T] for T in monb if all(i in S for i in T)]
    z=m.NewBoolVar("")
    a=m.NewIntVar(0,len(qt)//2+1,"")
    m.Add(sum(qt)==2*a+z)
    k=m.NewIntVar(0,2*len(bt)//3+1,"")
    r=m.NewIntVar(0,2,"")
    m.Add(sum(bt)==3*k+r)
    m.Add(r>=1).OnlyEnforceIf(z.Not())
# mild symmetry breaking: b(e_0) >= b(e_i)? skip; let solver detect.
s=cp_model.CpSolver(); s.parameters.max_time_in_seconds=tl; s.parameters.num_workers=workers
t=time.time(); st=s.Solve(m)
print("N=%d dq=%d db=%d status=%s time=%.1f"%(N,dq,db,s.StatusName(st),time.time()-t))
if st in (cp_model.OPTIMAL,cp_model.FEASIBLE):
    print("Q", [T for T in monq if s.Value(Q[T])])
    print("B", {T:s.Value(C[T]) for T in monb if s.Value(C[T])})
