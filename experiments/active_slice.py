"""Check the sharp Boolean overlap example with the independent solver."""
import subprocess
from direct_origin import degree, exact


def check(m, solver):
    n = 2*m+1
    a = ((1 << m)-1) << 1
    b = a << m
    bit = b & -b
    q, p = [], []
    for x in range(1 << n):
        q.append((x & 1) ^ int(bool(x & b)) ^ int((x & a) == a and bool(x & bit)))
        p.append(int(not x & (b if x & 1 else a)))
    partner = [1-v for v in p]
    assert q[0] == partner[0] == 0 and p[1] == 1
    assert all(q[x] or partner[x] for x in range(1, len(q)))
    assert degree(q, 2) == degree(partner) == m+1
    k, _, _ = exact(solver, q)
    assert k == m+1
    derivative = [1 ^ q[x] ^ q[x+1] for x in range(0, len(q), 2)]
    overlap = [p[x]*p[x+1] for x in range(0, len(q), 2)]
    assert not any(derivative) and overlap == [1]+[0]*((1 << (2*m))-1)
    assert degree(overlap) == 2*k-2
    print(n, k, degree(overlap), sep="\t", flush=True)


if __name__ == "__main__":
    with subprocess.Popen([".lake/work/origin_interpolate"], text=True,
                          stdin=subprocess.PIPE, stdout=subprocess.PIPE) as proc:
        print("N\torigin\terased_origin")
        for m in range(2, 8):
            check(m, proc)
        proc.stdin.close()
        assert proc.wait() == 0
