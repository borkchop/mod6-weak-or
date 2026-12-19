"""Explicit constructions of binary codes with no nonzero weight divisible by M, verified by
brute force over all 2^N codewords.  Columns are given as integers (bit j = row j)."""
import sys
def simplex_cols(k, drop=()):
    return [c for c in range(1, 1 << k) if c not in set(drop)]
def direct_sum(*blocks):
    # blocks: (k, cols); returns (N, cols) with block-diagonal rows
    cols = []; off = 0
    for k, cs in blocks:
        cols += [c << off for c in cs]; off += k
    return off, cols
def weights(N, cols):
    from collections import Counter
    W = Counter()
    for x in range(1, 1 << N):
        W[sum(bin(x & c).count('1') & 1 for c in cols)] += 1
    return W
def check(name, M, N, cols):
    W = weights(N, cols)
    bad = sum(v for w, v in W.items() if w % M == 0)
    print(f"{name}: M={M} N={N} length={len(cols)} bad={bad} weights={dict(sorted(W.items()))}")
    return bad == 0
if __name__ == "__main__" and len(sys.argv) == 1:
    ident = lambda a: (a, [1 << i for i in range(a)])
    # I_7 (+) S_5  (length 38)
    check("I7+S5", 12, *direct_sum(ident(7), (5, simplex_cols(5))))
    # I_7 (+) S_5 punctured at {p1, p2, p1+p2, p4}: weights 13..16  (length 34)
    check("I7+S5-{1,2,3,8}", 12, *direct_sum(ident(7), (5, simplex_cols(5, drop=(1, 2, 3, 8)))))

def check_fast(name, M, N, cols, wd="./wd"):
    """Gray-code weight distribution via the wd tool (gcc -O3 -o wd wd.c); for N up to ~30."""
    import subprocess
    rows = [sum(((c >> i) & 1) << j for j, c in enumerate(cols)) for i in range(N)]
    inp = f"{len(cols)} {N}\n" + "\n".join(f"{r >> 64:x} {r & ((1 << 64) - 1):x}" for r in rows)
    A = list(map(int, subprocess.run([wd], input=inp, capture_output=True, text=True).stdout.split()))
    bad = sum(A[w] for w in range(M, len(A), M))
    print(f"{name}: M={M} N={N} length={len(cols)} bad={bad} "
          f"weights={ {w: a for w, a in enumerate(A) if a} }")
    return bad == 0

# SAT-found blocks C (dim k, all weights mod M in [1, k-1]); I_{M-k} (+) C has dimension M.
BLOCKS = {
    18: (6, [1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 16, 16, 16, 16, 17, 17, 17, 17, 17,
             18, 18, 18, 18, 18, 19, 19, 19, 59]),   # [I_6 | T]: length 37
}
if __name__ == "__main__" and len(sys.argv) > 1 and sys.argv[1] == "blocks":
    for M, (k, T) in BLOCKS.items():
        Ccols = [1 << i for i in range(k)] + T
        check_fast(f"I{M-k}+C{M}", M, *direct_sum((M - k, [1 << i for i in range(M - k)]), (k, Ccols)),
                   wd=sys.argv[2])
