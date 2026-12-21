# Wave 32B: mixed-characteristic communication / Hadamard rank

Attack on the 28-year Tardos–Barrington wall for mod-6 weak-OR, using the
two-party matrices of `q(x ∧ y)` and `F(x ∧ y)`.

**Verdict: base 2 is not crushed.** The Hadamard factorization is real
after a 0-1 correction, the native-field rank bounds are real, and the
argument still stops at the mixed-characteristic rank bottleneck. No
universal bound `N ≤ C · α^d` with `α < 2` and no `d = ω(log N)` proof
came out of this route. Nothing was formalized in Lean.

Current `main` ceilings remain `N ≤ d(2^{d+1}+1)` and `N ≤ (4/3) d · 2^d`.

## The claim, checked

A weak-OR pair satisfies `q(0) = F(0) = 0` and, for every nonzero
`z ∈ {0,1}^N`, `q(z) ≠ 0` or `F(z) ≠ 0`. Therefore

```
z = 0    ⟺    q(z) = 0  and  F(z) = 0.
```

With `z = x ∧ y` this is the 0-1 identity

```
A(x,y) · B(x,y)  =  DISJ_N(x,y)  =  1_{x ∧ y = 0},
```

where `A(x,y) = 1_{q(x ∧ y) = 0}` and `B(x,y) = 1_{F(x ∧ y) = 0}`.
The identity was checked on every tested pair, including the `N = 10`
two-block witness of degree 2.

Two corrections to the raw write-up:

1. Over `F_2`, `A = 1 + q(x ∧ y)` is correct, because `q` is `{0,1}`-valued.
2. The formula `B = 1 - F^2` is correct only in `F_3`. As an integer,
   `F = 2` gives `1 - 4 = -3`, not `0`. Every pair with `N ≥ 3` in the
   tables realizes `F = 2`, so the `{0,1}` matrix must be `1_{F = 0}`,
   which is the `{0,1}`-lift of `1 - F^2 mod 3`.

The native rank bounds also hold:

- `rank_{F_2}(A) ≤ ∑_{j ≤ d} C(N, j)`, because `q(x ∧ y)` is a linear
  combination of the monomial matrices `∏_{i ∈ S} x_i y_i`.
- `rank_{F_3}(B) ≤ ∑_{j ≤ 2d} C(N, j)`, because `1 - F^2` has degree at
  most `2d`.
- `DISJ_N` has rank `2^N` over `F_2`, `F_3`, and `Q` for every tested `N`.

## Rank bottleneck

The Hadamard rank inequality `rank(A ∘ B) ≤ rank(A) rank(B)` needs one
common field. The native bounds live in different characteristics:

| matrix | small rank | field of that rank |
|---|---|---|
| `A` | `≤ ∑_{j≤d} C(N,j)` | `F_2` |
| `B` | `≤ ∑_{j≤2d} C(N,j)` | `F_3` |

The missing ranks are large. On the `N = 10`, `d = 2` two-block pair:

| quantity | value | budget that would be needed |
|---|---:|---:|
| `rank_{F_2}(A)` | 36 | 56 |
| `rank_{F_3}(A)` | **1024** | would need to stay near 56 |
| `rank_Q(A)` | **1024** | would need to stay near 56 |
| `rank_{F_3}(B)` | 256 | 386 |
| `rank_{F_2}(B)` | **484** | would need to stay near 386 |
| `rank_Q(B)` | **484** | would need to stay near 386 |
| `rank(DISJ)` | 1024 | 1024 |

So `A` is low-rank over `F_2` and full-rank over `F_3` and `Q`. The legal
rational inequality `2^N ≤ rank_Q(A) rank_Q(B)` holds as
`1024 ≤ 1024 · 484` and does not constrain `N` in terms of `d`.

The same pattern appears at `N = 8`, `d = 3`: `rank_{F_2}(A) = 9` while
`rank_Q(A) = 256 = 2^N`. Degree over `F_2` does not control rational rank.
A linear form over `F_2` can be full parity, whose real degree is `N`.

Approximate rank does not repair the lift. At `N = 10`, the best rank-56
approximation of `A` still has relative Frobenius residual `0.50`. At
`N = 8`, `d = 2`, the residual at the `F_2` budget is `0.31`.

If both native ranks existed over one field, then
`2^N ≤ R_2(N,d) R_3(N,2d)` would force `N = O(d log N)`, far stronger
than base 2. That inequality is exactly what mixed characteristic blocks.
The first `N` at which the illegal same-field comparison already fails is
`N = 21` for `d = 2`, `N = 33` for `d = 3`, `N = 46` for `d = 4`. Those
sizes are outside the `2^N × 2^N` tables, but the finite tables already
show the cross ranks exploding.

## Variants

Every variant below was evaluated on the same weak-OR pairs.

| variant | identity | rank outcome |
|---|---|---|
| AND / disjointness | `A ∘ B = DISJ_N` | identity holds; mixed ranks block the product bound |
| XOR / equality | `A_⊕ ∘ B_⊕ = I_{2^N}` | identity holds; XOR does not preserve the monomial rank budget across fields (`N=8,d=2`: XOR-rank of `A` over `F_3` is 256) |
| OR | product is `1` only at `(0,0)` | target rank 1, no lower bound on `N` |
| constant-weight slices | slice Hadamard holds | slice of `DISJ` stays full rank; cross ranks stay large |
| unique-disjointness on singletons | Hadamard holds | `N × N` complement-of-identity; too small to beat base 2 |
| 3-party AND, `N ≤ 6` | `1_{x∧y∧z=0}` | identity holds; same mixed-rank obstruction |
| Sherstov-style pattern matrix of `OR(x ∧ y)` | equals `1 - DISJ` | rank `2^N - 1`; still needs a common field |
| log-rank | `log rank(DISJ) = N` | native log-ranks are `O(d log N)`, but log-rank is not a protocol, and the two native ranks live in different fields |
| discrepancy proxy | spectral `σ_max / 2^N` of the `±1` matrices | `DISJ` is biased under uniform measure; no `α < 2` bound |

Dense random ANF search did not find a non-symmetric pair at `N ∈ {6,7,8}`
within the trial budget; that search is `UNKNOWN`. It is not needed for
the bottleneck: the `N = 10` two-block pair is non-symmetric, and the
`N = 3` pair `q = x_0 + x_1`, `F = x_1 + x_2` is non-symmetric and already
realizes `F = 2`.

## What would have beaten base 2

A common-field bound `rank(A) ≤ N^{O(d)}` and `rank(B) ≤ N^{O(d)}` would
have given `N = O(d log N)`. The measurements show that no such bound
holds for `rank_Q(A)`, `rank_{F_3}(A)`, or `rank_{F_2}(B)` on actual
weak-OR pairs. Communication complexity of `DISJ` is `Θ(N)`
deterministically, but the weak-OR polynomials do not supply a protocol
of cost `O(d log N)`: the `F_2`-rank protocol costs up to `rank_{F_2}(A)`
bits, already larger than `N` in the tables, and `B` is invisible to that
`F_2` protocol.

## Replay

```
python3 experiments/wave32b_comm_rank/verify.py
```

The verifier rebuilds the `N = 2,3,8,10` pairs, recomputes Hadamard
products and ranks, rejects tampered matrices, and prints

```
VERIFIED
TAMPER_REJECTED
BASE_CRUSHED no
```

Optional engine and SVD logs:

```
gcc -O3 -std=c11 -o /tmp/wave32b_engine experiments/wave32b_comm_rank/engine.c
/tmp/wave32b_engine full-n10
python3 experiments/wave32b_comm_rank/analyze.py
```

Recorded outputs are in `engine_log.txt` and `analyze_log.txt`.
Each script finished in under 3 minutes.
