# B3 inclusion rank and the enlarged origin-degree reduction

`A_L(q)` is the `F_3` inclusion matrix with rows `U`, `|U| ≥ L`, columns
`T ≠ ∅` with `3 | |T|` and `q(T) = 1`, and entries `[T ⊆ U]`.
`B_3(q)` is the least `K` such that the all-ones vector lies in the column
space of `A_{K+3}(q)`.

## Verdict

**KILL** for the unrestricted rank identity
`rank_{F_3} A_L(S) = Σ_i C(N, N-L-3i)`, where `S` is the set of nonempty
multiples of 3.

**PROVED** for the exact reduction
`B_3(q) + 2 = o_{F_3}(Z(q) ∪ {x : 3 ∤ |x|})`, which implies
`o(Z(q)) - 2 ≤ B_3(q) ≤ o(Z(q))`.

**UNKNOWN** for the degree gap. The reduction keeps `B_3` within 2 of the
origin degree, and the mod-8 BBR half has `B_3 = 0`. No tested family
produces `B_3 = (log N)^{1+ε}`.

## The rank identity is false

Independent Gaussian elimination over `F_3`, columns the nonempty sets of
weight divisible by 3:

| N | L | rank | `Σ_i C(N, N-L-3i)` |
|---:|---:|---:|---:|
| 8 | 4 | 77 | 78 |
| 8 | 6 | 28 | 28 |
| 12 | 4 | 1354 | 1353 |
| 12 | 8 | 507 | 507 |

The formula matches several generic feasible levels and fails at others,
including the feasible level `L = 4` of `e_1+e_2+e_3` at `N = 12`. It is
not an identity, so it cannot be the next theorem.

The same comparison for every `L` and `3 ≤ N ≤ 13`, and for
`N = 14`, `3 ≤ L ≤ 10`, finds further misses, among them
`(9,4)`, `(10,5)`, `(11,4)`, `(13,5)`, `(14,4)` and `(14,7)`.

## Exact reduction

Let `Sup(q) = {T ≠ ∅ : 3 | |T| and q(T) = 1}` and
`E(q) = Z(q) ∪ {x : 3 ∤ |x|}`.

**Theorem.** For every binary `q` with `q(0) = 0`,
`B_3(q) + 2` equals the `F_3` origin degree of `E(q)`.

Proof. Suppose `1` lies in the column space of `A_{K+3}(q)`, with
coefficients `v_T` on `Sup(q)`. Define `Q(0) = 1` and
`Q(T) = -(-1)^{|T|} v_T` on `Sup(q)`, and `Q = 0` elsewhere. The Möbius
coefficient of `Q` at a set `U` with `|U| ≥ K+3` is

```
(-1)^{|U|} (1 - Σ_{T ⊆ U, T ∈ Sup(q)} v_T) = 0.
```

Hence `Q` has degree at most `K+2`, value `1` at the origin, and value
`0` on `E(q) \ {0}`. So the enlarged origin degree is at most `B_3(q)+2`.

Conversely, if `Q` separates `E(q)` with degree `D`, then `Q` vanishes
off `Sup(q) ∪ {0}`. For `|U| > D` the Möbius coefficient vanishes, and
the same identity rearranges to a primal for `A_{D+1}(q)`. Thus
`B_3(q) ≤ D-2`. Taking `D` minimal gives equality.

The sandwich follows because a degree-`K` separator of `Z(q)`, multiplied
by `1 - (Σ x_i)^2`, separates `E(q)` in degree at most `K+2`, while
`E(q) ⊇ Z(q)` forces the enlarged origin degree to be at least `o(Z(q))`.

**Characterization.** `1 ∈ col A_L(q)` if and only if `E(q)` has origin
degree at most `L-1`. Equivalently, `1` stays out of the column space
exactly when every `F_3` polynomial of degree at most `L-1` that equals
`1` at the origin is nonzero somewhere off `Sup(q) ∪ {0}`.

## Calibration

Exact checks, with the enlarged origin degree computed by the existing
interpolator:

| family | N | `o(Z(q))` | `o(E(q))` | `B_3` |
|---|---:|---:|---:|---:|
| `e_1+e_2+e_3` | 8 | 2 | 2 | 0 |
| `e_1+e_2+e_3` | 10 | 2 | 2 | 0 |
| `e_1+e_2+e_3` | 12 | 3 | 3 | 1 |
| `e_1+e_2+e_3` | 14 | 3 | 5 | 3 |
| random cubic, seed 1 | 8 | 4 | 5 | 3 |
| random cubic, seed 1 | 10 | 5 | 6 | 4 |
| random cubic, seed 1 | 12 | 6 | 7 | 5 |
| random quadratic, seed 1 | 11 | 6 | 7 | 5 |
| random quartic, seed 1 | 12 | 6 | 7 | 5 |
| mod-8 BBR half | 8..14 | 1 | 2 | 0 |

On every row, `B_3 + 2 = o(E(q))` and `o-2 ≤ B_3 ≤ o`.
The mod-8 half satisfies `q = 1` on every nonempty multiple of 3, so
`1 - (Σ x_i)^2` separates `E(q)` in degree 2 and `B_3 = 0`. The matrix
does not rule out BBR.

At `N = 14`, `e_1+e_2+e_3` has `1 ∉ col A_5` and `1 ∈ col A_6`, so
`B_3 = 3`.

## Dual support

Bottom-layer duals are not general. For `e_1+e_2+e_3` at `N = 12`, the
failing level is `L = 3`, the bottom layer alone still contains the
all-ones vector in its column space, and a verified dual uses weights
`3,6,9,12`. A random cubic at `N = 8` likewise needs two layers. Face
parity is not used as a dual ansatz here.

## Replay

```sh
gcc -O3 -std=c11 -o /tmp/b3_solver experiments/b3_polar_dual/b3_solver.c
python3 -B experiments/b3_polar_dual/verify.py
```

`verify.py` recomputes the rank counterexample by a separate elimination,
checks one primal, rejects a tampered primal, and checks
`B_3 + 2 = o(E(q))` on the rows listed in the script.

## Next theorem step

Prove a lower bound on the origin degree of
`Z(q) ∪ {x : 3 ∤ |x|}` that beats `O(N/d)` on some explicit family of
degree `d ≤ log N`, while remaining compatible with the mod-8 BBR half,
where that enlarged degree equals `2`. The inclusion-rank formula cannot
supply that bound.
