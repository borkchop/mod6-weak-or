# Wave 41C: coupled difference-table slice rank on `Z(q)`

The Croot–Lev–Pach / slice-rank test on the coupled table

```
M_{x,y} = P(x XOR y),    P = 1 - F^2,
```

with `x, y ∈ Z(q)`, does **not** force `N ≤ C · α^d` with `α < 2`, and it
does **not** prove `d = ω(log N)`.

Boolean XOR embeds in `F_3` by `x + y + xy`, equivalently `x + y - 2xy`.
On the diagonal, `x XOR x = 0` and `P(0) = 1`. The identity matrix appears
only on a subset `A ⊆ Z(q)` that is closed under XOR. On such an `A` one
has `rank(M|_A) = |A|` and `rank ≤ ∑_{j ≤ 2d} binom(N, j)`, because each
row `y ↦ P(x XOR y)` is an `F_3`-polynomial of degree at most `2d`. That
comparison is the counting engine already on `main`.

On the full zero set the same degree bound still caps the rank, but the
rank is not `|Z(q)|` once `Z(q)` fails to be XOR-closed. The 3-tensor
`T_{x,y,z} = P(x XOR y XOR z)` has flattening rank bounded by the same
budget. Neither rank equals `|Z(q)|` on the BBR-scale witnesses.

No Lean module is added.

## Gates

**Gate A.** The degree-1 pair `q = e_1`, `F = e_1` at `N = 5` is a weak-OR
witness, consistent with `N ≤ 6d + 1`. Here `Z(q)` is the even-weight
hyperplane, `M` is the identity, and `rank = 16 = ∑_{j ≤ 2} binom(5, j)`.
The q-alone overlap matrix is the all-ones matrix of rank 1, so the
coupled rank and the q-alone rank disagree.

**Gate B.** The live pairs survive:

| pair | `N` | `d` | `|Z(q)|` | `rank(M)` | budget `∑_{j≤2d} binom(N,j)` |
|---|---:|---:|---:|---:|---:|
| `q = e_2`, `F = e_1` | 8 | 2 | 136 | 37 | 163 |
| two-block quadratic | 10 | 2 | 256 | 256 | 386 |
| `q = e_1+e_2+e_3`, `F = e_2+2e_3` | 11 | 3 | 496 | 496 | 1486 |
| same cubic | 16 | 3 | 16512 | `≤ 14893` | 14893 |
| same cubic | 27 | 3 | `2^{26}` | subspace identity on 4096 points | 397594 |
| `q = e_1+e_2+e_3+e_4`, `F = e_2+e_3+e_4` | 36 | 4 | sampled | subspace identity on 64 points | 40999516 |

At `N = 8` the coupled rank is 37, while the q-alone overlap rank is 136.
At `N = 16`, `|Z(q)| = 16512 > 14893`, so the coupled rank cannot equal
`|Z(q)|`. A 640-point submatrix already has rank 640. The `N = 27` and
`N = 36` witnesses are checked on every Hamming weight; both fail at the
next integer.

Weight 4 is a zero of `e_1+e_2+e_3` and is not a zero of
`e_1+e_2+e_3+e_4`. The `N = 36` subspace used here is therefore not a
Hamming code.

**Gate C.** Coefficient perturbations of the `N = 8` quadratic witness
were re-paired with a degree-2 ternary partner. On those pairs the matrix
is built from `P(x XOR y)`, and the coupled rank differs from the q-alone
overlap rank. A fully random quadratic at `N = 8` produced no degree-2
partner inside the node limit; that search failure is not replaced by a
q-alone overlap count.

## Why the base stays 2

If `rank(M)` equalled `|Z(q)|` for every weak-OR pair, the binomial budget
would force `N` into a linear range: the scan in the engine reports
`N = 9, 13, 17, 21` for `d = 2, 3, 4, 5`. The measurements refute that
hypothesis. What remains is the identity case on an XOR-closed subset.
Guaranteeing a large closed subset from `deg q ≤ d` is the Cohen–Tal /
counting-engine bottleneck, and the resulting comparison is still
exponential with base 2. The design ceiling `N ≤ d(2^{d+1}+1)` is
unchanged.

Joint degree of `P(x XOR y)` at `N = 5` is 4, equal to `4d`, while each
XOR translate has degree 2, equal to `2d`. The matrix-rank budget is the
one-variable degree `2d`.

## Replay

```
bash experiments/wave41c_clp_slice_rank/run_all.sh
```

The verifier prints `VERIFIED`, `TAMPER_REJECTED`, `BASE_STILL_2` and
`ALPHA_LT_2 no`.
