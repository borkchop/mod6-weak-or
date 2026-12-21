# Wave 41C: coupled Croot–Lev–Pach slice-rank on `Z(q)`

This wave applies the Croot–Lev–Pach / Ellenberg–Gijswijt / Tao slice-rank
bookkeeping to the **coupled** difference table of a weak-OR pair. It does
**not** prove `N ≤ C · α^d` with `α < 2`, and it does **not** prove
`d = ω(log N)`. No Lean module is added.

Replay:

```
bash experiments/wave41c_clp_slice_rank/run_all.sh
```

The verifier prints `VERIFIED`, `GATES_SURVIVE`, `ALPHA_LT_2_NOT_FORCED`
and `TAMPER_REJECTED`.

## Coupled tables

Write `P = 1 - F²` over `F_3`. On `{0,1}` the coordinate formula
`x + y + xy (mod 3)` is exactly bitwise XOR. For
`Z(q) = {x ∈ {0,1}^N : q(x) = 0 mod 2}` the engine builds

```
M_{x,y}   = P(x XOR y)
T_{x,y,z} = P(x XOR y XOR z)
```

with `x,y,z ∈ Z(q)`. The diagonal law is checked on every materialised
pair: `M_{x,x} = P(0) = 1`, and `M_{x,y} = 0` whenever `x XOR y ∈ Z(q) \ {0}`.

A Croot–Lev–Pach diagonal argument would need `M` to be the identity, or
`T` to be slice-diagonal with nonzero diagonal. The 3-tensor never meets
the second demand on these pairs: `T_{x,x,x} = P(x)`, and a weak-OR
separator vanishes on `Z(q) \ {0}`.

The `q`-alone overlap matrix `1_{x XOR y ∈ Z(q)}` is recorded only as a
control. Gate C rejects any decision that uses those overlaps in place of
`P`.

## Muse gates

| Gate | Check | Outcome |
|---|---|---|
| A | Degree-1 witness at `N = 5`: `q` is parity, `F` is the bit-sum mod 3. `N ≤ 6d+1`. | Survives. `Z(q)` is the even-weight hyperplane, `M` is the identity, `rank(M) = 16 = dim(deg ≤ 2)`. |
| B | BBR / record pairs at `(d,N) = (2,8), (2,10), (3,27), (4,36)`. | Survives. The `N=10` two-block zero set is a subspace and `M` is the identity of size `256 ≤ 386`. The pairs at `N=8,27,36` have `M` not identity. |
| C | Random `q` at `N = 5,8,10,11,16,27`, coupled with `P = 1-F²`. | Survives. Every row uses `P`, and the coupled table disagrees with the `q`-alone overlap table. |

Listed computational arities `N = 5,8,10,11,16,27` are all present.

## What the ranks do

| pair | `N` | `d` | `|Z(q)|` | `dim ≤ 2d` | `M` identity? | `rank_{F_3}(M)` |
|---|---:|---:|---:|---:|---|---:|
| parity / bit-sum | 5 | 1 | 16 | 16 | yes | 16 |
| `e_2` symmetric | 8 | 2 | 136 | 163 | no | 37 |
| two-block | 10 | 2 | 256 | 386 | yes | 256 |
| `e_1+e_2+e_3` | 11 | 3 | 496 | 1486 | no | 496 |
| `e_1+e_2+e_3` | 16 | 3 | 16512 | 14893 | no | — |
| `e_1+e_2+e_3` | 27 | 3 | 33550336 | 397594 | no | — |
| `e_1+…+e_4` | 36 | 4 | 31961192704 | 40999516 | no | — |

At `N=16,27,36` one has `|Z(q)| > dim(deg ≤ 2d)`, so `M` cannot be the
identity: an identity matrix would have rank `|Z(q)|`, while every row of
`M` is the restriction of a degree-`≤ 2d` function. Explicit off-diagonal
witnesses are stored for those three pairs. At `N=11` the matrix is full
rank without being diagonal, so high rank alone is not a diagonal test.

On the degree-1 witness the `q`-alone matrix is the all-ones matrix of
rank 1, while the coupled matrix is the identity of rank 16. The two
tables answer different questions.

## Why this does not force `α < 2`

Slice-rank or matrix-rank of the coupled table is at most the number of
multilinear monomials of degree `≤ deg P ≤ 2d`. That upper bound bites
only on a set whose coupled table is diagonal, hence only on a set `S`
with `P(x XOR y) = 0` for all distinct `x,y ∈ S`. The counting engine
already bounds every such `S` by `∑_{j≤2d} binom(N,j)`.

Degree `≤ d` of `q` guarantees large subspaces in `Z(q)` only at the
Chevalley–Warning scale `m ~ N^{1/(d-1)}`. Substituting that dimension
into `2^m ≤ N^{O(d)}` recovers a logarithmic lower bound on degree, not
an upper bound `N ≤ C α^d` with `α < 2`. The current design ceiling
`N ≤ d(2^{d+1}+1)` still has base 2.

Random degree-`d` zero sets have `|Z(q)|` near `2^{N-1}` and coupled
tables far from the identity. High additive energy of `Z(q)` forces many
entries of `M` to vanish, because those XORs land back in `Z(q)`, but it
does not make `M` diagonal and it does not raise `rank(M)` above the
degree budget.

## Files

* `engine.py` builds the tables, ranks, witnesses and `results.json`.
* `verify.py` recomputes the gate pairs independently of `engine.py`.
* `results.json` is the recorded output of `engine.py`.
* `run_all.sh` runs both scripts.
