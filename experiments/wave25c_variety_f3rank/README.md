# Wave 25C: restriction-free F3 origin degree on degree-d F2 varieties

## Verdict

The unrestricted mod-6 weak-OR degree is **not** improved past
Tardos–Barrington’s `Ω(log N)`. A restriction-free attack on the minimum
`F_3` origin-separator degree of an arbitrary degree-`d` `F_2` variety does
not produce a universal bound stronger than `T_3(d)` or `Ω(log N)`.

The checked obstruction is structural. The adversarial minimum is attained
by low origin degree, not by the generic variety. Evaluation rank, the XOR
matrix `1_{x XOR y in Z(q)}`, the union matrix `1_{x OR y in Z(q)}`,
Reynolds averaging over a 3-cycle, and `F_2`-linear zero subspaces do not
force that minimum upward. In particular an `F_2`-linear subspace inside
`Z(q)` need not push the `F_3` origin degree up to the subspace dimension,
because an `F_2` change of basis is not degree-preserving over `F_3`.

No Lean file is added: a universal lower bound beating Tardos–Barrington
was not proved.

Replay:

```
bash experiments/wave25c_variety_f3rank/run_all.sh
```

`analyze.py` and `verify.py` each finish in under three minutes. The
verifier prints `VERIFIED` and `TAMPER_REJECTED`.

## Setup

A degree-`d` polynomial `q` over `F_2` with `q(0)=0` has at least
`2^{N-d}` zeros on `{0,1}^N`. This is the Reed–Muller / Alon–Füredi bound
already formalized as `bp_nonzero_card` after replacing `q` by `1+q`.
Every record in this wave satisfies that density bound.

A weak-OR partner `F` over `F_3` must vanish at the origin and be nonzero
on every other zero of `q`. The origin-separator degree `o(Z(q))` is the
least degree of an `F_3` polynomial equal to `1` at the origin and `0` on
`Z(q) \ {0}`. A partner of degree `b` produces the separator `1-F^2` of
degree at most `2b`, so `o(Z(q)) ≤ 2b`.

The existing restriction proof `weakOR_ground_le` still gives
`N ≤ 2^{a+1} b + a`. The factor `2^a` is the translate product on an
`a`-flat. The present wave asks whether a global invariant on `Z(q)`
removes that factor.

## Exact origin degrees, `N ≤ 12`

Origin-separator degree is computed by Gaussian elimination over `F_3`.
The table records the smallest value found for each length, including
structured families and non-symmetric samples.

| `N` | `e_2` | `e_1+e_2` | parity | matching | `OR` of 2 bits | random deg `≤ 2` |
|---:|---:|---:|---:|---:|---:|---:|
| 8 | 2 | 4 | 4 | 4 | 6 | 4–6 |
| 10 | 4 | 4 | 5 | 5 | 8 | 5–7 |
| 12 | 6 | 5 | 6 | 6 | 10 | 6 |

The minimum is not the generic polynomial. At `N=8` the symmetric
quadratic `e_2` has origin degree `2`, while every random quadratic sample
has origin degree at least `4`. At `N=12` the smallest recorded value is
`5`, from `e_1+e_2`. A dual measure through degree `o-1` is stored for the
`N=8` family instances `e_d`, `e_1+e_2`, and the bit-OR varieties, and the
verifier recomputes every moment.

These finite values do not beat `T_3(d)`. The published ceiling
`T_3(2)=21` still permits a degree-2 pair at every length `N ≤ 20`.

## Face lower bounds, `N = 16,20,24`

For `N>12` the engine records a lower bound: the origin degree of the
12-bit coordinate face, and the largest coordinate cube contained in
`Z(q)`. A separator restricts to a separator of the face, and a coordinate
cube of dimension `m` forces origin degree at least `m`.

| `N` | family | degree | zeros | cube | face `o` | lower bound |
|---:|---|---:|---:|---:|---:|---:|
| 24 | `e_2` | 2 | 8390656 | 1 | 6 | 6 |
| 24 | `e_1+e_2` | 2 | 8390656 | 0 | 5 | 5 |
| 24 | `OR` of 2 bits | 2 | 4194304 | 22 | 10 | 22 |
| 24 | random quadratic | 2 | 8388608 | 7 | 7 | 7 |
| 24 | `e_3` | 3 | 12582912 | 2 | 9 | 9 |
| 24 | random cubic | 3 | 8388352 | 6 | 6 | 6 |
| 24 | `e_4` | 4 | 7761376 | 3 | 7 | 7 |
| 24 | `OR` of 4 bits | 4 | 1048576 | 20 | 8 | 20 |

The bit-OR varieties have large coordinate cubes and large origin degree.
They are the opposite of the adversarial case. The small lower bound `5`
on `e_1+e_2` is the 12-bit face degree, and it does not grow when `N`
goes from 16 to 24. A face of bounded size cannot prove
`o = ω(log N)`.

## Rank, subspace, and Reynolds checks

On the `N=8` samples:

* Parity has XOR-matrix rank `1` on the sampled zeros and origin degree
  `4`. The quadratic `e_2` has XOR-matrix rank `29` and origin degree `2`.
  Low XOR rank does not mean large origin degree, and high XOR rank does
  not mean small origin degree.
* The union matrix has rank `1` on the bit-OR zero set, which is a
  coordinate cube, and origin degree equal to the cube dimension. On
  parity the union rank is `16` and the origin degree is `4`.
* Evaluation rank of degree-`o` monomials on `Z(e_2)` is `37`, against
  `136` zeros. The origin delta lies in a proper subspace of the
  evaluation span. Full evaluation rank is therefore not the separator
  criterion.
* A greedy `F_2`-linear subspace inside `Z(parity)` at `N=8` has dimension
  `7`, while the origin degree is `4`. Subspace dimension is a weak-OR
  counting invariant only after XOR closure is used. It is not an
  `F_3` degree lower bound for a general separator.
* Reynolds averaging of a non-symmetric ANF over the coordinate 3-cycle
  `(0 1 2)`, whose order is invertible in `F_2`, left the origin degree
  unchanged on every recorded trial at `N=8` and `N=10`.

## Why the proposed replacements do not remove the `2^j` cost

Alon–Füredi says a nonzero degree-`K` separator is nonzero on at least
`2^{N-K}` points. Those nonzeros may sit entirely outside `Z(q)`, and
`|Z(q)|` may be as large as `2^N - 2^{N-d}`. The counting inequality is
compatible with `K=O(1)`.

Bhowmick–Lovett and affine-subspace covering control bias and
equidistribution of one polynomial. They do not produce a coordinate cube
inside every degree-`d` zero set of dimension `ω(log N)` when
`d = Θ(log N)`. Cohen–Tal already supplies a zero subspace of dimension
`N^{1/(d-1)}`, which is `O(1)` on that scale.

The translate-product proof remains the argument that quantifies over
every degree-`d` binary polynomial. Its block sizes still sum to
`T_3(d) ≥ 2^d` for `d ≥ 2`, and the resulting lower bound is still
`d = Ω(log N)`.

## Files

* `engine.c` — evaluations, exact origin degree for `N≤12`, duals, cubes,
  face lower bounds, ranks
* `analyze.py` — families, non-symmetric samples, Reynolds, subspaces,
  `N≤24` lower bounds
* `verify.py` — independent origin degrees, dual moments, RM checks, tampers
* `certificates.json` — recorded census
* `run_all.sh` — build, analyze, verify
