# Wave 31C: slice-rank / CLP tensor and exact `F_3` interpolation on `Z(q)`

## Verdict

The identity tensor `T(x, y) = 1 - F(x XOR y)^2` does **not** beat base 2, and
it does **not** prove `d = ω(log N)`. The matrix really is the identity on a
zero subspace of `q`, and its `F_3`-rank is at most `∑_{j ≤ 2d} C(N, j)`.
That comparison is the counting engine already formalized on `main`. The
quantity that stays too small is the guaranteed size of a difference-closed
set `S` with `S XOR S ⊆ Z(q)`.

No Lean module is added. A universal bound `N ≤ C · α^d` with `α < 2` was
not proved.

## What was computed

Boolean XOR embeds into `F_3` by `x XOR y = x + y + xy`. On a subspace
`V ⊆ Z(q)` the restricted matrix `T|_V` is the identity over `F_3`, so
`rank(T|_V) = |V|`. The same identity holds for the trilinear flattening of
`1 - F(x XOR y XOR z)^2` on `V`: the flattening rank equals `|V|`.

Exact `F_3` ranks of the unrestricted matrix equal the number of nonzero
Walsh coefficients of `1 - F^2` over `F_3`. That Walsh rank matches dense
Gaussian elimination on `N = 6` and stays below the binomial ceiling.

| pair | `N` | `|V|` | `rank(T|_V)` | Walsh rank | `∑_{j≤2d} C(N,j)` |
|---|---:|---:|---:|---:|---:|
| two-block quadratic | 10 | 256 | 256 | 256 | 386 |
| symmetric cubic | 8 | 16 | 16 | 191 | 247 |
| symmetric cubic | 12 | 32 | 32 | 1949 | 2510 |
| symmetric cubic | 16 | 256 | 256 | 8689 | 14893 |
| symmetric quartic | 16 | 32 | 32 | 25927 | 39203 |
| symmetric cubic | 27 | ≥4096 | identity on `V` | n/a | 397594 |

Every live witness satisfies `|V| ≤` Walsh rank `≤` binomial budget, with
slack. The counting inequality is valid and does not contradict the known
pairs.

## Bottleneck on `k(N, d)` and `|S|`

Cohen–Tal / Chevalley–Warning supplies a linear zero subspace of dimension
`k = Ω(N^{1/(d-1)})` for binary degree `d ≥ 3`. The counting engine needs
`2^k > ∑_{j≤2d} C(N, j)`, i.e. `k` larger than about `2d log_2 N`.

On the Wave 24F scale `N = d(2^{d+1}+1)`:

| `d` | `N` | guaranteed `k` | `2^k` | counting needs `k ≥` |
|---:|---:|---:|---:|---:|
| 3 | 51 | 8 | 256 | 25 |
| 4 | 132 | 8 | 256 | 41 |
| 5 | 325 | 9 | 512 | 61 |
| 8 | 4104 | 11 | 2048 | 61+ |

The guaranteed subspace never trips the rank bound for `d ≥ 3`. Combining
`k = Ω(N^{1/(d-1)})` with `k = O(d log N)` only recovers
`d = Ω(N^{1/(d-1)} / log N)`, which is weaker than Tardos–Barrington
`Ω(log N)` once `d` grows. For fixed `d = 2` the same engine is already
linear, because every quadratic vanishes on a subspace of dimension
`⌊(N-1)/2⌋`.

Non-subspace sets help only a little on exhaustive small cubes. For random
degree-3 polynomials on `N = 8`, the exact maximum `|S|` equals `2^k`. One
degree-4 sample on `N = 8` reached `|S| = 10` against `2^k = 8`. Starting
from a zero subspace and adjoining extra points did not produce a set
larger than the binomial budget on any tested witness. Even the
self-orthogonal ceiling `k ≤ ⌊N/2⌋` fails to fire at `d = 3`, `N = 27`:
`2^{13} = 8192 < 397594`.

## Interpolation duals

On random cubic and quartic zero sets with `N ≤ 8`, the degree-`≤ 2d`
evaluation matrix on `Z(q)` has full rank `|Z(q)|`. The origin indicator is
therefore interpolable as soon as its origin degree is at most `2d`, which
it is on these cubes. Full evaluation rank makes the separator easier to
write; it does not force origin degree `> 2d`.

## Replay

```
bash experiments/wave31c_slice_rank_clp/run_all.sh
```

The verifier prints `VERIFIED`, `TAMPER_REJECTED`, and `BASE_CRUSHED no`.
