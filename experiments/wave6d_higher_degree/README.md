# Wave 6D: higher-degree scaling and `ker_{F_3}(E)`

**DEGRADES WITH d / KILLED**

Raising the binary degree from `d = 3` to `d = 4, 5` does not lift the
origin degree at fixed `N`. On the random, low-cube, and `GL`-twisted
samples, `o(Z(q))` stays `6, 7, 8` at `N = 12, 14, 16`, so `o/d` falls as
`d` grows. The symmetric family `q_d = e_1 + ... + e_d` keeps a small
`o_sym` until a Lucas jump, but the symmetric pair ceilings are
`2, 27, 36, 53`. Those ceilings sit on the classical BBR scale. They do
not open a route past `Omega(log N)`.

On the generic samples, `o(Z(q)) > K` holds because `rank(E) = M`, so
`ker(E) = {0}`. The nontrivial trapped ideal appears only on structured
instances, and there `o` exceeds `K_full` by a small additive gap. The
punctured Gram deficiency `Delta / M` is near `0` for random `q` and large
for symmetric `q`. A large `Delta` does not produce a larger origin degree.

No Lean file was added. No pull request.

## Definitions

`Z'(q) = Z(q) \ {0}`. Columns of `E` are the multilinear monomials of
degree at most `K`, including the constant. `G' = E^T E` over `F_3`.
`o(Z(q)) > K` if and only if every `P in ker(E)` satisfies `P(0) = 0`.
`K_full` is the largest computed `K` with `rank(E) = M`. `K_gram` is the
largest computed `K` with `rank(G') = M`.

The BBR sanity check records the measured facts: `e_1+e_2+e_3` at `N = 23`
has `o_sym = 5 <= 6`, `e_1+e_2` at `N = 10` has `o = 4`, and `e_1+e_2` at
`N = 11` has `o = 5`. The last value is the first `d = 2` crossing of
`2d = 4`.

## Symmetric family `q_d = e_1 + ... + e_d`

| d | N range | `o_sym` at the left / right end | `o_sym` crosses `2d` | symmetric pair ceiling |
|---:|---|---|---|---:|
| 2 | 6..20 | 3 ... 7 | `N = 11` (`o_sym = 5 > 4`) | 2 |
| 3 | 10..36 | 2 ... 9 | `N = 28` (`o_sym = 7 > 6`) | 27 |
| 4 | 16..56 | 5 ... 31 | `N = 45` (`o_sym = 15 > 8`) | 36 |
| 5 | 20..80 | 4 ... 30 | `N = 54` (`o_sym = 27 > 10`) | 53 |

Selected `o_sym` values:

| d | N | `o_sym` | pair |
|---:|---:|---:|---|
| 2 | 10 | 4 | no |
| 2 | 11 | 5 | no |
| 3 | 23 | 5 | yes |
| 3 | 27 | 6 | yes |
| 3 | 28 | 7 | no |
| 4 | 36 | 7 | yes |
| 4 | 37 | 8 | no |
| 4 | 44 | 8 | no |
| 4 | 45 | 15 | no |
| 5 | 53 | 8 | yes |
| 5 | 54 | 27 | no |

The `d = 4` and `d = 5` crossings are Lucas jumps. Weight `45` is a zero of
`q_4` and `C(45, j) ≡ 0 (mod 3)` for `1 <= j <= 8`. Weight `54` is a zero of
`q_5` and `C(54, j) ≡ 0 (mod 3)` for `1 <= j <= 26`. A low-degree symmetric
polynomial cannot separate those weights from the origin. The pair ceiling
for `d = 4` is already `36`, before that jump. For `d = 5` the pair dies at
the same `N = 54` jump.

On every symmetric row with `N <= 16`, the unrestricted origin degree equals
`o_sym`.

Symmetric-block Gram ranks at `K = o_sym` are in `artifacts/symmetric.tsv`.
The recorded block rank uses `K = min(o_sym, 12)`, so the `sep_at_osym`
column is informative only while `o_sym <= 12`. Multiplicities `C(N, w)`
that vanish modulo `3` drop whole weight blocks from `G'`. That is why
`rank(G')` is often far below `rank(E)` on the symmetric family.

## Non-symmetric origin degrees

Exact unrestricted `o(Z(q))`:

| family | d | N=12 | N=14 | N=16 | `o/d` at N=16 |
|---|---:|---:|---:|---:|---:|
| sym | 2 | 5 | 5 | 6 | 3.00 |
| rand | 2 | 6 | 7 | 8 | 4.00 |
| lowcube | 2 | 6 | 7 | 8 | 4.00 |
| gl | 2 | 6 | 7 | 8 | 4.00 |
| sym | 3 | 3 | 3 | 4 | 1.33 |
| rand | 3 | 6 | 7 | 8 | 2.67 |
| lowcube | 3 | 7 | 8 | 9 | 3.00 |
| gl | 3 | 5 | 6 | 7 | 2.33 |
| sym | 4 | 4 | 5 | 5 | 1.25 |
| rand | 4 | 6 | 7 | 8 | 2.00 |
| lowcube | 4 | 6 | 7 | 8 | 2.00 |
| gl | 4 | 7 | 8 | 8 | 2.00 |
| sym | 5 | 3 | 4 | 4 | 0.80 |
| rand | 5 | 6 | 7 | 8 | 1.60 |
| lowcube | 5 | 6 | 7 | 8 | 1.60 |
| gl | 5 | 6 | 7 | 8 | 1.60 |

At `N = 18`, every tested quartic and quintic sample has no separator of
degree `6`. The random and low-cube samples, and the degree-5 `GL` sample
through `K = 6`, also have no separator of degree `7`, so `o >= 8`. Two
`GL` degree-7 checks timed out and are recorded as `TIMEOUT`.

At `N = 20`, `K = 4`, the random quartic and quintic both have
`rank(E) = M`, hence `o > 4`.

## `ker(E)` and the Gram deficiency

Where `o` and the rank grid overlap, random samples satisfy
`K_full = o - 1` and `ker(E) = {0}` for every `K < o`. The origin degree
does not beat `K_full + 1` on those samples.

Trapped kernels, with `ker(E) != {0}` and every basis vector satisfying
`P(0) = 0`:

| instance | K | o | `K_full` | kernel |
|---|---:|---:|---:|---|
| sym d=5, N=12 | 2 | 3 | 1 | one quadratic, `e_1 + e_2` over `F_3` |
| sym d=5, N=14 | 2 | 4 | 1 | one-dimensional, `P(0) = 0` |
| sym d=5, N=14 | 3 | 4 | 1 | trapped, dimension 14 |
| sym d=5, N=16 | 3 | 4 | 2 | trapped |
| GL d=3, N=12 | 2,3,4 | 5 | 1 | at `K = 2`: `2x_0+2x_1+2x_0 x_1+x_11` and two multiples by `x_0`, `x_1` |
| GL d=5, N=12 | 2..5 | 6 | 1 | at `K = 2`: the same shape on coordinates `0,2,4` |
| low-cube d=3, N=12 | 6 | 7 | 5 | trapped |
| low-cube d=3, N=14 | 6 | 8 | 5 | trapped |

The symmetric quintic kernel polynomial `sum_i x_i + sum_{i<j} x_i x_j`
vanishes at weights `6` and `8`, the nonzero zeros of `q_5` at `N = 12`,
and it vanishes at the origin because it has no constant term. The `GL`
kernels are quadratic identities among three coordinates of the twisted
zero set. Every dumped basis vector has `P(0) = 0`.

`Delta / M` for random `q` at `K = d` is `0` or `1/M`. For the symmetric
cubic at `N = 12`, `K = 3`, `Delta = 156` and `M = 299`. The Gram is a
weaker certificate than `rank(E)`: `K_gram <= K_full`, and equality fails
often. Neither threshold grows faster than the already measured origin
degree.

## Asymptotic takeaway

For Muse: the global `rank(E)` test is real on generic zero sets, and it
is exactly the statement `K_full = o - 1`. That threshold follows `o`, and
`o` for unstructured degree-`d` samples stays near `N/2` while `d` rises
from `2` to `5`. The ratio `o/d` therefore falls. The symmetric BBR family
keeps `o` small, and its pair ceilings `27, 36, 53` remain the classical
`3^d`-scale cutoffs, with later Lucas jumps in `o_sym` that arrive only
after the pair has already died for `d = 4`. A nontrivial ideal trapped in
`{P : P(0) = 0}` exists on structured instances, and it does not open a
gap that grows with `d` or with `N`.

## Replay

```sh
python3 -B experiments/wave6d_higher_degree/verify.py
```

The stored tables are `artifacts/symmetric.tsv`, `artifacts/origins.tsv`,
`artifacts/ranks.tsv`, `artifacts/n18_sep_bounds.tsv`, and
`artifacts/kernels.json`. `collect_ranks.py` rebuilds the rank grid from
the engine. The verifier recomputes every `o_sym` and pair bit, checks
unrestricted origin degrees of the symmetric and `e_2` rows with the
repository interpolator, rebuilds `N = 12`, `K <= 3` ranks from the
definition of `E` and `G'`, and rejects tampered values.

Expected tail:

```
TAMPER_REJECTED
BBR_SANITY_OK
B_SUM_GATE_OK
VERIFIED 581/581
```
