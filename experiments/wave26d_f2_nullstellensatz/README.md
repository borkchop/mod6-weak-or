# Wave 26D: `F_2` zero-set dimension and Nullstellensatz over `F_3`

## Verdict

This angle does **not** prove `d = ω(log N)` for unrestricted mod-6 weak-OR
pairs. The Tardos–Barrington bound `d = Ω(log N)` remains the verified
universal lower bound.

The proposed replacement for the `2^{-d}` loss was: find, inside every
degree-`d` zero set `Z(q) ⊆ F_2^N`, a structured set large enough that
Alon's Combinatorial Nullstellensatz over `F_3` forces the partner degree
above `O(log N)`. Three independent gaps stop that argument.

1. A general `F_2`-linear zero subspace does not transfer its dimension to
   `F_3` origin degree.
2. The structures that do transfer degree are Tardos–Barrington block cubes,
   and the guaranteed dimension of those cubes is logarithmic on the scale
   `N = 2^{Θ(d)}`.
3. Cohen–Tal subspace dimension on that same scale is `O(d)`, while the
   counting engine needs dimension far larger than `2d`.

No Lean file is added. A universal bound stronger than `Ω(log N)` was not
proved.

## Setup

A mod-6 weak-OR pair is a polynomial `q` over `F_2` and a polynomial `F`
over `F_3`, both of degree at most `d`, with `q(0) = F(0) = 0` and
`Z(q) ∩ Z(F) = {0}` on `{0,1}^N`.

The origin degree `o_{F_3}(Z(q))` is the least degree of a polynomial over
`F_3` that equals `1` at the origin and `0` on `Z(q) \ {0}`. A partner `F`
of degree `b` produces the separator `1 - F^2` of degree at most `2b`, so
`o_{F_3}(Z(q)) ≤ 2b`. Conversely, an origin separator of degree `K` yields
the partner `1 - P` of degree `K`. Thus a lower bound on origin degree is a
lower bound on partner degree only up to the factor `2`, unless the
separator itself is produced by a degree-preserving restriction.

Tardos–Barrington (1998), Lemma 3, builds disjoint blocks
`S^1, …, S^k` on which one CRT component is constant. The combination
vectors form a `k`-dimensional block cube. After `j` blocks, the next block
is a common zero of the restricted polynomials, and inclusion–exclusion
makes the fresh-variable budget
`1 + (q-1) ∑_{i} binom(j,i) (d-i)`. For `k = Θ(d)` that budget is
`2^{Θ(d)}`. Lemma 5 then forces the other component to weakly represent OR
on those `k` blocks. For modulus 6 this yields `N ≤ 2^{O(d)}`.

## Barrier 1: linear subspaces do not carry `F_3` degree

Cohen–Tal give, for every degree-`d` polynomial over `F_2`, an affine
subspace of dimension `Ω(d · N^{1/(d-1)})` on which the polynomial is
constant. Through the origin, and with `q(0) = 0`, that constant is `0`.
The bound is tight for `d ≤ log N / 10`.

On the Tardos–Barrington scale `N = d · 2^d`, the guaranteed dimension is
only `O(d)`. The repo budget `N ≤ m + S_d(m)` produces the dimensions in
the scale table below.

Even a larger subspace would not finish the argument. An `F_2`-linear
change of coordinates is not an `F_3`-linear change of coordinates: on
Boolean inputs, `x XOR y = x + y + xy` over `F_3`. A general subspace is
therefore not a coordinate grid, and Combinatorial Nullstellensatz does not
apply in the ambient coordinates. The counting engine only gives
`2^m ≤ ∑_{j ≤ 2d} binom(N, j)`.

The `d = 2`, `N = 10` witness `q = OR(parity_A, parity_B)` makes the gap
exact:

* `Z(q)` is the linear subspace of dimension `8` cut out by the two even
  parities;
* the partner `w_A^2 + w_B^2` has degree `2`;
* the independently recomputed origin degree is `4`.

So a zero subspace of dimension `8` coexists with origin degree `4`.
Dimension alone does not force `o_{F_3} ≥ m`.

## Barrier 2: block cubes transfer degree, and their dimension stays logarithmic

A Tardos–Barrington block cube is different. Identifying the variables
inside each block is a strict restriction: the restricted partner is still
a polynomial of degree at most `d` over `F_3`, now in `k` variables. If the
cube lies in `Z(q)`, that restriction weakly represents `OR_k` over `F_3`.
Tardos–Barrington Corollary 2 then requires `2d ≥ k`. Equivalently, a block
cube of dimension `k` forces partner degree at least `⌈k/2⌉`.

This is the Nullstellensatz content of the restriction: on the `k`-cube,
the origin indicator has degree `k`, and the restricted separator `1 - F^2`
has degree at most `2d`.

The same mechanism is already visible on the symmetric seed
`q = e_1 + e_2 + e_3`. That polynomial vanishes on every weight divisible
by `4`, so `⌊N/4⌋` disjoint 4-blocks form a zero cube.

| `N` | block-cube dimension | `2d` at `d = 3` | degree-3 partner |
|---:|---:|---:|---|
| 27 | 6 | 6 | exists |
| 28 | 7 | 6 | impossible |

The `N = 27` witness survives because `6 ≤ 2·3`. The `N = 28` cube has
dimension `7 > 6`, which is the finite kill already formalized in
`Deg3SymKill`. Raising `N` from 27 to 28 moves the cube dimension by one.
It does not produce dimension `ω(log N)`.

To beat `Ω(log N)` by this route, every degree-`d` polynomial would need a
zero block cube of dimension `ω(d)` already at some `N = 2^{o(d)}`.
Lemma 3 only guarantees such a cube once `N` reaches the inclusion–exclusion
budget `2^{Θ(k)}`. Wave 22A checked that the same budget is the
Chevalley–Warning sum of degrees for the derivative system, and that the
budget is tight on a degree-2 slice. The present scans do not find larger
cubes on random instances: exact block-cube dimension stays between `3` and
`6` for the sampled polynomials with `N ≤ 12`.

## Barrier 3: counting needs more dimension than Cohen–Tal supplies

If a zero subspace of dimension `m` is plugged into the counting engine, a
contradiction with separator degree `2d` requires
`2^m > ∑_{j ≤ 2d} binom(N, j)`. The least such `m` is `count_need_m` below.

| `d` | `N = d·2^d` | Cohen–Tal `m` | TB block `k` | `count_need_m` | `2d` |
|---:|---:|---:|---:|---:|---:|
| 3 | 24 | 5 | 3 | 18 | 6 |
| 4 | 64 | 6 | 4 | 33 | 8 |
| 6 | 384 | 8 | 6 | 74 | 12 |
| 8 | 2048 | 10 | 8 | 132 | 16 |
| 10 | 10240 | 12 | 10 | 206 | 20 |

The guaranteed subspace dimension tracks `d`, hence `O(log N)` on this
scale. The counting threshold grows much faster. Closing that gap would
require a zero-subspace theorem of dimension `ω((log N)^2)`, which
Cohen–Tal does not give and which the tightness examples rule out for
unrestricted degree-`d` polynomials.

## Nonlinear images, sunflowers, and rank

A degree-`r` polynomial embedding `φ : {0,1}^m → Z(q)` can be composed with
an origin separator. The composed separator on the `m`-cube has degree at
most a constant times `r` times the ambient separator degree, so the forced
partner degree is at most proportional to `m / r`. A nonlinear embedding
therefore needs a larger parameter `m` than a block cube needs, and it
still has to land inside `Z(q)`. The scan's bounded search for quadratic
graphs found image dimension at most `3` on the sampled instances.

A sunflower inside `Z(q)` constrains a partner only on the sunflower
points. Origin degree is a property of the whole zero set. In the scans,
petal counts increase with `|Z(q)|` and do not track origin degree. The
two-block witness has sunflower count `4` and origin degree `4`; `e_2` at
`N = 10` has sunflower count `10` and origin degree `4`.

Bhowmick–Lovett and the later partition-rank theorems say that bias implies
low rank. They do not say that an arbitrary degree-`d` polynomial has a
large zero grid. High rank is compatible with the random samples, whose
origin degrees at `N = 10` and `N = 12` sit at `5` and `6`.

## Computational record

`scan.cpp` checks the three witnesses, then records zero-set size, a
greedy lower bound on zero-subspace dimension, exact block-cube dimension
when the search finishes, sunflower count, origin degree for `N ≤ 12`, and
the quadratic-image probe. `subex = -2` means the exact subspace search hit
its node limit; the printed subspace value is then only a greedy lower
bound. `blkex = -1` means exact block search was not attempted.

Checked witnesses:

* repo matching pair, `d = 2`, `N = 10`: weak-OR holds, origin degree `4`,
  exact block-cube dimension `4`;
* two-block parity pair, `d = 2`, `N = 10`: weak-OR holds, `Z(q)` is an
  `8`-dimensional subspace, origin degree `4`, exact block-cube dimension
  `4`;
* symmetric seed `e_1+e_2+e_3`, `d = 3`, `N = 27`: weak-OR holds,
  `|Z(q)| = 33550336`, block-cube lower bound `6`.

Random samples, exact block dimension where computed:

* `N = 10`, `d = 2`: block dimension `4` or `5`, origin degree `5`;
* `N = 10`, `d = 3`: block dimension `4`, origin degree `5`;
* `N = 12`, `d = 2`: block dimension `5` or `6`, origin degree `6`;
* `N = 12`, `d = 3,4`: block dimension `4` or `5`, origin degree `6`;
* `N = 16`, `d = 3,4`: greedy subspace lower bound `4` or `5`, greedy
  block lower bound `4` or `5`.

These finite values are not an asymptotic theorem. They match the
logarithmic scale of the proved barriers, and they show that the extremal
witnesses do not hide a larger Nullstellensatz grid than the block cubes
already used by Tardos–Barrington.

## What would still be needed

A proof of `d = ω(log N)` along this line needs a structure theorem with
all three of the following properties, for every degree-`d` polynomial over
`F_2`:

* the structure lies in `Z(q)` and contains the origin;
* its size or rank is `ω(log N)` already for some `N = 2^{o(d)}`;
* restriction or Nullstellensatz over `F_3` converts that size into a
  partner-degree lower bound of the same order.

Linear subspaces fail the third property and, on the Tardos–Barrington
scale, the second. Block cubes satisfy the third property, and the known
existence theorem supplies only logarithmic dimension. Nonlinear images and
sunflowers have not been shown to satisfy the second and third properties
simultaneously.

## Replay

```
g++ -O3 -std=c++17 experiments/wave26d_f2_nullstellensatz/scan.cpp -o /tmp/wave26d_scan
/tmp/wave26d_scan
python3 experiments/wave26d_f2_nullstellensatz/verify.py
```

The scanner finished in 68 seconds. The independent checker recomputes the
witness partners, the two origin degrees, the subspace test, the symmetric
block cubes, and the scale inequalities, then prints `VERIFIED` and
`TAMPER_REJECTED`. Raw scanner output is in `results.txt`.
