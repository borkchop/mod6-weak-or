# Wave 24C: global algebraic attack on Tardos–Barrington

The unrestricted mod-6 weak-OR degree is **not** improved past
`Ω(log N)`. The global methods below were tested on every quadratic
zero set at `N ≤ 6`, on structured and random families through `N = 24`,
and on hill-climb adversaries at `N = 8, 10`. None of them forces
`d = ω(log N)`.

Replay:

```
python3 -B experiments/wave24c_global_algebraic/run.py
python3 -B experiments/wave24c_global_algebraic/verify.py
```

The verifier prints `VERIFIED` and `TAMPER_REJECTED`. Lean lemmas are in
`Mod6WeakOR/GlobalAlgebraic.lean`.

## Proved in Lean

All five theorems report only `[propext, Classical.choice, Quot.sound]`.
No `sorry`, no `native_decide`.

* `weakOR_and_common_zero`: after coordinatewise AND, a weak-OR pair
  vanishes simultaneously on `x ∧ y` if and only if the supports are
  disjoint. The disjointness pattern is exactly the common-zero pattern
  of the AND-composed pair.
* `weakOR_covers_singletons`: every coordinate singleton is covered by
  `q` or by `F`.
* `originSep_forbids_nonzero_flat`: an origin separator cannot stay
  nonzero on a linear flat of dimension greater than `deg q`. This is
  the global core of `weakOR_ground_le`.
* `weakOR_forbids_nonzero_flat`: the same obstruction for the separator
  `1 - F²` of a weak-OR pair.
* `originSep_degree_ge_coord_subcube`: a coordinate subcube through the
  origin inside `Z(q)` forces separator degree at least the dimension of
  that subcube.

The nonzero-flat argument still pays a factor `2^{deg q}` to manufacture
the flat inside the nonzero set of the separator. That cost is the same
logarithmic scale as Tardos–Barrington.

## Exhaustive origin-degree floors

Every nonzero binary polynomial of the stated degree, with zero constant
term, was enumerated. `MIN_O` is the least `F_3` origin degree of `Z(q)`.

| `N` | `d` | polynomials | `MIN_O` | `MAX_O` |
|---:|---:|---:|---:|---:|
| 4 | 2 | 1023 | 1 | 3 |
| 4 | 3 | 16383 | 1 | 3 |
| 5 | 2 | 32767 | 2 | 4 |
| 6 | 2 | 2097151 | 2 | 5 |

At `N = 6`, `d = 2`, the minimum origin degree is `2`. A degree-`2`
separator is therefore not excluded by origin degree alone. The
Hilbert function of a minimum-origin adversary does **not** saturate
`|Z(q)|` at degree `MIN_O` (`HFULLMIN = 0`). Saturation degree is not a
surrogate for origin degree.

## Why the global invariants do not beat `Ω(log N)`

### Hilbert / Macaulay / evaluation rank

On the record family `e_1 + e_4` at `N = 12`, origin degree is `2` while
the evaluation map on `Z(q)` saturates only at degree `8`. A large
Hilbert function, or a late saturation degree, coexists with a
degree-`2` origin separator. The same gap appears on the exhaustive
`N = 6` adversary.

Reed–Muller gives `|Z(q)| ≥ 2^{N - deg q}`. That lower bound holds on
every cheap row through `N = 24`. Combined with the counting engine it
constrains a zero **subspace**, not an arbitrary zero set, so it does
not raise the general origin degree.

### Affine / combinatorial structure

A coordinate subcube through the origin does force origin degree, and
that lemma is formalized. The adversarial zero sets avoid large
coordinate subcubes:

* matching has coordinate-cube dimension `N/2` at `N = 16, 20, 24`;
* `e_1 + e_4` has coordinate-cube dimension `0` at those lengths;
* the AND of four bits has coordinate-cube dimension `N - 1`.

A linear subspace inside `Z(q)` need not force the same origin degree.
At `N = 8`, `e_3` contains a linear zero flat of dimension `7`, while
the origin degree is `5`. An `F_2`-linear change of coordinates need
not stay degree `1` over `F_3`.

### Nonzero-set flats for the separator

The NZSpan search looks for low-degree `F_3` polynomials with `P(0) = 1`
whose nonzero set contains only low-dimensional linear flats. At
`N = 8`, degree `2`, sampled polynomials realize subspace dimension `4`,
while the product `∏_{i<2}(1 - x_i)` realizes dimension `6`. The
existence proof used by `weakOR_ground_le` remains sufficient at
logarithmic degree; the census does not produce a cheaper flat.

### Communication / rank

For `N = 4, 5, 6`:

* the `F_2` rank of the disjointness matrix is `2^N`;
* the `F_3` rank of the inner-product matrix `⟨x, y⟩` is `N`;
* the singleton fooling number of the intersection pattern is `N`.

The inner-product matrix already has the real zero pattern of
disjointness and rank `N`. Rank of that zero pattern therefore cannot
force degree `ω(log N)`. The AND-composed ranks of parity, `e_2`,
matching, and a single quadratic monomial stay within the monomial
budget `∑_{j ≤ d} C(N, j)`.

OR itself has constant two-party communication complexity, so a
Grolmusz-style multiparty bound does not apply to OR.

## Scaling

The record pair `(e_1 + e_4, weight mod 3)` still has origin degree `2`
at `N = 12` and fails the weight-mod-3 partner at `N = 16`. Cheap
invariants through `N = 24` separate easy families (matching, juntas)
from adversarial ones (`e_1 + e_4`, random cubics and quartics), but
the adversarial rows keep coordinate-cube dimension bounded while
`|Z(q)|` stays above the Reed–Muller floor.

No checked inequality yields `d = Ω((log N)^{1+ε})` or `d = Ω(N^c)`.
The general lower bound remains `d = Ω(log N)`.
