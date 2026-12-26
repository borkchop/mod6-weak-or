# Wave 11A — exact basepoint locus `B_D(q)` and origin trapping

**KILL** the naive claim that `B_D(q)` is tiny or empty near `D = N/2`. On `e1+e2+e3`, `|B_{N/2}|` equals `|Z(q)|` at `N = 10, 12, 14`, and the locus stays nonempty until `D = 6, 8, 9, 11`.

**ADVANCE, finite structural map only:** on random cubic, `Tr(x^7)`, `Tr(x^3+x^7)`, Dickson, and bent+cubic at `N = 8, 10, 12, 14`, the translated origin degree is constant and equal to `N/2`. The origin is generic, and `B_D(q)` is already empty for every `D >= N/2`. Origin trapping appears on `e1+e2+e3` and on the locked adversarial cubics, where `o(Z(q) XOR x)` is a function of Hamming weight and `B_D` is a union of weight shells. The last nonempty locus is an isolated corner, or the complementary pair `{0, 1^N}` when `N` is divisible by 4. No scanned cubic beat the `e1+e2+e3` origin degree `2, 2, 3` at `N = 8, 10, 12`.

This does not prove `o(Z(q)) = omega(log N)`. It maps the finite locus that the Wave 10 reduction says is equivalent to that bound.

No Lean file was added. Do not merge unless requested.

## Definitions

`Z(q) = {x : q(x) = 0}`. Degrees are multilinear degrees over `F_3`.

* `o(Z(q) XOR x)` is the least degree of a separator that is `1` at `x` and `0` on `Z(q) \ {x}`.
* `I({q=1})_{<= D}` is the space of degree-`<= D` polynomials vanishing on `{q=1}`.
* `B_D(q) = {x in Z(q) : H(x) = 0 for every H in I({q=1})_{<= D}}`.
* Equivalently, `x in B_D(q)` iff `o(Z(q) XOR x) <= N - D - 1`.
* The engine computes every translated degree from one incremental `F_3` column span of the monomials restricted to `Z(q)`. The median is the lower median, index `(|Z|-1)//2`.
* `D_empty` is the smallest `D` with `B_D(q)` empty, equal to `N - min_x o(Z(q) XOR x)`.

The `N=8` ideal definition was recomputed independently from a kernel basis of `I({q=1})_{<= D}` on `e1+e2+e3` and the random cubic, and matched the o-map.

## Exact o-distribution

| family | N | \|Z\| | min | med | max | o(0) | gap | D_empty | o constant? |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---|
| random cubic | 8 | 116 | 4 | 4 | 4 | 4 | 0 | 4 | yes |
| Tr(x^7) | 8 | 128 | 4 | 4 | 4 | 4 | 0 | 4 | yes |
| Tr(x^3+x^7) | 8 | 144 | 4 | 4 | 4 | 4 | 0 | 4 | yes |
| Dickson | 8 | 136 | 4 | 4 | 4 | 4 | 0 | 4 | yes |
| bent+cubic | 8 | 136 | 4 | 4 | 4 | 4 | 0 | 4 | yes |
| e1+e2+e3 | 8 | 72 | 2 | 4 | 4 | 2 | 2 | 6 | no |
| random cubic | 10 | 504 | 5 | 5 | 5 | 5 | 0 | 5 | yes |
| Tr(x^7) | 10 | 512 | 5 | 5 | 5 | 5 | 0 | 5 | yes |
| Tr(x^3+x^7) | 10 | 552 | 5 | 5 | 5 | 5 | 0 | 5 | yes |
| Dickson | 10 | 528 | 5 | 5 | 5 | 5 | 0 | 5 | yes |
| bent+cubic | 10 | 528 | 5 | 5 | 5 | 5 | 0 | 5 | yes |
| e1+e2+e3 | 10 | 256 | 2 | 4 | 4 | 2 | 2 | 8 | no |
| random cubic | 12 | 2064 | 6 | 6 | 6 | 6 | 0 | 6 | yes |
| Tr(x^7) | 12 | 2024 | 6 | 6 | 6 | 6 | 0 | 6 | yes |
| Tr(x^3+x^7) | 12 | 2088 | 6 | 6 | 6 | 6 | 0 | 6 | yes |
| Dickson | 12 | 2080 | 6 | 6 | 6 | 6 | 0 | 6 | yes |
| bent+cubic | 12 | 2080 | 6 | 6 | 6 | 6 | 0 | 6 | yes |
| e1+e2+e3 | 12 | 992 | 3 | 5 | 5 | 3 | 2 | 9 | no |
| random cubic | 14 | 8240 | 7 | 7 | 7 | 7 | 0 | 7 | yes |
| Tr(x^7) | 14 | 8192 | 7 | 7 | 7 | 7 | 0 | 7 | yes |
| Tr(x^3+x^7) | 14 | 8192 | 7 | 7 | 7 | 7 | 0 | 7 | yes |
| Dickson | 14 | 8256 | 7 | 7 | 7 | 7 | 0 | 7 | yes |
| bent+cubic | 14 | 8256 | 7 | 7 | 7 | 7 | 0 | 7 | yes |
| e1+e2+e3 | 14 | 4096 | 3 | 6 | 6 | 3 | 3 | 11 | no |

Origin degrees match the Wave 10 locked values. On every non-`e123` row the histogram is a single spike at `N/2`.

`e1+e2+e3` histograms, with `o` determined by Hamming weight:

| N | histogram | weight rule |
|---:|---|---|
| 8 | `2:2, 4:70` | wt 0 and 8: `o=2`; wt 4: `o=4` |
| 10 | `2:1, 3:45, 4:210` | wt 0: `o=2`; wt 8: `o=3`; wt 4: `o=4` |
| 12 | `3:2, 5:990` | wt 0 and 12: `o=3`; wt 4 and 8: `o=5` |
| 14 | `3:1, 4:91, 5:1001, 6:3003` | wt 0: `o=3`; wt 12: `o=4`; wt 4: `o=5`; wt 8: `o=6` |

The two points of degree `2` at `N=8` are `0` and `1^8`. The two points of degree `3` at `N=12` are `0` and `1^{12}`.

## `|B_D(q)|` from `D = N/2` to `N-1`

On every non-`e123` row, `B_D` is empty for all `D >= N/2`.

| family | N | \|B_D\| for D = N/2 .. N-1 | D_empty |
|---|---:|---|---:|
| e1+e2+e3 | 8 | 2, 2, 0, 0 | 6 |
| e1+e2+e3 | 10 | 256, 46, 1, 0, 0 | 8 |
| e1+e2+e3 | 12 | 992, 2, 2, 0, 0, 0 | 9 |
| e1+e2+e3 | 14 | 4096, 1093, 92, 1, 0, 0, 0 | 11 |

## Structure of nonempty `B_D`

On `e1+e2+e3`, every nonempty `B_D` in the sweep is a union of Hamming-weight shells inside `Z(q)`. It is not an affine coset once more than one shell is present: the affine rank equals `N-1` on the large shells. A proper derivative slice `Z(q) ∩ (Z(q) XOR a)` matched none of the proper nonempty loci at `N = 8, 10, 12`, nor the size-92 and size-1 loci at `N = 14`. The one coincidence is `N = 12`, `D = 6`, where `B_D` is all of `Z(q)` and `Z(q)` is invariant under XOR with `1^{12}`.

| N | D | \|B_D\| | geometry |
|---:|---:|---:|---|
| 8 | 4, 5 | 2 | `{0, 1^8}`, a 1-dimensional coset and a weight shell |
| 10 | 5 | 256 | all of `Z`, weight shells 0, 4, 8 |
| 10 | 6 | 46 | `{0}` plus the 45 weight-8 zeros |
| 10 | 7 | 1 | isolated origin |
| 12 | 6 | 992 | all of `Z` |
| 12 | 7, 8 | 2 | `{0, 1^{12}}` |
| 14 | 7 | 4096 | all of `Z` |
| 14 | 8 | 1093 | weights 0, 4, 12 |
| 14 | 9 | 92 | `{0}` plus the 91 weight-12 zeros |
| 14 | 10 | 1 | isolated origin |

So near `D = N/2` the locus is the whole zero set on this family, and it collapses to the origin only at `D = N - o(0) - 1`.

## Adversarial origin trapping

Degree-3 search at `N = 8, 10, 12`: named symmetric cubics, `e1+e2+e3` plus one or two linear terms, and a seeded hill-climb. The locked gap champion maximises `median o - o(0)`. The locked origin champion minimises `o(0)`, breaking ties by gap.

| N | champion | o(0) | min | med | max | gap | Z | hist | D_empty |
|---:|---|---:|---:|---:|---:|---:|---:|---|---:|
| 8 | `e1+e2+e3 + x_0` | 2 | 2 | 5 | 5 | 3 | 128 | `2:1, 4:43, 5:84` | 6 |
| 10 | `e1+e2+e3 + x_0` | 3 | 3 | 6 | 7 | 3 | 528 | `3:10, 5:126, 6:221, 7:171` | 7 |
| 10 | `e1+e2+e3` (min o(0)) | 2 | 2 | 4 | 4 | 2 | 256 | `2:1, 3:45, 4:210` | 8 |
| 12 | `e1+e2+e3 + x_0` | 3 | 3 | 8 | 8 | 5 | 2048 | `3:1, 5:495, 8:1552` | 9 |

What caused the drop:

* Pure `e1+e2+e3` vanishes iff the weight is divisible by 4. The origin is the unique minimum, or pairs with `1^N` when `4` divides `N`. That weight predicate is the structural reason `o(0)` falls to `2, 2, 3`.
* Adding the linear term `x_0` keeps `o(0) = 2` at `N=8` and `o(0) = 3` at `N=12`, while generic zeros rise to median `5` and `8`. The gap grows, and `o` remains weight-determined. At `N=12`, `B_6` has size `496` (weights 0, 4, 8) and `B_7 = B_8 = {0}`.
* At `N=10`, the same linear perturbation raises `o(0)` from `2` to `3`. The deepest origin trap found at `N=10` is still pure `e1+e2+e3`.
* No candidate reached `o(0) = 1`, and none reached an origin degree below `e1+e2+e3`.

Dense random cubics did not trap the origin: 400 samples at `N=8`, 200 at `N=10`, and 60 at `N=12` all had constant `o = N/2`.

## Kill / advance

**KILL** “`B_D(q)` is tiny or empty near `D = N/2`” as a general claim. `e1+e2+e3` fills `B_{N/2}` at `N = 10, 12, 14`. The exact vanishing thresholds on that family are `D = 6, 8, 9, 11`.

**KILL** origin trapping as a generic cubic phenomenon on this range. The five balanced families, and the dense random samples, have constant translated degree `N/2` and empty `B_D` for `D >= N/2`.

**ADVANCE, finite structure:** every nonempty locus locked here is a union of weight shells, and the deepest surviving points are isolated corners. That restriction bounds the geometry of `B_D` on these instances. It does not yet give `o(0) = omega(log N)` for arbitrary degree-3 `q`, because `e1+e2+e3` still realises `o(0) = O(1)` with a large locus above `N/2`.

## Replay

```sh
python3 -B experiments/wave11a_basepoint_locus_map/run_map.py
python3 -B experiments/wave11a_basepoint_locus_map/run_adv.py
python3 -B experiments/wave11a_basepoint_locus_map/verify.py
```

Expected verifier tail:

```
TAMPER_REJECTED
BBR_SANITY_OK
B_SUM_GATE_OK
VERIFIED 188/188
```
