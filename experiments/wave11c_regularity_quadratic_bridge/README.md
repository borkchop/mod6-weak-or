# Wave 11C — regularity / quadratic-system castle bridge

**VERDICT: KILL the low-rank regularity bridge as a uniform `Omega(N/r)` origin-degree theorem.**

Adversarial `r = 3` quadratics at `N = 12` reach exact `o_{F_3}(Z(Q_1,Q_2,Q_3)) = 2`. That hits the kill gate `o <= 2` at `N = 12`. At `N = 14` the locked adversarial search stayed at `o = 3` for `r = 2, 3`, so the same crush was not reproduced one step later. The weaker floor `o >= floor(N/(2r))` still holds on every locked adversarial row, and every such row beats `dim_coord` because the crushers have `dim_coord = 0`. That weaker floor is not a clean `Omega(N/r)` theorem: `N/r = 4` at `N = 12, r = 3`, while the adversarial value is `2`.

Random hill-climbing from unstructured quadratics did **not** find the crush. The minimizers sit next to the symmetric pair `(e_2, e_1+e_2)`, whose common zero set is the weight-multiple-of-4 set, plus one ANF flip.

No Lean. Do not merge unless requested.

## Definitions

`Z(Q_1,...,Q_r) = {x : Q_i(x) = 0 for all i}`, with each `Q_i` a mod-2 polynomial of degree at most `2` and `Q_i(0) = 0`.

`o_{F_3}(S)` is the least degree of a separator `P` over `F_3` with `P(0) = 1` and `P = 0` on `S \ {0}`. Every locked row stores an exact separator and a dual H-gate of degree `N - o`, and the verifier checks `o + d_H = N`.

`dim_coord(S)` is the largest origin coordinate subcube contained in `S`.

The one-flip adversary starts from the structured tuple

* `Q_1 = e_2`
* `Q_2 = e_1 + e_2`
* `Q_3 =` Dickson quadratic
* `Q_4 =` bent quadratic

and keeps the lowest-`o` system among that tuple and its one-coefficient ANF neighbours.

## Random quadratic systems

Each cell is `min o / min dim_coord` over three deterministic samples.

| N | r=1 | r=2 | r=3 | r=4 |
|---:|---|---|---|---|
| 8 | 4/1 | 3/0 | 2/1 | 2/0 |
| 10 | 5/2 | 4/1 | 3/1 | 3/0 |
| 12 | 6/3 | 5/0 | 4/1 | 3/0 |
| 14 | 7/2 | 6/1 | 5/0 | 4/0 |

Random systems lose about one degree of `o` per added quadratic and stay well above `dim_coord`. They do **not** crush `o` to `O(log N)` in this range.

## Structured systems

| family | N | r=1 | r=2 | r=3 | r=4 |
|---|---:|---:|---:|---:|---:|
| e2e1 | 8 | 2 | 2 | 2 | 2 |
| e2e1 | 10 | 4 | 2 | 2 | 1 |
| e2e1 | 12 | 6 | 3 | 3 | 3 |
| e2e1 | 14 | 8 | 3 | 3 | 2 |
| Dickson blocks | 14 | 7 | 7 | 7 | 7 |
| disjoint `e_2` blocks | 14 | 8 | 4 | 5 | 6 |
| coordinate linear forms | 14 | 13 | 12 | 11 | 10 |
| AND-pair pins | 14 | 12 | 10 | 8 | 6 |

Linear forms do not crush `o`: `r` independent coordinates give `o = N-r`. Dickson blocks stay at the single-Dickson value `o = N/2`. The small values come from the symmetric catalogue, especially `(e_2, e_1+e_2)`.

Un-locked scaling check: `e2e1` with `r = 2` has `o = 4` at `N = 16`, matching `e_1+e_2+e_3`. That family grows like the weight-mod-4 origin degree, not like a collapse to `2`.

## Adversarial minima

Hill-climb from random starts, then the locked one-flip adversary. Cells are adversarial `o`. `floor(N/(2r))` is the advance floor.

| N | r | hill o | adv o | adv dim_coord | floor(N/(2r)) | N/r | kill `o<=2` |
|---:|---:|---:|---:|---:|---:|---:|---|
| 12 | 2 | 5 | 3 | 0 | 3 | 6.00 | no |
| 12 | 3 | 4 | **2** | 0 | 2 | 4.00 | **yes** |
| 12 | 4 | 3 | 2 | 0 | 1 | 3.00 | yes, r=4 |
| 14 | 2 | 6 | 3 | 0 | 3 | 7.00 | no |
| 14 | 3 | 5 | 3 | 0 | 2 | 4.67 | no |
| 14 | 4 | 4 | 2 | 0 | 1 | 3.50 | yes, r=4 |

Full adversarial `o` table:

| N | r=1 | r=2 | r=3 | r=4 |
|---:|---:|---:|---:|---:|
| 8 | 2 | 2 | 1 | 1 |
| 10 | 4 | 2 | 2 | 1 |
| 12 | 6 | 3 | 2 | 2 |
| 14 | 8 | 3 | 3 | 2 |

`r = 2` never reached `o <= 2` at `N = 12, 14`. `r = 3` did, at `N = 12`. Both stay on or above `floor(N/(2r))` and strictly above `dim_coord`.

## Single-step `d = 3 -> d = 2` slices

`coord_*`, `lin_*`, and `quad_*` are origin degrees after intersecting `Z(q)` with one hyperplane or one quadratic zero set. `shift_*` is `o` of `{x : q(x) = q(x XOR a) = 0}` over origin-preserving shifts: weight-1 zeros of `q` when they exist, otherwise the first low-weight zeros. For `e_1+e_2+e_3` every weight-1 point is a one of `q`, so those shifts are weight-4 zeros.

| family | N | o | dim_coord | coord min/med | lin min/med | quad min/med | shift min/med/max |
|---|---:|---:|---:|---|---|---|---|
| random cubic | 10 | 5 | 3 | 4/4 | 4/4 | 4/4 | 4/4/5 |
| random cubic | 12 | 6 | 3 | 5/6 | 5/5 | 5/5 | 5/5/5 |
| random cubic | 14 | 7 | 4 | 6/7 | 6/6 | 6/6 | 6/6/6 |
| Tr(x^7) | 10 | 5 | 1 | 4/4 | 4/4 | 4/4 | 5/5/5 |
| Tr(x^7) | 12 | 6 | 4 | 5/5 | 5/5 | 5/5 | 5/5/5 |
| Tr(x^7) | 14 | 7 | 3 | 6/7 | 6/6 | 6/6 | 6/6/6 |
| Tr(x^3+x^7) | 10 | 5 | 2 | 5/5 | 4/4 | 4/4 | 5/5/5 |
| Tr(x^3+x^7) | 12 | 6 | 3 | 5/6 | 5/5 | 5/5 | 5/5/5 |
| Tr(x^3+x^7) | 14 | 7 | 3 | 6/6 | 6/6 | 6/6 | 6/6/6 |
| e1+e2+e3 | 10 | 2 | 0 | 2/2 | 2/2 | 2/2 | 2/2/2 |
| e1+e2+e3 | 12 | 3 | 0 | 2/2 | 2/2 | 2/3 | 3/3/3 |
| e1+e2+e3 | 14 | 3 | 0 | 3/3 | 3/3 | 3/3 | 3/3/3 |

On random and trace cubics, one linear or quadratic restriction drops `o` by `0` or `1`. At `N = 14` the derivative slice keeps `6/7` of `o`. The slice reduction preserves a large fraction of origin degree on those families. It does not by itself create an `omega(log N)` lower bound, because the unrestricted cubic values in this range are already `N/2`.

## Kill / advance gate

* **KILL** the low-rank branch as an `Omega(N/r)` castle: adversarial `r = 3` quadratics reach `o = 2` at `N = 12`.
* The crush is structured, not a random-hill-climb phenomenon. Random `r = 3` systems still have `o = 4, 5` at `N = 12, 14`.
* `N = 14` adversarial `r = 2, 3` stayed at `o = 3` in the locked one-flip search, above the kill threshold `2` and equal to `floor(N/4)`.
* The weaker numerical floor `floor(N/(2r))` was not broken on the locked rows.
* One-step slices of random/trace cubics preserve `o-1` or `o`.

## Replay

```sh
python3 -B experiments/wave11c_regularity_quadratic_bridge/verify.py
```

```
TAMPER_REJECTED
BBR_SANITY_OK
B_SUM_GATE_OK
VERIFIED 208/208
```
