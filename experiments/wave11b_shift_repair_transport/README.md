# Wave 11B — exact shift-repair transport

**KILL** shift-repair transport as a route to `o(Z(q)) = ω(log N)` on the hard cubics.

The translate is degree-preserving, and the leak set is repaired by a genuine degree-`(d-1)` gate. On every exhaustively checked shift of the random cubic at `N = 8, 10, 12`, the repaired product has degree exactly `N - 1`. The same exhaustive scan gives best savings `2` on `Tr(x^7)` at `N = 8, 10, 12`. Multilinear reduction never drops the product degree below `D_1(x_0) + d_rep_L(x_0)`. Restricting to a maximum singular subspace of the derivative raises the savings only to `3` or `4` on the random and trace cubics, while true `o` is `4, 5, 6, 7`. Dickson and bent+cubic do reach `o`, and only by cutting out a codimension-`1` flat of an affine derivative.

`N = 16` was not scanned. No Lean file was added. Do not merge unless requested.

## Mechanism

For `x_0 ∈ Z(q) \ {0}` and an `H`-gate of the shifted function `q(x ⊕ x_0)`,

```
H_tilde(x) = H(x ⊕ x_0),    deg H_tilde = D_1(x_0) = d_H(q(· ⊕ x_0)).
```

`H_tilde` leaks only on

```
L_{x_0} = {x : q(x) = 1 and q(x ⊕ x_0) = 0} ⊆ {Δ_{x_0} q = 1}.
```

A repair `R` with `R(0) = 1` and `R|_{L} = 0` makes `H_0 = H_tilde · R` an origin gate, so `o(Z(q)) ≥ N - deg(H_0)`. Two repair degrees are recorded:

- `d_rep_L(x_0) = d_H` of the leak indicator,
- `d_rep_D(x_0) = d_H(Δ_{x_0} q)`.

The polar rank of the quadratic `Δ_{x_0} q` is exact for every `x_0 ∈ Z(q) \ {0}`. The restricted test builds a maximum linear subspace through `0` inside `{Δ = 0}` and multiplies the restricted shifted gate by a minimum-degree `F_3` gate of that subspace.

## Baseline degrees

Duality `o + d_H = N` holds on all 24 rows.

| family | N=8 o | N=10 o | N=12 o | N=14 o |
|---|---:|---:|---:|---:|
| random cubic | 4 | 5 | 6 | 7 |
| Tr(x^7) | 4 | 5 | 6 | 7 |
| Tr(x^3+x^7) | 4 | 5 | 6 | 7 |
| Dickson | 4 | 5 | 6 | 7 |
| bent+cubic | 4 | 5 | 6 | 7 |
| e1+e2+e3 | 2 | 2 | 3 | 3 |

## Minimum derivative rank

`min r = (1/2) min rank(Δ_{x_0} q)` over `x_0 ∈ Z(q) \ {0}`. The minimum is exact.

| family | N=8 | N=10 | N=12 | N=14 |
|---|---:|---:|---:|---:|
| random cubic | 2 | 3 | 4 | 4 |
| Tr(x^7) | 2 | 3 | 4 | 5 |
| Tr(x^3+x^7) | 2 | 3 | 4 | 5 |
| Dickson | 0 | 0 | 0 | 0 |
| bent+cubic | 0 | 0 | 0 | 0 |
| e1+e2+e3 | 0 | 1 | 0 | 1 |

On the random and trace cubics the cheapest derivative still has rank growing with `N`. Dickson derivatives are affine, so the quadratic rank is `0`. The `e1+e2+e3` rank drops to `0` precisely when `N ≡ 0 (mod 4)` and translation by the all-ones vector preserves the weight modulo `4`.

## Exhaustive product degree

Every `x_0 ∈ Z(q) \ {0}` was tested at `N = 8, 10`, and at `N = 12` for the random cubic, `Tr(x^7)`, and `e1+e2+e3`. The product uses the particular minimum-degree shifted gate and the particular minimum-degree leak repair. On every one of these rows `min deg(H_0) = min (D_1 + d_rep_L)`: the multilinear product does not cancel.

| family | N | shifts | min D_1 | min d_rep_L | min deg(H_0) | best savings | o |
|---|---:|---:|---:|---:|---:|---:|---:|
| random cubic | 8 | 115 | 4 | 3 | 7 | 1 | 4 |
| Tr(x^7) | 8 | 127 | 4 | 2 | 6 | 2 | 4 |
| Tr(x^3+x^7) | 8 | 143 | 4 | 2 | 6 | 2 | 4 |
| Dickson | 8 | 135 | 4 | 1 | 5 | 3 | 4 |
| bent+cubic | 8 | 135 | 4 | 1 | 5 | 3 | 4 |
| e1+e2+e3 | 8 | 71 | 4 | 0 | 6 | 2 | 2 |
| random cubic | 10 | 503 | 5 | 4 | 9 | 1 | 5 |
| Tr(x^7) | 10 | 511 | 5 | 3 | 8 | 2 | 5 |
| Tr(x^3+x^7) | 10 | 551 | 5 | 4 | 9 | 1 | 5 |
| Dickson | 10 | 527 | 5 | 1 | 6 | 4 | 5 |
| bent+cubic | 10 | 527 | 5 | 1 | 6 | 4 | 5 |
| e1+e2+e3 | 10 | 255 | 6 | 1 | 8 | 2 | 2 |
| random cubic | 12 | 2063 | 6 | 5 | 11 | 1 | 6 |
| Tr(x^7) | 12 | 2023 | 6 | 4 | 10 | 2 | 6 |
| e1+e2+e3 | 12 | 991 | 7 | 0 | 9 | 3 | 3 |

On the random cubic, `D_1(x_0) = d_H(q)` and `d_rep_L(x_0) = d_H(q) - 1` for every shift at `N = 8, 10, 12`. The naive sum is `N - 1`, and the product degree equals that sum. Savings stay `1` while `o` grows.

`e1+e2+e3` is the one family where the translate recovers the true origin degree: savings `2, 2, 3` match `o`. That recovery does not grow past the already-known values `o = 2, 2, 3`, and at `N = 12` the empty-leak shift is the weight-preserving translation by the all-ones vector.

## Sampled shifts and restricted transport

At `N = 14`, and for the restricted construction at every `N`, the scan uses the minimum-rank shift, the minimum-leak shift, the maximum-rank shift, a weight-1 zero when one exists, and two or three deterministic samples. `rest sav` is the best `N - deg(H_rest · R_sub)` among those shifts.

| family | N | o | min r | prod sav | rest sav | D_1 | d_rep_L |
|---|---:|---:|---:|---:|---:|---:|---:|
| random cubic | 8 | 4 | 2 | 1 | 3 | 4 | 3 |
| Tr(x^7) | 8 | 4 | 2 | 2 | 4 | 4 | 2 |
| e1+e2+e3 | 8 | 2 | 0 | 2 | 2 | 4–6 | 0–2 |
| random cubic | 10 | 5 | 3 | 1 | 3 | 5 | 4 |
| Tr(x^7) | 10 | 5 | 3 | 2 | 3 | 5 | 3 |
| e1+e2+e3 | 10 | 2 | 1 | 2 | 2 | 6–7 | 1–2 |
| random cubic | 12 | 6 | 4 | 1 | 3 | 6 | 5 |
| Tr(x^7) | 12 | 6 | 4 | 2 | 3 | 6 | 4 |
| e1+e2+e3 | 12 | 3 | 0 | 3 | 3 | 7–9 | 0–2 |
| random cubic | 14 | 7 | 4 | 1 | 4 | 7 | 6 |
| Tr(x^7) | 14 | 7 | 5 | 1 | 3 | 7 | 6 |
| Tr(x^3+x^7) | 14 | 7 | 5 | 1 | 3 | 7 | 6 |
| Dickson | 14 | 7 | 0 | 6 | 7 | 7 | 1 |
| bent+cubic | 14 | 7 | 0 | 6 | 7 | 7 | 1 |
| e1+e2+e3 | 14 | 3 | 1 | 3 | 3 | 8–9 | 2–3 |

The `N = 14` product savings are from the sampled shifts. The exhaustive `N = 12` table already shows that a missed shift can improve `Tr(x^7)` savings from `1` to `2`; even that exhaustive champion stays at savings `2` against `o = 6`.

Restricted savings on the random cubic are `3, 3, 3, 4`. On `Tr(x^7)` they are `4, 3, 3, 3`. Both stay far below `o` after `N = 8`. The subspace gate is an `F_2`-linear flat through the origin, which is the extraction route this wave was required to avoid, and even that flat does not produce savings that track `o`.

Dickson and bent+cubic restricted savings equal `o` at every scanned `N`. Their minimum-rank derivatives are affine, the singular subspace has codimension `1`, and the repair is a degree-`1` cut. That is a flat restriction of a quadratic or near-quadratic zero set, not a global cubic argument.

## Degree drop

On every exhaustive row the best product degree equals the best naive sum `D_1 + d_rep_L`. Sampling other points of the minimum-degree solution spaces did not lower the product degree on the recorded shifts. Repairing the full derivative instead of the leak set is never cheaper in the stored products: `d_rep_D ≥ d_rep_L`, and `deg(H_tilde · R_Δ)` is at least the leak-repair product degree on the hard cubics.

## Kill / advance

**KILL** unrestricted shift-repair transport on the random cubic: every shift at `N = 8, 10, 12` has `deg(H_0) = N - 1`.

**KILL** the same transport on `Tr(x^7)`: exhaustive best savings are `2, 2, 2` at `N = 8, 10, 12`, and the `N = 14` sample stays at savings `1`.

**KILL** the transport as a bound that grows on `e1+e2+e3`: it matches `o = 2, 2, 3, 3` and does not produce a larger certificate.

**KILL** singular-subspace restriction as a subcube-free improvement on the hard cubics: best recorded savings are `3` or `4`, the cut is an `F_2`-linear flat, and `deg(R_sub)` is often strictly larger than the codimension.

**ADVANCE, finite only:** the leak really is a degree-`(d-1)` repair problem, and `D_1 + d_rep_L` can fall below `N`. The deficit is `1` or `2` on the hard cubics and does not track `o`.

## Replay

```sh
python3 -B experiments/wave11b_shift_repair_transport/run.py rank
python3 -B experiments/wave11b_shift_repair_transport/run.py base
python3 -B experiments/wave11b_shift_repair_transport/run.py exhaust 8
python3 -B experiments/wave11b_shift_repair_transport/run.py exhaust 10
python3 -B experiments/wave11b_shift_repair_transport/run.py exhaust 12 rand_cubic tr7 e123
python3 -B experiments/wave11b_shift_repair_transport/run.py shifts 14
python3 -B experiments/wave11b_shift_repair_transport/verify.py
```

Each command stays inside the 3-minute cap. Expected verifier tail:

```
TAMPER_REJECTED
BBR_SANITY_OK
B_SUM_GATE_OK
VERIFIED 47/47
```
