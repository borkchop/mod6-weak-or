# Wave 40B: global character-Gram dual threshold

## Verdict

The coupled character-Gram of `(q, P = 1 - F^2)` does **not** break base 2.
No bound `N ≤ C · α^d` with `α < 2` is proved, and `d = ω(log N)` is not
proved. The dual threshold `K ≤ F(N, d)` is circular: the least `K` that
separates `δ_0` from the low-degree span on `Z(q)` is exactly the `F_3`
origin degree of `Z(q)`, and a weak-OR partner only restates `K ≤ 2d`.

```
VERIFIED
GATE_A_OK
GATE_B_OK
GATE_C_OK
BASE_STILL_2
TAMPER_REJECTED
```

Replay:

```
bash experiments/wave40b_muse_char_gram/run_all.sh
```

No Lean module is added. The universal ceiling on `main` remains
`N ≤ (4/3) d · 2^d`.

## Coupled identity

For a weak-OR pair, `P(x) = 1 - F(x)^2` over `F_3` satisfies `P(0) = 1`,
`deg(P) ≤ 2d`, and `P = 0` on `Z(q) \ {0}`. The coupled measure

```
μ(x) = 1_{q(x)=0} · P(x)
```

is therefore `δ_0`. Every character moment of `μ` equals `1`, so the
coupled character-Gram

```
G_{S,T} = ∑_x μ(x) χ_S(x) χ_T(x)
```

is the all-ones matrix. Rank, nuclear norm and trace powers are then

```
rank(G) = 1,    ||G||_* = m,    tr(G^t) = m^t,
```

where `m` is the number of characters in the cutoff. The same collapse
holds for the mixed Gram of `χ_S(x) ω^{k F(x)}` and for the `F_3`
monomial Gram of `μ`. These numbers do not depend on `N` or `d`.

The uncoupled Grams of `1_{q=0}` and of `P` do not collapse. On the
degree-1 witness at `N = 5`, the `q`-alone Gram of characters of weight
`≤ 1` has rank `6`, while the coupled Gram has rank `1`.

## Dual threshold

The dual threshold is

```
K*(q) = min { K : δ_0 lies in the F_3-span of monomials of degree ≤ K on Z(q) }.
```

This is the origin-separator degree of `Z(q)`. Exact values on the
calibration witnesses:

| pair | `N` | `d` | `K*` | `2d` | real degree of `P` |
|---|---:|---:|---:|---:|---:|
| parity / residue | 5 | 1 | 2 | 2 | 5 |
| two-block | 8 | 2 | 4 | 4 | 8 |
| `e_2`, `e_1` | 8 | 2 | 2 | 4 | 8 |
| two-block | 10 | 2 | 4 | 4 | 10 |
| `wt ≡ 0 (mod 4)`, `C(wt,3)` | 11 | 3 | 2 | 6 | 10 |
| `e_1+e_2+e_3`, `2e_2+e_3` | 12 | 3 | 3 | 6 | 12 |
| same cubic pair | 27 | 3 | `≤ 6` | 6 | — |
| `e_1+⋯+e_4`, `e_2+e_3+e_4` | 36 | 4 | `≤ 8` | 8 | — |

Setting `F(N, d) = 2d` restates the partner budget. A non-circular
threshold would lower-bound `K*(q)` from `N` and `deg(q)` alone, with
that lower bound exceeding `2d` once `N` is large. Character-Gram
spectra over `C` do not supply it: on every cube witness above,
the `{0,1}`-function `P` has real degree `N` or `N-1`, while
`deg_{F_3}(P) ≤ 2d`.

## Algebraic obstruction

Three exact mismatches stop the upgrade.

1. **Coupled collapse.** After the partner is present, `μ = δ_0`, so
   every spectral invariant of `G_{q,P}` is a universal constant. The
   same all-ones matrix appears at `N = 5` and at `N = 27`.
2. **Real versus `F_3` degree.** Complex character sums see the real
   multilinear degree of `P`, which is typically `N`. The budget
   `K ≤ 2d` is an `F_3` degree. The transfer fails already at `N = 5`.
3. **Integer lift.** If `F` is lifted to `{0,1,2}`, then `1 - F^2`
   takes the value `-3` whenever `F = 2`. On the two-block pair at
   `N = 10` the integer coupled mass is `-674`, not `1`. Boolean `P`
   restores the delta, and then the `F_3` degree bound is the only
   remaining constraint.

The `F_3` dual threshold itself stays at most `2d` on the BBR and
symmetric witnesses at `N = 8, 10, 27, 36`. Any ceiling proved only
from this threshold must sit above those lengths. At `d = 4` the
surviving length `36` already exceeds `2^d`.

## Muse gates

| Gate | Check | Result |
|---|---|---|
| A, degree 1 | `(parity, weight mod 3)` is weak-OR at `N = 5`, and `5 ≤ 6·1+1` | pass |
| B, BBR | pairs survive at `(2,8)`, `(2,10)`, `(3,27)`, `(4,36)` with `K ≤ 2d` | pass |
| C, random `q` | degree-2 sample at `N = 10` has `K* = 5 > 4`; `q`-alone Gram is not all-ones; the coupled identity uses `P` | pass |

The `N = 27` pair is checked on all `2^{27}` inputs. The `N = 36` pair
is symmetric, so the weight scan `1..36` is exhaustive; it fails at
weight `37`.

## Not claimed

- No value of `α < 2`.
- No proof that `d = ω(log N)`.
- No new finite `N_max` record.
- No Lean theorem.
