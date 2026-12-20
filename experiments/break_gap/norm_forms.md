# Norm-form b = N_m(Hx): thin zero sets do not escape the block-cube obstruction

Status: one paper proof (below), plus exact computations and checked certificates. Nothing here is in Lean.

Verdict: **no `H` beats the symmetric ceiling.**
* For linear `H` the exact ceiling is `5d`, attained at d = 2, 3, 4: N = 10, 15, 20.
* That is *linear* in `d`, worse than symmetric (27 at d = 3, 36 at d = 4).
* Quadratic inner forms `N₂(Q₁, Q₂)` at d = 4, N = 37 are killed by explicit block cubes.

## Setup

* `N_m` is the norm form of `F_{3^m}/F_3`. It uses the moduli `t²+1`, `t³+2t²+1` and `t⁴+t³+t²+1`.
* `normform.py` checks that `N_m` is homogeneous of degree `m` and that `N_m(v) = 0 ⇔ v = 0` on `F₃^m`, for m = 2, 3, 4.
* So `b(x) = N_m(Hx)` has degree ≤ `m` and `Z(b) = K_H := {x ∈ {0,1}^N : Hx ≡ 0 (mod 3)}`.
* The d = 2, N = 10 witness of `README.md` is exactly this with `H = [1_A ; 1_B]`. Its `b = w_A + w_B + 2C(w_A,2) + 2C(w_B,2) = w_A² + w_B²`.

## Why the zero density 3^{-m} does not help (paper proof)

**Lemma.** Let `S₁, …, S_k` be pairwise disjoint nonempty column sets with `H·1_{S_i} = 0` (zero-sum subsequences of the columns).
* `K_H` is closed under disjoint union, so all `2^k − 1` unions lie in `Z(b) \ 0`. This is a `k`-dim coordinate block cube.
* If `k ≥ dq + 1`, no `q` of degree `≤ dq` works. Restricted to the block cube, `q` has degree ≤ `dq < k`, so its sum over the cube is 0. But `q = 1` on all `2^k − 1` nonzero points.

**Consequence.** `N ≤ D_{dq+1}(C₃^m) − 1`, where `D_k` is the least length that forces `k` disjoint nonempty zero-sum subsequences.

* **Elementary bound (Olson).** `D(C₃^m) = 2m + 1`. Repeatedly extracting a zero-sum subsequence of length ≤ `2m+1` gives `N ≤ (dq+1)(2m+1) − 1`.
  * At m = dq = 3 this is `N ≤ 27` **for every 3×N ternary H**. That already answers N = 28.
  * At d = 4 it gives `N ≤ 44`.
* **Sharp bound.** The multi-set constant `D_k(C₃^m) = 2m + 1 + 3(k−1)` is known for elementary p-groups. I recall this from Halter-Koch and from Geroldinger–Halter-Koch's book, but did not check the source. It gives `N ≤ 2m + 3dq`, i.e. **`N ≤ 5d`** for `m = dq = d`.
  * The value `D₃(C₃²) = 11` is verified exhaustively below.
* **Extremal H.** `e₁^{3dq+2} e₂² … e_m²` (length `2m + 3dq − 1`) has only `dq` disjoint zero-sums.

The thinness of `Z(b)` is paid for by additive closure. Any `2m+1` columns already contain a zero-sum set, and disjoint zero-sums stack into block cubes.

## Exact computations

| test | result |
|---|---|
| **d = 2**, all 2×N ternary H (`kerq.c`), every column multiset from F₃², exact F₂ solve for `q` | N = 9: 3,384 / 24,310 admit `q`; N = 10: 1,200 / 43,758; **N = 11: 0 / 75,582; N = 12: 0 / 125,970** |
| d = 2: is the block-cube obstruction the only one? | yes: at N = 9, 10, `q` exists ⇔ no 3 disjoint zero-sum sets (counts are complementary) |
| **d = 3**, N = 15, `H = e₁¹¹ e₂² e₃²` | `q` (deg 3) **exists**, |Z| = 682 |
| d = 3, N = 16, `H = e₁¹² e₂² e₃²` | killed (4 disjoint zero-sums) |
| **d = 3, N = 28** (`zspack.py`): (a) blocks (9,9,10); (b) 13 projective points cyclically; all 26 nonzero columns + 2; 5 random 3×28 H | **all KILLED**: explicit 4 disjoint zero-sum sets of sizes 1–3, checked |
| **d = 4**, N = 20, `H = e₁¹⁴ e₂² e₃² e₄²` | `q` (deg 4) **exists**, |Z| = 5,460 (`kerq_big.c`) |
| d = 4, N = 21, `H = e₁¹⁵ e₂² e₃² e₄²` | killed |
| **d = 4, N = 37** (`d4tests.py`): 4 projectively-distinct H with random signs; 3 random H; N = 40, 44 with all 40 projective points | **all KILLED** by 5 disjoint zero-sum sets (mostly 3-term) |
| **d = 4, N = 37, b = N₂(Q₁, Q₂) = Q₁² + Q₂²** (`quadinner.py`, `quadinner_retry.py`): 4 random pairs; Paley(37) + e₁+e₂; Paley + twisted Paley | **all KILLED** by explicit 5-dim block cubes. Blocks have `Q_j(S_i) = 0` and cross terms `B_j(S_i, S_l) = 0`, block sizes 2–8. All 31 unions re-verified by direct evaluation. |

Projective distinctness does not help. Three projectively distinct points can still sum to zero (a line), so the columns would need to form a cap. The largest cap in F₃⁴ has 20 points, and even caps only stop 3-term zero-sums.

## Quadratic inner forms (heuristic only)

For `Z = {Q₁ = … = Q_r = 0}` with quadratic `Q_j`, `Z` is no longer closed under disjoint union. A `k`-block cube needs `Q_j(S_i) = 0` and `B_j(S_i, S_l) = 0`, about `r·k(k+1)/2` F₃ conditions. At N = 37, r = 2, k = 5 that is 30 conditions against ≫ 3³⁰ choices of 5 disjoint small blocks, so cubes are abundant. The greedy count (block `t` costs about `r(t+1)` conditions) suggests cubes appear once N is about `r·k²·log 3`. That is polynomial, and no better than the period-block cap.

## Files
`normform.py`, `kerq.c` (exhaustive / single-H mode), `kerq_big.c`, `zspack.py`, `d4search.py`,
`d4tests.py`, `quadinner.py`, `quadinner_retry.py`.
