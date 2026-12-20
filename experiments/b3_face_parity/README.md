# Face-parity dual gate for `B_3(q)`

For binary `q` with `q(0) = 0`, `A_{K+3}(q)` is the `F₃` inclusion matrix with
rows `U ⊆ [N]`, `|U| ≥ K+3`, and columns `T ≠ ∅` with `3 | |T|` and `q(T) = 1`
(`Sup(q)`). `B_3(q)` is the least `K` with `1 ∈ col_{F₃} A_{K+3}(q)`.

**Sign convention (checked).** For multilinear `Q` of degree `≤ D`, the
Möbius coefficient at `|U| > D` vanishes:
`Σ_{T⊆U} (-1)^{|T|} Q(T) = 0`. With `Q(0) = 1` and `Q` supported on
`Sup ∪ {0}`, this reads `Σ_{T⊆U, T∈Sup} v_T = 1` with
`v_T = -(-1)^{|T|} Q(T)`. So `B_3(q) + 2` is the origin degree of
`Z(q) ∪ {3 ∤ |x|}`, and `o(Z(q)) − 2 ≤ B_3(q) ≤ o(Z(q))`. The verifier rebuilds
`Q` from every primal and checks its `F₃` degree. `B_3 ≥ 0` always, because a
degree-1 `Q` cannot vanish on weight-2 points.

## Replay (every script has a hard 300 s `alarm`)

```sh
python3 -B experiments/b3_face_parity/run_b3.py --ns 8,10,12,14   # ~30 s
python3 -B experiments/b3_face_parity/run_b3.py --ns 16 --out b3_gate_N16.tsv  # ~230 s
python3 -B experiments/b3_face_parity/sym_b3.py        # orbit checks, N ≤ 24
python3 -B experiments/b3_face_parity/b_gate.py        # b = Σx_i degree gate
python3 -B experiments/b3_face_parity/dual_structure.py
python3 -B experiments/b3_face_parity/adv_b3.py        # ~230 s
python3 -B experiments/b3_face_parity/check_artifacts.py
```

* `b3_f3.c` is the solver. It runs Gauss–Jordan on the columns `a_T` (with a
  tracking block) plus the all-ones vector, at a fixed level `L = K+3`. If the
  reduced ones-row is `0`, it reads off a primal `v` with `A v = 1`. Otherwise
  it reads off the smallest fundamental circuit `w = e_j − Σ_i R_i[j] e_{p_i}`,
  which satisfies `Aᵀw = 0` and `1ᵀw = r_j ≠ 0`.
* `b3lib.py` steps `L` down until the first DUAL. Feasibility is monotone in
  `L`, so `K* = L − 2` comes with a primal at `L+1` and a dual at `L`.
* `verify_b3.py` is the independent checker: numpy subset and superset zeta
  transforms, no elimination. A tampered primal and a tampered dual must both
  be rejected. The dual tamper shifts one entry by `−1ᵀw`.

## 1. Exact `B_3` gate (`b3_gate.tsv`, ranks per level in `b3_ranks.tsv`)

All 40 instances: primal verified 40/40, dual verified 40/40, tampered primal
rejected 40/40, tampered dual rejected 40/40. The 24 witness pairs for
`N ≤ 12` are in `artifacts/` and rechecked by `check_artifacts.py`.

| N | `e1+e2+e3` | `[|x|≢0 mod 8]` (BBR) | `Tr(x^7)` | 5 random cubics | `o(Tr x^7)` | `rank A_{K*+3}` (cubics) | `rank A_{K*+2}` |
|---:|---:|---:|---:|---|---:|---:|---|
| 8 | 0 | 0 | 3 | 3,3,3,3,3 | 4 | 28 | `= C` |
| 10 | 0 | 0 | 4 | 4,4,4,4,4 | 5 | 121 | `= C` |
| 12 | 1 | 0 | 5 | 5,5,5,5,5 | 6 | 507 | `= C` |
| 14 | 3 | 0 | 6 | 6,6,6,6,6 | 7 | 2093 | `= C` |
| 16 | 3 | 0 | 7 | 7,7,7,7,7 | 8 | 8569 | `= C` |

* For every cubic (trace and random), `B_3 = N/2 − 1 = o − 1`.
* At the feasible level, `rank A_{K*+3}` is the same for every cubic and
  equals `Σ_{i≥0} C(N, N−L−3i)` with `L = K*+3`. This is the rank of the
  inclusion matrix on all of `S = {3 | |T|}`, so it does not depend on `q`.
* At the failing level, `A` has full column rank `C = |Sup|`, below the full-`S`
  rank, and `1` falls outside its column space.
* `e1+e2+e3 = [|x| ≢ 0 mod 4]` is the degree-3 BBR member. It sits well below
  the generic cubic, but `B_3 ≥ o − 2` still holds, with `o(e123) = 3, 3, 4` at
  N = 12, 14, 16.
* The mod-8 control (degree 7) has `B_3 = 0` up to `N = 23`: `Z(q) ∩ S = {0}`, so
  `Q = 1 − b²` works. `A` does not falsely rule out BBR.

**Orbit checks (`sym_b3.out`).** For symmetric `q` the script searches for a
symmetric primal `g(|T|)` and a symmetric dual `f(|U|)`. These are genuine
witnesses, and they are expanded and rechecked on the full cube.

| q | N | exact `B_3` | bracket otherwise |
|---|---:|---:|---|
| `e1+e2+e3` | 14 | 3 (matches the general solver; full-cube check, tampers rejected) | |
| `e1+e2+e3` | 23 | 3 | |
| `e1+e2+e3` | 16, 20, 21, 22, 24 | | `[2,3]`, `[0,3]`, `[1,3]`, `[2,3]`, `[4,6]` |
| mod-8 BBR | 12, 16, 20, 23 | 0 | `[1,3]` at 24 |

Symmetric witnesses exist only at some N, because averaging over orbits is
not available over `F₃`. N = 20 and 24 therefore give brackets, not exact
values. At N = 16 the general solver gives the exact value, 3.

**`b = Σx_i` gate (`b_gate.out`).** The least `F₂`-degree of a `q` with
`q(0) = 0` and `q ≡ 1` on `S∖{0}` is exactly `⌊N/3⌋ + 1` for N = 3..14. Each
case has an ANF witness checked on the whole cube, and an odd point set
certifies that degree `d − 1` fails. The symmetric minimum is the same up to
N = 30. So for `N ≥ 9` a cubic must vanish somewhere on `S∖{0}`, and the
trivial `K = 0` separator is unavailable.

## 2. What the duals look like (`dual_structure.out`)

* **No face-parity lift.** A dual of the form `w_U = Σ α_k φ_k(U)` was
  searched exactly over `F₃`. The 95–132 features per instance were built only
  from `q`'s face data, layer by layer in `|U|`:
  * `[|U|=j]`, `q(U)`;
  * the layer face parities `#{T⊆U : |T|=t, q(T)=1} mod 2`;
  * the layer face counts, the same count `mod 3`;
  * the full face parity `Σ_{T⊆U} q(T) mod 2`.

  No such dual exists for any trace or random cubic at N = 10, 12. The only
  structured dual found is the symmetric (weight-class) dual of `e1+e2+e3`,
  supported on `|U| ∈ {3, 6, 9, 12}` at N = 12.

  Structural reason: the identities `Σ_{T⊆U} q(T) ≡ 0 (mod 2)` are
  multiplicative in `χ = (−1)^q = 1 + q̂ (mod 3)`, namely `∏_{T⊆U} χ(T) = 1`.
  They are not `F₃`-linear. The `F₃` lift `q̂` of a cubic has `F₃`-degree near
  `N`, so a product `ν = ν₀ (1 − q̂)` cannot stay low-degree.
* **Smallest duals are a counting effect.** The smallest circuit duals have
  support 48–90 at N = 10, 182–425 at N = 12, and about 1.8k at N = 14. They
  are spread over every layer `|U| ≥ L`, mostly the bottom two.
  * At N = 10 and 12 a dual exists on the bottom layer `|U| = L` alone. At
    N = 14 no single-layer dual exists.
  * Together with the `q`-independent rank formula, this says the cubic duals
    exist because `|Sup| ≈ |S|/2` is smaller than the full-`S` rank at level
    `N/2 + 1`. That is a dimension count, not an identity coming from `q`.
* **One explicit local pattern.** If some `U` with `|U| ≥ K+3` contains no
  point of `Sup`, then `w = e_U` is a dual. This gives `B_3(q) ≥ m(q) − 2`,
  where `m(q)` is the largest `|U|` such that `q` vanishes on `S ∩ 2^U ∖ {0}`.
  It is the whole dual for sparse cubics (support 1 in `adv_b3.out`), and is
  useless for dense ones.

## 3. Adversarial search (`adv_b3.out`)

57 instances: all verified, all tampers rejected. They cover:
* all 7 symmetric `f(|x| mod 4)`, at N = 12 and 14;
* low-rank `g(ℓ_1..ℓ_r)` with r = 3..6;
* block sums of 2–4 blocks;
* quadratic plus 1, 3 or 8 cubic terms;
* sparse ANFs with 3–24 terms;
* `e123` on a sub-block plus random terms;
* a hill-climb at N = 12 (flip one monomial, minimise `(B_3, −|Sup|)`).

| family (N=12) | min `B_3` |
|---|---:|
| `e1+e2+e3` (also the hill-climb optimum from it) | 1 |
| `e123` on 10–11 coordinates + 1 term | 2 |
| `e1+e2` (degree 2) | 3 |
| low-rank, block, quadratic+cubic, random hill-climb | 5 |
| sparse ANF | 6–8 |

The minimiser is always the BBR-type `e1+e2+e3`, with `B_3 = 1, 3, 3` at
N = 12, 14, 16. No cubic tested falls below `o(Z(q)) − 2`, and
`o(e123)/N ∈ [0.18, 0.25]` (`trace_cubic_gate/origin.tsv`). There is no
`O(log N)` candidate.

## Verdict: **UNKNOWN**

* **Not KILL.** No cubic has `B_3` scaling like `log N`. The smallest is
  `e1+e2+e3`, and it is tied to `o(e123) ≈ N/4` by `B_3 ≥ o − 2`.
* **Not WIN.**
  * `B_3` stays linear in the data: `N/2 − 1` for generic cubics, about
    `o − 1` for `e123`.
  * But no face-parity dual pattern exists. The duals are explained by a
    dimension count against the `q`-independent rank `Σ_i C(N, N−L−3i)`, and
    the bottom-layer support already breaks at N = 14.
  * Since `B_3 = o ± 2`, the matrix reformulation gives no leverage beyond
    `o(Z(q))` unless its dual has structure.

**Next mathematical step.** Prove the rank identity
`rank_{F₃} A_L(S) = Σ_{i≥0} C(N, N−L−3i)` (for example, via the
`3`-adic / Lucas structure of the inclusion matrices `W_{t,j}` restricted to
`t ≡ 0 mod 3`). Then characterise when a subfamily `Sup ⊆ S` keeps `1` in its
`F₃` span. That turns the question into a 3-adic design problem, where
`e1+e2+e3` (Sup = `S` minus the weights `≡ 0 mod 12`) is the test case to
beat.
