# Parity square-form obstruction: invariant, transfer, limits

Notation:
* `d_3^sq(q)` is the least `deg_{F₃} b` with `b(0) = 0` and `b ≠ 0` on
  `Z(q)∖{0}`.
* `o(Z)` is the linear origin degree.
* `E` is the set of even-weight points of `{0,1}^N`, so `E = Z(parity_N)`.

In `y = 1 − 2x` coordinates, `E = {∏ y_i = 1}` and the origin is `1^N`.
The antipode `x = 1^N` is `y = −1^N`, which also lies in `E` because N is even.
The map `y → −y` preserves `E`.

## Results (every claim is checked by an independent engine, with tamper tests)

**Theorem A (exact).** `d_3^sq(parity_8) = 3 > 2 = ⌈o/2⌉`, where `o = 4`.
For `N ≤ 7`, `d_3^sq(parity_N) ≤ 2`, with the exact values in
`block_transfer.out`. N = 8 is therefore the first N with a gap.
* Degree 2 is UNSAT for parity_8 by an exhaustive ANF DFS (`deg2_dfs.c`, no
  SAT) and by glucose on the value-table encoding (`sq_sat.py`).
* Tamper test: removing the single point `1^8` from `Z` makes degree 2 SAT.
* Degree 3 has a verified witness (previous branch, `ff5c3de`).

**Theorem B (the invariant: antipodal forcing).** Let `b ∈ F₃[x_1..x_8]` have
degree ≤ 2 and `b(0) = 0`, and suppose `b ≠ 0` on `E∖{0, 1^8}`. Then
`b(1^8) = 0`.

Theorem B is equivalent to Theorem A. Evidence (`antipode.out`,
`layers_N8.out`):
* parity_8 with the antipode removed is SAT at degree 2, and the verified
  witness found vanishes at `1^8`.
* All four weight layers 2, 4, 6, 8 of `E` are needed: dropping any one makes
  degree 2 SAT.
* parity_7 (no antipode in `E`) is SAT.

So the obstruction is not a local sub-configuration. It is the forced zero at
the antipode.

Combinatorial form (exact; `reform_check.py` checks the identity on 2000
random `b` over all 256 `T`, and the graph form on 256k cases, with a
tampered formula rejected). For
`deg b ≤ 2` with `b(0) = 0`:
* put `s_i = b({i})` and `p_ij = b({i,j})`;
* then `b(T) = P(T) + (2 − |T|) s(T)` with `P(T) = Σ_{pairs ⊆ T} p_ij`.

On `E` every `p_ij ∈ {±1}`. Let `G` be the graph of the pairs with
`p_ij = +1`, and `e(T)` the number of edges of `G` inside `T`. Theorem B then
reads:

> For every graph `G` on 8 vertices and every `s ∈ F₃⁸` with
> `e(T) ≢ s(T)` for all 4-sets `T`, and `e(T) ≢ −s(T)` for all 6-sets `T`,
> we have `e(G) ≡ 2 (mod 3)`.

The 8-set condition `b([8]) ≠ 0` is `e(G) ≢ 2`; note that `s` drops out
because `8 ≡ 2 (mod 3)`.

In `y`-coordinates, write `b = c₀ + Σ c_i y_i + Σ c_ij y_i y_j`. The identity
`b² = 1 − δ_{1} + κ δ_{−1}` on `E`, with all coefficients reduced mod `y^S = y^{S^c}`,
gives:
* `c_i c_jk + c_j c_ik + c_k c_ij = −1 − κ` for every triple;
* `Haf(C_T) + Haf(C_{T^c}) = κ − 1` for every 4-set `T`;
* lower-degree equations.

Theorem B states that this system forces `κ = 0`.

**Theorem C (block monotonicity).** Let `B_1..B_m` be disjoint blocks and
`φ(z) = ∪_{z_k=1} B_k`. Then `d_3^sq(q) ≥ d_3^sq(q∘φ)` and
`o(q) ≥ o(q∘φ)`.

Proof: `φ` is coordinatewise `x_i ∈ {z_k, 0}`, so it does not raise degree.
It fixes the origin and maps `Z(q∘φ)∖{0}` into `Z(q)∖{0}`. ∎

`q∘φ` was compared with the target function on the full truth table, with a
tampered target rejected (`block_transfer.out`).

| q | blocks | `q∘φ` | consequence |
|---|---|---|---|
| `e1+e2+e3`, N=16 | 8 pairs | parity_8 | `d_3^sq ≥ 3`. With the verified symmetric `b = C(|x|,3)`: **`d_3^sq(e123_16) = 3 > 2 = ⌈o/2⌉`** (o = 4, certified on main) |
| `e1+e2`, N=16 | 8 pairs | parity_8 | `d_3^sq ≥ 3` |
| `e1+e2+e3`, N=12 | 6 pairs | parity_6 | `≥ 2`, which is tight |
| BBR `[|x|≢0 mod 8]`, N=20 | 5 blocks of 4 | parity_5 | `≥ 1`. `b = Σx_i` works, so BBR is **not** falsely killed |
| BBR mod 8, N=24 | 6 blocks of 4 | parity_6 | `≥ 2`. Consistent: `Σx_i` fails at weight 24 |
| parity_8 | 4 pairs | OR₄ | only `≥ 2` (see the negative result below) |

**More exact gaps at N=8.** Dickson `r=4`, `q = x₁x₂+x₃x₄+x₅x₆+x₇x₈`, has
`o = 4` (separator plus dual, tamper rejected) and `d_3^sq = 3`:
* degree 2 is UNSAT by the DFS;
* degree 3 has a verified witness.

This is a strict gap. `e1+e2` at N=8 has `o = 4` and `d_3^sq = 3` (previous
branch).

## Negative results

* **The pair-cube (2-flip) lemma is false.** OR₄, the restriction of `b` to
  the 16-point cube spanned by 4 disjoint 2-flips, has 114 degree-2 partners
  (`or4_bruteforce.out`, exhaustive over `3^10`, one witness re-verified). So
  no proof that sees only one 2-flip cube can kill `D = 2`. The obstruction
  needs all 105 pair cubes at once, through the antipode.
* **No short Chevalley–Warning / moment proof was found.** On `E` the moment
  sums `Σ_{x∈E} x^M = 2^{N−|M|−1}` are nonzero mod 3. A human-readable proof
  of Theorem B (the triple/hafnian system forcing `κ = 0`) is still **open**.
* **Asymptotics.** `d_3^sq(parity_10) = 3 = ⌈5/2⌉` (previous branch), so the
  parity gap does not persist at N = 10. parity_12 at degree 3 is
  **undetermined**: the 178 s alarm fired during the SAT run.

## Files

| file | contents |
|---|---|
| `block_transfer.py` | exact `d_3^sq(parity_N)` at D = 1, 2 for N ≤ 8, the pullback checks, and the `e123_16` witness |
| `antipode.py` | antipode removal, Dickson4, parity_12 at D = 3 |
| `or4_bruteforce.py` | the pair-cube lemma test |
| `reform_check.py` | checks the `P(T) + (2−|T|)s(T)` identity and its graph form |
| `layers_N8.out` | the layer-subset DFS runs |
| `sq_sat.py`, `verify_sq.py`, `deg2_dfs.c` | engines and verifier, copied from `ff5c3de` |

Every script uses `signal.alarm(≤180)`.
