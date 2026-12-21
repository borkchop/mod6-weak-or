# Wave 48 — the first interior cells of `N + 1 ≤ (d_q + 1)(2s + 1)` (s = 2)

**Correction first.** Proved so far: the `s = 1` row (every `d`, Wave 47) and the
`d_q = 0` and `d_q = 1` rows (every `s`). The `d_q = 2` row is **not** proved: the pairing
route breaks at `d = 2`. So the smallest open cell is `(d, s) = (2, 2)` (bound `N ≤ 14`), not
`(3, 2)` (bound `N ≤ 19`). Both are tested here.

**Verdict at `(d_q = 3, s = 2)`, `N = 20`:** no counterexample. Every structured search
(symmetric, every block-symmetric `F` on up to 4 blocks with an **unrestricted** binary side)
stops at **`N = 13`**. The exact non-symmetric small cells sit **below** the inequality:
`M(1, 2) = 7` against the bound 9. All evidence points to `M(d, 2) = 3d + 4`, which would
make `N = 20` hold with slack 7. The cell is **not proved**: an exact decision at `N = 20` is
out of computational reach, and no general argument is known (see the last section).

## Setting

A `(d, s)` pair on `N` variables is a binary `g` of degree `≤ d` with `g(0) = 1` (so
`q = 1 + g`) and a ternary `F` of degree `≤ s` with `F(0) = 0`, with no `x ≠ 0` such that
`F(x) = 0` and `g(x) = 1`. Through CRT this is a weak representation of `OR_N` mod 6. `M(d, s)`
is the largest such `N`. The inequality claims `M(d, s) ≤ (d + 1)(2s + 1) − 1`. Restricting
to fewer variables preserves pairs, so each `M(d, s)` is well defined.

## Results for `s = 2`

| d | bound `(d+1)·5 − 1` | exact non-symmetric | best block-symmetric (≤ 4 blocks, g unrestricted) | construction |
|---|---|---|---|---|
| 0 | 4 | **4** (exhaustive) | 4 | `OR(x₁,x₄) + OR(x₂,x₃)` |
| 1 | 9 | **7** (SAT: 7 SAT, 8 UNSAT) | 7 | `3d + 4` |
| 2 | 14 | ≥ 10 (SAT); 11 undecided (1 h, `--sb`) | 10 | `3d + 4` |
| 3 | 19 | ≥ 13; 14 undecided (1 h, `--sb`) | 13 (all 107,634 four-block orbits; 16,984 reach 13) | `3d + 4` |

**Construction (all d).** Take `F = (x₁+…+x_n)² + (y₁+y₂)²` with `n = 3d + 2`, and let `g = h(x)`
be Wave 47's symmetric degree-`d` `g` for the all-ones linear form.
- Each square is a 0/1 indicator of "block weight ≢ 0 (mod 3)".
- So any zero of `F` has `y = 00` and `x ∈ Z(Σx)`, and `h` vanishes there.
- This gives `M(d, 2) ≥ 3d + 4`. It is the maximum in every block-symmetric search.
- A third square fails, because `1 + 1 + 1 ≡ 0`.
- Witnesses for `d = 0..5` (`N = 4..19`) are in `witnesses/squares_d*.json`.

## Methods

* `cell_sat.py`: exact SAT (CaDiCaL) for one cell, with nothing assumed symmetric. Prefix sums
  are shared (`F(x) = F(x') + c_i + L_i(x')`), so the formula has about `2^{N+1}` mod-3 adders.
  Optional reductions: `--gfix A` (for `d = 1`, `g = 1 + x₁ + … + x_A` up to permutation), and
  `--sb` (variables sorted by the permutation-invariant key `(a_i, c_i)`).
  Controls reproduce every proved value: `(0,2)` 4/5, `(1,1)` 5/6, `(2,1)` 8/9.
* `(1, 2)` at `N = 8` is UNSAT two ways: for each `|A| = 0..8` separately (`--gfix`), and again
  with `--sb`. `N = 9` is UNSAT for every `|A|` as well.
* `blocksearch.c`: `F` is the general block-invariant quadratic
  `Σ a_b w_b + Σ β_b C(w_b, 2) + Σ γ_bc w_b w_c` (mod 3), on orbits under block permutations
  and `F → 2F`. The binary side is decided by an exact F₂ engine over **all** monomials.
  Because `o₂ ≤ d` is closed under shrinking a block, a breadth-first search over block sizes
  finds the whole feasible region of each `F`.
* Four blocks: 107,634 F-orbits searched exhaustively for `d = 3` up to `N = 20`
  ([table](data/block_d3_r4.txt)); none goes past 13. Frontier certificates were extracted
  and verified for 3 blocks only.
* `certify_blocks.py`: one dual certificate per minimal failing size vector ("frontier node").
  By zero padding it is a dual for every larger size vector, so the frontier covers every
  block-symmetric `F` at every `N ≤ 20`, in particular `N = 20`.

## Dual structure

A dual for `o₂(Z) > k` is exactly a Boolean `y` of F₂-degree `≤ N − k − 1` (the Reed–Muller
dual) with `y(0) = 1` and `supp y ⊆ Z`. Three kinds appear on the 3-block frontier:

1. **Product (zero-cube) duals.** These are disjoint blocks, all of whose unions lie in `Z(F)`;
   Wave 47's kind.
2. **Zero subspaces.** Any F₂-linear subspace `V ⊆ Z(F)` of dimension `t` is a dual for
   `o₂ ≥ t`: for `|m| < t`, the codewords containing `m` form a coset of a nonzero kernel. The
   generators may overlap, so unions become XORs. Example: `{0, 110, 101, 011}`.
3. **XORs of faces.** For example `y = [x₃ = x₄ = 0] + [x₁ = x₂ = 1]`. Each face of dimension
   `> k` kills every monomial of degree `≤ k`.

| d | frontier nodes | product | not product | non-product nodes sampled (≤150 per N): zero subspace / neither |
|---|---|---|---|---|
| 1 | 16,557 | 12,855 | 3,702 | 465 / 74 |
| 2 | 28,344 | 16,261 | 12,083 | 568 / 326 |
| 3 | 43,513 | 19,933 | 23,580 | 563 / 453 (N ≤ 11) |

**At the binding sizes every frontier node is product-certified.** For `d = 3`, all 443 nodes at
`N = 13` and all 37 at `N = 14` have a disjoint zero 4-cube; the same holds at the top for
`d = 1` and `d = 2`. Non-product duals appear only at small `N`, where `Z(F)` is sparse.

## Verification

`scripts/verify_interior.py` shares no code with this directory. Every check gave `VERIFIED`
and `TAMPER_REJECTED`:

* **Witnesses (full cube)** ([log](data/verify_witnesses.log)): the SAT pairs `(0,2)@4`, `(1,2)@7`, `(2,2)@10`, the controls
  `(1,1)@5` and `(2,1)@8`, and the squares family for `d = 0..5`. Tampers: `g + 1`, `F = 0`,
  and the claim `deg g ≤ d − 1`.
* **All 71,857 frontier duals (`d = 2, 3`, 3 blocks)** ([certs_r3.tar.xz](data/certs_r3.tar.xz), [log](data/verify_frontier_duals.log)). The checker rebuilds `Z(F)` with
  `math.comb` and checks superset sums on the full cube. Tampers: drop the origin, add a point
  outside `Z(F)`, toggle a low-weight point of `Z(F)`.

## Why `N = 20` stays open, and what a proof needs

* Exact SAT at `N = 20` with a cubic `g` needs about `20·2^20` auxiliary parity states. It is
  out of reach, and so is UNSAT even at `(2, 2)`, `N = 11` (one hour with symmetry breaking).
* **Product duals.** A product dual for the cell needs a disjoint 4-dimensional zero cube:
  `F(Bᵢ) = 0` and `β(Bᵢ, Bⱼ) = 0`, ten conditions mod 3. A random quadratic has about
  `5²⁰·3⁻¹⁰ ≈ 10⁹` of them, but Boolean Chevalley–Warning cannot force one, since the total
  degree is 20 and CW needs `N > 40`.
* **The `(1, 2)` gap is not detected by ternary degree alone.** `o₃(S_A) ≤ 4` already at
  `A = 7, 8` (N = 8). The UNSAT comes from requiring a square separator `1 − F²` (the
  `s₃` vs `o₃/2` gap of Wave 46). A proof of the interior has to use that square structure.
* Context: the full interior inequality implies an `Ω(√N)` weak-degree lower bound for `OR`
  mod 6 against non-symmetric polynomials. The known general lower bound is `Ω(log N)`
  (Tardos–Barrington).

## Reproduce

```sh
python3 cell_sat.py 8 1 2 --sb                       # UNSAT  (M(1,2) = 7)
python3 cell_sat.py 7 1 2 --sb --out w.json          # SAT
gcc -O3 -march=native -o blocksearch blocksearch.c
./blocksearch 3 3 20                                 # max N = 13 for 3-block F
FRONTIER=1 ./blocksearch 3 3 20 > frontier_d3_r3.txt
python3 zerocube.py frontier_d3_r3.txt 3 --dump nonproduct_d3_r3.txt
python3 certify_blocks.py frontier_d3_r3.txt 3 certs_d3_r3.jsonl
python3 ../../scripts/verify_interior.py duals certs_d3_r3.jsonl
python3 squares_family.py 5 && python3 ../../scripts/verify_interior.py witness witnesses/*.json
```
