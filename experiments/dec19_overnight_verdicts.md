# Dec 19, 2026 Overnight Verdicts & Pivot to Finite Upper Bounds

This note summarizes the verified experimental verdicts from the Dec 19 overnight run so subsequent search and cloud-agent lanes do not re-test closed routes.

## 1. Plan B (`Y_{A,B}` derivative-flattening inclusion dual) — KILLED
- **Suite:** 105 C++ FWHT runs (`cyclic_cubic`, `rand_cubic` at `N = 12..18, K = 3`; `cyclic_quartic`, `rand_quartic` at `N = 14, 16, K = 4`), with 97/97 reconstructed dual witnesses independently verified in Python (0 bad equations, 0/20 FWHT mismatches).
- **Result:** On every high-rank target, even the tightest generator slice V1 fills the entire moment space (`rank Y = m = rank E`, e.g., `988/988` at `N = 18`, `2517/2517` at `N = 16`).
- **Controls & sparse slices:** On `e1+e2+e3` (`K = 3`), an origin-separator dual exists at `N = 16` (`rank E = 697/697`; none at `N = 12, 14`), missed by V1 (`32/697`) and V2 (`480/697`), hit only by V3 (`110,889` generators, `681/697`). Across 9 high-rank cubics × 13 `O(1)`-shift sparse slices, `-1` never once appeared while `rank Y < m` (e.g., `N = 16, s = 8` gave `648/697` without `-1`). Proper-subspace hits occurred only on structured controls (`Tr(x^7)`, `x0*e2`).

## 2. Anchored Subspace Route — KILLED BY COUNTING
- First-moment counting obstruction (`N = 20, d = 5, r = 9`: at most `10^20 ≈ 2^66` disjoint-block choices vs `381` independent `F_2` constraints, `< 2^{-300}` expected count), generalizing to all non-block subspaces (`r ≈ N^{1/(d-1)} = O(1)` at `d = ω(log N)`).

## 3. Shift-Span Gram over `F_27` and `F_81` — WEAK PASS (LOWER-BOUND CERTIFICATES PARKED)
- **Verification:** `F_27` (`x^3 + 2x + 1`) and `F_81` (`x^4 + x + 2`) field checks passed; 0/20 FWHT mismatches (C++ and Python); 11/11 independent Python direct-sum rank rebuilds matched; 32/32 agreement with Plan B CSV.
- **High-rank targets (20 total):** `rank(E) = m` and `D(c) ≠ 0` on all 20 with 1–2 shifts over `F_27`/`F_81`, but plain unshifted `G_0 = E^T E` is already full rank on 8/20 (6/12 random cubics, 2/2 random quartics) and within 1–5 of full rank on cyclic instances (`cyclic_cubic` `N = 18`: `987/988`; `cyclic_quartic` `N = 14`: `1470/1471`, `N = 16`: `2514/2517`).
- **Opposite-direction control split (kills uniform two-shift lemma):**
  - `e1+e2+e3`, `N = 16` (`rank E = 697/697`): every weight-1 shift set stalls at `578/697` (defect 119); 8 random shifts hit `696` over `F_27` and `697` over `F_81`.
  - `Tr(x^7)`, `N = 13, 15`: random shifts stall (`319/378`, `253/576`), while 2 weight-1 shifts hit full rank over `F_27`/`F_81`.
- **Decision:** Shift-span Gram is a repackaging of `rank(E) = m` with no extracted lower-bound proof mechanism. Lower-bound certificate routes are parked.

## 4. `AGL(1, 37)` Degree-4, `N = 37` Weak-OR Pair Search — NO SURVIVING CANDIDATE
- **Verified structure:** `K = 64` `AGL(1, 37)` orbits (`1, 1, 7, 55` by degree; `74,518` subsets, `0/20` naive Python mismatches), `10` `PGL(2, 37)` classes (`226` merged pairs), `10` QR/Paley classes, `1,076` deduplicated seed patterns.
- **Exact `H_3` obstruction:** On all `1,365` unions of `3k` cosets of `H_3 = {1, 10, 26} ≤ F_37×` (weights `9, 18, 27, 36`), every orbit count satisfies `c_j(V) ≡ 0 (mod 3)`, forcing `F(V) ≡ 0 (mod 3)` and hence `q(V) ≡ 1 (mod 2)` for every `AGL(1, 37)`-invariant pair. That `F_2` system has rank `56/64`, collapsing the entire `2^64` `q`-space to exactly `256` admissible `q`'s (`e1+e2+e3+e4` plus `255` non-PGL-extendable `q`'s).
- **Stage 1 (symmetric `q`):** `14/15` rigorously UNSAT; only `e1+e2+e3+e4` survives `H_3`, stalling WalkSAT at `156/793` violations (`F_3`-rank `64/64`) and CaDiCaL at CEGAR iter 2 (`382` rows).
- **Stage 2 (QR-biased `q`):** Rigorously proved UNSAT for all `1,022` non-symmetric QR-biased `q`'s (`0` survive `H_3`).
- **Stage 3 (all `256` admissible `q`'s):** Parallel WalkSAT found `0/256` solutions (minimum `78/481` violations on `ALL256_q_173`; all top candidates have full `F_3`-rank `64/64`).

## 5. Active Next Targets (Upper-Bound Pivot)
1. **Non-invariant `d = 4, N = 37`** (fixed-defect `r = 10, 11, 12`, avoiding subgroup mod-3 collapse).
2. **`d = 5, N = 54`** (beating the symmetric degree-5 ceiling of `53`, choosing a group ansatz with no order-3 subgroup collapse).
