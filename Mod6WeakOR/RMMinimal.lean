import Mod6WeakOR.EvenCube

open Finset Nat

namespace Mod6Statements

/-! ## Reed-Muller minimal supports and the `F₃` origin degree

`o_F3(S)` is the least degree of a multilinear polynomial over `ZMod 3`
with value `1` at the origin and value `0` on `S \ {0}`.

The even-weight hyperplane is the minimum-weight codeword of `RM(1, m)`
through the origin.  `evenCubeOriginIndicator_degree_ge` already gives
degree at least `⌊m / 2⌋`.  Below, an explicit symmetric polynomial of
degree `t = ⌊m / 2⌋` matches that bound whenever `t = 3^a - 1` or
`t = 2 · 3^a - 1` (`m ∈ {2t, 2t+1}`).  The values are binomial
coefficients, and Lucas's theorem modulo `3` kills every positive even
weight up to `2t`.

Minimum-weight codewords of `RM(d, M)` are kernels of `d` independent
linear forms.  Pairing coordinates of equal nonzero color, and keeping
each color-zero coordinate free, embeds a combinatorial cube in the
kernel.  Counting those fibers gives

`2 · o_F3(S) + 2^d ≥ M + 1`.
-/


def chooseMulSum (t w : ℕ) : ℕ :=
  ∑ k ∈ range (t + 1), choose t k * choose w k

lemma choose_succ_sub (w j : ℕ) :
    (choose (w + 1) (j + 1) : ℤ) - (choose w (j + 1) : ℤ) = (choose w j : ℤ) := by
  rw [choose_succ_succ']
  push_cast
  ring

lemma aux_diff (t w : ℕ) :
    ((∑ k ∈ range (t + 2), choose (t + 1) k * choose (w + 1) k : ℕ) : ℤ) -
        ((∑ k ∈ range (t + 2), choose (t + 1) k * choose w k : ℕ) : ℤ) =
      ∑ j ∈ range (t + 1), (choose (t + 1) (j + 1) : ℤ) * (choose w j : ℤ) := by
  rw [Nat.cast_sum, Nat.cast_sum, ← sum_sub_distrib]
  have hfac :
      (∑ k ∈ range (t + 2),
          (((choose (t + 1) k * choose (w + 1) k : ℕ) : ℤ) -
            ((choose (t + 1) k * choose w k : ℕ) : ℤ))) =
        ∑ k ∈ range (t + 2),
          (choose (t + 1) k : ℤ) * ((choose (w + 1) k : ℤ) - (choose w k : ℤ)) := by
    refine sum_congr rfl ?_
    intro k _
    push_cast
    ring
  rw [hfac, sum_range_succ']
  simp
  refine sum_congr rfl ?_
  intro j _
  rw [choose_succ_sub]

lemma chooseMulSum_rec (t w : ℕ) :
    chooseMulSum (t + 1) (w + 1) =
      chooseMulSum (t + 1) w + chooseMulSum t (w + 1) := by
  apply Int.ofNat_inj.mp
  rw [Int.natCast_add]
  have hdiff := aux_diff t w
  have hexpand :
      (∑ j ∈ range (t + 1), (choose (t + 1) (j + 1) : ℤ) * (choose w j : ℤ)) =
        (∑ j ∈ range (t + 1), (choose t j : ℤ) * (choose w j : ℤ)) +
          (∑ j ∈ range (t + 1), (choose t (j + 1) : ℤ) * (choose w j : ℤ)) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl ?_
    intro j _
    rw [choose_succ_succ']
    push_cast
    ring
  have hpred :
      (∑ j ∈ range (t + 1), (choose t (j + 1) : ℤ) * (choose w j : ℤ)) =
        (∑ j ∈ range (t + 1),
          (choose t j : ℤ) * ((choose (w + 1) j : ℤ) - (choose w j : ℤ))) := by
    have hleft :
        (∑ j ∈ range (t + 1), (choose t (j + 1) : ℤ) * (choose w j : ℤ)) =
          ∑ j ∈ range t, (choose t (j + 1) : ℤ) * (choose w j : ℤ) := by
      rw [sum_range_succ]
      simp
    have hright :
        (∑ j ∈ range (t + 1),
            (choose t j : ℤ) * ((choose (w + 1) j : ℤ) - (choose w j : ℤ))) =
          ∑ j ∈ range t, (choose t (j + 1) : ℤ) * (choose w j : ℤ) := by
      rw [sum_range_succ']
      simp
      refine sum_congr rfl ?_
      intro j _
      rw [choose_succ_sub]
    rw [hleft, hright]
  have hmain :
      ((∑ k ∈ range (t + 2), choose (t + 1) k * choose (w + 1) k : ℕ) : ℤ) -
          ((∑ k ∈ range (t + 2), choose (t + 1) k * choose w k : ℕ) : ℤ) =
        ((∑ j ∈ range (t + 1), choose t j * choose (w + 1) j : ℕ) : ℤ) := by
    rw [hdiff, hexpand, hpred, ← sum_add_distrib]
    rw [Nat.cast_sum]
    refine sum_congr rfl ?_
    intro j _
    push_cast
    ring
  -- Relate the raw sums to chooseMulSum.  The (t+1)-sum's range is t+2.
  have hrange : t + 1 + 1 = t + 2 := by omega
  unfold chooseMulSum
  rw [hrange]
  linarith

theorem chooseMulSum_eq (t w : ℕ) : chooseMulSum t w = choose (t + w) t := by
  induction t generalizing w with
  | zero =>
      simp [chooseMulSum]
  | succ t ih =>
      induction w with
      | zero =>
          classical
          unfold chooseMulSum
          rw [sum_eq_single 0]
          · simp
          · intro k _ hk0
            exact mul_eq_zero_of_right _ (choose_eq_zero_of_lt (Nat.pos_of_ne_zero hk0))
          · intro h0
            simp at h0
      | succ w ihw =>
          rw [chooseMulSum_rec, ihw, ih]
          have e1 : (t + 1) + w = t + w + 1 := by omega
          have e2 : t + (w + 1) = t + w + 1 := by omega
          have e3 : (t + 1) + (w + 1) = (t + w + 1) + 1 := by omega
          rw [e1, e2, e3, add_comm]
          exact (choose_succ_succ' (t + w + 1) t).symm

end Mod6Statements
