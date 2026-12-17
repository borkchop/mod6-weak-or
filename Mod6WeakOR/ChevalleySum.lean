import Mod6WeakOR.Basic

/-!
# The Chevalley–Warning degree sum

We sum by the number of directions in a mixed difference. Vandermonde's
identity absorbs the dimension of the starting subspace in the j = 1 term.
-/

open Finset

namespace Mod6Statements

/-- Total degree budget on the complement of an m-dimensional zero subspace. -/
def cwSum (r m : ℕ) : ℕ := ∑ j ∈ range r, m.choose j * (r - j)

theorem cwSum_eq (r m : ℕ) :
    ∑ s : Finset (Fin m), (r - s.card) = cwSum r m := by
  have hu : (univ : Finset (Fin m)).powerset = univ := by ext; simp
  rw [← hu, sum_powerset_apply_card (fun j => r - j), card_univ, Fintype.card_fin]
  simp only [smul_eq_mul, cwSum]
  rcases le_total (m+1) r with h | h
  · refine sum_subset (range_mono h) fun j _ hj => ?_
    rw [Nat.choose_eq_zero_of_lt (by simp only [mem_range] at hj; omega), zero_mul]
  · symm
    refine sum_subset (range_mono h) fun j _ hj => ?_
    rw [Nat.sub_eq_zero_of_le (by simp only [mem_range] at hj; omega), mul_zero]

/-- Six times the quartic cost, so no natural-number division is needed. -/
theorem quartic_cwSum (m : ℕ) :
    6 * cwSum 4 m = m^3 + 3*m^2 + 14*m + 24 := by
  have h₂ (k : ℕ) : k^2 = k + 2 * k.choose 2 := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [Nat.choose_succ_succ k 1, Nat.choose_one_right]
      nlinarith
  have h₃ (k : ℕ) : k^3 = k + 6 * k.choose 2 + 6 * k.choose 3 := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [Nat.choose_succ_succ k 1, Nat.choose_succ_succ k 2, Nat.choose_one_right]
      nlinarith [h₂ k]
  norm_num [cwSum, sum_range_succ, Nat.choose_one_right]
  nlinarith [h₂ m, h₃ m]

theorem quartic_stop_iff (m N : ℕ) :
    N ≤ m + cwSum 4 m ↔ 6*N ≤ m^3 + 3*m^2 + 20*m + 24 := by
  have := quartic_cwSum m
  omega

theorem quartic_cube_lt {m N : ℕ} (h : N ≤ m + cwSum 4 m) :
    6*N < (m+3)^3 := by
  have := (quartic_stop_iff m N).mp h
  nlinarith

private theorem cw_weight_le {t j : ℕ} (ht : 2 ≤ t) (hj : j ≤ t) :
    t+1-j + (if j = 1 then 1 else 0) ≤ (t+1).choose (t-j) := by
  have lower (n : ℕ) (hn : t-j+1 ≤ n) : t-j+1 ≤ n.choose (t-j) := by
    exact (Nat.choose_succ_self_right (t-j)).symm.le.trans (Nat.choose_le_choose _ hn)
  split
  · next he =>
    rw [Nat.choose_succ_left _ _ (by omega)]
    have := Nat.choose_pos (n := t) (k := t-j-1) (by omega)
    have := lower t (by omega)
    omega
  · have := lower (t+1) (by omega)
    omega

/-- In Vandermonde's expansion of C(m+r,r-1), the first-order term has
enough extra weight to cover m. -/
theorem cwSum_add_le_choose (m : ℕ) {r : ℕ} (hr : 3 ≤ r) :
    m + cwSum r m ≤ (m+r).choose (r-1) := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
  have h1 : (∑ j ∈ range (t+1), m.choose j * (if j = 1 then 1 else 0)) = m := by
    simp [mul_ite, show 1 < t+1 by omega]
  rw [Nat.succ_eq_add_one, add_comm m (cwSum _ _), cwSum, Nat.add_choose_eq, Nat.add_sub_cancel,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  calc
    _ = ∑ j ∈ range (t+1), m.choose j * (t+1-j + (if j = 1 then 1 else 0)) := by
      simp only [mul_add, sum_add_distrib, h1]
    _ ≤ _ := sum_le_sum fun j hj => Nat.mul_le_mul_left _
      (cw_weight_le (by omega) (mem_range_succ_iff.mp hj))

/-- The falling factorial is strictly smaller than the power for r ≥ 3. -/
theorem cw_factorial_lt {r m N : ℕ} (hr : 3 ≤ r) (h : N ≤ m + cwSum r m) :
    (r-1).factorial * N < (m+r)^(r-1) := by
  refine (Nat.mul_le_mul_left _ (h.trans (cwSum_add_le_choose m hr))).trans_lt ?_
  rw [← Nat.descFactorial_eq_factorial_mul_choose]
  exact Nat.descFactorial_lt_pow (by omega) (by omega)

end Mod6Statements
