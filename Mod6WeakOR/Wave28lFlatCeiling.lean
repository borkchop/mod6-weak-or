import Mathlib
import Mod6WeakOR.FlatWeight

/-!
# Flat-weight ceiling below the design ceiling

The hyperplane-gate bound `Design.flat_weakOR` applies to every weak-OR
pair of binary degree at most `d ≥ 2`. Substituting ternary degree `d`
gives an explicit ceiling `flatCeiling d`. For every `d ≥ 2` that ceiling
is strictly smaller than the translation/design ceiling `d · (2^{d+1} + 1)`.

The same ceiling is still at least `2^d`, so the comparison does not change
the logarithmic scale of the Tardos–Barrington lower bound.
-/

namespace Mod6Statements
namespace Wave28l

/-- Leading coefficient in `Design.flat_weakOR`. -/
def flatCoeff (d : ℕ) : ℕ := (2 ^ d - 1) * 2 - 2 ^ (d - 1)

/-- Right-hand side of `Design.flat_weakOR` at equal degrees `k = d`. -/
def flatRhs (d : ℕ) : ℕ :=
  (2 ^ d - 1) * (2 * (2 ^ (d - 1) * (2 * d)) + 2 * (d - 1)) + 2 ^ (d - 1)

/-- Universal flat-weight ceiling for degree-`d` weak-OR pairs. -/
def flatCeiling (d : ℕ) : ℕ := flatRhs d / flatCoeff d

/-- Translation/design ceiling `d · (2^{d+1} + 1)`. -/
def designCeiling (d : ℕ) : ℕ := d * (2 ^ (d + 1) + 1)

lemma pow_eq_two_mul_pred {d : ℕ} (hd : 1 ≤ d) : 2 ^ d = 2 * 2 ^ (d - 1) := by
  have hd' : d - 1 + 1 = d := Nat.sub_add_cancel hd
  conv_lhs => rw [← hd']
  rw [pow_succ, mul_comm]

lemma two_pow_pred_ge_two {d : ℕ} (hd : 2 ≤ d) : 2 ≤ 2 ^ (d - 1) := by
  have : 2 ^ 1 ≤ 2 ^ (d - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  simpa using this

lemma flatCoeff_pos {d : ℕ} (hd : 2 ≤ d) : 0 < flatCoeff d := by
  have hpow := pow_eq_two_mul_pred (d := d) (by omega)
  have hge := two_pow_pred_ge_two hd
  have hprod : (2 ^ d - 1) * 2 = 2 ^ d * 2 - 2 := by
    have : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
    rw [Nat.sub_mul]
  have hlt : 2 ^ (d - 1) < (2 ^ d - 1) * 2 := by
    rw [hprod, hpow]
    omega
  exact Nat.sub_pos_of_lt hlt

lemma flatCoeff_eq {d : ℕ} (hd : 2 ≤ d) :
    flatCoeff d = 3 * 2 ^ (d - 1) - 2 := by
  have hpow := pow_eq_two_mul_pred (d := d) (by omega)
  have hge := two_pow_pred_ge_two hd
  have hprod : (2 ^ d - 1) * 2 = 2 ^ d * 2 - 2 := by
    have : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
    rw [Nat.sub_mul]
  unfold flatCoeff
  rw [hprod, hpow]
  omega

lemma three_half_ge_two {d : ℕ} (hd : 2 ≤ d) : 2 ≤ 3 * 2 ^ (d - 1) := by
  have := two_pow_pred_ge_two hd
  omega

/-! ### Integer comparison after writing `2^d = 2h` -/

lemma gap_pos (d h : ℤ) (hd : 2 ≤ d) (hh : 2 ≤ h) :
    0 < 4 * d * h ^ 2 - 5 * d * h + 3 * h - 2 := by
  have hcore : 9 ≤ 4 * d * h - 5 * d + 3 := by
    have hmul : 2 * 2 ≤ d * h := mul_le_mul hd hh (by decide) (by omega)
    nlinarith
  nlinarith

lemma strict_cmp (d h : ℤ) (hd : 2 ≤ d) (hh : 2 ≤ h) :
    (2 * h - 1) * (4 * h * d + 2 * d - 2) + h <
      (3 * h - 2) * (d * (4 * h + 1)) := by
  have hdiff :
      (3 * h - 2) * (d * (4 * h + 1)) -
        ((2 * h - 1) * (4 * h * d + 2 * d - 2) + h) =
      4 * d * h ^ 2 - 5 * d * h + 3 * h - 2 := by
    ring
  have := gap_pos d h hd hh
  linarith

lemma lower_cmp (d h : ℤ) (hd : 2 ≤ d) (hh : 2 ≤ h) :
    (3 * h - 2) * (2 * h) ≤
      (2 * h - 1) * (4 * h * d + 2 * d - 2) + h := by
  have hdiff :
      ((2 * h - 1) * (4 * h * d + 2 * d - 2) + h) -
        (3 * h - 2) * (2 * h) =
      (8 * d - 6) * h ^ 2 + h - 2 * d + 2 := by
    ring
  have hsq : 4 ≤ h ^ 2 := by nlinarith
  have hcoef : 0 ≤ 8 * d - 6 := by nlinarith
  have hmain : (8 * d - 6) * 4 ≤ (8 * d - 6) * h ^ 2 :=
    mul_le_mul_of_nonneg_left hsq hcoef
  have hpos : 0 ≤ (8 * d - 6) * h ^ 2 + h - 2 * d + 2 := by
    nlinarith
  linarith

lemma cast_flatRhs {d : ℕ} (hd : 1 ≤ d) :
    (flatRhs d : ℤ) =
      (((2 ^ d : ℕ) : ℤ) - 1) *
          (4 * ((2 ^ (d - 1) : ℕ) : ℤ) * d + 2 * d - 2) +
        ((2 ^ (d - 1) : ℕ) : ℤ) := by
  have hp1 : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
  unfold flatRhs
  push_cast [hp1, hd]
  ring

lemma cast_flatCoeff {d : ℕ} (hd : 2 ≤ d) :
    (flatCoeff d : ℤ) = 3 * ((2 ^ (d - 1) : ℕ) : ℤ) - 2 := by
  have hA := flatCoeff_eq hd
  have hsub := three_half_ge_two hd
  rw [hA, Nat.cast_sub hsub]
  simp

lemma cast_design {d : ℕ} :
    (designCeiling d : ℤ) = (d : ℤ) * (4 * ((2 ^ (d - 1) : ℕ) : ℤ) + 1) := by
  unfold designCeiling
  have hpow : 2 ^ (d + 1) = 4 * 2 ^ (d - 1) ∨ d = 0 := by
    by_cases hd : d = 0
    · exact Or.inr hd
    · left
      have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd
      have := pow_eq_two_mul_pred hd1
      rw [pow_succ, this]
      ring
  cases hpow with
  | inl h =>
    rw [h]
    simp [mul_add, mul_comm]
  | inr hd =>
    subst hd
    simp [designCeiling]

/-- The flat-weight right-hand side is strictly below the design budget. -/
lemma flatRhs_lt_coeff_mul_design {d : ℕ} (hd : 2 ≤ d) :
    flatRhs d < flatCoeff d * designCeiling d := by
  have hhalf := two_pow_pred_ge_two hd
  have hpow := pow_eq_two_mul_pred (d := d) (by omega)
  have hZ :
      (flatRhs d : ℤ) < (flatCoeff d : ℤ) * (designCeiling d : ℤ) := by
    rw [cast_flatRhs (by omega), cast_flatCoeff hd, cast_design]
    set h : ℤ := ((2 ^ (d - 1) : ℕ) : ℤ)
    have hp : ((2 ^ d : ℕ) : ℤ) = 2 * h := by
      simp [h, hpow]
    have hdZ : (2 : ℤ) ≤ d := by exact_mod_cast hd
    have hhZ : (2 : ℤ) ≤ h := by
      change (2 : ℤ) ≤ ((2 ^ (d - 1) : ℕ) : ℤ)
      exact_mod_cast hhalf
    rw [hp]
    -- `4 * h * d + 2 * d - 2 = 4 * h * d + 2 * d - 2`
    convert strict_cmp (d : ℤ) h hdZ hhZ using 2 <;> ring
  exact_mod_cast hZ

lemma flatCeiling_lt_designCeiling {d : ℕ} (hd : 2 ≤ d) :
    flatCeiling d < designCeiling d := by
  have hpos := flatCoeff_pos hd
  have hlt := flatRhs_lt_coeff_mul_design hd
  have hdiv : flatRhs d / flatCoeff d < designCeiling d := by
    rw [Nat.div_lt_iff_lt_mul hpos]
    simpa [mul_comm] using hlt
  simpa [flatCeiling] using hdiv

/-- Every degree-`d` weak-OR pair with `d ≥ 2` satisfies `N ≤ flatCeiling d`. -/
theorem weakOR_flat_ceiling {N d : ℕ} (hd : 2 ≤ d)
    (Q : Poly (ZMod 2) (Fin N) d) (F : Poly (ZMod 3) (Fin N) d)
    (h : WeakORPair Q F) : N ≤ flatCeiling d := by
  have hbound := Design.flat_weakOR (d := d) (k := d) hd h
  have hpos := flatCoeff_pos hd
  have hmul : flatCoeff d * N ≤ flatRhs d := by
    simpa [flatCoeff, flatRhs] using hbound
  exact (Nat.le_div_iff_mul_le hpos).mpr (by simpa [mul_comm] using hmul)

/-- The flat-weight ceiling is strictly below the design ceiling. -/
theorem weakOR_flat_lt_design {N d : ℕ} (hd : 2 ≤ d)
    (Q : Poly (ZMod 2) (Fin N) d) (F : Poly (ZMod 3) (Fin N) d)
    (h : WeakORPair Q F) : N < designCeiling d :=
  (weakOR_flat_ceiling hd Q F h).trans_lt (flatCeiling_lt_designCeiling hd)

lemma flatCeiling_two : flatCeiling 2 = 14 := by decide
lemma flatCeiling_three : flatCeiling 3 = 36 := by decide
lemma flatCeiling_four : flatCeiling 4 = 91 := by decide

/-- The known degree-2 witness on 10 points sits below the new ceiling. -/
theorem sanity_n10_d2 : 10 ≤ flatCeiling 2 := by
  rw [flatCeiling_two]; decide

/-- The known degree-3 witness on 27 points sits below the new ceiling. -/
theorem sanity_n27_d3 : 27 ≤ flatCeiling 3 := by
  rw [flatCeiling_three]; decide

/-- The degree-1 parity witness on 5 points is the sharp linear case. -/
theorem sanity_parity_n5 : 5 ≤ 4 * 1 + 1 := by decide

/-- The new ceiling is still exponential: `2^d ≤ flatCeiling d` for `d ≥ 2`. -/
lemma two_pow_le_flatCeiling {d : ℕ} (hd : 2 ≤ d) : 2 ^ d ≤ flatCeiling d := by
  have hpos := flatCoeff_pos hd
  have hhalf := two_pow_pred_ge_two hd
  have hpow := pow_eq_two_mul_pred (d := d) (by omega)
  have hmul : flatCoeff d * 2 ^ d ≤ flatRhs d := by
    have hZ : ((flatCoeff d * 2 ^ d : ℕ) : ℤ) ≤ (flatRhs d : ℤ) := by
      rw [Nat.cast_mul, cast_flatCoeff hd, cast_flatRhs (by omega)]
      set h : ℤ := ((2 ^ (d - 1) : ℕ) : ℤ)
      have hp : ((2 ^ d : ℕ) : ℤ) = 2 * h := by simp [h, hpow]
      have hdZ : (2 : ℤ) ≤ d := by exact_mod_cast hd
      have hhZ : (2 : ℤ) ≤ h := by
        change (2 : ℤ) ≤ ((2 ^ (d - 1) : ℕ) : ℤ)
        exact_mod_cast hhalf
      rw [hp]
      convert lower_cmp (d : ℤ) h hdZ hhZ using 2 <;> ring
    exact_mod_cast hZ
  exact (Nat.le_div_iff_mul_le hpos).mpr (by simpa [mul_comm] using hmul)

end Wave28l
end Mod6Statements
