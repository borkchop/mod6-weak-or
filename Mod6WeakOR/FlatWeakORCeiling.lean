import Mod6WeakOR.FlatWeight
import Mod6WeakOR.Wave24fTB

/-!
# Universal weak-OR ceiling from the flat-weight bound

`Design.flat_weakOR` applies to every weak-OR pair whose binary factor has
degree at most `d ≥ 2` and whose ternary factor has degree at most `d`.
Substituting separator degree `2d` gives

```
A(d) · N ≤ R(d),
A(d) = 3 · 2^(d-1) − 2,
R(d) = (2^d − 1) · (2^(d+1) · d + 2 · d − 2) + 2^(d-1).
```

The integer ceiling `R(d) / A(d)` is strictly smaller than the design
ceiling `d · (2^(d+1) + 1)` for every `d ≥ 2`.
-/

open Mod6Statements.Design
open Mod6Statements.Wave24f

namespace Mod6Statements
namespace FlatWeakORCeiling

/-- Left-hand coefficient of `Design.flat_weakOR`. -/
def A (d : ℕ) : ℕ := 3 * 2 ^ (d - 1) - 2

/-- Right-hand side of `Design.flat_weakOR` at partner degree `d`. -/
def R (d : ℕ) : ℕ :=
  (2 ^ d - 1) * (2 ^ (d + 1) * d + 2 * d - 2) + 2 ^ (d - 1)

lemma two_le_pow_pred {d : ℕ} (hd : 2 ≤ d) : 2 ≤ 2 ^ (d - 1) := by
  have : 2 ^ 1 ≤ 2 ^ (d - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  simpa using this

lemma pow_eq_two_mul_pred {d : ℕ} (hd : 1 ≤ d) : 2 ^ d = 2 * 2 ^ (d - 1) := by
  calc
    2 ^ d = 2 ^ ((d - 1) + 1) := by rw [Nat.sub_add_cancel hd]
    _ = 2 ^ (d - 1) * 2 := by rw [pow_succ]
    _ = 2 * 2 ^ (d - 1) := by ring

lemma pow_succ_eq_four_mul_pred {d : ℕ} (hd : 1 ≤ d) :
    2 ^ (d + 1) = 4 * 2 ^ (d - 1) := by
  calc
    2 ^ (d + 1) = 2 ^ d * 2 := by rw [pow_succ]
    _ = (2 * 2 ^ (d - 1)) * 2 := by rw [pow_eq_two_mul_pred hd]
    _ = 4 * 2 ^ (d - 1) := by ring

lemma A_pos {d : ℕ} (hd : 2 ≤ d) : 0 < A d := by
  have hp := two_le_pow_pred hd
  unfold A
  omega

lemma A_eq {d : ℕ} (hd : 2 ≤ d) :
    A d = (2 ^ d - 1) * 2 - 2 ^ (d - 1) := by
  have hp := two_le_pow_pred hd
  have hpow := pow_eq_two_mul_pred (d := d) (by omega)
  unfold A
  rw [hpow]
  omega

lemma inner_eq {d : ℕ} (hd : 1 ≤ d) :
    2 * (2 ^ (d - 1) * (2 * d)) + 2 * (d - 1) =
      2 ^ (d + 1) * d + 2 * d - 2 := by
  have hpow := pow_succ_eq_four_mul_pred hd
  have hsub : 2 * (d - 1) = 2 * d - 2 := by omega
  rw [hpow, hsub]
  ring_nf
  omega

lemma two_le_inner {d : ℕ} (hd : 1 ≤ d) :
    2 ≤ 2 ^ (d + 1) * d + 2 * d := by
  have : 2 * d ≤ 2 ^ (d + 1) * d + 2 * d := Nat.le_add_left _ _
  omega

lemma R_eq {d : ℕ} (hd : 2 ≤ d) :
    R d =
      (2 ^ d - 1) * (2 * (2 ^ (d - 1) * (2 * d)) + 2 * (d - 1)) +
        2 ^ (d - 1) := by
  unfold R
  rw [inner_eq (d := d) (by omega)]

/-- Every degree-`d` weak-OR pair satisfies `A(d) · N ≤ R(d)`. -/
theorem weakOR_mul_le {N d : ℕ} (hd : 2 ≤ d)
    (Q : Poly (ZMod 2) (Fin N) d) (F : Poly (ZMod 3) (Fin N) d)
    (h : WeakORPair Q F) : A d * N ≤ R d := by
  have hflat := flat_weakOR (k := d) hd h
  rwa [← A_eq hd, ← R_eq hd] at hflat

lemma rhs_lt_A_mul_design {d : ℕ} (hd : 2 ≤ d) :
    R d < A d * (d * (2 ^ (d + 1) + 1)) := by
  have hp := two_le_pow_pred hd
  have hpow := pow_eq_two_mul_pred (d := d) (by omega)
  have hpow' := pow_succ_eq_four_mul_pred (d := d) (by omega)
  unfold R A
  rw [hpow, hpow']
  set p := 2 ^ (d - 1)
  have hp' : 2 ≤ p := hp
  have hA : 2 ≤ 3 * p := by omega
  have h1 : 1 ≤ 2 * p := by omega
  have hinner : 2 ≤ 4 * p * d + 2 * d := by
    have : 2 * d ≤ 4 * p * d + 2 * d := Nat.le_add_left _ _
    omega
  have hlt :
      (((2 * p - 1) * (4 * p * d + 2 * d - 2) + p : ℕ) : ℤ) <
        (((3 * p - 2) * (d * (4 * p + 1)) : ℕ) : ℤ) := by
    zify [hA, h1, hinner]
    have hpZ : (2 : ℤ) ≤ p := by exact_mod_cast hp'
    have hdZ : (2 : ℤ) ≤ d := by exact_mod_cast hd
    nlinarith
  exact_mod_cast hlt

/-- The flat-weight right-hand side is strictly below `A(d)` times the
Wave 24F design ceiling. -/
theorem rhs_lt_designCeiling {d : ℕ} (hd : 2 ≤ d) :
    R d < A d * designCeiling d := by
  simpa [designCeiling] using rhs_lt_A_mul_design hd

/-- Every degree-`d` weak-OR pair with `d ≥ 2` satisfies
`N < d · (2^(d+1) + 1)`. -/
theorem weakOR_lt_design {N d : ℕ} (hd : 2 ≤ d)
    (Q : Poly (ZMod 2) (Fin N) d) (F : Poly (ZMod 3) (Fin N) d)
    (h : WeakORPair Q F) : N < d * (2 ^ (d + 1) + 1) := by
  have hmul := weakOR_mul_le hd Q F h
  have hlt := rhs_lt_A_mul_design hd
  have : A d * N < A d * (d * (2 ^ (d + 1) + 1)) :=
    lt_of_le_of_lt hmul hlt
  exact Nat.lt_of_mul_lt_mul_left this

/-- Every degree-`d` weak-OR pair with `d ≥ 2` satisfies `N ≤ R(d) / A(d)`. -/
theorem weakOR_le_div {N d : ℕ} (hd : 2 ≤ d)
    (Q : Poly (ZMod 2) (Fin N) d) (F : Poly (ZMod 3) (Fin N) d)
    (h : WeakORPair Q F) : N ≤ R d / A d := by
  have hmul := weakOR_mul_le hd Q F h
  exact (Nat.le_div_iff_mul_le (A_pos hd)).2 (by rwa [mul_comm] at hmul)

lemma R_div_A_two : R 2 / A 2 = 14 := by decide
lemma R_div_A_three : R 3 / A 3 = 36 := by decide
lemma R_div_A_four : R 4 / A 4 = 91 := by decide
lemma R_div_A_six : R 6 / A 6 = 521 := by decide
lemma R_div_A_seven : R 7 / A 7 = 1206 := by decide
lemma R_div_A_eight : R 8 / A 8 = 2743 := by decide

theorem weakOR_d2_le_fourteen {N : ℕ}
    (Q : Poly (ZMod 2) (Fin N) 2) (F : Poly (ZMod 3) (Fin N) 2)
    (h : WeakORPair Q F) : N ≤ 14 := by
  simpa [R_div_A_two] using weakOR_le_div (d := 2) (by decide) Q F h

theorem weakOR_d3_le_thirtysix {N : ℕ}
    (Q : Poly (ZMod 2) (Fin N) 3) (F : Poly (ZMod 3) (Fin N) 3)
    (h : WeakORPair Q F) : N ≤ 36 := by
  simpa [R_div_A_three] using weakOR_le_div (d := 3) (by decide) Q F h

theorem weakOR_d4_le_ninetyone {N : ℕ}
    (Q : Poly (ZMod 2) (Fin N) 4) (F : Poly (ZMod 3) (Fin N) 4)
    (h : WeakORPair Q F) : N ≤ 91 := by
  simpa [R_div_A_four] using weakOR_le_div (d := 4) (by decide) Q F h

theorem weakOR_d6_le_521 {N : ℕ}
    (Q : Poly (ZMod 2) (Fin N) 6) (F : Poly (ZMod 3) (Fin N) 6)
    (h : WeakORPair Q F) : N ≤ 521 := by
  simpa [R_div_A_six] using weakOR_le_div (d := 6) (by decide) Q F h

theorem weakOR_d7_le_1206 {N : ℕ}
    (Q : Poly (ZMod 2) (Fin N) 7) (F : Poly (ZMod 3) (Fin N) 7)
    (h : WeakORPair Q F) : N ≤ 1206 := by
  simpa [R_div_A_seven] using weakOR_le_div (d := 7) (by decide) Q F h

theorem weakOR_d8_le_2743 {N : ℕ}
    (Q : Poly (ZMod 2) (Fin N) 8) (F : Poly (ZMod 3) (Fin N) 8)
    (h : WeakORPair Q F) : N ≤ 2743 := by
  simpa [R_div_A_eight] using weakOR_le_div (d := 8) (by decide) Q F h

end FlatWeakORCeiling
end Mod6Statements
