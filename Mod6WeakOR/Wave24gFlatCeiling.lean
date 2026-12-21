import Mod6WeakOR.FlatWeightSharp
import Mod6WeakOR.Wave24fTB

/-!
# Flat-weight ceiling below the Wave 24F design bound

The design induction bounds a degree-`d` weak-OR pair by
`d * (2^{d+1} + 1)`. The flat-weight inequality is sharper for every
`d ≥ 2`: averaging parity gates over the hyperplanes of one active flat
replaces the leading factor `2` by `4/3`. The resulting ceiling is still
`Θ(d · 2^d)`, so the Tardos–Barrington gap `d = Ω(log N)` remains.

The separator is still `1 - F²`, of degree at most `2d`. The improvement
comes from the existing estimate `flat_weakOR_half_sharp`, not from a
smaller exponential base.
-/

open Mod6Statements.Design

namespace Mod6Statements
namespace Wave24g

/-- Numerator of the flat-weight ceiling at separator degree `2d`. -/
def flatNumerator (d : ℕ) : ℕ :=
  flatHalfB d * (2 * d) + flatHalfC d

/-- Universal flat-weight ceiling for degree `d ≥ 2`. -/
def flatCeiling (d : ℕ) : ℕ :=
  flatNumerator d / flatHalfA d

lemma four_mul_pow_sub_two {d : ℕ} (hd : 2 ≤ d) : 4 * 2 ^ (d - 2) = 2 ^ d := by
  have hd' : d = d - 2 + 2 := by omega
  conv_rhs => rw [hd']
  rw [pow_add]
  ring

lemma two_mul_pow_pred {d : ℕ} (hd : 1 ≤ d) : 2 * 2 ^ (d - 1) = 2 ^ d := by
  have hd' : d = d - 1 + 1 := by omega
  conv_rhs => rw [hd']
  rw [pow_succ, mul_comm]

lemma pow_div_four {d : ℕ} (hd : 2 ≤ d) : 2 ^ d / 4 = 2 ^ (d - 2) := by
  have h := four_mul_pow_sub_two hd
  omega

lemma flatHalfA_pos {d : ℕ} (hd : 2 ≤ d) : 0 < flatHalfA d := by
  unfold flatHalfA
  have hpow : 1 ≤ 2 ^ (d - 2) := Nat.one_le_pow _ _ (by decide)
  have : 2 ≤ d := hd
  omega

lemma flatHalfA_mul_four {d : ℕ} (hd : 2 ≤ d) :
    4 * flatHalfA d + 4 = 3 * 2 ^ d := by
  unfold flatHalfA
  have hpow : 1 ≤ 3 * 2 ^ (d - 2) := by
    have : 1 ≤ 2 ^ (d - 2) := Nat.one_le_pow _ _ (by decide)
    omega
  have hfour := four_mul_pow_sub_two hd
  rw [Nat.mul_sub_left_distrib]
  have hmul : 4 * (3 * 2 ^ (d - 2)) = 3 * (4 * 2 ^ (d - 2)) := by ring
  rw [hmul, hfour]
  omega

lemma flatNumerator_eq {d : ℕ} (hd : 2 ≤ d) :
    flatNumerator d =
      d * 2 ^ d * (2 ^ d - 1) + (2 ^ d - 1) * (d - 1) + 2 ^ (d - 2) := by
  unfold flatNumerator flatHalfB flatHalfC
  have htwo := two_mul_pow_pred (d := d) (by omega)
  have hB : (2 ^ d - 1) * 2 ^ (d - 1) * (2 * d) = d * 2 ^ d * (2 ^ d - 1) := by
    calc
      (2 ^ d - 1) * 2 ^ (d - 1) * (2 * d)
          = (2 ^ d - 1) * (2 * 2 ^ (d - 1)) * d := by ring
      _ = (2 ^ d - 1) * 2 ^ d * d := by rw [htwo]
      _ = d * 2 ^ d * (2 ^ d - 1) := by ring
  rw [hB, add_assoc]

/-- Multiplied comparison: four times the flat numerator is strictly below
`(3 * 2^d - 4)` times the design ceiling. -/
lemma four_mul_flatNumerator_lt {d : ℕ} (hd : 2 ≤ d) :
    4 * flatNumerator d <
      (3 * 2 ^ d - 4) * (d * (2 ^ (d + 1) + 1)) := by
  rw [flatNumerator_eq hd]
  set P := 2 ^ d
  have hP : 4 ≤ P := by
    have : 2 ^ 2 ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hd
    simpa [P] using this
  have hP4 : P / 4 = 2 ^ (d - 2) := by
    simpa [P] using pow_div_four hd
  have hsucc : 2 ^ (d + 1) = 2 * P := by
    simp [P, pow_succ, mul_comm]
  rw [← hP4, hsucc]
  have hPpos : 1 ≤ P := by omega
  have hdpos : 1 ≤ d := by omega
  have h4P : 4 ∣ P := by
    refine ⟨2 ^ (d - 2), ?_⟩
    simpa [P] using (four_mul_pow_sub_two hd).symm
  have hdiv : P / 4 * 4 = P := Nat.div_mul_cancel h4P
  -- Both sides are positive combinations of `P` and `d`. Compare in `ℤ`.
  have hleft :
      ((4 * (d * P * (P - 1) + (P - 1) * (d - 1) + P / 4) : ℕ) : ℤ) =
        4 * d * P * P - 3 * P - 4 * d + 4 := by
    have hdivZ : ((P / 4 : ℕ) : ℤ) * 4 = P := by exact_mod_cast hdiv
    zify [hPpos, hdpos]
    -- After the cast, `P / 4` is the natural quotient.
    have : (4 : ℤ) * ((P / 4 : ℕ) : ℤ) = P := by
      rw [mul_comm, hdivZ]
    nlinarith
  have hright :
      (((3 * P - 4) * (d * (2 * P + 1)) : ℕ) : ℤ) =
        6 * d * P * P - 5 * d * P - 4 * d := by
    have h3 : 4 ≤ 3 * P := by omega
    zify [h3]
    ring
  have hdiff :
      (6 * (d : ℤ) * P * P - 5 * d * P - 4 * d) -
        (4 * (d : ℤ) * P * P - 3 * P - 4 * d + 4) =
          (P : ℤ) * (2 * d * P - 5 * d + 3) - 4 := by
    ring
  have hgap : (4 : ℤ) < P * (2 * d * P - 5 * d + 3) := by
    have hinner : (9 : ℤ) ≤ 2 * d * P - 5 * d + 3 := by
      have hdZ : (2 : ℤ) ≤ d := by exact_mod_cast hd
      have hPZ : (4 : ℤ) ≤ P := by exact_mod_cast hP
      nlinarith
    have hPZ : (4 : ℤ) ≤ P := by exact_mod_cast hP
    nlinarith
  have hltZ :
      ((4 * (d * P * (P - 1) + (P - 1) * (d - 1) + P / 4) : ℕ) : ℤ) <
        (((3 * P - 4) * (d * (2 * P + 1)) : ℕ) : ℤ) := by
    rw [hleft, hright]
    linarith
  exact_mod_cast hltZ

lemma flatNumerator_lt_design {d : ℕ} (hd : 2 ≤ d) :
    flatNumerator d < flatHalfA d * Wave24f.designCeiling d := by
  have hmul := four_mul_flatNumerator_lt hd
  have hA := flatHalfA_mul_four hd
  have hscale :
      4 * (flatHalfA d * Wave24f.designCeiling d) =
        (3 * 2 ^ d - 4) * (d * (2 ^ (d + 1) + 1)) := by
    unfold Wave24f.designCeiling
    have hfour : 4 * flatHalfA d = 3 * 2 ^ d - 4 := by omega
    rw [← mul_assoc, hfour]
  have : 4 * flatNumerator d < 4 * (flatHalfA d * Wave24f.designCeiling d) := by
    rw [hscale]
    exact hmul
  exact Nat.lt_of_mul_lt_mul_left this

lemma flatHalfAdd_le_flatHalfC {d N : ℕ} :
    flatHalfAdd d N ≤ flatHalfC d := by
  unfold flatHalfAdd
  exact Nat.sub_le _ _

/-- Every degree-`d` weak-OR pair with `d ≥ 2` satisfies the flat-weight
numerator bound. -/
theorem weakOR_flat_numerator {N d : ℕ} (hd : 2 ≤ d)
    (Q : Poly (ZMod 2) (Fin N) d) (F : Poly (ZMod 3) (Fin N) d)
    (h : WeakORPair Q F) :
    flatHalfA d * N ≤ flatNumerator d := by
  have hsharp := flat_weakOR_half_sharp (N := N) (d := d) (k := d) hd h
  have hadd := flatHalfAdd_le_flatHalfC (d := d) (N := N)
  unfold flatNumerator
  omega

/-- Universal ceiling extracted from the flat-weight inequality. -/
theorem weakOR_flat_ceiling {N d : ℕ} (hd : 2 ≤ d)
    (Q : Poly (ZMod 2) (Fin N) d) (F : Poly (ZMod 3) (Fin N) d)
    (h : WeakORPair Q F) : N ≤ flatCeiling d := by
  have hnum := weakOR_flat_numerator hd Q F h
  have hA := flatHalfA_pos hd
  unfold flatCeiling
  exact (Nat.le_div_iff_mul_le hA).mpr (by simpa [mul_comm] using hnum)

lemma flatCeiling_lt_designCeiling {d : ℕ} (hd : 2 ≤ d) :
    flatCeiling d < Wave24f.designCeiling d := by
  have hlt := flatNumerator_lt_design hd
  have hA := flatHalfA_pos hd
  by_contra hge
  have hge' : Wave24f.designCeiling d ≤ flatCeiling d := Nat.le_of_not_gt hge
  have hmul : flatHalfA d * Wave24f.designCeiling d ≤ flatHalfA d * flatCeiling d :=
    Nat.mul_le_mul_left _ hge'
  have hdiv : flatHalfA d * flatCeiling d ≤ flatNumerator d := by
    unfold flatCeiling
    exact Nat.mul_div_le _ _
  have : flatHalfA d * Wave24f.designCeiling d ≤ flatNumerator d := hmul.trans hdiv
  exact (not_le_of_gt hlt) this

/-- The flat-weight ceiling beats the Wave 24F design ceiling for every
weak-OR pair of degree at least 2. -/
theorem weakOR_lt_designCeiling {N d : ℕ} (hd : 2 ≤ d)
    (Q : Poly (ZMod 2) (Fin N) d) (F : Poly (ZMod 3) (Fin N) d)
    (h : WeakORPair Q F) : N < Wave24f.designCeiling d :=
  (weakOR_flat_ceiling hd Q F h).trans_lt (flatCeiling_lt_designCeiling hd)

lemma flatCeiling_two : flatCeiling 2 = 14 := by
  decide

lemma flatCeiling_three : flatCeiling 3 = 36 := by
  decide

lemma flatCeiling_four : flatCeiling 4 = 91 := by
  decide

end Wave24g
end Mod6Statements
