import Mod6WeakOR.CodeWeight

open Finset

namespace Mod6Statements
namespace CodeWeight

/-! ## Doubling every column

Repeating every column doubles every codeword weight.  A code that avoids
multiples of `M` therefore becomes a code that avoids multiples of `2M`.
-/

variable {M s : ℕ}

/-- Column family with every column repeated twice. -/
def dupCols (hs : 0 < s) (T : Fin s → Finset (Fin M)) : Fin (2 * s) → Finset (Fin M) :=
  fun i => T ⟨i.1 % s, Nat.mod_lt _ hs⟩

lemma dup_mod_left (i : Fin s) : i.1 % s = i.1 :=
  Nat.mod_eq_of_lt i.2

lemma dup_mod_right (i : Fin s) : (s + i.1) % s = i.1 := by
  rw [Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_eq_of_lt i.2, Nat.mod_eq_of_lt i.2]

lemma left_lt_two_mul (hs : 0 < s) (i : Fin s) : i.1 < 2 * s :=
  Nat.lt_of_lt_of_le i.2 (Nat.le_mul_of_pos_left s (by decide : 0 < 2))

lemma right_lt_two_mul (i : Fin s) : s + i.1 < 2 * s := by
  have : s + i.1 < s + s := Nat.add_lt_add_left i.2 s
  simpa [two_mul] using this

lemma dupCols_left (hs : 0 < s) (T : Fin s → Finset (Fin M)) (i : Fin s) :
    dupCols hs T ⟨i.1, left_lt_two_mul hs i⟩ = T i := by
  simp only [dupCols]
  congr 1
  exact Fin.ext (dup_mod_left i)

lemma dupCols_right (hs : 0 < s) (T : Fin s → Finset (Fin M)) (i : Fin s) :
    dupCols hs T ⟨s + i.1, right_lt_two_mul i⟩ = T i := by
  simp only [dupCols]
  congr 1
  exact Fin.ext (dup_mod_right i)

lemma mem_codeSupp_dup_left (hs : 0 < s) (T : Fin s → Finset (Fin M))
    (V : Finset (Fin M)) (i : Fin s) :
    (⟨i.1, left_lt_two_mul hs i⟩ : Fin (2 * s)) ∈ codeSupp (dupCols hs T) V ↔
      i ∈ codeSupp T V := by
  simp [codeSupp, dupCols_left hs T i]

lemma mem_codeSupp_dup_right (hs : 0 < s) (T : Fin s → Finset (Fin M))
    (V : Finset (Fin M)) (i : Fin s) :
    (⟨s + i.1, right_lt_two_mul i⟩ : Fin (2 * s)) ∈ codeSupp (dupCols hs T) V ↔
      i ∈ codeSupp T V := by
  simp [codeSupp, dupCols_right hs T i]

/-- Duplicating every column doubles the codeword weight. -/
theorem codeWeight_dupCols (hs : 0 < s) (T : Fin s → Finset (Fin M))
    (V : Finset (Fin M)) :
    codeWeight (dupCols hs T) V = 2 * codeWeight T V := by
  classical
  let left : Finset (Fin (2 * s)) :=
    (codeSupp T V).image fun i => ⟨i.1, left_lt_two_mul hs i⟩
  let right : Finset (Fin (2 * s)) :=
    (codeSupp T V).image fun i => ⟨s + i.1, right_lt_two_mul i⟩
  have hdisj : Disjoint left right := by
    refine disjoint_left.mpr ?_
    intro x hxL hxR
    obtain ⟨i, _, hi⟩ := mem_image.mp hxL
    obtain ⟨j, _, hj⟩ := mem_image.mp hxR
    have hval : i.1 = s + j.1 := by
      simpa using congrArg Fin.val (hi.trans hj.symm)
    have : i.1 < s := i.2
    omega
  have hunion : codeSupp (dupCols hs T) V = left ∪ right := by
    ext x
    constructor
    · intro hx
      have hx' : (dupCols hs T x ∩ V).card % 2 = 1 := by
        simpa [codeSupp] using hx
      by_cases hlt : x.1 < s
      · refine mem_union_left _ (mem_image.mpr ⟨⟨x.1, hlt⟩, ?_, ?_⟩)
        · have hdup : dupCols hs T x = T ⟨x.1, hlt⟩ := by
            simp only [dupCols]
            congr 1
            exact Fin.ext (Nat.mod_eq_of_lt hlt)
          simpa [codeSupp, hdup] using hx'
        · apply Fin.ext
          simp
      · have hxge : s ≤ x.1 := Nat.le_of_not_gt hlt
        have hxlt : x.1 - s < s := by
          have hx2 : x.1 < 2 * s := x.2
          omega
        refine mem_union_right _ (mem_image.mpr ⟨⟨x.1 - s, hxlt⟩, ?_, ?_⟩)
        · have hmod : x.1 % s = x.1 - s := by
            have hxeq : x.1 = s + (x.1 - s) := (Nat.add_sub_of_le hxge).symm
            have hright : (s + (x.1 - s)) % s = x.1 - s :=
              dup_mod_right (⟨x.1 - s, hxlt⟩ : Fin s)
            calc
              x.1 % s = (s + (x.1 - s)) % s := by
                conv_lhs => rw [hxeq]
              _ = x.1 - s := hright

          have hdup : dupCols hs T x = T ⟨x.1 - s, hxlt⟩ := by
            simp only [dupCols]
            congr 1
            exact Fin.ext hmod
          simpa [codeSupp, hdup] using hx'
        · apply Fin.ext
          simp
          omega
    · intro hx
      rcases mem_union.mp hx with hL | hR
      · obtain ⟨i, hi, rfl⟩ := mem_image.mp hL
        exact (mem_codeSupp_dup_left hs T V i).2 hi
      · obtain ⟨i, hi, rfl⟩ := mem_image.mp hR
        exact (mem_codeSupp_dup_right hs T V i).2 hi
  have hcardL : left.card = (codeSupp T V).card :=
    card_image_of_injective _ fun a b h => by
      apply Fin.ext
      simpa using congrArg (fun z : Fin (2 * s) => z.1) h
  have hcardR : right.card = (codeSupp T V).card :=
    card_image_of_injective _ fun a b h => by
      apply Fin.ext
      have := congrArg (fun z : Fin (2 * s) => z.1) h
      simp at this
      omega
  unfold codeWeight
  rw [hunion, card_union_of_disjoint hdisj, hcardL, hcardR, two_mul]

/-- If no nonzero weight is divisible by `Mod`, then after duplicating every
column no nonzero weight is divisible by `2 * Mod`. -/
theorem dupCols_avoids_double (hs : 0 < s) (T : Fin s → Finset (Fin M)) (Mod : ℕ)
    (hT : ∀ V : Finset (Fin M), V.Nonempty → ¬ Mod ∣ codeWeight T V) :
    ∀ V : Finset (Fin M), V.Nonempty → ¬ (2 * Mod) ∣ codeWeight (dupCols hs T) V := by
  intro V hV hdiv
  rw [codeWeight_dupCols hs T V] at hdiv
  have : Mod ∣ codeWeight T V :=
    Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hdiv
  exact hT V hV this

/-- Doubling a code that avoids multiples of `2^k·3^r` produces a code that
avoids multiples of `2^{k+1}·3^r`. -/
theorem dupCols_avoids_succ_two_pow (hs : 0 < s) (T : Fin s → Finset (Fin M)) (k r : ℕ)
    (hT : ∀ V : Finset (Fin M), V.Nonempty → ¬ (2 ^ k * 3 ^ r ∣ codeWeight T V)) :
    ∀ V : Finset (Fin M), V.Nonempty →
      ¬ (2 ^ (k + 1) * 3 ^ r ∣ codeWeight (dupCols hs T) V) := by
  intro V hV hdiv
  have hpow : 2 ^ (k + 1) * 3 ^ r = 2 * (2 ^ k * 3 ^ r) := by
    rw [pow_succ, mul_comm (2 ^ k) 2, mul_assoc]
  rw [hpow] at hdiv
  exact dupCols_avoids_double hs T (2 ^ k * 3 ^ r) hT V hV hdiv

end CodeWeight
end Mod6Statements
