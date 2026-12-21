import Mod6WeakOR.MuseMatching

/-!
# The exact length of the short modified BBR row

Fix `A = 2^a`, `B = 3^j` and a unit `u` with `u A ≡ 1 (mod 3B)`. The short
row pairs the binary test `[A ∤ w]` (degree `A - 1`) with the ternary test
`E + h` (degree `B`), where `u w mod 3B = B h + l` and `E = [l ≠ 0]`.

`MuseMatching.weakOR` shows that this pair has no nonempty common zero on
`N < A (2B + 1)` bits. Here we prove the converse: on `A (2B + 1)` bits the
full set is a common zero (`l = 1`, `h = 2`, so `E + h = 3 = 0`; for `j = 0`
the scaled weight is `0 mod 3`). Hence the largest admissible length `W`
satisfies

  `W + 1 = 2^a (2·3^j + 1)`.

The same statement is given for the explicit multilinear polynomials, so one
uniform symmetric family is a weak-OR pair exactly when `N ≤ W`.
-/

open Finset
namespace Mod6Statements.MuseMatching
open CutWeakOR CoupledEquiv

variable {N : ℕ}

/-- The short row on `N` bits has no nonempty common zero. -/
def ShortOK (a j u N : ℕ) : Prop :=
  ∀ V : Finset (Fin N), V.Nonempty →
    ¬ (qFun (copies N 1) a V = 0 ∧ ternary false j u V = 0)

/-- The low ternary digit and the next digit of `2B + 1`, for `B = 3^j`. -/
private lemma short_digits (j : ℕ) :
    joinDigits false
      (if (2 * 3 ^ j + 1) % 3 ^ j = 0 then 0 else 1)
      (((2 * 3 ^ j + 1) / 3 ^ j % 3 : ℕ) : ZMod 3) = 0 := by
  rcases j with _ | k
  · decide
  · have hB : 3 ≤ 3 ^ (k + 1) := by
      calc 3 = 3 ^ 1 := by norm_num
        _ ≤ 3 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have e : 2 * 3 ^ (k + 1) + 1 = 1 + 3 ^ (k + 1) * 2 := by ring
    have lo : (2 * 3 ^ (k + 1) + 1) % 3 ^ (k + 1) = 1 := by
      rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    have hi : (2 * 3 ^ (k + 1) + 1) / 3 ^ (k + 1) = 2 := by
      rw [e, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega)]
    rw [lo, hi]
    decide

/-- At weight `2^a (2·3^j + 1)` both short tests vanish. -/
theorem short_common_zero {a j u : ℕ} (hu : u * 2 ^ a ≡ 1 [MOD 3 ^ j * 3])
    {V : Finset (Fin N)} (hV : V.card = 2 ^ a * (2 * 3 ^ j + 1)) :
    qFun (copies N 1) a V = 0 ∧ ternary false j u V = 0 := by
  constructor
  · rw [qFun_eq_zero_iff, copies_weight, one_mul, hV]
    exact dvd_mul_right _ _
  · have modt : u * V.card % (3 ^ j * 3) = (2 * 3 ^ j + 1) % (3 ^ j * 3) := by
      rw [hV, ← mul_assoc]
      have := hu.mul_right (2 * 3 ^ j + 1)
      rwa [one_mul] at this
    have lo := congrArg (· % 3 ^ j) modt
    have hi := congrArg (· / 3 ^ j) modt
    simp only [Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self] at lo hi
    unfold ternary
    simp only [FFun_eq, choose_digit_zmod, copies_weight, Nat.dvd_iff_mod_eq_zero, lo, hi]
    exact short_digits j

/-- The short row works on exactly the lengths below `2^a (2·3^j + 1)`. -/
theorem shortOK_iff {a j u : ℕ} (hu : u * 2 ^ a ≡ 1 [MOD 3 ^ j * 3]) :
    ShortOK a j u N ↔ N < 2 ^ a * (2 * 3 ^ j + 1) := by
  constructor
  · intro h
    by_contra hN
    rw [not_lt] at hN
    obtain ⟨V, -, hV⟩ := Finset.exists_subset_card_eq
      (s := (univ : Finset (Fin N))) (by simpa using hN)
    have hpos : 0 < V.card := by rw [hV]; positivity
    exact h V (card_pos.mp hpos) (short_common_zero hu hV)
  · intro size V hv h
    rw [qFun_eq_zero_iff, copies_weight, one_mul] at h
    exact ternary_ne false hu hv
      (lt_of_le_of_lt (card_finset_fin_le V) (by simpa [window] using size)) h.1 h.2

/-- `2^a (2·3^j + 1) - 1` is the largest length on which the short row works. -/
theorem short_row_isGreatest {a j u : ℕ} (hu : u * 2 ^ a ≡ 1 [MOD 3 ^ j * 3]) :
    IsGreatest {N | ShortOK a j u N} (2 ^ a * (2 * 3 ^ j + 1) - 1) := by
  have hpos : 0 < 2 ^ a * (2 * 3 ^ j + 1) := by positivity
  refine ⟨(shortOK_iff hu).mpr (by omega), fun N hN => ?_⟩
  have := (shortOK_iff hu).mp hN
  omega

/-- **Short-row length.** If `W` is the largest number of bits on which the
short row is a weak OR, then `W + 1 = 2^a (2·3^j + 1)`. -/
theorem short_row_length {a j u W : ℕ} (hu : u * 2 ^ a ≡ 1 [MOD 3 ^ j * 3])
    (hW : IsGreatest {N | ShortOK a j u N} W) :
    W + 1 = 2 ^ a * (2 * 3 ^ j + 1) := by
  have hpos : 0 < 2 ^ a * (2 * 3 ^ j + 1) := by positivity
  rw [hW.unique (short_row_isGreatest hu)]
  omega

/-- The polynomial form. For each `a, j` there is one symmetric family of
multilinear polynomials, binary of degree `2^a - 1` and ternary of degree
`3^j`, both with zero constant term, which is a weak-OR pair on `N` bits
exactly when `N + 1 ≤ 2^a (2·3^j + 1)`. -/
theorem short_row_polys (a j : ℕ) :
    ∃ u : ℕ, ∀ N : ℕ, ∃ (P : Poly (ZMod 2) (Fin N) (2 ^ a - 1))
      (Q : Poly (ZMod 3) (Fin N) (3 ^ j)),
      (∀ V, eval P V = qFun (copies N 1) a V) ∧
      (∀ V, eval Q V = ternary false j u V) ∧
      (WeakORPair P Q ↔ N + 1 ≤ 2 ^ a * (2 * 3 ^ j + 1)) := by
  obtain ⟨u, hu⟩ := scale_exists a j
  refine ⟨u, fun N => ?_⟩
  obtain ⟨P, hP⟩ := (hasDeg_qFun (copies N 1) a).toPoly
    (by simp [qFun_eq, copies_weight])
  have hT : HasDeg (ZMod 3) N (3 ^ j) (ternary false j u) := ternary_degree false j u
  obtain ⟨Q, hQ⟩ := hT.toPoly (by
    simp [ternary, FFun_eq, copies_weight, choose_digit_zmod, joinDigits])
  refine ⟨P, Q, hP, hQ, ?_⟩
  rw [Nat.add_one_le_iff, ← shortOK_iff hu]
  simp only [WeakORPair, ShortOK, hP, hQ]

end Mod6Statements.MuseMatching
