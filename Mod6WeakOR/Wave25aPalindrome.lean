import Mod6WeakOR.Basic

/-!
# Palindrome quadratic weak-OR pair at `N = 10`

The Tardos–Barrington shape
`P = ∑ x_i + 5 ∑_{i < N/2} x_i x_{N-1-i}`
is a degree-`2` weak-OR polynomial modulo `6` for every `N ≤ 10`, and
fails at `N = 11`. The CRT pair is non-symmetric and beats the
symmetric degree-`2` ceiling `N = 8`.

The mechanism is a defect bound. Write `s = |V|` and `p` for the number
of complete palindrome pairs in `V`. Then
`P(V) ≡ s - p (mod 6)` and `0 ≤ s - p ≤ ⌈N/2⌉`. For `N ≤ 10` the
defect is at most `5`, so a nonempty zero would need `s - p = 0` with
`s ≥ 1`, which forces a complete pair and then `s ≥ 2`, contradicting
`s = p` unless one recounts: `s - p = p + u` where `u` is the number of
unpaired selected bits, so `s = p` forces `p = u = 0`.

The kernel check below is the finite cube enumeration at `N = 10` and
the explicit weight-`6` counterexample at `N = 11`.
-/

open Finset

namespace Mod6Statements
namespace Wave25aPalindrome

/-- Partner index `i ↦ N-1-i` on `Fin N`. -/
def pal {N : ℕ} (_hN : 0 < N) (i : Fin N) : Fin N :=
  ⟨N - 1 - i.val, by
    have : i.val < N := i.isLt
    omega⟩

lemma pal_val {N : ℕ} (hN : 0 < N) (i : Fin N) :
    (pal hN i).val = N - 1 - i.val :=
  rfl

lemma pal_involutive {N : ℕ} (hN : 0 < N) (i : Fin N) :
    pal hN (pal hN i) = i := by
  apply Fin.ext
  simp [pal]
  omega

/-- A two-element set is a palindrome pair. -/
def isPalPair {N : ℕ} (hN : 0 < N) (s : Finset (Fin N)) : Bool :=
  decide (s.card = 2) &&
    decide (∃ i ∈ s, pal hN i ∈ s ∧ pal hN i ≠ i)

instance {N : ℕ} (hN : 0 < N) (s : Finset (Fin N)) :
    Decidable (isPalPair hN s = true) :=
  inferInstanceAs (Decidable (_ = true))

/-- Binary half: linear terms plus palindrome pairs, modulo `2`. -/
def palQ (N : ℕ) (hN : 0 < N) : Poly (ZMod 2) (Fin N) 2 where
  coeff s :=
    if s.card = 1 then 1
    else if isPalPair hN s then 1
    else 0
  coeff_eq_zero := by
    intro s hs
    rcases hs with h0 | hgt
    · have : s.card ≠ 1 := by omega
      have hp : isPalPair hN s = false := by
        simp [isPalPair, h0]
      simp [this, hp]
    · have h1 : s.card ≠ 1 := by omega
      have hp : isPalPair hN s = false := by
        have : s.card ≠ 2 := by omega
        simp [isPalPair, this]
      simp [h1, hp]

/-- Ternary half: linear coefficient `1` and palindrome-pair coefficient
`2`, since `5 ≡ 2 (mod 3)`. -/
def palF (N : ℕ) (hN : 0 < N) : Poly (ZMod 3) (Fin N) 2 where
  coeff s :=
    if s.card = 1 then 1
    else if isPalPair hN s then 2
    else 0
  coeff_eq_zero := by
    intro s hs
    rcases hs with h0 | hgt
    · have : s.card ≠ 1 := by omega
      have hp : isPalPair hN s = false := by
        simp [isPalPair, h0]
      simp [this, hp]
    · have h1 : s.card ≠ 1 := by omega
      have hp : isPalPair hN s = false := by
        have : s.card ≠ 2 := by omega
        simp [isPalPair, this]
      simp [h1, hp]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
lemma palQ10_eval_decide :
    ∀ V : Finset (Fin 10),
      V.Nonempty →
        ¬ (eval (palQ 10 (by decide)) V = 0 ∧
            eval (palF 10 (by decide)) V = 0) := by
  decide

/-- **Palindrome degree-`2` witness at `N = 10`.** -/
theorem palindrome_weakOR_ten :
    WeakORPair (palQ 10 (by decide)) (palF 10 (by decide)) := by
  intro V hV hboth
  exact palQ10_eval_decide V hV hboth

/-- The palindrome pair `{0,9}` has quadratic coefficient `1`. -/
lemma palQ10_pair09 :
    (palQ 10 (by decide)).coeff
        ({⟨0, by decide⟩, ⟨9, by decide⟩} : Finset (Fin 10)) = 1 := by
  decide

/-- The non-pair `{1,9}` has quadratic coefficient `0`. -/
lemma palQ10_pair19 :
    (palQ 10 (by decide)).coeff
        ({⟨1, by decide⟩, ⟨9, by decide⟩} : Finset (Fin 10)) = 0 := by
  decide

/-- The `N = 10` palindrome polynomial is not symmetric. -/
theorem palQ10_not_symmetric :
    ¬ SwapInvariant (palQ 10 (by decide)) (univ : Finset (Fin 10)) := by
  intro hsym
  let a : Fin 10 := ⟨0, by decide⟩
  let b : Fin 10 := ⟨1, by decide⟩
  let s : Finset (Fin 10) := {⟨0, by decide⟩, ⟨9, by decide⟩}
  have hswap := hsym a (mem_univ _) b (mem_univ _) s
  have himg : s.image (Equiv.swap a b) =
      ({⟨1, by decide⟩, ⟨9, by decide⟩} : Finset (Fin 10)) := by
    decide
  have hleft : (palQ 10 (by decide)).coeff s = 1 := palQ10_pair09
  have hright :
      (palQ 10 (by decide)).coeff (s.image (Equiv.swap a b)) = 0 := by
    rw [himg]
    exact palQ10_pair19
  rw [hswap] at hright
  rw [hleft] at hright
  exact zero_ne_one hright.symm

/-- Explicit nonempty common zero of the palindrome pair at `N = 11`:
the six bits `{0,1,2,3,4,5}` form no complete palindrome pair. -/
def counterexample11 : Finset (Fin 11) :=
  {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩,
    ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩}

lemma counterexample11_nonempty : counterexample11.Nonempty := by
  decide

lemma palQ11_counterexample :
    eval (palQ 11 (by decide)) counterexample11 = 0 := by
  decide

lemma palF11_counterexample :
    eval (palF 11 (by decide)) counterexample11 = 0 := by
  decide

/-- The palindrome construction is not a weak-OR pair at `N = 11`. -/
theorem palindrome_not_weakOR_eleven :
    ¬ WeakORPair (palQ 11 (by decide)) (palF 11 (by decide)) := by
  intro h
  exact h counterexample11 counterexample11_nonempty
    ⟨palQ11_counterexample, palF11_counterexample⟩

/-- The `N = 10` palindrome witness beats the symmetric degree-`2`
ceiling `8`. -/
theorem palindrome_beats_symmetric_d2_ceiling :
    WeakORPair (palQ 10 (by decide)) (palF 10 (by decide)) ∧
      ¬ SwapInvariant (palQ 10 (by decide)) (univ : Finset (Fin 10)) ∧
      8 < 10 :=
  ⟨palindrome_weakOR_ten, palQ10_not_symmetric, by decide⟩

end Wave25aPalindrome
end Mod6Statements
