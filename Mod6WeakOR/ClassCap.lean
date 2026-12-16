import Mod6WeakOR.CountVector

open Finset

namespace Mod6Statements

/-! ## 2. Class-size cap

No swap class has size `≥ L(a, b)`. Proof route: take `V ⊆ C` with
`|V| = L(a, b)`; by invariance the coefficient of a monomial inside `C`
depends only on its cardinality `j`, so `eval q V = ∑_{j=1}^{a} c_j * C(L, j)`
in `ZMod 2` and `eval F V = ∑_{j=1}^{b} c'_j * C(L, j)` in `ZMod 3`;
Lucas (`Choose.choose_modEq_choose_mod_mul_choose_div_nat`, iterated, or
`Choose.lucas_theorem`) gives `C(L, j) ≡ 0 [MOD 2]` for `1 ≤ j ≤ a` since
`nextPow 2 a ∣ L`, and `C(L, j) ≡ 0 [MOD 3]` for `1 ≤ j ≤ b` since
`nextPow 3 b ∣ L`. So `V` is a nonempty common zero, contradiction. -/

theorem class_size_cap
    {ι : Type} [DecidableEq ι] {a b : ℕ}
    (q : Poly (ZMod 2) ι a) (F : Poly (ZMod 3) ι b)
    (hpair : WeakORPair q F)
    (C : Finset ι) (hq : SwapInvariant q C) (hF : SwapInvariant F C) :
    C.card < L a b := by
  by_contra hle
  push_neg at hle
  have hLpos : 0 < L a b := by
    unfold L nextPow
    exact Nat.lcm_pos (pow_pos (by norm_num) _) (pow_pos (by norm_num) _)
  obtain ⟨V, hVC, hVcard⟩ := Finset.exists_subset_card_eq hle
  have hVne : V.Nonempty := by
    rw [← Finset.card_pos, hVcard]
    exact hLpos
  apply hpair V hVne
  constructor
  · apply eval_eq_zero_of_invariant Nat.prime_two q hq hVC
    rw [hVcard]
    unfold L
    exact Nat.dvd_lcm_left _ _
  · apply eval_eq_zero_of_invariant Nat.prime_three F hF hVC
    rw [hVcard]
    unfold L
    exact Nat.dvd_lcm_right _ _


end Mod6Statements
