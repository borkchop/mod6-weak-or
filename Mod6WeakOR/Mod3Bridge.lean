import Mod6WeakOR.Basic

open Finset

namespace Mod6Statements

/-! ## Mod-3 bridge at `N = 28` for `q = e₁ + e₂`

`e₁ + e₂` over `ZMod 2` vanishes exactly on sets whose cardinality is `0` or `3`
modulo `4`.  On that zero set the symmetric weight-level test (constant
coefficient on each degree) stays non-obstructing through degree `26` once
`N ≥ 27`, because Lucas's theorem kills `C(27, j) (mod 3)` for `0 < j < 27`
and `27 ≡ 3 (mod 4)` is itself a zero weight.  That is the jump.

The jump does not raise the true obstruction degree.  A symmetric dual mass on
the zero weights is orthogonal to every monomial of degree `1..9` and has
nonzero total mass, so every polynomial of degree `≤ 9` over `ZMod 3` that
vanishes on the nonempty zero-weight sets has constant term `0`.  An explicit
degree-`10` polynomial — the degree-`8` alternating elementary polynomial on
`26` coordinates, multiplied by `(1 + 2x)(1 + 2y)` — vanishes on those sets
and has constant term `1`.  The F₃ obstruction degree is therefore exactly
`10`, and the largest certificate degree is `9`.
-/

/-- `e₁ + e₂` over `ZMod 2`: every nonempty monomial of degree `1` or `2` has
coefficient `1`. -/
def e1e2 (n : ℕ) : Poly (ZMod 2) (Fin n) 2 where
  coeff s := if s.card = 1 ∨ s.card = 2 then 1 else 0
  coeff_eq_zero := by
    intro s hs
    by_cases h : s.card = 1 ∨ s.card = 2
    · rcases hs with h0 | hgt
      · simp [h0] at h
      · rcases h with h1 | h2
        · omega
        · omega
    · simp [h]

lemma choose_one_add_choose_two_eq_tri (n : ℕ) :
    Nat.choose n 1 + Nat.choose n 2 = n * (n + 1) / 2 := by
  have hsucc : 2 ∣ n * (n + 1) := (Nat.even_mul_succ_self n).two_dvd
  have hpred : 2 ∣ n * (n - 1) := (Nat.even_mul_pred_self n).two_dvd
  rw [Nat.choose_one_right, Nat.choose_two_right]
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  rw [Nat.mul_add, Nat.mul_div_cancel' hpred, Nat.mul_div_cancel' hsucc]
  cases n with
  | zero => simp
  | succ m =>
      simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
      ring

/-- The triangular number `n(n + 1) / 2` is even exactly for `n ≡ 0` or
`3 (mod 4)`. -/
lemma tri_mod_two (q r : ℕ) (hr : r < 4) :
    ((4 * q + r) * (4 * q + r + 1) / 2) % 2 =
      if r = 0 ∨ r = 3 then 0 else 1 := by
  interval_cases r
  · have htwo : (4 * q) * (4 * q + 1) = 2 * (2 * q * (4 * q + 1)) := by ring
    simp only [add_zero]
    rw [htwo, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    simp [Nat.mul_mod]
  · have htwo : (4 * q + 1) * (4 * q + 2) = 2 * ((4 * q + 1) * (2 * q + 1)) := by ring
    rw [htwo, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    have ho1 : (4 * q + 1) % 2 = 1 := by simp [Nat.add_mod, Nat.mul_mod]
    have ho2 : (2 * q + 1) % 2 = 1 := by simp [Nat.add_mod, Nat.mul_mod]
    rw [Nat.mul_mod, ho1, ho2]; decide
  · have htwo : (4 * q + 2) * (4 * q + 3) = 2 * ((2 * q + 1) * (4 * q + 3)) := by ring
    rw [htwo, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    have ho1 : (2 * q + 1) % 2 = 1 := by simp [Nat.add_mod, Nat.mul_mod]
    have ho2 : (4 * q + 3) % 2 = 1 := by simp [Nat.add_mod, Nat.mul_mod]
    rw [Nat.mul_mod, ho1, ho2]; decide
  · have htwo : (4 * q + 3) * (4 * q + 4) = 2 * ((4 * q + 3) * (2 * (q + 1))) := by ring
    rw [htwo, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    simp [Nat.mul_mod]

lemma tri_even_iff_mod_four (n : ℕ) :
    (n * (n + 1) / 2) % 2 = 0 ↔ n % 4 = 0 ∨ n % 4 = 3 := by
  have hn : n = 4 * (n / 4) + n % 4 := (Nat.div_add_mod n 4).symm
  have hr : n % 4 < 4 := Nat.mod_lt _ (by decide)
  rw [hn]
  rw [tri_mod_two (n / 4) (n % 4) hr]
  by_cases h0 : n % 4 = 0
  · simp [h0]
  · by_cases h3 : n % 4 = 3
    · simp [h0, h3]
    · have hne : ¬ (n % 4 = 0 ∨ n % 4 = 3) := by tauto
      simp [h0, h3, hne]

lemma choose_one_add_choose_two_mod_two (n : ℕ) :
    (Nat.choose n 1 + Nat.choose n 2) % 2 = 0 ↔ n % 4 = 0 ∨ n % 4 = 3 := by
  rw [choose_one_add_choose_two_eq_tri]
  exact tri_even_iff_mod_four n

lemma eval_e1e2 (n : ℕ) (V : Finset (Fin n)) :
    eval (e1e2 n) V =
      ((Nat.choose V.card 1 + Nat.choose V.card 2 : ℕ) : ZMod 2) := by
  classical
  unfold eval e1e2
  have hsplit :
      ∑ s ∈ V.powerset, (if s.card = 1 ∨ s.card = 2 then (1 : ZMod 2) else 0) =
        ∑ s ∈ V.powerset.filter fun s => s.card = 1, (1 : ZMod 2) +
        ∑ s ∈ V.powerset.filter fun s => s.card = 2, (1 : ZMod 2) := by
    have hdisj : Disjoint
        (V.powerset.filter fun s => s.card = 1)
        (V.powerset.filter fun s => s.card = 2) := by
      rw [Finset.disjoint_filter]
      intro s _ h1 h2
      omega
    have hunion :
        V.powerset.filter (fun s => s.card = 1 ∨ s.card = 2) =
          (V.powerset.filter fun s => s.card = 1) ∪
          (V.powerset.filter fun s => s.card = 2) := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨hs, hcard⟩
        rcases hcard with h1 | h2
        · exact Or.inl ⟨hs, h1⟩
        · exact Or.inr ⟨hs, h2⟩
      · rintro (⟨hs, h1⟩ | ⟨hs, h2⟩)
        · exact ⟨hs, Or.inl h1⟩
        · exact ⟨hs, Or.inr h2⟩
    rw [Finset.sum_ite]
    simp only [Finset.sum_const_zero, add_zero]
    rw [hunion, Finset.sum_union hdisj]
  rw [hsplit, Finset.sum_const, Finset.sum_const]
  simp only [nsmul_eq_mul, mul_one]
  have h1 : (V.powerset.filter fun s => s.card = 1) = V.powersetCard 1 := by
    rw [Finset.powersetCard_eq_filter]
  have h2 : (V.powerset.filter fun s => s.card = 2) = V.powersetCard 2 := by
    rw [Finset.powersetCard_eq_filter]
  rw [h1, h2, Finset.card_powersetCard, Finset.card_powersetCard]
  simp [Nat.cast_add]

/-- `e₁ + e₂` vanishes on `V` if and only if `|V| ≡ 0` or `3 (mod 4)`. -/
theorem e1e2_eval_eq_zero_iff (n : ℕ) (V : Finset (Fin n)) :
    eval (e1e2 n) V = 0 ↔ V.card % 4 = 0 ∨ V.card % 4 = 3 := by
  rw [eval_e1e2, ZMod.natCast_eq_zero_iff_even, Nat.even_iff,
    choose_one_add_choose_two_mod_two]

/-! ### Lucas barrier: no symmetric obstruction of degree `≤ 26` -/

lemma choose_27_mod_three (k : ℕ) (hk : k ≤ 27) :
    Nat.choose 27 k % 3 = if k = 0 ∨ k = 27 then 1 else 0 := by
  interval_cases k <;> decide

/-- Base-3 digits of `27 = 3³` are `(1,0,0,0)`.  By Lucas, `C(27, j) ≢ 0 (mod 3)`
only for `j ∈ {0, 27}`, and both of those binomial coefficients are `1`. -/
lemma choose_27_mid_mod_three {j : ℕ} (hj0 : 0 < j) (hj : j < 27) :
    Nat.choose 27 j % 3 = 0 := by
  have h := choose_27_mod_three j (Nat.le_of_lt hj)
  have hne : ¬ (j = 0 ∨ j = 27) := by
    intro h
    rcases h with rfl | rfl
    · exact lt_irrefl _ hj0
    · exact lt_irrefl _ hj
  simpa [hne] using h

/-- A symmetric `ZMod 3` polynomial of degree at most `26`, evaluated on the
full `27`-set, equals its constant term.  Since that set has cardinality
`27 ≡ 3 (mod 4)`, it lies in `Z(e₁ + e₂) \ {0}`.  No symmetric obstruction of
degree `≤ 26` exists on `27` or more points. -/
theorem symSum_27_eq_constant (c : ℕ → ZMod 3) :
    (∑ j ∈ Finset.range 27, c j * ((Nat.choose 27 j : ℕ) : ZMod 3)) = c 0 := by
  classical
  rw [Finset.sum_eq_single 0]
  · simp
  · intro j hj hne
    have hj' : j < 27 := Finset.mem_range.mp hj
    have hj0 : 0 < j := Nat.pos_of_ne_zero hne
    have hz : ((Nat.choose 27 j : ℕ) : ZMod 3) = 0 := by
      rw [ZMod.natCast_eq_zero_iff]
      exact Nat.dvd_of_mod_eq_zero (choose_27_mid_mod_three hj0 hj')
    simp [hz]
  · intro h
    simp at h

theorem no_symmetric_obstruction_degree_le_26 :
    ∀ c : ℕ → ZMod 3,
      ((∑ j ∈ Finset.range 27, c j * ((Nat.choose 27 j : ℕ) : ZMod 3)) = 0) →
        c 0 ≠ 1 := by
  intro c h
  rw [symSum_27_eq_constant] at h
  simp [h]

/-! ### Dual mass: degree `≤ 9` cannot obstruct -/

/-- Cardinalities `0` or `3` modulo `4`. -/
def ZeroWt (w : ℕ) : Prop := w % 4 = 0 ∨ w % 4 = 3

instance (w : ℕ) : Decidable (ZeroWt w) := by
  unfold ZeroWt
  infer_instance

/-- Evaluation of a multilinear polynomial given by arbitrary coefficients,
constant term allowed. -/
def ev {N : ℕ} (c : Finset (Fin N) → ZMod 3) (V : Finset (Fin N)) : ZMod 3 :=
  ∑ s ∈ V.powerset, c s

lemma powerset_eq_filter_univ {N : ℕ} (V : Finset (Fin N)) :
    V.powerset =
      (Finset.univ : Finset (Fin N)).powerset.filter (fun s => s ⊆ V) := by
  ext s
  simp [Finset.subset_univ]

lemma sum_over_subsets_eq_filter {N : ℕ}
    (f : Finset (Fin N) → Finset (Fin N) → ZMod 3) :
    ∑ V ∈ (Finset.univ : Finset (Fin N)).powerset,
        ∑ s ∈ V.powerset, f V s =
      ∑ s ∈ (Finset.univ : Finset (Fin N)).powerset,
        ∑ V ∈ (Finset.univ : Finset (Fin N)).powerset.filter (fun V => s ⊆ V),
          f V s := by
  classical
  have hL :
      ∑ V ∈ (Finset.univ : Finset (Fin N)).powerset,
          ∑ s ∈ V.powerset, f V s =
        ∑ V ∈ (Finset.univ : Finset (Fin N)).powerset,
          ∑ s ∈ (Finset.univ : Finset (Fin N)).powerset,
            if s ⊆ V then f V s else 0 := by
    apply Finset.sum_congr rfl
    intro V hV
    rw [powerset_eq_filter_univ V, Finset.sum_filter]
  rw [hL, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s hs
  rw [← Finset.sum_filter]

lemma weighted_container {N : ℕ} (a : ℕ → ZMod 3) (s : Finset (Fin N)) :
    ∑ V ∈ (Finset.univ : Finset (Fin N)).powerset.filter (fun V => s ⊆ V),
        a V.card =
      ∑ w ∈ Finset.range (N + 1),
        if s.card ≤ w then
          a w * ((Nat.choose (N - s.card) (w - s.card) : ℕ) : ZMod 3)
        else 0 := by
  classical
  have hmaps : ∀ V ∈ (Finset.univ : Finset (Fin N)).powerset.filter (fun V => s ⊆ V),
      V.card ∈ Finset.range (N + 1) := by
    intro V hV
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_range] at hV ⊢
    have : V.card ≤ N := by
      simpa using Finset.card_le_univ V
    omega
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun V => V.card) hmaps]
  apply Finset.sum_congr rfl
  intro w hw
  by_cases hsw : s.card ≤ w
  · have hst : s ⊆ (Finset.univ : Finset (Fin N)) := Finset.subset_univ _
    have hcard :=
      Finset.card_filter_powersetCard_subset s (Finset.univ : Finset (Fin N)) w hst hsw
    have hfiber :
        ((Finset.univ : Finset (Fin N)).powerset.filter (fun V => s ⊆ V)).filter
            (fun V => V.card = w) =
          ((Finset.univ : Finset (Fin N)).powersetCard w).filter (fun V => s ⊆ V) := by
      ext V
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_powerset,
        Finset.subset_univ, true_and]
      tauto
    rw [hfiber]
    have hconst : ∀ V ∈ ((Finset.univ : Finset (Fin N)).powersetCard w).filter (fun V => s ⊆ V),
        a V.card = a w := by
      intro V hV
      have hVc : V.card = w := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hV).1).2
      simp [hVc]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hcard]
    simp [hsw, mul_comm]
  · have hempty :
        ((Finset.univ : Finset (Fin N)).powerset.filter (fun V => s ⊆ V)).filter
            (fun V => V.card = w) = ∅ := by
      ext V
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
        Finset.notMem_empty, iff_false, not_and]
      intro hsV hcard
      have : s.card ≤ V.card := Finset.card_le_card hsV
      omega
    rw [hempty]
    simp [hsw]

/-- If a weight-mass `a` is supported on zero weights, orthogonal to degrees
`1..K`, and has nonzero total mass, then every degree-`≤ K` polynomial over
`ZMod 3` vanishing on the nonempty zero-weight sets has constant term `0`.
Such an `a` is an F₃ dual certificate of strength `K`. -/
theorem const_zero_of_dual {N K : ℕ} (a : ℕ → ZMod 3)
    (ha0 : a 0 = 0)
    (ha_off : ∀ w, ¬ ZeroWt w → a w = 0)
      (ha_orth : ∀ j, 1 ≤ j → j ≤ K → j ≤ N →
      (∑ w ∈ Finset.range (N + 1),
        if j ≤ w then a w * ((Nat.choose (N - j) (w - j) : ℕ) : ZMod 3) else 0) = 0)
    (ha_mass :
      ∑ w ∈ Finset.range (N + 1),
        a w * ((Nat.choose N w : ℕ) : ZMod 3) ≠ 0)
    (c : Finset (Fin N) → ZMod 3)
    (hcK : ∀ s, K < s.card → c s = 0)
    (hcV : ∀ V : Finset (Fin N), V.Nonempty → ZeroWt V.card → ev c V = 0) :
    c ∅ = 0 := by
  classical
  let S : ZMod 3 :=
    ∑ V ∈ (Finset.univ : Finset (Fin N)).powerset, a V.card * ev c V
  have hS0 : S = 0 := by
    apply Finset.sum_eq_zero
    intro V _
    by_cases hempty : V = ∅
    · simp [hempty, ha0, ev]
    · by_cases hwt : ZeroWt V.card
      · have hne : V.Nonempty := Finset.ne_empty_iff_nonempty.mp hempty
        simp [hcV V hne hwt]
      · simp [ha_off _ hwt]
  have hfac :
      S = ∑ s ∈ (Finset.univ : Finset (Fin N)).powerset,
        c s *
          ∑ V ∈ (Finset.univ : Finset (Fin N)).powerset.filter (fun V => s ⊆ V),
            a V.card := by
    simp only [S, ev, mul_sum]
    rw [sum_over_subsets_eq_filter (fun V s => a V.card * c s)]
    apply Finset.sum_congr rfl
    intro s _
    apply Finset.sum_congr rfl
    intro V _
    ac_rfl
  have hinner : ∀ s : Finset (Fin N),
      (∑ V ∈ (Finset.univ : Finset (Fin N)).powerset.filter (fun V => s ⊆ V),
          a V.card) =
        ∑ w ∈ Finset.range (N + 1),
          if s.card ≤ w then
            a w * ((Nat.choose (N - s.card) (w - s.card) : ℕ) : ZMod 3)
          else 0 :=
    fun s => weighted_container a s
  rw [hfac] at hS0
  have hmass_empty :
      (∑ w ∈ Finset.range (N + 1),
        if (∅ : Finset (Fin N)).card ≤ w then
          a w * ((Nat.choose (N - (∅ : Finset (Fin N)).card) (w - 0) : ℕ) : ZMod 3)
        else 0) =
        ∑ w ∈ Finset.range (N + 1), a w * ((Nat.choose N w : ℕ) : ZMod 3) := by
    apply Finset.sum_congr rfl
    intro w hw
    simp
  have hS' :
      (∑ s ∈ (Finset.univ : Finset (Fin N)).powerset,
        c s * (∑ w ∈ Finset.range (N + 1),
          if s.card ≤ w then
            a w * ((Nat.choose (N - s.card) (w - s.card) : ℕ) : ZMod 3)
          else 0)) = 0 := by
    simpa only [hinner] using hS0
  have honly :
      (∑ s ∈ (Finset.univ : Finset (Fin N)).powerset,
        c s * (∑ w ∈ Finset.range (N + 1),
          if s.card ≤ w then
            a w * ((Nat.choose (N - s.card) (w - s.card) : ℕ) : ZMod 3)
          else 0)) =
        c ∅ *
          ∑ w ∈ Finset.range (N + 1), a w * ((Nat.choose N w : ℕ) : ZMod 3) := by
    rw [Finset.sum_eq_single (∅ : Finset (Fin N))]
    · simp [hmass_empty]
    · intro s _ hsne
      by_cases hgt : K < s.card
      · simp [hcK s hgt]
      · have hpos : 1 ≤ s.card := by
          have hcard : s.card ≠ 0 := by
            intro h
            have : s = ∅ := Finset.card_eq_zero.mp h
            exact hsne this
          omega
        have hleK : s.card ≤ K := Nat.le_of_not_gt hgt
        have hleN : s.card ≤ N := by simpa using Finset.card_le_univ s
        have horth := ha_orth s.card hpos hleK hleN
        have :
            (∑ w ∈ Finset.range (N + 1),
              if s.card ≤ w then
                a w * ((Nat.choose (N - s.card) (w - s.card) : ℕ) : ZMod 3)
              else 0) = 0 := horth
        simp [this]
    · intro h
      simp at h
  rw [honly] at hS'
  exact (mul_eq_zero.mp hS').resolve_right ha_mass

/-! The concrete dual mass at `N = 28`.  Nonzero exactly on the zero weights
`3,4,7,8,11,15,19,23,27`. -/

def dualA28 (w : ℕ) : ℕ :=
  if w = 3 then 1
  else if w = 4 then 2
  else if w = 7 then 1
  else if w = 8 then 2
  else if w = 11 then 1
  else if w = 15 then 1
  else if w = 19 then 1
  else if w = 23 then 1
  else if w = 27 then 1
  else 0

lemma dualA28_orthog (j : ℕ) (hj : 1 ≤ j ∧ j ≤ 9) :
    (∑ w ∈ Finset.range 29,
        if j ≤ w then dualA28 w * Nat.choose (28 - j) (w - j) else 0) % 3 = 0 := by
  rcases hj with ⟨h1, h9⟩
  interval_cases j <;> decide

lemma dualA28_mass :
    (∑ w ∈ Finset.range 29, dualA28 w * Nat.choose 28 w) % 3 = 1 := by
  decide

lemma dualA28_zero_of_not_zeroWt {w : ℕ} (h : ¬ ZeroWt w) : dualA28 w = 0 := by
  unfold ZeroWt at h
  unfold dualA28
  by_cases h3 : w = 3
  · exact absurd (by decide : (3 : ℕ) % 4 = 0 ∨ (3 : ℕ) % 4 = 3) (by simpa [h3] using h)
  by_cases h4 : w = 4
  · exact absurd (by decide : (4 : ℕ) % 4 = 0 ∨ (4 : ℕ) % 4 = 3) (by simpa [h4] using h)
  by_cases h7 : w = 7
  · exact absurd (by decide : (7 : ℕ) % 4 = 0 ∨ (7 : ℕ) % 4 = 3) (by simpa [h7] using h)
  by_cases h8 : w = 8
  · exact absurd (by decide : (8 : ℕ) % 4 = 0 ∨ (8 : ℕ) % 4 = 3) (by simpa [h8] using h)
  by_cases h11 : w = 11
  · exact absurd (by decide : (11 : ℕ) % 4 = 0 ∨ (11 : ℕ) % 4 = 3) (by simpa [h11] using h)
  by_cases h15 : w = 15
  · exact absurd (by decide : (15 : ℕ) % 4 = 0 ∨ (15 : ℕ) % 4 = 3) (by simpa [h15] using h)
  by_cases h19 : w = 19
  · exact absurd (by decide : (19 : ℕ) % 4 = 0 ∨ (19 : ℕ) % 4 = 3) (by simpa [h19] using h)
  by_cases h23 : w = 23
  · exact absurd (by decide : (23 : ℕ) % 4 = 0 ∨ (23 : ℕ) % 4 = 3) (by simpa [h23] using h)
  by_cases h27 : w = 27
  · exact absurd (by decide : (27 : ℕ) % 4 = 0 ∨ (27 : ℕ) % 4 = 3) (by simpa [h27] using h)
  simp [h3, h4, h7, h8, h11, h15, h19, h23, h27]

lemma dualA28_at_zero : dualA28 0 = 0 := by decide

/-- Every `ZMod 3` polynomial of degree `≤ 9` on `28` variables that vanishes
on nonempty sets of cardinality `≡ 0` or `3 (mod 4)` has constant term `0`. -/
theorem no_obstruction_degree_le_9
    (c : Finset (Fin 28) → ZMod 3)
    (hcK : ∀ s, 9 < s.card → c s = 0)
    (hcV : ∀ V : Finset (Fin 28), V.Nonempty → ZeroWt V.card → ev c V = 0) :
    c ∅ = 0 := by
  classical
  let a : ℕ → ZMod 3 := fun w => (dualA28 w : ZMod 3)
  have ha_orth : ∀ j, 1 ≤ j → j ≤ 9 → j ≤ 28 →
      (∑ w ∈ Finset.range (28 + 1),
        if j ≤ w then a w * ((Nat.choose (28 - j) (w - j) : ℕ) : ZMod 3) else 0) = 0 := by
    intro j h1 h9 hN
    have hmod := dualA28_orthog j ⟨h1, h9⟩
    have hsum :
        ((∑ w ∈ Finset.range 29,
            if j ≤ w then dualA28 w * Nat.choose (28 - j) (w - j) else 0 : ℕ) :
          ZMod 3) = 0 := by
      rw [ZMod.natCast_eq_zero_iff]
      exact Nat.dvd_of_mod_eq_zero hmod
    rw [Nat.cast_sum] at hsum
    simpa [a, Nat.cast_ite, Nat.cast_mul] using hsum
  have ha_mass :
      ∑ w ∈ Finset.range (28 + 1), a w * ((Nat.choose 28 w : ℕ) : ZMod 3) ≠ 0 := by
    have hsum :
        ((∑ w ∈ Finset.range 29, dualA28 w * Nat.choose 28 w : ℕ) : ZMod 3) = 1 := by
      rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff']
      simpa using dualA28_mass
    rw [Nat.cast_sum] at hsum
    have : ∑ w ∈ Finset.range 29, a w * ((Nat.choose 28 w : ℕ) : ZMod 3) = 1 := by
      simpa [a, Nat.cast_mul] using hsum
    simp [this]
  apply const_zero_of_dual a
  · simpa [a] using congrArg (fun n : ℕ => (n : ZMod 3)) dualA28_at_zero
  · intro w hw
    simpa [a] using congrArg (fun n : ℕ => (n : ZMod 3)) (dualA28_zero_of_not_zeroWt hw)
  · exact ha_orth
  · exact ha_mass
  · exact hcK
  · exact hcV


/-! ### Explicit degree-10 obstruction -/

/-- Coefficient of `(1 + 2x₀)(1 + 2x₁)` times `∑_{j ≤ 8} 2^j e_j` on the
other 26 coordinates. -/
def obs10 (U : Finset (Fin 28)) : ZMod 3 :=
  let rest := U.filter (fun i => 2 ≤ i.val)
  (if (0 : Fin 28) ∈ U then 2 else 1) *
    (if (1 : Fin 28) ∈ U then 2 else 1) *
    (if rest.card ≤ 8 then (2 : ZMod 3) ^ rest.card else 0)

lemma obs10_degree (U : Finset (Fin 28)) (hU : 10 < U.card) : obs10 U = 0 := by
  classical
  set restU : Finset (Fin 28) := U.filter (fun i => 2 ≤ i.val)
  have hA : (U.filter (fun i : Fin 28 => i = 0)).card ≤ 1 := by
    have : U.filter (fun i : Fin 28 => i = 0) ⊆ ({0} : Finset (Fin 28)) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_singleton] at hi ⊢
      exact hi.2
    simpa using Finset.card_le_card this
  have hB : (U.filter (fun i : Fin 28 => i = 1)).card ≤ 1 := by
    have : U.filter (fun i : Fin 28 => i = 1) ⊆ ({1} : Finset (Fin 28)) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_singleton] at hi ⊢
      exact hi.2
    simpa using Finset.card_le_card this
  have hUeq : U =
      (U.filter (fun i : Fin 28 => i = 0)) ∪
      (U.filter (fun i : Fin 28 => i = 1)) ∪ restU := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hi
      by_cases h0 : i = 0
      · exact Or.inl (Or.inl ⟨hi, h0⟩)
      · by_cases h1 : i = 1
        · exact Or.inl (Or.inr ⟨hi, h1⟩)
        · have h2 : 2 ≤ i.val := by
            have hval0 : i.val ≠ 0 := by
              simpa using Fin.val_injective.ne h0
            have hval1 : i.val ≠ 1 := by
              simpa using Fin.val_injective.ne h1
            omega
          exact Or.inr (Finset.mem_filter.mpr ⟨hi, h2⟩)
    · intro h
      rcases h with h | h
      · rcases h with h | h
        · exact h.1
        · exact h.1
      · exact (Finset.mem_filter.mp h).1
  have hd1 : Disjoint (U.filter (fun i : Fin 28 => i = 0))
      (U.filter (fun i : Fin 28 => i = 1)) := by
    rw [Finset.disjoint_left]
    intro i hi hj
    simp only [Finset.mem_filter] at hi hj
    omega
  have hd2 : Disjoint
      ((U.filter (fun i : Fin 28 => i = 0)) ∪ (U.filter (fun i : Fin 28 => i = 1)))
      restU := by
    rw [Finset.disjoint_left]
    intro i hi hr
    simp only [Finset.mem_union, Finset.mem_filter] at hi hr
    rcases hi with hi | hi
    · have hi0 : i = 0 := hi.2
      have hle : 2 ≤ i.val := (Finset.mem_filter.mp hr).2
      simp [hi0] at hle
    · have hi1 : i = 1 := hi.2
      have hle : 2 ≤ i.val := (Finset.mem_filter.mp hr).2
      simp [hi1] at hle
  have hcard : U.card =
      (U.filter (fun i : Fin 28 => i = 0)).card +
      (U.filter (fun i : Fin 28 => i = 1)).card + restU.card := by
    have h1 := Finset.card_union_of_disjoint hd1
    have h2 := Finset.card_union_of_disjoint hd2
    rw [← hUeq] at h2
    rw [h1] at h2
    exact h2.symm.symm
  have hnot : ¬ restU.card ≤ 8 := by omega
  change (if (0 : Fin 28) ∈ U then (2 : ZMod 3) else 1) *
      (if (1 : Fin 28) ∈ U then 2 else 1) *
      (if restU.card ≤ 8 then (2 : ZMod 3) ^ restU.card else 0) = 0
  rw [ite_eq_right hnot]
  exact mul_zero _

lemma obs10_constant : obs10 (∅ : Finset (Fin 28)) = 1 := by
  decide

lemma obs10_on_initial :
    obs10 (Finset.univ.filter (fun i : Fin 28 => i.val ≤ 9)) = 1 := by
  decide

lemma sym8_nat_sum (w : ℕ)
    (hw : w ∈ ({3, 4, 7, 8, 11, 12, 15, 16, 19, 20, 23, 24} : Finset ℕ)) :
    (∑ j ∈ Finset.range 9, 2 ^ j * Nat.choose w j) % 3 = 0 := by
  fin_cases hw <;> decide

lemma zeroWt_mem_block_list {w : ℕ} (hw : w ≤ 26) (hne : w ≠ 0) (hz : ZeroWt w) :
    w ∈ ({3, 4, 7, 8, 11, 12, 15, 16, 19, 20, 23, 24} : Finset ℕ) := by
  revert hz hne
  interval_cases w <;> decide

lemma binomial_trunc_sum (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1),
        (if j ≤ 8 then
          ((Nat.choose n j : ℕ) : ZMod 3) * (2 : ZMod 3) ^ j else 0) =
      ∑ j ∈ Finset.range 9,
        ((Nat.choose n j : ℕ) : ZMod 3) * (2 : ZMod 3) ^ j := by
  classical
  by_cases hn : n ≤ 8
  · have hsub : Finset.range (n + 1) ⊆ Finset.range 9 := by
      intro j hj
      simp only [Finset.mem_range] at hj ⊢
      omega
    have hright :
        ∑ j ∈ Finset.range 9,
            ((Nat.choose n j : ℕ) : ZMod 3) * (2 : ZMod 3) ^ j =
          ∑ j ∈ Finset.range (n + 1),
            ((Nat.choose n j : ℕ) : ZMod 3) * (2 : ZMod 3) ^ j := by
      refine (Finset.sum_subset hsub ?_).symm
      intro j hj hjout
      have : n < j := by
        simp only [Finset.mem_range] at hj hjout
        omega
      simp [Nat.choose_eq_zero_of_lt this]
    rw [hright]
    apply Finset.sum_congr rfl
    intro j hj
    have hj8 : j ≤ 8 := by
      simp only [Finset.mem_range] at hj
      omega
    simp [hj8]
  · have hsub : Finset.range 9 ⊆ Finset.range (n + 1) := by
      intro j hj
      simp only [Finset.mem_range] at hj ⊢
      omega
    have hleft :
        ∑ j ∈ Finset.range (n + 1),
            (if j ≤ 8 then
              ((Nat.choose n j : ℕ) : ZMod 3) * (2 : ZMod 3) ^ j else 0) =
          ∑ j ∈ Finset.range 9,
            (if j ≤ 8 then
              ((Nat.choose n j : ℕ) : ZMod 3) * (2 : ZMod 3) ^ j else 0) := by
      refine (Finset.sum_subset hsub ?_).symm
      intro j hj hjout
      have hj8 : ¬ j ≤ 8 := by
        simp only [Finset.mem_range] at hj hjout
        omega
      simp [hj8]
    rw [hleft]
    apply Finset.sum_congr rfl
    intro j hj
    have hj8 : j ≤ 8 := by
      simp only [Finset.mem_range] at hj
      omega
    simp [hj8]

lemma obs10_pair (a : Fin 28) (ha : a = 0 ∨ a = 1)
    (W : Finset (Fin 28)) (hW : a ∉ W) :
    obs10 W + obs10 (insert a W) = 0 := by
  classical
  have hrest : (insert a W).filter (fun i => 2 ≤ i.val) =
      W.filter (fun i => 2 ≤ i.val) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hmem, h2⟩
      rcases hmem with rfl | hi
      · rcases ha with rfl | rfl <;> simp at h2
      · exact ⟨hi, h2⟩
    · rintro ⟨hi, h2⟩
      exact ⟨Or.inr hi, h2⟩
  unfold obs10
  rcases ha with rfl | rfl
  · have h1eq : ((1 : Fin 28) ∈ insert 0 W) ↔ (1 : Fin 28) ∈ W := by simp
    simp only [hW, Finset.mem_insert_self, hrest, h1eq, ite_false, ite_true]
    ring_nf
    simp [show (3 : ZMod 3) = 0 by decide]
  · have h0eq : ((0 : Fin 28) ∈ insert 1 W) ↔ (0 : Fin 28) ∈ W := by simp
    simp only [hW, Finset.mem_insert_self, hrest, h0eq, ite_false, ite_true]
    ring_nf
    simp [show (3 : ZMod 3) = 0 by decide]

lemma obs10_eval_hits (a : Fin 28) (ha : a = 0 ∨ a = 1)
    (V : Finset (Fin 28)) (hV : a ∈ V) : ev obs10 V = 0 := by
  classical
  have hne : a ∉ V.erase a := Finset.notMem_erase a V
  unfold ev
  rw [← Finset.insert_erase hV]
  rw [Finset.powerset_insert (V.erase a) a]
  have hdisj : Disjoint (V.erase a).powerset
      ((V.erase a).powerset.image (insert a)) := by
    rw [Finset.disjoint_left]
    intro W hW hWi
    obtain ⟨W', _, rfl⟩ := Finset.mem_image.mp hWi
    exact Finset.notMem_of_mem_powerset_of_notMem hW hne (Finset.mem_insert_self a W')
  rw [Finset.sum_union hdisj]
  have hinj : Set.InjOn (insert a) ((V.erase a).powerset : Set (Finset (Fin 28))) := by
    intro x hx y hy hxy
    have hx0 : a ∉ x := Finset.notMem_of_mem_powerset_of_notMem hx hne
    have hy0 : a ∉ y := Finset.notMem_of_mem_powerset_of_notMem hy hne
    ext i
    by_cases hi : i = a
    · simp [hi, hx0, hy0]
    · have hxi : i ∈ insert a x ↔ i ∈ x := by simp [hi]
      have hyi : i ∈ insert a y ↔ i ∈ y := by simp [hi]
      rw [← hxi, ← hyi, hxy]
  rw [Finset.sum_image hinj, ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro W hW
  exact obs10_pair a ha W (Finset.notMem_of_mem_powerset_of_notMem hW hne)

lemma obs10_eval_avoiding (V : Finset (Fin 28))
    (h0 : (0 : Fin 28) ∉ V) (h1 : (1 : Fin 28) ∉ V) :
    ev obs10 V =
      ∑ j ∈ Finset.range 9,
        (2 : ZMod 3) ^ j * ((Nat.choose V.card j : ℕ) : ZMod 3) := by
  classical
  have hcoeff : ∀ U ∈ V.powerset, obs10 U =
      if U.card ≤ 8 then (2 : ZMod 3) ^ U.card else 0 := by
    intro U hU
    have hUsub : U ⊆ V := Finset.mem_powerset.mp hU
    have h0U : (0 : Fin 28) ∉ U := fun h => h0 (hUsub h)
    have h1U : (1 : Fin 28) ∉ U := fun h => h1 (hUsub h)
    have hrest : U.filter (fun i => 2 ≤ i.val) = U := by
      ext i
      constructor
      · intro hi
        exact (Finset.mem_filter.mp hi).1
      · intro hi
        have hval0 : i ≠ 0 := fun h => h0U (by simpa [h] using hi)
        have hval1 : i ≠ 1 := fun h => h1U (by simpa [h] using hi)
        have : 2 ≤ i.val := by
          have h0v : i.val ≠ 0 := by simpa [Fin.val_zero] using Fin.val_injective.ne hval0
          have h1v : i.val ≠ 1 := by simpa [Fin.val_one] using Fin.val_injective.ne hval1
          omega
        simp [hi, this]
    unfold obs10
    simp [h0U, h1U, hrest]
  unfold ev
  rw [Finset.sum_congr rfl hcoeff]
  have hmaps : ∀ U ∈ V.powerset, U.card ∈ Finset.range (V.card + 1) := by
    intro U hU
    have : U.card ≤ V.card := Finset.card_le_card (Finset.mem_powerset.mp hU)
    simp only [Finset.mem_range]
    omega
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun U => U.card) hmaps]
  have hfin :
      ∑ j ∈ Finset.range (V.card + 1),
          ∑ U ∈ V.powerset.filter (fun U => U.card = j),
            (if U.card ≤ 8 then (2 : ZMod 3) ^ U.card else 0) =
        ∑ j ∈ Finset.range (V.card + 1),
          (if j ≤ 8 then
            ((Nat.choose V.card j : ℕ) : ZMod 3) * (2 : ZMod 3) ^ j else 0) := by
    apply Finset.sum_congr rfl
    intro j _
    have hfilt : V.powerset.filter (fun U => U.card = j) = V.powersetCard j := by
      rw [Finset.powersetCard_eq_filter]
    rw [hfilt]
    by_cases hj8 : j ≤ 8
    · have :
          ∑ U ∈ V.powersetCard j,
              (if U.card ≤ 8 then (2 : ZMod 3) ^ U.card else 0) =
            ∑ U ∈ V.powersetCard j, (2 : ZMod 3) ^ j := by
        apply Finset.sum_congr rfl
        intro U hU
        have hcard : U.card = j := (Finset.mem_powersetCard.mp hU).2
        simp [hcard, hj8]
      rw [this, Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard]
      simp [hj8, mul_comm]
    · rw [Finset.sum_eq_zero (fun U hU => by
        have hcard : U.card = j := (Finset.mem_powersetCard.mp hU).2
        simp [hcard, hj8])]
      simp [hj8]
  rw [hfin, binomial_trunc_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma obs10_vanishes (V : Finset (Fin 28))
    (hne : V.Nonempty) (hz : ZeroWt V.card) : ev obs10 V = 0 := by
  classical
  by_cases h0 : (0 : Fin 28) ∈ V
  · exact obs10_eval_hits 0 (Or.inl rfl) V h0
  · by_cases h1 : (1 : Fin 28) ∈ V
    · exact obs10_eval_hits 1 (Or.inr rfl) V h1
    · rw [obs10_eval_avoiding V h0 h1]
      have hsub : V ⊆ Finset.univ.filter (fun i : Fin 28 => 2 ≤ i.val) := by
        intro i hi
        have hi0 : i ≠ 0 := fun h => h0 (by simpa [h] using hi)
        have hi1 : i ≠ 1 := fun h => h1 (by simpa [h] using hi)
        have : 2 ≤ i.val := by
          have h0v : i.val ≠ 0 := by simpa [Fin.val_zero] using Fin.val_injective.ne hi0
          have h1v : i.val ≠ 1 := by simpa [Fin.val_one] using Fin.val_injective.ne hi1
          omega
        simp [hi, this]
      have hblock :
          (Finset.univ.filter (fun i : Fin 28 => 2 ≤ i.val)).card = 26 := by
        decide
      have hle : V.card ≤ 26 :=
        le_trans (Finset.card_le_card hsub) (by simp [hblock])
      have hne0 : V.card ≠ 0 := by
        intro h
        exact (Finset.ne_empty_iff_nonempty.mpr hne)
          (Finset.card_eq_zero.mp h)
      have hmem := zeroWt_mem_block_list hle hne0 hz
      have hnat := sym8_nat_sum V.card hmem
      have hcast :
          ((∑ j ∈ Finset.range 9, 2 ^ j * Nat.choose V.card j : ℕ) : ZMod 3) = 0 := by
        rw [ZMod.natCast_eq_zero_iff]
        exact Nat.dvd_of_mod_eq_zero hnat
      rw [Nat.cast_sum] at hcast
      simpa [Nat.cast_mul, Nat.cast_pow] using hcast

/-- A degree-`≤ K` polynomial over `ZMod 3` with constant term `1` that
vanishes on every nonempty set of cardinality `≡ 0` or `3 (mod 4)`. -/
def HasF3Obstruction (N K : ℕ) : Prop :=
  ∃ c : Finset (Fin N) → ZMod 3,
    c ∅ = 1 ∧
    (∀ s, K < s.card → c s = 0) ∧
    (∀ V : Finset (Fin N), V.Nonempty → ZeroWt V.card → ev c V = 0)

theorem hasF3Obstruction_28_10 : HasF3Obstruction 28 10 :=
  ⟨obs10, obs10_constant, obs10_degree, obs10_vanishes⟩

/-- The F₃ obstruction degree of `Z(e₁ + e₂)` on `28` points is exactly `10`:
a degree-10 witness exists, and every vanishing polynomial of degree `≤ 9`
has constant term `0`. Equivalently, an F₃ dual certificate exists through
degree `9` and fails at degree `10`. The symmetric primal test, which stays
clear until degree `27` by `symSum_27_eq_constant`, is not tight. -/
theorem f3Obstruction_degree_28 :
    HasF3Obstruction 28 10 ∧ ∀ K, HasF3Obstruction 28 K → 10 ≤ K := by
  refine ⟨hasF3Obstruction_28_10, ?_⟩
  intro K hK
  by_contra hlt
  have hK9 : K ≤ 9 := by omega
  rcases hK with ⟨c, hc1, hcdeg, hcvan⟩
  have hc9 : ∀ s, 9 < s.card → c s = 0 := by
    intro s hs
    exact hcdeg s (by omega)
  have hz := no_obstruction_degree_le_9 c hc9 hcvan
  rw [hz] at hc1
  simp at hc1

end Mod6Statements
