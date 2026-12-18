import Mod6WeakOR.OriginSeparator

open Finset

namespace Mod6Statements

/-! ## The flat-product degree is sharp

Extending a nonvanishing flat one dimension uses
`R(x) = ∏_{v ∈ V} P(x + v)`. Declared degree at most `|V| · deg P = 2ʳ d`.
Three facts pin that factor down.

* At `M = 3`, degree `1`, `P = 1 + e₁` has no nonvanishing `2`-flat.
  The step `2¹ · 1 + 2 ≤ M` cannot start at `M = 3`.
* At `M = 5`, the degree-`2` polynomial `1 + 2 e₁ + e₂` is the `{0,1}`-valued
  indicator of weights `{0, 3}`. It is an origin separator of the parity
  polynomial, and it has no nonvanishing `2`-flat. The step
  `2¹ · 2 + 2 ≤ M` cannot start at `M = 5`. Being `{0,1}`-valued, symmetric,
  and an origin separator of a linear polynomial does not remove the example.
* At `M = 6`, `P = 1 + e₁` and the `2`-flat
  `V = {0, e₀, e₁+e₂+e₃, e₀+e₁+e₂+e₃}` have good cosets exactly `V`.
  Every certificate of degree `≤ 3` fails, while the product of the four
  translates is a certificate whose degree-`4` coefficient on
  `{1,2,4,5}` is nonzero. Weighted sums of translates and sums of squares
  sit in degree `≤ 2`, so they are not certificates. The nonzero count of
  this product is `|V| = 2^{6-4}`, so `exists_coset`'s strict inequality
  is false for it.

The hypothesis that bypasses the product is binary degree `≤ 2`: polar
bilinearity in `Embedding.quadratic_origin` gives separator degree `≥ M / 3`,
which dominates the flat-hitting degree `(M - 3) / 4`. Neither witness is a
quadratic zero set.
-/

lemma filter_powersetCard {α : Type*} [DecidableEq α] (s : Finset α) (n : ℕ) :
    s.powerset.filter (fun t => t.card = n) = s.powersetCard n := by
  ext t
  simp [Finset.mem_powersetCard, Finset.mem_filter, Finset.mem_powerset]

lemma card_filter_powerset {α : Type*} [DecidableEq α] (s : Finset α) (n : ℕ) :
    (s.powerset.filter (fun t => t.card = n)).card = s.card.choose n := by
  rw [filter_powersetCard, Finset.card_powersetCard]

lemma contrib_two (a b : ZMod 2) :
    (if a ≠ 0 then 1 else 0) + (if b ≠ 0 then 1 else 0) +
        (if a + b ≠ 0 then 1 else 0) =
      2 * (if a ≠ 0 ∨ b ≠ 0 then 1 else 0) := by
  decide +revert

lemma weight_triple_even {M : ℕ} (x y : Fin M → ZMod 2) :
    Even (hamWt x + hamWt y + hamWt (x + y)) := by
  classical
  have hsum :
      hamWt x + hamWt y + hamWt (x + y) =
        ∑ i : Fin M, 2 * (if x i ≠ 0 ∨ y i ≠ 0 then 1 else 0) := by
    simp only [hamWt_eq_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simpa [Pi.add_apply] using contrib_two (x i) (y i)
  rw [hsum, ← Finset.mul_sum]
  exact even_two_mul _

lemma not_even_three_odds {a b c : ℕ} (ha : Odd a) (hb : Odd b) (hc : Odd c) :
    ¬ Even (a + b + c) :=
  (Nat.not_even_iff_odd).mpr ((Even.add_odd (Odd.add_odd ha hb) hc))

lemma hamWt_ne_zero_of_ne {M : ℕ} {x : Fin M → ZMod 2} (hx : x ≠ 0) : hamWt x ≠ 0 := by
  intro h0
  apply hx
  ext i
  have hi : i ∉ bSupp x := by
    rw [show bSupp x = ∅ by
      apply Finset.card_eq_zero.mp
      simpa [hamWt, bSupp] using h0]
    simp
  simpa [mem_bSupp] using hi

lemma odd_of_weight_three {M : ℕ} {x : Fin M → ZMod 2} (h : hamWt x = 3) : Odd (hamWt x) := by
  rw [h]
  decide

/-- No three odd-weight vectors form a `2`-flat. -/
theorem odd_weight_no_two_flat {M : ℕ} {x y : Fin M → ZMod 2}
    (hx : Odd (hamWt x)) (hy : Odd (hamWt y)) (hxy : Odd (hamWt (x + y))) :
    False :=
  not_even_three_odds hx hy hxy (weight_triple_even x y)

/-! ### Degree 2 on five bits -/

def sharpQuad : BoolPoly 5 2 where
  coeff s :=
    if s.card = 0 then 1
    else if s.card = 1 then 2
    else if s.card = 2 then 1
    else 0
  deg_le := by
    intro s hs
    have hgt : 2 < s.card := hs
    have hne0 : s.card ≠ 0 := by omega
    have hne1 : s.card ≠ 1 := by omega
    have hne2 : s.card ≠ 2 := by omega
    simp [hne0, hne1, hne2]

lemma sharpQuad_eval (x : Fin 5 → ZMod 2) :
    bpEval sharpQuad x =
      1 + 2 * (hamWt x) + (hamWt x).choose 2 := by
  classical
  unfold bpEval
  have hcoeff : ∀ s, sharpQuad.coeff s =
      if s.card = 0 then 1 else if s.card = 1 then 2 else if s.card = 2 then 1 else 0 :=
    fun _ => rfl
  rw [Finset.sum_congr rfl (fun s _ => hcoeff s)]
  rw [Finset.sum_ite]
  have hrest :
      ∑ s ∈ (bSupp x).powerset.filter (fun s => ¬ s.card = 0),
          (if s.card = 1 then (2 : ZMod 3) else if s.card = 2 then 1 else 0) =
        ∑ s ∈ (bSupp x).powerset.filter (fun s => s.card = 1), (2 : ZMod 3) +
          ∑ s ∈ (bSupp x).powerset.filter (fun s => s.card = 2), (1 : ZMod 3) := by
    have hsplit := Finset.sum_ite
      (s := (bSupp x).powerset.filter (fun s => ¬ s.card = 0))
      (p := fun s => s.card = 1)
      (f := fun _ => (2 : ZMod 3))
      (g := fun s => if s.card = 2 then (1 : ZMod 3) else 0)
    rw [hsplit]
    have hfilter1 : ((bSupp x).powerset.filter (fun s => ¬ s.card = 0)).filter
        (fun s => s.card = 1) = (bSupp x).powerset.filter (fun s => s.card = 1) := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_powerset]
      constructor
      · intro h
        exact ⟨h.1.1, h.2⟩
      · intro h
        exact ⟨⟨h.1, by omega⟩, h.2⟩
    have htail :
        ∑ s ∈ ((bSupp x).powerset.filter (fun s => ¬ s.card = 0)).filter (fun s => ¬ s.card = 1),
            (if s.card = 2 then (1 : ZMod 3) else 0) =
          ∑ s ∈ (bSupp x).powerset.filter (fun s => s.card = 2), (1 : ZMod 3) := by
      have hsplit2 := Finset.sum_ite
        (s := ((bSupp x).powerset.filter (fun s => ¬ s.card = 0)).filter (fun s => ¬ s.card = 1))
        (p := fun s => s.card = 2)
        (f := fun _ => (1 : ZMod 3))
        (g := fun _ => (0 : ZMod 3))
      rw [hsplit2, Finset.sum_const_zero, add_zero]
      congr 1
      ext s
      simp only [Finset.mem_filter, Finset.mem_powerset]
      constructor
      · intro h
        exact ⟨h.1.1.1, h.2⟩
      · intro h
        exact ⟨⟨⟨h.1, by omega⟩, by omega⟩, h.2⟩
    rw [hfilter1, htail]
  rw [hrest]
  have hempty : ∑ s ∈ (bSupp x).powerset.filter (fun s => s.card = 0), (1 : ZMod 3) = 1 := by
    rw [Finset.sum_const, nsmul_one, card_filter_powerset, Nat.choose_zero_right]
    simp
  have hsing : ∑ s ∈ (bSupp x).powerset.filter (fun s => s.card = 1), (2 : ZMod 3) =
      2 * hamWt x := by
    rw [Finset.sum_const, nsmul_eq_mul, card_filter_powerset, Nat.choose_one_right]
    simp [hamWt, bSupp, mul_comm]
  have hpair : ∑ s ∈ (bSupp x).powerset.filter (fun s => s.card = 2), (1 : ZMod 3) =
      (hamWt x).choose 2 := by
    rw [Finset.sum_const, nsmul_one, card_filter_powerset]
    simp [hamWt, bSupp]
  rw [hempty, hsing, hpair]
  ring

lemma sharpQuad_by_weight (n : ℕ) (hn : n ≤ 5) :
    (1 : ZMod 3) + 2 * n + n.choose 2 = if n = 0 ∨ n = 3 then 1 else 0 := by
  interval_cases n <;> decide

lemma hamWt_le_five (x : Fin 5 → ZMod 2) : hamWt x ≤ 5 := by
  have hle := Finset.card_filter_le Finset.univ (fun i : Fin 5 => x i ≠ 0)
  simpa [hamWt, Finset.card_univ, Fintype.card_fin] using hle

theorem sharpQuad_value (x : Fin 5 → ZMod 2) :
    bpEval sharpQuad x = if hamWt x = 0 ∨ hamWt x = 3 then 1 else 0 := by
  rw [sharpQuad_eval, sharpQuad_by_weight _ (hamWt_le_five x)]

theorem sharpQuad_zero_one (x : Fin 5 → ZMod 2) :
    bpEval sharpQuad x = 0 ∨ bpEval sharpQuad x = 1 := by
  rw [sharpQuad_value]
  by_cases h : hamWt x = 0 ∨ hamWt x = 3 <;> simp [h]

theorem sharpQuad_no_two_flat (x y : Fin 5 → ZMod 2) (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y) :
    bpEval sharpQuad x = 0 ∨ bpEval sharpQuad y = 0 ∨ bpEval sharpQuad (x + y) = 0 := by
  by_contra h
  push Not at h
  rw [sharpQuad_value, sharpQuad_value, sharpQuad_value] at h
  have hiff (n : ℕ) :
      ((if n = 0 ∨ n = 3 then (1 : ZMod 3) else 0) ≠ 0) ↔ n = 0 ∨ n = 3 := by
    by_cases hn : n = 0 ∨ n = 3 <;> simp [hn]
  have hx3 : hamWt x = 3 := by
    rcases (hiff (hamWt x)).1 h.1 with h0 | h3
    · exact absurd h0 (hamWt_ne_zero_of_ne hx)
    · exact h3
  have hy3 : hamWt y = 3 := by
    rcases (hiff (hamWt y)).1 h.2.1 with h0 | h3
    · exact absurd h0 (hamWt_ne_zero_of_ne hy)
    · exact h3
  have hxy0 : x + y ≠ 0 := by
    intro h0
    apply hxy
    ext i
    have hi : x i + y i = 0 := by simpa [Pi.add_apply, Pi.zero_apply] using congrFun h0 i
    revert hi
    generalize x i = a
    generalize y i = b
    decide +revert
  have hxy3 : hamWt (x + y) = 3 := by
    rcases (hiff (hamWt (x + y))).1 h.2.2 with h0 | h3
    · exact absurd h0 (hamWt_ne_zero_of_ne hxy0)
    · exact h3
  exact odd_weight_no_two_flat (odd_of_weight_three hx3) (odd_of_weight_three hy3)
    (odd_of_weight_three hxy3)

/-- Parity, as a degree-`1` binary polynomial. -/
def parity5 : Poly (ZMod 2) (Fin 5) 1 where
  coeff s := if s.card = 1 then 1 else 0
  coeff_eq_zero := by
    intro s hs
    rcases hs with h0 | hgt
    · simp [h0]
    · have : s.card ≠ 1 := by omega
      simp [this]

lemma parity5_eval (x : Fin 5 → ZMod 2) :
    eval parity5 (bSupp x) = (hamWt x : ZMod 2) := by
  classical
  unfold eval
  have hconst : ∀ s ∈ (bSupp x).powerset, parity5.coeff s =
      if s.card = 1 then 1 else 0 := fun _ _ => rfl
  rw [Finset.sum_congr rfl hconst]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_one,
    card_filter_powerset, Nat.choose_one_right]
  simp [hamWt, bSupp]

theorem sharpQuad_originSep : OriginSep sharpQuad parity5 := by
  refine ⟨?_, ?_⟩
  · have h := sharpQuad_value (0 : Fin 5 → ZMod 2)
    simpa [hamWt] using h
  · intro x hx hq
    have heven : Even (hamWt x) := by
      rw [← ZMod.natCast_eq_zero_iff_even, ← parity5_eval]
      exact hq
    have hpos : 0 < hamWt x := by
      have hne := hamWt_ne_zero_of_ne hx
      omega
    have hle := hamWt_le_five x
    have hnot : ¬ (hamWt x = 0 ∨ hamWt x = 3) := by
      intro h
      rcases h with h0 | h3
      · omega
      · rw [h3] at heven
        have : ¬ Even (3 : ℕ) := by decide
        exact this heven
    simp [sharpQuad_value, hnot]

/-! ### Degree 1 on three bits -/

def sharpLin : BoolPoly 3 1 where
  coeff s := if s.card ≤ 1 then 1 else 0
  deg_le := by
    intro s hs
    simp [show ¬ s.card ≤ 1 by omega]

lemma eval_ones {M : ℕ} (P : BoolPoly M 1)
    (hP : ∀ s, P.coeff s = if s.card ≤ 1 then (1 : ZMod 3) else 0)
    (x : Fin M → ZMod 2) : bpEval P x = 1 + hamWt x := by
  classical
  unfold bpEval
  rw [Finset.sum_congr rfl (fun s _ => hP s), Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, nsmul_one]
  have hsplit : (bSupp x).powerset.filter (fun s => s.card ≤ 1) =
      (bSupp x).powerset.filter (fun s => s.card = 0) ∪
        (bSupp x).powerset.filter (fun s => s.card = 1) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_powerset]
    constructor
    · intro hs
      rcases (show s.card = 0 ∨ s.card = 1 by omega) with h0 | h1
      · exact Or.inl ⟨hs.1, h0⟩
      · exact Or.inr ⟨hs.1, h1⟩
    · intro hs
      rcases hs with ⟨hsub, h0⟩ | ⟨hsub, h1⟩
      · exact ⟨hsub, by omega⟩
      · exact ⟨hsub, by omega⟩
  have hdisj : Disjoint ((bSupp x).powerset.filter (fun s => s.card = 0))
      ((bSupp x).powerset.filter (fun s => s.card = 1)) := by
    rw [Finset.disjoint_filter]
    intro _ _ h0 h1
    omega
  rw [hsplit, Finset.card_union_of_disjoint hdisj, card_filter_powerset, card_filter_powerset,
    Nat.choose_zero_right, Nat.choose_one_right]
  simp [hamWt, bSupp]

lemma sharpLin_eval (x : Fin 3 → ZMod 2) : bpEval sharpLin x = 1 + hamWt x :=
  eval_ones sharpLin (fun _ => rfl) x

lemma hamWt_le_three (x : Fin 3 → ZMod 2) : hamWt x ≤ 3 := by
  have hle := Finset.card_filter_le Finset.univ (fun i : Fin 3 => x i ≠ 0)
  simpa [hamWt, Finset.card_univ, Fintype.card_fin] using hle

lemma sharpLin_by_weight (n : ℕ) (hn : n ≤ 3) : ((1 : ZMod 3) + n = 0) ↔ n = 2 := by
  interval_cases n <;> decide

theorem sharpLin_value (x : Fin 3 → ZMod 2) : bpEval sharpLin x = 0 ↔ hamWt x = 2 := by
  rw [sharpLin_eval]
  exact sharpLin_by_weight _ (hamWt_le_three x)

theorem sharpLin_no_two_flat (x y : Fin 3 → ZMod 2) (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y) :
    bpEval sharpLin x = 0 ∨ bpEval sharpLin y = 0 ∨ bpEval sharpLin (x + y) = 0 := by
  by_contra h
  push Not at h
  have hodd (z : Fin 3 → ZMod 2) (hz : z ≠ 0) (h2 : hamWt z ≠ 2) : Odd (hamWt z) := by
    have hle := hamWt_le_three z
    have hpos : 0 < hamWt z := by
      have := hamWt_ne_zero_of_ne hz
      omega
    interval_cases hamWt z
    · decide
    · exact absurd rfl h2
    · decide
  have hxy0 : x + y ≠ 0 := by
    intro h0
    apply hxy
    ext i
    have hi : x i + y i = 0 := by simpa [Pi.add_apply, Pi.zero_apply] using congrFun h0 i
    revert hi
    generalize x i = a
    generalize y i = b
    decide +revert
  exact odd_weight_no_two_flat (hodd x hx ((sharpLin_value x).not.mp h.1))
    (hodd y hy ((sharpLin_value y).not.mp h.2.1))
    (hodd (x + y) hxy0 ((sharpLin_value (x + y)).not.mp h.2.2))

/-! ### Subcube inversion -/

lemma three_pow_eq_zero_of_pos {m : ℕ} (hm : 0 < m) : (3 : ZMod 3) ^ m = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  rw [pow_succ]
  have h3 : (3 : ZMod 3) = 0 := by decide
  rw [h3, mul_zero]

lemma geom_subcube {α : Type*} [DecidableEq α] (L : Finset α) :
    ∑ U ∈ L.powerset, (2 : ZMod 3) ^ (L.card - U.card) = (3 : ZMod 3) ^ L.card := by
  classical
  rw [Finset.sum_powerset_apply_card (f := fun k => (2 : ZMod 3) ^ (L.card - k))]
  have hsum :
      ∑ k ∈ Finset.range (L.card + 1), L.card.choose k • ((2 : ZMod 3) ^ (L.card - k)) =
        ∑ k ∈ Finset.range (L.card + 1),
          (1 : ZMod 3) ^ k * (2 : ZMod 3) ^ (L.card - k) * L.card.choose k := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [nsmul_eq_mul, mul_comm, one_pow, one_mul]
  rw [hsum, ← add_pow]
  norm_num

lemma supset_geom {α : Type*} [DecidableEq α] {S K : Finset α} (hS : S ⊆ K) :
    ∑ T ∈ K.powerset.filter (fun T => S ⊆ T), (2 : ZMod 3) ^ (K.card - T.card) =
      (3 : ZMod 3) ^ (K.card - S.card) := by
  classical
  let L := K \ S
  have hL : L.card = K.card - S.card := by
    rw [Finset.card_sdiff]
    have hinter : S ∩ K = S := Finset.inter_eq_left.mpr hS
    simp [hinter]
  have hdisj : Disjoint S L := by
    rw [Finset.disjoint_left]
    intro i hi hL'
    exact (Finset.mem_sdiff.mp hL').2 hi
  rw [← hL, ← geom_subcube L]
  refine Finset.sum_bij (fun T (_hT : T ∈ K.powerset.filter (fun T => S ⊆ T)) => T \ S) ?_ ?_ ?_ ?_
  · intro T hT
    have hTK : T ⊆ K := by
      rw [Finset.mem_filter, Finset.mem_powerset] at hT
      exact hT.1
    rw [Finset.mem_powerset]
    intro i hi
    rw [Finset.mem_sdiff] at hi
    exact Finset.mem_sdiff.mpr ⟨hTK hi.1, hi.2⟩
  · intro T₁ h₁ T₂ h₂ hEq
    have hS1 : S ⊆ T₁ := (Finset.mem_filter.mp h₁).2
    have hS2 : S ⊆ T₂ := (Finset.mem_filter.mp h₂).2
    ext i
    by_cases hi : i ∈ S
    · exact iff_of_true (hS1 hi) (hS2 hi)
    · have h1 : i ∈ T₁ ↔ i ∈ T₁ \ S := by simp [hi]
      have h2 : i ∈ T₂ ↔ i ∈ T₂ \ S := by simp [hi]
      exact h1.trans (hEq ▸ h2.symm)
  · intro U hU
    refine ⟨S ∪ U, ?_, ?_⟩
    · rw [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨Finset.union_subset hS ((Finset.mem_powerset.mp hU).trans Finset.sdiff_subset),
        Finset.subset_union_left⟩
    · rw [Finset.mem_powerset] at hU
      ext i
      constructor
      · intro hi
        have hmem : i ∈ S ∪ U ∧ i ∉ S := Finset.mem_sdiff.mp hi
        rcases Finset.mem_union.mp hmem.1 with hS' | hU'
        · exact absurd hS' hmem.2
        · exact hU'
      · intro hi
        have hiS : i ∉ S := (Finset.mem_sdiff.mp (hU hi)).2
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hi, hiS⟩
  · intro T hT
    have hTS : S ⊆ T := (Finset.mem_filter.mp hT).2
    have hTK : T ⊆ K := by
      rw [Finset.mem_filter, Finset.mem_powerset] at hT
      exact hT.1
    have hTcard : T.card = S.card + (T \ S).card := by
      have hdisjT : Disjoint S (T \ S) := by
        rw [Finset.disjoint_left]
        intro i hi hT'
        exact (Finset.mem_sdiff.mp hT').2 hi
      rw [← Finset.card_union_of_disjoint hdisjT, Finset.union_sdiff_of_subset hTS]
    have hKcard : K.card = S.card + L.card := by
      rw [← Finset.card_union_of_disjoint hdisj, Finset.union_sdiff_of_subset hS]
    have hle : (T \ S).card ≤ L.card :=
      Finset.card_le_card (by
        intro i hi
        exact Finset.mem_sdiff.mpr ⟨hTK (Finset.mem_sdiff.mp hi).1, (Finset.mem_sdiff.mp hi).2⟩)
    have : K.card - T.card = L.card - (T \ S).card := by omega
    simp [this]

lemma subset_extract {α : Type*} [DecidableEq α] (c : Finset α → ZMod 3) (K : Finset α) :
    ∑ T ∈ K.powerset, (2 : ZMod 3) ^ (K.card - T.card) * ∑ S ∈ T.powerset, c S = c K := by
  classical
  simp_rw [Finset.mul_sum]
  let pairs := K.powerset.sigma fun T => T.powerset
  have hleft :
      ∑ T ∈ K.powerset, ∑ S ∈ T.powerset,
          (2 : ZMod 3) ^ (K.card - T.card) * c S =
        ∑ p ∈ pairs, (2 : ZMod 3) ^ (K.card - p.1.card) * c p.2 := by
    simp [pairs, Finset.sum_sigma]
  let pairs' := K.powerset.sigma fun S => K.powerset.filter (fun T => S ⊆ T)
  have hright :
      ∑ S ∈ K.powerset,
          ∑ T ∈ K.powerset.filter (fun T => S ⊆ T),
            (2 : ZMod 3) ^ (K.card - T.card) * c S =
        ∑ p ∈ pairs', (2 : ZMod 3) ^ (K.card - p.2.card) * c p.1 := by
    simp [pairs', Finset.sum_sigma, mul_comm]
  have hbij :
      ∑ p ∈ pairs, (2 : ZMod 3) ^ (K.card - p.1.card) * c p.2 =
        ∑ p ∈ pairs', (2 : ZMod 3) ^ (K.card - p.2.card) * c p.1 := by
    refine Finset.sum_bij
      (fun (p : Σ _ : Finset α, Finset α) (_hp : p ∈ pairs) =>
        (⟨p.2, p.1⟩ : Σ _ : Finset α, Finset α)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [pairs, Finset.mem_sigma, Finset.mem_powerset] at hp
      simp only [pairs', Finset.mem_sigma, Finset.mem_filter, Finset.mem_powerset]
      exact ⟨hp.2.trans hp.1, hp.1, hp.2⟩
    · intro p₁ _ p₂ _ hEq
      cases p₁ with
      | mk T₁ S₁ =>
        cases p₂ with
        | mk T₂ S₂ =>
          have hS : S₁ = S₂ := congrArg Sigma.fst hEq
          have hT : T₁ = T₂ := congrArg Sigma.snd hEq
          subst hS
          subst hT
          rfl
    · intro q hq
      refine ⟨⟨q.2, q.1⟩, ?_, rfl⟩
      simp only [pairs', Finset.mem_sigma, Finset.mem_filter, Finset.mem_powerset] at hq
      simp only [pairs, Finset.mem_sigma, Finset.mem_powerset]
      exact ⟨hq.2.1, hq.2.2⟩
    · intro p _
      cases p with
      | mk T S =>
        simp [mul_comm]
  have hfactor :
      ∑ S ∈ K.powerset,
          ∑ T ∈ K.powerset.filter (fun T => S ⊆ T),
            (2 : ZMod 3) ^ (K.card - T.card) * c S =
        ∑ S ∈ K.powerset, c S *
          ∑ T ∈ K.powerset.filter (fun T => S ⊆ T), (2 : ZMod 3) ^ (K.card - T.card) := by
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => ?_
    ring
  rw [hleft, hbij, ← hright, hfactor]
  have hsingle :
      ∑ S ∈ K.powerset, c S *
          ∑ T ∈ K.powerset.filter (fun T => S ⊆ T), (2 : ZMod 3) ^ (K.card - T.card) =
        c K * ∑ T ∈ K.powerset.filter (fun T => K ⊆ T), (2 : ZMod 3) ^ (K.card - T.card) := by
    refine Finset.sum_eq_single K ?_ ?_
    · intro S hS hne
      have hsub : S ⊆ K := Finset.mem_powerset.mp hS
      rw [supset_geom hsub]
      have hpos : 0 < K.card - S.card := by
        have hlt : S.card < K.card := by
          apply Finset.card_lt_card
          rw [ssubset_iff_subset_ne]
          exact ⟨hsub, hne⟩
        omega
      rw [three_pow_eq_zero_of_pos hpos, mul_zero]
    · intro hnot
      exact absurd (Finset.mem_powerset_self K) hnot
  rw [hsingle, supset_geom subset_rfl]
  simp

/-- On the boolean cube, the weighted subcube sum extracts one coefficient. -/
theorem cube_coeff {M d : ℕ} (P : BoolPoly M d) (K : Finset (Fin M)) :
    ∑ T ∈ K.powerset, (2 : ZMod 3) ^ (K.card - T.card) * bpEval P (indicator T) =
      P.coeff K := by
  classical
  simp_rw [bpEval_indicator]
  exact subset_extract P.coeff K

/-! ### A dead 2-flat in six bits

`P = 1 + e₁` on `F₂⁶`, and `V = {0, e₀, e₁+e₂+e₃, e₀+e₁+e₂+e₃}`.
The only coset on which all four translates are nonzero is `V` itself.
The coordinate 4-cube on bits `{1,2,4,5}` meets `V` only at the origin, so
the degree-4 coefficient of any certificate is its value at the origin.
A polynomial of degree at most 3 cannot be a certificate, while the product
of the four translates is a certificate of degree exactly 4.
-/

def allOnes6 : BoolPoly 6 1 where
  coeff s := if s.card ≤ 1 then 1 else 0
  deg_le := by
    intro s hs
    simp [show ¬ s.card ≤ 1 by omega]

def lin6 (x : Fin 6 → ZMod 2) : ZMod 3 :=
  1 + ∑ i : Fin 6, if x i = 0 then 0 else 1

lemma allOnes6_eval (x : Fin 6 → ZMod 2) : bpEval allOnes6 x = 1 + hamWt x :=
  eval_ones allOnes6 (fun _ => rfl) x

lemma lin6_eq (x : Fin 6 → ZMod 2) : bpEval allOnes6 x = lin6 x := by
  rw [allOnes6_eval, lin6, hamWt_eq_sum, Nat.cast_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : x i = 0 <;> simp [h]

def deadE0 : Fin 6 → ZMod 2 := Pi.single 0 1

def deadU : Fin 6 → ZMod 2 :=
  Pi.single 1 1 + Pi.single 2 1 + Pi.single 3 1

def deadK : Finset (Fin 6) := {1, 2, 4, 5}

def deadFlat (x : Fin 6 → ZMod 2) : Prop :=
  x = 0 ∨ x = deadE0 ∨ x = deadU ∨ x = deadE0 + deadU

theorem deadFlat_coset_iff (x : Fin 6 → ZMod 2) :
    (lin6 x ≠ 0 ∧ lin6 (x + deadE0) ≠ 0 ∧ lin6 (x + deadU) ≠ 0 ∧
        lin6 (x + deadE0 + deadU) ≠ 0) ↔
      deadFlat x := by
  unfold deadFlat
  revert x
  decide

lemma indicator_empty {M : ℕ} : indicator (∅ : Finset (Fin M)) = 0 := by
  ext i
  simp [indicator]

lemma deadK_card : deadK.card = 4 := by decide

lemma two_pow_four : (2 : ZMod 3) ^ 4 = 1 := by decide

lemma indicator_outside_deadK {T : Finset (Fin 6)} (hT : T ⊆ deadK) (hne : T ≠ ∅) :
    indicator T ≠ 0 ∧ indicator T ≠ deadE0 ∧ indicator T ≠ deadU ∧
      indicator T ≠ deadE0 + deadU := by
  have h0 : (0 : Fin 6) ∉ T := fun h => by
    have : (0 : Fin 6) ∈ deadK := hT h
    simp [deadK] at this
  have h3 : (3 : Fin 6) ∉ T := fun h => by
    have : (3 : Fin 6) ∈ deadK := hT h
    simp [deadK] at this
  have hind0 : indicator T 0 = 0 := by simp [indicator, h0]
  have hind3 : indicator T 3 = 0 := by simp [indicator, h3]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    apply hne
    ext i
    have hi : i ∉ bSupp (indicator T) := by rw [h]; simp [bSupp]
    simpa [bSupp_indicator, mem_bSupp] using hi
  · intro h
    have : deadE0 0 = 1 := by simp [deadE0]
    rw [← h] at this
    exact absurd hind0 (by simp [this])
  · intro h
    have : deadU 3 = 1 := by
      simp [deadU, Pi.single_eq_same]
    rw [← h] at this
    exact absurd hind3 (by simp [this])
  · intro h
    have : (deadE0 + deadU) 0 = 1 := by
      simp [deadE0, deadU, Pi.add_apply, Pi.single_eq_same]
    rw [← h] at this
    exact absurd hind0 (by simp [this])

lemma cube_sum_of_flat_certificate {d : ℕ} (R : BoolPoly 6 d)
    (hoff : ∀ x, ¬ deadFlat x → bpEval R x = 0) :
    ∑ T ∈ deadK.powerset, (2 : ZMod 3) ^ (deadK.card - T.card) * bpEval R (indicator T) =
      bpEval R 0 := by
  classical
  have hsingle :
      ∑ T ∈ deadK.powerset, (2 : ZMod 3) ^ (deadK.card - T.card) * bpEval R (indicator T) =
        (2 : ZMod 3) ^ (deadK.card - (∅ : Finset (Fin 6)).card) * bpEval R (indicator ∅) := by
    refine Finset.sum_eq_single ∅ ?_ ?_
    · intro T hT hne
      have hsub : T ⊆ deadK := Finset.mem_powerset.mp hT
      have hout := indicator_outside_deadK hsub hne
      have hnot : ¬ deadFlat (indicator T) := by
        intro hflat
        rcases hflat with h | h | h | h
        · exact hout.1 h
        · exact hout.2.1 h
        · exact hout.2.2.1 h
        · exact hout.2.2.2 h
      simp [hoff _ hnot]
    · intro hnot
      exact absurd (Finset.mem_powerset.mpr (Finset.empty_subset _)) hnot
  rw [hsingle, indicator_empty, deadK_card]
  simp
  rw [two_pow_four, one_mul]

/-- No polynomial of degree at most 3 vanishes off `V` and is nonzero at `0`. -/
theorem deadFlat_no_certificate (R : BoolPoly 6 3)
    (h0 : bpEval R 0 ≠ 0) (hoff : ∀ x, ¬ deadFlat x → bpEval R x = 0) : False := by
  have hcoeff : R.coeff deadK = 0 := R.deg_le _ (by simp [deadK_card])
  have hcube := cube_coeff R deadK
  rw [cube_sum_of_flat_certificate R hoff, hcoeff] at hcube
  exact h0 hcube

def bpWiden {M d1 d2 : ℕ} (h : d1 ≤ d2) (P : BoolPoly M d1) : BoolPoly M d2 where
  coeff := P.coeff
  deg_le := fun s hs => P.deg_le s (lt_of_le_of_lt h hs)

lemma bpEval_widen {M d1 d2 : ℕ} (h : d1 ≤ d2) (P : BoolPoly M d1) (x) :
    bpEval (bpWiden h P) x = bpEval P x := rfl

/-- Weighted sums of translates have degree `≤ 1`, and sums of squares have
degree `≤ 2`. Neither degree is enough to certify this flat. -/
theorem deadFlat_no_low_certificate {d : ℕ} (hd : d ≤ 3) (R : BoolPoly 6 d)
    (h0 : bpEval R 0 ≠ 0) (hoff : ∀ x, ¬ deadFlat x → bpEval R x = 0) : False :=
  deadFlat_no_certificate (bpWiden hd R) (by simpa [bpEval_widen] using h0)
    (fun x hx => by simpa [bpEval_widen] using hoff x hx)

/-- The product of the four translates is a certificate, and its coefficient
on `{1,2,4,5}` is nonzero, so the reduced degree is exactly 4. -/
theorem deadFlat_product_degree_four :
    ∃ R : BoolPoly 6 4, bpEval R 0 ≠ 0 ∧
      (∀ x, ¬ deadFlat x → bpEval R x = 0) ∧ R.coeff deadK ≠ 0 := by
  classical
  let shifts : List (Fin 6 → ZMod 2) := [0, deadE0, deadU, deadE0 + deadU]
  obtain ⟨R0, hR0⟩ := bp_eval_product_list allOnes6 shifts
  have hdeg : shifts.length * 1 = 4 := by decide
  let R : BoolPoly 6 4 := bpCast hdeg R0
  have hR : ∀ x, bpEval R x =
      lin6 x * (lin6 (x + deadE0) * (lin6 (x + deadU) * lin6 (x + deadE0 + deadU))) := by
    intro x
    rw [bpEval_cast, hR0]
    simp [shifts, lin6_eq, add_assoc]
  have h0 : bpEval R 0 ≠ 0 := by
    have hvals : lin6 0 ≠ 0 ∧ lin6 deadE0 ≠ 0 ∧ lin6 deadU ≠ 0 ∧
        lin6 (deadE0 + deadU) ≠ 0 := by decide
    rw [hR]
    simp only [zero_add]
    exact mul_ne_zero hvals.1 (mul_ne_zero hvals.2.1 (mul_ne_zero hvals.2.2.1 hvals.2.2.2))
  have hoff : ∀ x, ¬ deadFlat x → bpEval R x = 0 := by
    intro x hx
    rw [hR]
    have hnot := (deadFlat_coset_iff x).not.mpr hx
    simp only [not_and, not_not] at hnot
    by_cases h : lin6 x = 0
    · simp [h]
    · by_cases h1 : lin6 (x + deadE0) = 0
      · simp [h1]
      · by_cases h2 : lin6 (x + deadU) = 0
        · simp [h2]
        · have h3 : lin6 (x + deadE0 + deadU) = 0 := hnot h h1 h2
          simp [h3]
  have hcoeff : R.coeff deadK ≠ 0 := by
    have hcube := cube_coeff R deadK
    rw [cube_sum_of_flat_certificate R hoff] at hcube
    rw [← hcube]
    exact h0
  exact ⟨R, h0, hoff, hcoeff⟩

/-! ### What bypasses the product

`Embedding.quadratic_origin` uses polar bilinearity, which these witnesses do
not have: `sharpLin` separates no quadratic, and `sharpQuad` separates the
degree-1 parity polynomial. On a quadratic zero set the polar bound
`M / 3` dominates the flat-hitting count `(M - 3) / 4`. -/

theorem polar_beats_flat_hitting (M : ℕ) : (M - 3) / 4 ≤ M / 3 := by
  by_cases hM : 3 ≤ M
  · calc (M - 3) / 4
      _ ≤ (M - 3) / 3 := Nat.div_le_div_left (by omega : 3 ≤ 4) (by omega : 0 < 3)
      _ ≤ M / 3 := Nat.div_le_div_right (Nat.sub_le M 3)
  · have h0 : M - 3 = 0 := by omega
    simp [h0]

end Mod6Statements
