import Mod6WeakOR.CubicExtremals

open Finset

namespace Mod6Statements

/-! ## A symmetric quartic whose origin ratio beats the ten-bit extremal

`σ₁ + σ₄` vanishes on a Boolean point exactly when bits `0` and `2` of its
weight agree. For every `M ≤ 14` the degree-`2` polynomial `1 + 2σ₁ + σ₂`
over `ZMod 3` is an origin separator. For every `M ≥ 7` no degree-`1`
separator exists: every weight-`2` point forces the linear coefficients to
equal `1`, and the weight-`7` point then survives.

The origin degree is therefore exactly `2` on `7 ≤ M ≤ 14`. At `M = 14`
the ratio is `1/7`, strictly below the ratio `1/5` of the minimal quartic
on ten variables. The value equals `⌊14 / 5⌋`, so the degree floor stands.
-/

def symQuarticCoeff {M : ℕ} (s : Finset (Fin M)) : ZMod 2 :=
  if s.card = 1 ∨ s.card = 4 then 1 else 0

def symQuartic (M : ℕ) : Poly (ZMod 2) (Fin M) 4 where
  coeff := symQuarticCoeff
  coeff_eq_zero := by
    intro s hs
    rcases hs with h | h
    · simp [symQuarticCoeff, h]
    · have hne : ¬ (s.card = 1 ∨ s.card = 4) := by omega
      simp [symQuarticCoeff, hne]

def symQuarticSepCoeff {M : ℕ} (s : Finset (Fin M)) : ZMod 3 :=
  if s.card = 0 then 1
  else if s.card = 1 then 2
  else if s.card = 2 then 1 else 0

def symQuarticSep (M : ℕ) : BoolPoly M 2 where
  coeff := symQuarticSepCoeff
  deg_le := by
    intro s hs
    simp only [symQuarticSepCoeff]
    split_ifs with h0 h1 h2
    · omega
    · omega
    · omega
    · rfl

lemma symQuartic_eval {M : ℕ} (V : Finset (Fin M)) :
    eval (symQuartic M) V =
      (Nat.choose V.card 1 : ZMod 2) + (Nat.choose V.card 4 : ZMod 2) := by
  classical
  rw [eval]
  have hcoeff : ∀ s ∈ V.powerset, (symQuartic M).coeff s =
      if s.card = 1 ∨ s.card = 4 then (1 : ZMod 2) else 0 := by
    intro s _
    simp [symQuartic, symQuarticCoeff]
  rw [sum_congr rfl hcoeff]
  have hfilter : ∑ s ∈ V.powerset,
      (if s.card = 1 ∨ s.card = 4 then (1 : ZMod 2) else 0) =
      ∑ s ∈ V.powerset.filter (fun s => s.card = 1 ∨ s.card = 4), (1 : ZMod 2) := by
    rw [sum_filter]
  rw [hfilter]
  have hunion : V.powerset.filter (fun s => s.card = 1 ∨ s.card = 4) =
      V.powersetCard 1 ∪ V.powersetCard 4 := by
    ext s
    simp only [mem_filter, mem_powerset, mem_union, mem_powersetCard]
    tauto
  rw [hunion]
  have hd := disjoint_powersetCard (V := V) (a := 1) (b := 4) (by decide)
  rw [sum_union hd, sum_const, sum_const, card_powersetCard, card_powersetCard,
    nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_one]

lemma symQuarticSep_eval {M : ℕ} (V : Finset (Fin M)) :
    bpEval (symQuarticSep M) (indicator V) =
      1 + (2 : ZMod 3) * (Nat.choose V.card 1 : ZMod 3) +
        (Nat.choose V.card 2 : ZMod 3) := by
  classical
  rw [bpEval_indicator]
  let A0 := V.powersetCard 0
  let A1 := V.powersetCard 1
  let A2 := V.powersetCard 2
  let Abig := V.powerset.filter (fun s => 2 < s.card)
  have hcover : V.powerset = A0 ∪ A1 ∪ A2 ∪ Abig := by
    ext s
    constructor
    · intro hs
      have hsub : s ⊆ V := mem_powerset.mp hs
      rcases Nat.lt_trichotomy s.card 2 with hlt | heq | hgt
      · rcases (by omega : s.card = 0 ∨ s.card = 1) with h0 | h1
        · exact mem_union_left _ (mem_union_left _ (mem_union_left _
            (mem_powersetCard.mpr ⟨hsub, h0⟩)))
        · exact mem_union_left _ (mem_union_left _ (mem_union_right _
            (mem_powersetCard.mpr ⟨hsub, h1⟩)))
      · exact mem_union_left _ (mem_union_right _ (mem_powersetCard.mpr ⟨hsub, heq⟩))
      · exact mem_union_right _ (mem_filter.mpr ⟨hs, hgt⟩)
    · intro hs
      rcases mem_union.mp hs with hs | hs
      · rcases mem_union.mp hs with hs | hs
        · rcases mem_union.mp hs with hs | hs
          · exact mem_powerset.mpr (mem_powersetCard.mp hs).1
          · exact mem_powerset.mpr (mem_powersetCard.mp hs).1
        · exact mem_powerset.mpr (mem_powersetCard.mp hs).1
      · exact (mem_filter.mp hs).1
  have hd01 := disjoint_powersetCard (V := V) (a := 0) (b := 1) (by decide)
  have hd02 := disjoint_powersetCard (V := V) (a := 0) (b := 2) (by decide)
  have hd12 := disjoint_powersetCard (V := V) (a := 1) (b := 2) (by decide)
  have hdbig : ∀ k, k ≤ 2 → Disjoint (V.powersetCard k) Abig := by
    intro k hk
    rw [disjoint_left]
    intro s hs hb
    have hk' : s.card = k := (mem_powersetCard.mp hs).2
    have hb' : 2 < s.card := (mem_filter.mp hb).2
    omega
  have hd0b := hdbig 0 (by decide)
  have hd1b := hdbig 1 (by decide)
  have hd2b := hdbig 2 (by decide)
  have hd01_2 : Disjoint (A0 ∪ A1) A2 := by
    rw [disjoint_union_left]; exact ⟨hd02, hd12⟩
  have hd012_b : Disjoint (A0 ∪ A1 ∪ A2) Abig := by
    rw [disjoint_union_left]
    refine ⟨?_, hd2b⟩
    rw [disjoint_union_left]
    exact ⟨hd0b, hd1b⟩
  have hsum : ∑ s ∈ V.powerset, (symQuarticSep M).coeff s =
      (∑ s ∈ A0, (symQuarticSep M).coeff s) +
        (∑ s ∈ A1, (symQuarticSep M).coeff s) +
          (∑ s ∈ A2, (symQuarticSep M).coeff s) +
            (∑ s ∈ Abig, (symQuarticSep M).coeff s) := by
    rw [hcover, sum_union hd012_b, sum_union hd01_2, sum_union hd01]
  have h0 : ∑ s ∈ A0, (symQuarticSep M).coeff s = 1 := by
    have hone : ∀ s ∈ A0, (symQuarticSep M).coeff s = 1 := by
      intro s hs
      have hc : s.card = 0 := (mem_powersetCard.mp hs).2
      change symQuarticSepCoeff s = 1
      simp [symQuarticSepCoeff, hc]
    rw [sum_congr rfl hone, sum_const, card_powersetCard, Nat.choose_zero_right,
      nsmul_eq_mul, mul_one]
    norm_num
  have h1 : ∑ s ∈ A1, (symQuarticSep M).coeff s =
      (2 : ZMod 3) * (Nat.choose V.card 1 : ZMod 3) := by
    have hone : ∀ s ∈ A1, (symQuarticSep M).coeff s = 2 := by
      intro s hs
      have hc : s.card = 1 := (mem_powersetCard.mp hs).2
      change symQuarticSepCoeff s = 2
      simp [symQuarticSepCoeff, hc]
    rw [sum_congr rfl hone, sum_const, card_powersetCard, nsmul_eq_mul]
    ring
  have h2 : ∑ s ∈ A2, (symQuarticSep M).coeff s =
      (Nat.choose V.card 2 : ZMod 3) := by
    have hone : ∀ s ∈ A2, (symQuarticSep M).coeff s = 1 := by
      intro s hs
      have hc : s.card = 2 := (mem_powersetCard.mp hs).2
      change symQuarticSepCoeff s = 1
      simp [symQuarticSepCoeff, hc]
    rw [sum_congr rfl hone, sum_const, card_powersetCard, nsmul_eq_mul, mul_one]
  have hbig : ∑ s ∈ Abig, (symQuarticSep M).coeff s = 0 := by
    apply sum_eq_zero
    intro s hs
    have hc : 2 < s.card := (mem_filter.mp hs).2
    change symQuarticSepCoeff s = 0
    simp only [symQuarticSepCoeff]
    split_ifs with h0 h1 h2
    · omega
    · omega
    · omega
    · rfl
  rw [hsum, h0, h1, h2, hbig, add_zero]

lemma indicator_eq_self {M : ℕ} (x : Fin M → ZMod 2) : indicator (bSupp x) = x := by
  funext i
  by_cases hx : x i = 0
  · simp [indicator, mem_bSupp, hx]
  · have h1 : x i = 1 := by
      rcases (by decide : ∀ u : ZMod 2, u = 0 ∨ u = 1) (x i) with h | h
      · exact absurd h hx
      · exact h
    simp [indicator, mem_bSupp, h1]

lemma sym_weight_sep (w : ℕ) (hw : w ≤ 14) (hpos : 0 < w)
    (hg : (Nat.choose w 1 : ZMod 2) + (Nat.choose w 4 : ZMod 2) = 0) :
    (1 : ZMod 3) + 2 * (Nat.choose w 1 : ZMod 3) + (Nat.choose w 2 : ZMod 3) = 0 := by
  have hw1 : 1 ≤ w := hpos
  interval_cases w <;> revert hg <;> decide

theorem symQuartic_originSep {M : ℕ} (hM : M ≤ 14) :
    OriginSep (symQuarticSep M) (symQuartic M) := by
  refine ⟨?_, ?_⟩
  · rw [show (0 : Fin M → ZMod 2) = indicator (∅ : Finset (Fin M)) by
      funext i; simp [indicator]]
    rw [symQuarticSep_eval]
    simp
  · intro x hx hg
    rw [← indicator_eq_self x, symQuarticSep_eval]
    have hcard : (bSupp x).card ≤ 14 :=
      le_trans (card_le_univ _) (by simpa using hM)
    have hpos : 0 < (bSupp x).card := by
      refine card_pos.mpr ?_
      by_contra hempty
      apply hx
      funext i
      have hempty' : bSupp x = ∅ := not_nonempty_iff_eq_empty.mp hempty
      have hi : i ∉ bSupp x := by simp [hempty']
      simpa [mem_bSupp] using hi
    have hg' : (Nat.choose (bSupp x).card 1 : ZMod 2) +
        (Nat.choose (bSupp x).card 4 : ZMod 2) = 0 := by
      have he := symQuartic_eval (bSupp x)
      rwa [he] at hg
    exact sym_weight_sep _ hcard hpos hg'

theorem symQuartic_originLE_two {M : ℕ} (hM : M ≤ 14) :
    Embedding.OriginLE (Embedding.zeros (symQuartic M)) 2 :=
  originLE_of_originSep (symQuartic M) (symQuarticSep M) (symQuartic_originSep hM)

def weightSeven {M : ℕ} (hM : 7 ≤ M) : Finset (Fin M) :=
  (univ : Finset (Fin 7)).map (Fin.castLEEmb hM)

lemma weightSeven_card {M : ℕ} (hM : 7 ≤ M) : (weightSeven hM).card = 7 := by
  rw [weightSeven, card_map, card_univ, Fintype.card_fin]

lemma indicator_nonempty {M : ℕ} {s : Finset (Fin M)} (hs : s.Nonempty) :
    indicator s ≠ 0 := by
  obtain ⟨i, hi⟩ := hs
  intro h
  have := congrFun h i
  simp [indicator, hi] at this

theorem symQuartic_not_originLE_one {M : ℕ} (hM : 7 ≤ M) :
    ¬ Embedding.OriginLE (Embedding.zeros (symQuartic M)) 1 := by
  classical
  intro hle
  obtain ⟨P, hsep⟩ := originSep_of_originLE (symQuartic M) hle
  have hconst : P.coeff (∅ : Finset (Fin M)) = 1 := by
    have hx0 : (0 : Fin M → ZMod 2) = indicator (∅ : Finset (Fin M)) := by
      funext i; simp [indicator]
    rw [← hsep.1, hx0, bpEval_indicator]
    simp
  have hpair : ∀ i j : Fin M, i ≠ j →
      P.coeff ({i} : Finset (Fin M)) + P.coeff {j} = 2 := by
    intro i j hij
    have hg : eval (symQuartic M) ({i, j} : Finset (Fin M)) = 0 := by
      rw [symQuartic_eval, card_pair hij]
      decide
    let x := indicator ({i, j} : Finset (Fin M))
    have hx : x ≠ 0 := indicator_nonempty (by simp)
    have h0 := hsep.2 x hx (by
      change eval (symQuartic M) (bSupp (indicator ({i, j} : Finset (Fin M)))) = 0
      rw [bSupp_indicator]
      exact hg)
    rw [bpEval_linear, hconst] at h0
    have hsum : ∑ t ∈ ({i, j} : Finset (Fin M)), P.coeff ({t} : Finset (Fin M)) =
        P.coeff {i} + P.coeff {j} := by
      rw [sum_pair hij]
    rw [hsum] at h0
    have hs : (1 : ZMod 3) + (P.coeff {i} + P.coeff {j}) = 0 := by
      simpa [add_assoc] using h0
    have htwo : (1 : ZMod 3) + 2 = 0 := by decide
    apply add_left_cancel (a := (1 : ZMod 3))
    rw [hs, htwo]
  let c : Fin M → ZMod 3 := fun i => P.coeff {i}
  have hadd : ∀ i j, i ≠ j → c i + c j = 2 := hpair
  let z : Fin M := ⟨0, by omega⟩
  let o : Fin M := ⟨1, by omega⟩
  let t : Fin M := ⟨2, by omega⟩
  have hzo := hadd z o (ne_of_apply_ne Fin.val (by decide : (0 : ℕ) ≠ 1))
  have hzt := hadd z t (ne_of_apply_ne Fin.val (by decide : (0 : ℕ) ≠ 2))
  have hot := hadd o t (ne_of_apply_ne Fin.val (by decide : (1 : ℕ) ≠ 2))
  have hot_eq : c o = c t := add_left_cancel (by rw [hzo, hzt] : c z + c o = c z + c t)
  have hdouble : c o + c o = 2 := by simpa [hot_eq] using hot
  have hone : c o = 1 := by
    rcases (by decide : ∀ u : ZMod 3, u = 0 ∨ u = 1 ∨ u = 2) (c o) with h | h | h
    · rw [h] at hdouble
      exact absurd hdouble (by decide)
    · exact h
    · rw [h] at hdouble
      exact absurd hdouble (by decide)
  have hz1 : c z = 1 := add_right_cancel <| by
    calc c z + 1 = c z + c o := by rw [hone]
      _ = 2 := hzo
      _ = 1 + 1 := by decide
  have hone_all : ∀ i : Fin M, c i = 1 := by
    intro i
    by_cases hi : i = z
    · rw [hi]; exact hz1
    · exact add_right_cancel <| by
        calc c i + 1 = c i + c z := by rw [hz1]
          _ = 2 := hadd i z hi
          _ = 1 + 1 := by decide
  have hseven : eval (symQuartic M) (weightSeven hM) = 0 := by
    rw [symQuartic_eval, weightSeven_card]
    decide
  have hbp := bpEval_linear P (weightSeven hM)
  rw [hconst] at hbp
  have hsumc : ∑ i ∈ weightSeven hM, P.coeff ({i} : Finset (Fin M)) = 7 := by
    have hone' : ∀ i ∈ weightSeven hM, P.coeff ({i} : Finset (Fin M)) = 1 := by
      intro i _
      simpa [c] using hone_all i
    rw [sum_congr rfl hone', sum_const, weightSeven_card]
    norm_num
  rw [hsumc] at hbp
  have hx : indicator (weightSeven hM) ≠ 0 :=
    indicator_nonempty (by
      rw [← card_pos, weightSeven_card]
      decide)
  have h0 := hsep.2 (indicator (weightSeven hM)) hx (by
    rw [bSupp_indicator]
    exact hseven)
  rw [hbp] at h0
  exact absurd h0 (by decide)

/-- On `7 ≤ M ≤ 14` the origin degree of `σ₁ + σ₄` is exactly `2`. -/
theorem symQuartic_origin_degree_eq_two {M : ℕ} (h7 : 7 ≤ M) (h14 : M ≤ 14) :
    Embedding.OriginLE (Embedding.zeros (symQuartic M)) 2 ∧
      ∀ k, Embedding.OriginLE (Embedding.zeros (symQuartic M)) k → 2 ≤ k := by
  refine ⟨symQuartic_originLE_two h14, ?_⟩
  intro k hk
  by_contra hlt
  exact symQuartic_not_originLE_one h7 (originLE_mono hk (by omega))

def weightFour {M : ℕ} (hM : 4 ≤ M) : Finset (Fin M) :=
  (univ : Finset (Fin 4)).map (Fin.castLEEmb hM)

theorem symQuartic_degree_four {M : ℕ} (hM : 4 ≤ M) :
    (symQuartic M).coeff (weightFour hM) = 1 := by
  have hcard : (weightFour hM).card = 4 := by
    rw [weightFour, card_map, card_univ, Fintype.card_fin]
  simp [symQuartic, symQuarticCoeff, hcard]

/-- `2/14 < 2/10`: fourteen bits improve on the ten-bit extremal ratio. -/
theorem symQuartic_ratio_lt_ten :
    (2 : ℚ) / 14 < (2 : ℚ) / 10 := by
  norm_num

theorem symQuartic_fourteen :
    Embedding.OriginLE (Embedding.zeros (symQuartic 14)) 2 ∧
      ¬ Embedding.OriginLE (Embedding.zeros (symQuartic 14)) 1 ∧
      (2 : ℚ) / 14 < (2 : ℚ) / 10 :=
  ⟨symQuartic_originLE_two (by decide),
    symQuartic_not_originLE_one (by decide),
    symQuartic_ratio_lt_ten⟩

end Mod6Statements
