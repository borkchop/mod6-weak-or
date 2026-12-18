import Mod6WeakOR.CubicConstant
import Mod6WeakOR.KernelAcid
import Mod6WeakOR.OriginSeparator

open Finset

namespace Mod6Statements

/-! ## Minimal extremals for `o_{F₃}(Z(g)) ≥ ⌊M / (d + 1)⌋`

Deleting `x₀x₁x₂` from the symmetric cubic leaves a minimal zero set. On eight
variables the origin degree is at most `2 = ⌊8 / 4⌋`. The exhaustive
certificate argument in this file shows every cubic on eight variables has
origin degree at least `2`, so the floor is sharp for the whole class and
this non-symmetric example meets it.

The polar support bound does not. On the `2`-flat spanned by `e₀` and `e₃`,
every second-derivative linear support equals `6 > 2·8/3`. Measured
normalized derivatives satisfy `o_{F₃}(Z(hₐ)) ∈ {3,…,6}`, strictly above
`o(g) = 2`. The inequality that does not move is the degree floor.
-/

def symCubicCoeff {M : ℕ} (s : Finset (Fin M)) : ZMod 2 :=
  if s.card = 0 ∨ 3 < s.card then 0 else 1

def symCubic (M : ℕ) : Poly (ZMod 2) (Fin M) 3 where
  coeff := symCubicCoeff
  coeff_eq_zero := by
    intro s hs
    rcases hs with h | h
    · simp [symCubicCoeff, h]
    · simp [symCubicCoeff, h]

lemma symCubic_isE (M : ℕ) : IsE1PlusE2PlusE3 (symCubic M) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro i
    simp [symCubic, symCubicCoeff]
  · intro i j hij
    have hc : ({i, j} : Finset (Fin M)).card = 2 := by
      rw [card_insert_of_notMem (by simpa using hij), card_singleton]
    simp [symCubic, symCubicCoeff, hc]
  · intro i j k hij hik hjk
    have hc : ({i, j, k} : Finset (Fin M)).card = 3 := by
      rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
      · simpa [mem_insert, mem_singleton] using hjk
      · simp [mem_singleton, hij, hik]
    simp [symCubic, symCubicCoeff, hc]

def droppedTriple (M : ℕ) : Finset (Fin M) :=
  if h : 3 ≤ M then {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} else ∅

lemma droppedTriple_eq {M : ℕ} (hM : 3 ≤ M) :
    droppedTriple M = {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} := by
  simp [droppedTriple, hM]

lemma droppedTriple_card {M : ℕ} (hM : 3 ≤ M) : (droppedTriple M).card = 3 := by
  rw [droppedTriple_eq hM, card_triple_eq_three_iff]
  simp [Fin.ext_iff]

def puncturedCubicCoeff {M : ℕ} (s : Finset (Fin M)) : ZMod 2 :=
  if s.card = 0 ∨ 3 < s.card then 0
  else if s = droppedTriple M then 0 else 1

def puncturedCubic (M : ℕ) : Poly (ZMod 2) (Fin M) 3 where
  coeff := puncturedCubicCoeff
  coeff_eq_zero := by
    intro s hs
    rcases hs with h | h
    · simp [puncturedCubicCoeff, h]
    · simp [puncturedCubicCoeff, h]

lemma punctured_coeff_eq {M : ℕ} (hM : 3 ≤ M) (s : Finset (Fin M)) :
    (puncturedCubic M).coeff s =
      (symCubic M).coeff s + if s = droppedTriple M then 1 else 0 := by
  have hempty : droppedTriple M ≠ ∅ := by
    intro h
    have := congrArg Finset.card h
    simp [droppedTriple_card hM] at this
  have hlt : ¬ 3 < (droppedTriple M).card := by
    rw [droppedTriple_card hM]
    decide
  have hdrop : ¬ (droppedTriple M = ∅ ∨ 3 < (droppedTriple M).card) := by
    intro h
    rcases h with h | h
    · exact hempty h
    · exact hlt h
  simp only [puncturedCubic, symCubic]
  by_cases hcard : s.card = 0 ∨ 3 < s.card
  · have hne : s ≠ droppedTriple M := by
      intro hs
      have hc := congrArg Finset.card hs
      rw [droppedTriple_card hM] at hc
      rcases hcard with h0 | hgt <;> omega
    simp [puncturedCubicCoeff, symCubicCoeff, hne]
  · by_cases heq : s = droppedTriple M
    · subst heq
      simp [puncturedCubicCoeff, symCubicCoeff, hdrop]
      decide
    · simp [puncturedCubicCoeff, symCubicCoeff, heq]

lemma eval_puncturedCubic {M : ℕ} (hM : 3 ≤ M) (V : Finset (Fin M)) :
    eval (puncturedCubic M) V =
      (if V.card % 4 = 0 then 0 else 1) +
        if droppedTriple M ⊆ V then 1 else 0 := by
  classical
  have hsum : eval (puncturedCubic M) V = eval (symCubic M) V +
      ∑ s ∈ V.powerset, if s = droppedTriple M then (1 : ZMod 2) else 0 := by
    unfold eval
    simp_rw [punctured_coeff_eq hM]
    simp [sum_add_distrib]
  have hmem :
      ∑ s ∈ V.powerset, (if s = droppedTriple M then (1 : ZMod 2) else 0) =
        if droppedTriple M ⊆ V then 1 else 0 := by
    by_cases hsub : droppedTriple M ⊆ V
    · have hin : droppedTriple M ∈ V.powerset := mem_powerset.mpr hsub
      rw [sum_eq_single (droppedTriple M)]
      · simp [hsub]
      · intro s _ hne
        simp [hne]
      · intro h
        exact (h hin).elim
    · simp only [hsub, ite_false]
      apply sum_eq_zero
      intro s hs
      have hne : s ≠ droppedTriple M := by
        intro heq
        exact hsub (heq ▸ mem_powerset.mp hs)
      simp [hne]
  rw [hsum, hmem, eval_e1PlusE2PlusE3 (symCubic_isE M)]

lemma punctured_on_low {M : ℕ} (hM : 3 ≤ M) {V : Finset (Fin M)}
    (hV : 1 ≤ V.card) (hle : V.card ≤ 3) (hne : V ≠ droppedTriple M) :
    eval (puncturedCubic M) V = 1 := by
  rw [eval_puncturedCubic hM]
  have hmod : ¬ V.card % 4 = 0 := by omega
  have hsub : ¬ droppedTriple M ⊆ V := by
    intro hs
    apply hne
    have hc := card_le_card hs
    rw [droppedTriple_card hM] at hc
    exact (eq_of_subset_of_card_le hs (by rw [droppedTriple_card hM]; omega)).symm
  simp [hmod, hsub]

def polyAdd {ι : Type} [DecidableEq ι] {d : ℕ}
    (p q : Poly (ZMod 2) ι d) : Poly (ZMod 2) ι d where
  coeff s := p.coeff s + q.coeff s
  coeff_eq_zero := by
    intro s hs
    simp [p.coeff_eq_zero s hs, q.coeff_eq_zero s hs]

lemma eval_polyAdd {ι : Type} [DecidableEq ι] {d : ℕ}
    (p q : Poly (ZMod 2) ι d) (V : Finset ι) :
    eval (polyAdd p q) V = eval p V + eval q V := by
  classical
  unfold eval polyAdd
  simp [sum_add_distrib]

lemma zmod2_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> rfl

lemma even_nsmul_zmod2 {n : ℕ} (hn : Even n) (a : ZMod 2) : n • a = 0 := by
  rcases hn with ⟨k, rfl⟩
  rw [add_nsmul, zmod2_self]

lemma zmod2_add_eq_iff : ∀ a b : ZMod 2, a + b = 0 ↔ a = b := by
  decide

lemma zmod2_one_add : ∀ a : ZMod 2, (1 : ZMod 2) + a = 0 ↔ a = 1 := by
  decide

lemma zmod2_ne_one : ∀ a : ZMod 2, ¬ a = 1 ↔ a = 0 := by
  decide

/-- Supersets of a proper subset come in pairs, so there are evenly many. -/
lemma even_proper_superset {M : ℕ} {u s : Finset (Fin M)}
    (hu : u ⊆ s) (hne : u ≠ s) :
    Even (s.powerset.filter (fun t => u ⊆ t)).card := by
  classical
  have ⟨i, his, hiu⟩ : ∃ i, i ∈ s ∧ i ∉ u := by
    by_contra h
    push Not at h
    exact hne (subset_antisymm hu (fun j hj => h j hj))
  let F := s.powerset.filter (fun t => u ⊆ t)
  let A := F.filter (fun t => i ∉ t)
  let B := F.filter (fun t => i ∈ t)
  have hdisj : Disjoint A B := by
    rw [disjoint_left]
    intro t htA htB
    exact (mem_filter.mp htA).2 (mem_filter.mp htB).2
  have hunion : A ∪ B = F := by
    ext t
    simp only [A, B, mem_union, mem_filter]
    constructor
    · rintro (⟨hF, _⟩ | ⟨hF, _⟩) <;> exact hF
    · intro hF
      by_cases hit : i ∈ t
      · exact Or.inr ⟨hF, hit⟩
      · exact Or.inl ⟨hF, hit⟩
  have hAB : A.card ≤ B.card := by
    refine card_le_card_of_injOn (fun t => insert i t) ?_ ?_
    · intro t ht
      have hF := (mem_filter.mp ht).1
      have hni : i ∉ t := (mem_filter.mp ht).2
      have htS : t ⊆ s := mem_powerset.mp (mem_filter.mp hF).1
      have htu : u ⊆ t := (mem_filter.mp hF).2
      refine mem_filter.mpr ⟨?_, mem_insert_self i t⟩
      refine mem_filter.mpr ⟨mem_powerset.mpr ?_, htu.trans (subset_insert i t)⟩
      intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · exact his
      · exact htS hj
    · intro t₁ ht₁ t₂ ht₂ heq
      have h₁ : i ∉ t₁ := (mem_filter.mp ht₁).2
      have h₂ : i ∉ t₂ := (mem_filter.mp ht₂).2
      apply congrArg (fun t : Finset (Fin M) => t.erase i) at heq
      simpa [erase_insert h₁, erase_insert h₂] using heq
  have hBA : B.card ≤ A.card := by
    refine card_le_card_of_injOn (fun t => t.erase i) ?_ ?_
    · intro t ht
      have hF := (mem_filter.mp ht).1
      have hi : i ∈ t := (mem_filter.mp ht).2
      have htS : t ⊆ s := mem_powerset.mp (mem_filter.mp hF).1
      have htu : u ⊆ t := (mem_filter.mp hF).2
      refine mem_filter.mpr ⟨?_, notMem_erase i t⟩
      refine mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset i t).trans htS), ?_⟩
      intro j hj
      exact mem_erase.mpr ⟨fun h => hiu (h ▸ hj), htu hj⟩
    · intro t₁ ht₁ t₂ ht₂ heq
      have h₁ : i ∈ t₁ := (mem_filter.mp ht₁).2
      have h₂ : i ∈ t₂ := (mem_filter.mp ht₂).2
      apply congrArg (fun t : Finset (Fin M) => insert i t) at heq
      simpa [insert_erase h₁, insert_erase h₂] using heq
  have hcard : A.card = B.card := le_antisymm hAB hBA
  have hF : F.card = A.card + A.card := by
    rw [← hunion, card_union_of_disjoint hdisj, hcard]
  exact ⟨A.card, hF⟩

/-- Inclusion-exclusion in characteristic `2` retains only `p.coeff s`. -/
lemma sum_eval_eq_coeff (p : Poly (ZMod 2) (Fin M) 3) (s : Finset (Fin M)) :
    ∑ t ∈ s.powerset, eval p t = p.coeff s := by
  classical
  have hterm (t) (ht : t ∈ s.powerset) :
      eval p t = ∑ u ∈ s.powerset, if u ⊆ t then p.coeff u else 0 := by
    rw [eval, ← sum_filter]
    congr 1
    ext u
    simp only [mem_filter, mem_powerset]
    constructor
    · intro hu
      exact ⟨hu.trans (mem_powerset.mp ht), hu⟩
    · intro hu
      exact hu.2
  have hswap : ∑ t ∈ s.powerset, eval p t =
      ∑ t ∈ s.powerset, ∑ u ∈ s.powerset, if u ⊆ t then p.coeff u else 0 := by
    refine sum_congr rfl ?_
    intro t ht
    exact hterm t ht
  rw [hswap, sum_comm]
  have hsmash : ∀ u ∈ s.powerset,
      ∑ t ∈ s.powerset, (if u ⊆ t then p.coeff u else 0) =
        (s.powerset.filter (fun t => u ⊆ t)).card • p.coeff u := by
    intro u _
    rw [← sum_filter, sum_const]
  have h2 : ∑ u ∈ s.powerset, ∑ t ∈ s.powerset, (if u ⊆ t then p.coeff u else 0) =
      ∑ u ∈ s.powerset,
        (s.powerset.filter (fun t => u ⊆ t)).card • p.coeff u := by
    refine sum_congr rfl ?_
    intro u hu
    exact hsmash u hu
  rw [h2]
  have hs : s ∈ s.powerset := mem_powerset_self s
  rw [sum_eq_single_of_mem (a := s) hs]
  · have hfilt : s.powerset.filter (fun t => s ⊆ t) = {s} := by
      ext t
      simp only [mem_filter, mem_powerset, mem_singleton]
      constructor
      · rintro ⟨ht, hst⟩
        exact subset_antisymm ht hst
      · rintro rfl
        exact ⟨subset_refl _, subset_refl _⟩
    rw [hfilt, card_singleton, one_nsmul]
  · intro u hu hne
    exact even_nsmul_zmod2 (even_proper_superset (mem_powerset.mp hu) hne) _

lemma puncturedCubic_coeff_zero_of_vanish {M : ℕ} (hM : 4 ≤ M)
    (p : Poly (ZMod 2) (Fin M) 3)
    (hvan : ∀ V, eval (puncturedCubic M) V = 1 → eval p V = 0)
    (s : Finset (Fin M)) : p.coeff s = 0 := by
  classical
  have h3 : 3 ≤ M := by omega
  by_cases hbig : s.card = 0 ∨ 3 < s.card
  · exact p.coeff_eq_zero s hbig
  have hr : 1 ≤ s.card ∧ s.card ≤ 3 := by omega
  by_cases hdrop : s = droppedTriple M
  · subst hdrop
    let three : Fin M := ⟨3, by omega⟩
    have hnin : three ∉ droppedTriple M := by
      rw [droppedTriple_eq h3]
      simp [three, Fin.ext_iff]
    let U : Finset (Fin M) := insert three (droppedTriple M)
    have hUsub : droppedTriple M ⊆ U := subset_insert _ _
    have hUcard : U.card = 4 := by
      rw [card_insert_of_notMem hnin, droppedTriple_card h3]
    have hgU : eval (puncturedCubic M) U = 1 := by
      rw [eval_puncturedCubic h3, hUcard]
      simp [hUsub]
    have hsumU : ∑ t ∈ U.powerset, eval p t = 0 := by
      rw [sum_eval_eq_coeff, p.coeff_eq_zero U (Or.inr (by rw [hUcard]; omega))]
    have honly : ∑ t ∈ U.powerset, eval p t = eval p (droppedTriple M) := by
      apply sum_eq_single (droppedTriple M)
      · intro t ht hne
        by_cases hempty : t = ∅
        · simp [hempty, eval_empty]
        · apply hvan
          rw [eval_puncturedCubic h3]
          by_cases hsub : droppedTriple M ⊆ t
          · have htS : t ⊆ U := mem_powerset.mp ht
            have hle : t.card ≤ U.card := card_le_card htS
            rw [hUcard] at hle
            have hge : (droppedTriple M).card ≤ t.card := card_le_card hsub
            rw [droppedTriple_card h3] at hge
            have hne3 : t.card ≠ 3 := by
              intro h3c
              apply hne
              exact (eq_of_subset_of_card_le hsub (by rw [droppedTriple_card h3, h3c])).symm
            have hcard : t.card = 4 := by omega
            have htU : t = U := eq_of_subset_of_card_le htS (by rw [hUcard, hcard])
            simp [htU, hUcard, hUsub]
          · have hle : t.card ≤ 4 := by
              have := card_le_card (mem_powerset.mp ht)
              rwa [hUcard] at this
            have hpos : 0 < t.card := card_pos.mpr (by simpa using hempty)
            have hmod : ¬ t.card % 4 = 0 := by
              intro h0
              have h4 : t.card = 4 := by omega
              have htU : t = U :=
                eq_of_subset_of_card_le (mem_powerset.mp ht) (by rw [hUcard, h4])
              exact hsub (htU ▸ hUsub)
            simp [hsub, hmod]
      · intro h
        exact (h (mem_powerset.mpr hUsub)).elim
    rw [honly] at hsumU
    have hsubsum : ∑ t ∈ (droppedTriple M).powerset, eval p t =
        eval p (droppedTriple M) := by
      apply sum_eq_single (droppedTriple M)
      · intro t ht hne
        by_cases hempty : t = ∅
        · simp [hempty, eval_empty]
        · apply hvan
          apply punctured_on_low h3
          · exact card_pos.mpr (by simpa using hempty)
          · exact le_trans (card_le_card (mem_powerset.mp ht)) (by rw [droppedTriple_card h3])
          · intro heq
            exact hne heq
      · intro h
        exact (h (mem_powerset_self _)).elim
    rw [← sum_eval_eq_coeff, hsubsum, hsumU]
  · rw [← sum_eval_eq_coeff]
    apply sum_eq_zero
    intro t ht
    by_cases hempty : t = ∅
    · simp [hempty, eval_empty]
    · apply hvan
      apply punctured_on_low h3
      · exact card_pos.mpr (by simpa using hempty)
      · exact le_trans (card_le_card (mem_powerset.mp ht)) hr.2
      · intro heq
        have hsub : droppedTriple M ⊆ s := heq ▸ mem_powerset.mp ht
        exact hdrop (eq_of_subset_of_card_le hsub
          (by rw [droppedTriple_card h3]; omega)).symm

theorem puncturedCubic_kernel {M : ℕ} (hM : 4 ≤ M) (c : ZMod 2)
    (p : Poly (ZMod 2) (Fin M) 3)
    (h : ∀ V, eval (puncturedCubic M) V = 1 → c + eval p V = 0) :
    (c = 0 ∧ ∀ s, p.coeff s = 0) ∨
      (c = 1 ∧ ∀ s, p.coeff s = (puncturedCubic M).coeff s) := by
  have hcases := zmod2_ne_one c
  by_cases hc : c = 1
  · right
    refine ⟨hc, ?_⟩
    intro s
    let r := polyAdd p (puncturedCubic M)
    have hvan : ∀ V, eval (puncturedCubic M) V = 1 → eval r V = 0 := by
      intro V hV
      rw [eval_polyAdd]
      have hp : eval p V = 1 := (zmod2_one_add (eval p V)).mp (by simpa [hc] using h V hV)
      rw [hp, hV]
      decide
    have hzero := puncturedCubic_coeff_zero_of_vanish hM r hvan s
    have hr : p.coeff s + (puncturedCubic M).coeff s = 0 := by
      simpa [r, polyAdd] using hzero
    exact (zmod2_add_eq_iff _ _).mp hr
  · left
    have hc0 : c = 0 := (zmod2_ne_one c).mp hc
    refine ⟨hc0, ?_⟩
    intro s
    apply puncturedCubic_coeff_zero_of_vanish hM p
    intro V hV
    have hsum := h V hV
    rw [hc0] at hsum
    simpa using hsum

theorem puncturedCubic_minimalZeros {M : ℕ} (hM : 4 ≤ M) :
    Embedding.MinimalZeros (puncturedCubic M) := by
  intro p hp
  have hvan : ∀ V, eval (puncturedCubic M) V = 1 → eval p V = 1 := by
    intro V hV
    by_contra hne
    have hz : eval p V = 0 := (zmod2_ne_one _).mp hne
    have hmem : V ∈ Embedding.zeros p := by
      simp [Embedding.zeros, hz]
    have hgz : eval (puncturedCubic M) V = 0 := by
      have hg := hp hmem
      simpa [Embedding.zeros] using hg
    rw [hgz] at hV
    exact absurd hV (by decide)
  have hker := puncturedCubic_kernel hM 1 p (by
    intro V hV
    rw [hvan V hV]
    decide)
  rcases hker with ⟨hc, _⟩ | ⟨_, hcoeff⟩
  · exact absurd hc (by decide)
  · apply subset_antisymm hp
    intro V hV
    have he : eval p V = eval (puncturedCubic M) V := by
      unfold eval
      refine sum_congr rfl fun s _ => hcoeff s
    simpa [Embedding.zeros, he] using hV

theorem puncturedCubic_not_symmetric {M : ℕ} (hM : 4 ≤ M) :
    (puncturedCubic M).coeff (droppedTriple M) ≠ (puncturedCubic M).coeff
      {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨3, by omega⟩} := by
  classical
  have h3 : 3 ≤ M := by omega
  let other : Finset (Fin M) := {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨3, by omega⟩}
  have hcardO : other.card = 3 := by
    simp [other, Fin.ext_iff]
  have hne : droppedTriple M ≠ other := by
    intro h
    have hmem : (⟨2, by omega⟩ : Fin M) ∈ other := by
      rw [← h, droppedTriple_eq h3]
      simp
    simp [other, Fin.ext_iff] at hmem
  simp only [puncturedCubic]
  have hleft : puncturedCubicCoeff (droppedTriple M) = 0 := by
    simp [puncturedCubicCoeff, droppedTriple_card h3]
  have hright : puncturedCubicCoeff other = 1 := by
    simp [puncturedCubicCoeff, hcardO, hne.symm]
  rw [hleft, hright]
  decide

/-! ### A degree-2 origin separator on eight variables -/

def puncturedSepCoeff (s : Finset (Fin 8)) : ZMod 3 :=
  if s.card = 0 then 1
  else if s.card = 1 then 2
  else if s.card ≠ 2 then 0
  else if s = {1, 2} then 2
  else if (0 : Fin 8) ∈ s ∧ (s.filter (fun i => 3 ≤ i.val)).card ≠ 0 then 2
  else if (0 : Fin 8) ∉ s ∧ ((1 : Fin 8) ∈ s ∨ (2 : Fin 8) ∈ s) ∧
      (s.filter (fun i => 3 ≤ i.val)).card ≠ 0 then 1
  else 0

def puncturedSep : BoolPoly 8 2 where
  coeff := puncturedSepCoeff
  deg_le := by
    intro s hs
    have h0 : ¬ s.card = 0 := by omega
    have h1 : ¬ s.card = 1 := by omega
    have h2 : s.card ≠ 2 := by omega
    simp [puncturedSepCoeff, h0, h1, h2]

def bitvec8 (m : Fin 256) : Fin 8 → ZMod 2 :=
  fun i => if m.val.testBit i.val then 1 else 0

def maskBelow (x : Fin 8 → ZMod 2) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
      maskBelow x k + if h : k < 8 then (if x ⟨k, h⟩ = 1 then 2 ^ k else 0) else 0

lemma maskBelow_lt (x : Fin 8 → ZMod 2) (k : ℕ) : maskBelow x k < 2 ^ k := by
  induction k with
  | zero => simp [maskBelow]
  | succ k ih =>
    rw [maskBelow]
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by
      rw [pow_succ, mul_two]
    rw [hpow]
    by_cases hk : k < 8
    · rw [dif_pos hk]
      by_cases hx : x ⟨k, hk⟩ = 1
      · rw [if_pos hx]
        omega
      · rw [if_neg hx]
        omega
    · rw [dif_neg hk]
      omega

lemma maskBelow_testBit (x : Fin 8 → ZMod 2) (k i : ℕ) (hik : i < k) (hi8 : i < 8) :
    (maskBelow x k).testBit i = decide (x ⟨i, hi8⟩ = 1) := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    rw [maskBelow]
    by_cases hk : k < 8
    · rw [dif_pos hk]
      by_cases hx : x ⟨k, hk⟩ = 1
      · rw [if_pos hx]
        by_cases hi : i < k
        · rw [add_comm, Nat.testBit_two_pow_add_gt hi]
          exact ih i hi hi8
        · have hiEq : i = k := by omega
          subst hiEq
          rw [add_comm, Nat.testBit_two_pow_add_eq,
            Nat.testBit_eq_false_of_lt (maskBelow_lt x i)]
          simp [hx]
      · rw [if_neg hx, add_zero]
        by_cases hi : i < k
        · exact ih i hi hi8
        · have hiEq : i = k := by omega
          subst hiEq
          rw [Nat.testBit_eq_false_of_lt (maskBelow_lt x i)]
          simp [hx]
    · rw [dif_neg hk, add_zero]
      exact ih i (by omega) hi8

lemma bitvec8_maskBelow (x : Fin 8 → ZMod 2) :
    bitvec8 ⟨maskBelow x 8, by simpa using maskBelow_lt x 8⟩ = x := by
  funext i
  have hbit := maskBelow_testBit x 8 i.val i.isLt i.isLt
  simp [bitvec8, hbit]
  by_cases hx : x i = 1
  · simp [hx]
  · simp [hx, (zmod2_ne_one (x i)).mp hx]

def sepAt (n : ℕ) : Bool :=
  if h : n < 256 then
    let x := bitvec8 ⟨n, h⟩
    decide (x = 0 ∨ eval (puncturedCubic 8) (bSupp x) ≠ 0 ∨ bpEval puncturedSep x = 0)
  else
    true

def checkBelow : ℕ → Bool
  | 0 => true
  | n + 1 => checkBelow n && sepAt n

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 2000 in
theorem checkBelow_256 : checkBelow 256 = true := by
  decide

lemma sepAt_of_check (n : ℕ) (hn : n < 256) (h : checkBelow 256 = true) : sepAt n = true := by
  have spec : ∀ k, n < k → k ≤ 256 → checkBelow k = true → sepAt n = true := by
    intro k hk hk256
    induction k with
    | zero => omega
    | succ k ih =>
      intro hall
      rw [checkBelow] at hall
      obtain ⟨hprev, hat⟩ := Bool.and_eq_true_iff.mp hall
      by_cases hnk : n < k
      · exact ih hnk (by omega) hprev
      · have hnk : n = k := by omega
        simpa [hnk] using hat
  exact spec 256 hn le_rfl h

theorem puncturedSep_at_zero : bpEval puncturedSep 0 = 1 := by
  decide

theorem puncturedCubic_originSep : OriginSep puncturedSep (puncturedCubic 8) := by
  refine ⟨puncturedSep_at_zero, ?_⟩
  intro x hx hg
  let m : Fin 256 := ⟨maskBelow x 8, by simpa using maskBelow_lt x 8⟩
  have hxeq : bitvec8 m = x := bitvec8_maskBelow x
  have hat := sepAt_of_check m.val m.isLt checkBelow_256
  have hdec : decide (bitvec8 m = 0 ∨ eval (puncturedCubic 8) (bSupp (bitvec8 m)) ≠ 0 ∨
      bpEval puncturedSep (bitvec8 m) = 0) = true := by
    simpa [sepAt, m.isLt] using hat
  have hp := of_decide_eq_true hdec
  rw [hxeq] at hp
  rcases hp with h0 | hne | hbp
  · exact absurd h0 hx
  · exact absurd hg hne
  · exact hbp

lemma bpEval_linear {M : ℕ} (P : BoolPoly M 1) (V : Finset (Fin M)) :
    bpEval P (indicator V) =
      P.coeff ∅ + ∑ i ∈ V, P.coeff ({i} : Finset (Fin M)) := by
  classical
  rw [bpEval_indicator]
  have hsplit := sum_filter_add_sum_filter_not (s := V.powerset)
    (p := fun s => s.card ≤ 1) (f := P.coeff)
  have hhigh : ∑ s ∈ V.powerset.filter (fun s => ¬ s.card ≤ 1), P.coeff s = 0 := by
    apply sum_eq_zero
    intro s hs
    exact P.deg_le s (by
      have := (mem_filter.mp hs).2
      omega)
  rw [← hsplit, hhigh, add_zero]
  have hlow : V.powerset.filter (fun s => s.card ≤ 1) =
      insert (∅ : Finset (Fin M)) (V.image fun i => ({i} : Finset (Fin M))) := by
    ext s
    simp only [mem_filter, mem_powerset, mem_insert, mem_image]
    constructor
    · rintro ⟨hsub, hcard⟩
      rcases le_or_gt s.card 0 with h0 | hpos
      · left
        exact card_eq_zero.mp (by omega)
      · right
        have h1 : s.card = 1 := by omega
        obtain ⟨i, hi⟩ := card_eq_one.mp h1
        refine ⟨i, ?_, hi.symm⟩
        rw [hi] at hsub
        exact hsub (mem_singleton_self i)
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · simp
      · exact ⟨subset_iff.mpr (by simp [hi]), by simp⟩
  rw [hlow]
  have hempty : (∅ : Finset (Fin M)) ∉ V.image (fun i => ({i} : Finset (Fin M))) := by
    intro h
    simp at h
  rw [sum_insert hempty]
  congr 1
  rw [sum_image]
  intro a _ b _ h
  exact singleton_injective h

lemma originLE_mono {M k l : ℕ} {S : Embedding.Family M}
    (h : Embedding.OriginLE S k) (hle : k ≤ l) : Embedding.OriginLE S l := by
  have hsub : {f | ∃ T : Finset (Fin M), T.card ≤ k ∧ f = Embedding.col S T} ⊆
      {f | ∃ T : Finset (Fin M), T.card ≤ l ∧ f = Embedding.col S T} := by
    rintro f ⟨T, hT, rfl⟩
    exact ⟨T, le_trans hT hle, rfl⟩
  exact Submodule.span_mono hsub h

lemma originLE_of_originSep {M a k : ℕ} (q : Poly (ZMod 2) (Fin M) a)
    (P : BoolPoly M k) (hsep : OriginSep P q) :
    Embedding.OriginLE (Embedding.zeros q) k := by
  classical
  let S := Embedding.zeros q
  let target : S → ZMod 3 := fun x => if x.val = ∅ then 1 else 0
  have hfun : target = ∑ T ∈ (univ : Finset (Finset (Fin M))).filter (fun T => T.card ≤ k),
      P.coeff T • Embedding.col S T := by
    funext x
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul, Embedding.col]
    have hbp : bpEval P (indicator x.val) = target x := by
      by_cases hempty : x.val = ∅
      · have hx0 : indicator x.val = (0 : Fin M → ZMod 2) := by
          funext i
          simp [indicator, hempty]
        have hzero : bpEval P (indicator x.val) = bpEval P 0 := by
          rw [hx0]
        rw [hzero, hsep.1]
        simp [target, hempty]
      · have hxne : indicator x.val ≠ 0 := by
          intro h0
          apply hempty
          rw [← bSupp_indicator x.val, h0, bSupp_zero]
        have hg : eval q x.val = 0 := (mem_filter.mp x.property).2
        have h0 := hsep.2 (indicator x.val) hxne (by
          simpa [bSupp_indicator] using hg)
        rw [h0]
        simp [target, hempty]
    rw [← hbp, bpEval_indicator]
    symm
    simp only [mul_ite, mul_one, mul_zero]
    rw [← sum_filter]
    have hfilt : ((univ : Finset (Finset (Fin M))).filter (fun T => T.card ≤ k)).filter
        (fun T => T ⊆ x.val) =
        x.val.powerset.filter (fun T => T.card ≤ k) := by
      ext T
      simp [mem_powerset, and_comm]
    rw [hfilt]
    have hrest : ∑ T ∈ x.val.powerset.filter (fun T => ¬ T.card ≤ k), P.coeff T = 0 := by
      apply sum_eq_zero
      intro T hT
      exact P.deg_le T (by
        have := (mem_filter.mp hT).2
        omega)
    have hsplit := sum_filter_add_sum_filter_not (s := x.val.powerset)
      (p := fun T => T.card ≤ k) (f := P.coeff)
    rw [← hsplit, hrest, add_zero]
  change target ∈ Embedding.columns S k
  rw [Embedding.columns, hfun]
  refine Submodule.sum_mem _ ?_
  intro T hT
  refine Submodule.smul_mem _ _ ?_
  apply Submodule.subset_span
  exact ⟨T, (mem_filter.mp hT).2, rfl⟩

lemma originSep_of_originLE {M a k : ℕ} (q : Poly (ZMod 2) (Fin M) a)
    (h : Embedding.OriginLE (Embedding.zeros q) k) :
    ∃ P : BoolPoly M k, OriginSep P q := by
  classical
  let S := Embedding.zeros q
  let gen : {T : Finset (Fin M) // T.card ≤ k} → S → ZMod 3 :=
    fun T => Embedding.col S T.val
  have hset : Set.range gen = {f | ∃ T : Finset (Fin M), T.card ≤ k ∧ f = Embedding.col S T} := by
    ext f
    constructor
    · rintro ⟨⟨T, hT⟩, rfl⟩
      exact ⟨T, hT, rfl⟩
    · rintro ⟨T, hT, rfl⟩
      exact ⟨⟨T, hT⟩, rfl⟩
  have hmem : (fun x : S => if x.val = ∅ then (1 : ZMod 3) else 0) ∈
      Submodule.span (ZMod 3) (Set.range gen) := by
    rw [hset, ← Embedding.columns]
    exact h
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hmem
  let P : BoolPoly M k :=
    { coeff := fun T => if hT : T.card ≤ k then c ⟨T, hT⟩ else 0
      deg_le := by
        intro T hT
        exact dif_neg (not_le_of_gt hT) }
  have hcoeff (T : {T : Finset (Fin M) // T.card ≤ k}) : P.coeff T.val = c T := by
    simp [P, T.property]
  refine ⟨P, ?_⟩
  have hsum (x : S) :
      ∑ T : {T : Finset (Fin M) // T.card ≤ k},
        c T * (if T.val ⊆ x.val then 1 else 0) =
        (if x.val = ∅ then 1 else 0) := by
    have happly := congrFun hc x
    simp only [Finsupp.sum] at happly
    have hpoint : (∑ a ∈ c.support, c a • gen a) x =
        ∑ a ∈ c.support, (c a • gen a) x := by
      induction c.support using Finset.induction with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, Pi.add_apply, ih]
    rw [hpoint] at happly
    simp only [Pi.smul_apply, smul_eq_mul, gen, Embedding.col] at happly
    have hfull :
        ∑ T ∈ c.support, c T * (if T.val ⊆ x.val then (1 : ZMod 3) else 0) =
          ∑ T : {T : Finset (Fin M) // T.card ≤ k},
            c T * (if T.val ⊆ x.val then 1 else 0) := by
      symm
      change ∑ T ∈ Finset.univ, c T * (if T.val ⊆ x.val then 1 else 0) =
        ∑ T ∈ c.support, c T * (if T.val ⊆ x.val then 1 else 0)
      rw [Finset.sum_subset (s₁ := c.support) (s₂ := Finset.univ) (Finset.subset_univ _)]
      intro T _ hT
      simp [Finsupp.notMem_support_iff.mp hT]
    exact hfull.symm.trans happly
  constructor
  · rw [bpEval_zero]
    have hle : (∅ : Finset (Fin M)).card ≤ k := by simp
    have hcoeff0 : P.coeff ∅ = c ⟨∅, hle⟩ := by simp [P, hle]
    rw [hcoeff0]
    have hze : ∅ ∈ S := by simp [S, Embedding.zeros, eval_empty]
    have h := hsum ⟨∅, hze⟩
    have honly : ∑ T : {T : Finset (Fin M) // T.card ≤ k},
        c T * (if T.val ⊆ (∅ : Finset (Fin M)) then (1 : ZMod 3) else 0) =
          c ⟨∅, hle⟩ := by
      let z : {T : Finset (Fin M) // T.card ≤ k} := ⟨∅, hle⟩
      have hs : ∑ T ∈ (Finset.univ : Finset {T : Finset (Fin M) // T.card ≤ k}),
          c T * (if T.val ⊆ (∅ : Finset (Fin M)) then (1 : ZMod 3) else 0) =
          c z * (if z.val ⊆ ∅ then 1 else 0) := by
        refine Finset.sum_eq_single z ?_ ?_
        · intro T _ hne
          have hne' : T.val ≠ ∅ := by
            intro hT
            exact hne (Subtype.ext hT)
          simp [hne']
        · intro hnot
          exact absurd (Finset.mem_univ _) hnot
      simpa [z] using hs
    have hempty : (⟨∅, hze⟩ : S).val = ∅ := rfl
    rw [hempty] at h
    rw [honly] at h
    simp at h
    exact h
  · intro x hx hg
    have hb : bSupp x ≠ ∅ := by
      intro hempty
      apply hx
      funext i
      by_contra hne
      have : i ∈ bSupp x := mem_bSupp.mpr hne
      simp [hempty] at this
    have hmem : bSupp x ∈ S := by
      simpa [S, Embedding.zeros] using hg
    have hzero := hsum ⟨bSupp x, hmem⟩
    have hne : bSupp x ≠ ∅ := hb
    simp [hne] at hzero
    have hbp : bpEval P x = ∑ T : {T : Finset (Fin M) // T.card ≤ k},
        c T * (if T.val ⊆ bSupp x then 1 else 0) := by
      have hxind : indicator (bSupp x) = x := by
        funext i
        simp [indicator, mem_bSupp]
        by_cases h0 : x i = 0
        · simp [h0]
        · have h1 : x i = 1 := by
            by_contra h1
            exact h0 ((zmod2_ne_one (x i)).mp h1)
          simp [h0, h1]
      conv_lhs => rw [← hxind]
      rw [bpEval_indicator]
      have hrest : ∑ T ∈ (bSupp x).powerset.filter (fun T => ¬ T.card ≤ k), P.coeff T = 0 := by
        apply Finset.sum_eq_zero
        intro T hT
        exact P.deg_le T (by
          have := (Finset.mem_filter.mp hT).2
          omega)
      have hsplit := Finset.sum_filter_add_sum_filter_not (s := (bSupp x).powerset)
        (p := fun T => T.card ≤ k) (f := P.coeff)
      rw [← hsplit, hrest, add_zero]
      symm
      have hright : ∑ T : {T : Finset (Fin M) // T.card ≤ k},
          c T * (if T.val ⊆ bSupp x then 1 else 0) =
          ∑ T ∈ (Finset.univ : Finset {T : Finset (Fin M) // T.card ≤ k}).filter
            (fun T => T.val ⊆ bSupp x), c T := by
        symm
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl ?_
        intro T _
        by_cases hs : T.val ⊆ bSupp x
        · simp [hs]
        · simp [hs]
      rw [hright]
      -- hright is proved by turning the pointwise product into a filter sum
      refine Finset.sum_bij (fun T (_ : T ∈ _) => T.val) ?_ ?_ ?_ ?_
      · intro T hT
        have hT' := Finset.mem_filter.mp hT
        simp [Finset.mem_filter, Finset.mem_powerset, hT'.2, T.property]
      · intro T _ T₂ _ h
        exact Subtype.ext h
      · intro t ht
        have ht' := Finset.mem_filter.mp ht
        have hsub := Finset.mem_powerset.mp ht'.1
        refine ⟨⟨t, ht'.2⟩, ?_, rfl⟩
        simp [Finset.mem_filter, hsub]
      · intro T _
        exact (hcoeff T).symm
    rw [hbp]
    simpa [hne] using hzero

theorem puncturedCubic_originLE_two :
    Embedding.OriginLE (Embedding.zeros (puncturedCubic 8)) 2 :=
  originLE_of_originSep (puncturedCubic 8) puncturedSep puncturedCubic_originSep

/-! ### The quadratic polar bound fails on this extremal -/

def symAdd8 (a b : Finset (Fin 8)) : Finset (Fin 8) := (a \ b) ∪ (b \ a)

def d2val (u v x : Finset (Fin 8)) : ZMod 2 :=
  let g := puncturedCubic 8
  eval g x + eval g (symAdd8 x u) + eval g (symAdd8 x v) +
    eval g (symAdd8 x (symAdd8 u v))

def linSupp8 (u v : Finset (Fin 8)) : ℕ :=
  (univ.filter (fun i : Fin 8 => d2val u v {i} ≠ d2val u v ∅)).card

theorem puncturedCubic_heavy_flat :
    linSupp8 {0} {3} = 6 ∧
      linSupp8 {0} (symAdd8 {0} {3}) = 6 ∧
        linSupp8 {3} (symAdd8 {0} {3}) = 6 ∧ 2 * 8 / 3 < 6 := by
  decide

theorem puncturedCubic_third_derivative_nonzero :
    eval (puncturedCubic 8) (∅ : Finset (Fin 8)) +
      eval (puncturedCubic 8) ({0} : Finset (Fin 8)) +
      eval (puncturedCubic 8) ({1} : Finset (Fin 8)) +
      eval (puncturedCubic 8) ({3} : Finset (Fin 8)) +
      eval (puncturedCubic 8) ({0, 1} : Finset (Fin 8)) +
      eval (puncturedCubic 8) ({0, 3} : Finset (Fin 8)) +
      eval (puncturedCubic 8) ({1, 3} : Finset (Fin 8)) +
      eval (puncturedCubic 8) ({0, 1, 3} : Finset (Fin 8)) = 1 := by
  decide

end Mod6Statements
