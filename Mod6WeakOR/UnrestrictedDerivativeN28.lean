import Mod6WeakOR.E123N28
import Mod6WeakOR.VanishingEnlargement
import Mod6WeakOR.CoupledEquiv

/-!
# Unrestricted derivative origin degree at `N = 28`

For `q = e₁ + e₂ + e₃` and a weight-`2` shift `a`, the normalized derivative
`Dₐq` vanishes on every vector whose support meets `supp(a)` evenly and meets
the complementary `26` bits evenly. Fourteen disjoint coordinate pairs
therefore span a zero cube of dimension `14`. Every unrestricted `F₃` origin
separator of `Dₐq` has degree at least `14`, so the hard-shift set

```
S = { a | q(a) = 1 and o(Z(Dₐq)) ≥ 14 }
```

is nonempty. The argument uses the unrestricted origin degree: it never
averages a separator over `S_A × S_B`.
-/

open Finset

namespace Mod6Statements

/-- The weight-`2` shift supported on coordinates `0` and `1`. -/
def weightTwoShift : Fin 28 → ZMod 2 :=
  fun i => if i.val < 2 then 1 else 0

/-- Indicator of the `j`-th coordinate pair `{2j, 2j+1}`. -/
def pairVec28 (j : Fin 14) : Fin 28 → ZMod 2 :=
  fun i => if i.val / 2 = j.val then 1 else 0

lemma zmod2_eq_one_of_ne_zero {x : ZMod 2} (h : x ≠ 0) : x = 1 := by
  fin_cases x
  · exact (h rfl).elim
  · rfl

lemma zmod2_add_one_one : (1 + 1 : ZMod 2) = 0 := by decide

lemma pairIndex_div (j : Fin 14) :
    (2 * j.val) / 2 = j.val ∧ (2 * j.val + 1) / 2 = j.val := by
  constructor <;> omega

lemma pairVec28_ne_zero (j : Fin 14) : pairVec28 j ≠ 0 := by
  intro h
  let i : Fin 28 := ⟨2 * j.val, by have := j.isLt; omega⟩
  have hone : pairVec28 j i = 1 := by
    simp [pairVec28, i, (pairIndex_div j).1]
  have hzero : pairVec28 j i = 0 := by rw [h]; rfl
  exact absurd (hone.symm.trans hzero) (by decide)

lemma pairVec28_eq_one_iff (j : Fin 14) (i : Fin 28) :
    pairVec28 j i = 1 ↔ i.val / 2 = j.val := by
  simp [pairVec28]

lemma mem_pairVec28_bSupp (j : Fin 14) (i : Fin 28) :
    i ∈ bSupp (pairVec28 j) ↔ i.val / 2 = j.val := by
  rw [mem_bSupp]
  constructor
  · intro hi
    exact (pairVec28_eq_one_iff j i).mp (zmod2_eq_one_of_ne_zero hi)
  · intro hi
    have : pairVec28 j i = 1 := (pairVec28_eq_one_iff j i).mpr hi
    simp [this]

lemma pairVec28_disjoint {j k : Fin 14} (hjk : j ≠ k) :
    Disjoint (bSupp (pairVec28 j)) (bSupp (pairVec28 k)) := by
  refine disjoint_left.mpr ?_
  intro i hij hik
  have hj := (mem_pairVec28_bSupp j i).mp hij
  have hk := (mem_pairVec28_bSupp k i).mp hik
  exact hjk (Fin.ext (hj.symm.trans hk))

lemma pairVec28_bSupp_card (j : Fin 14) : (bSupp (pairVec28 j)).card = 2 := by
  classical
  let i0 : Fin 28 := ⟨2 * j.val, by have := j.isLt; omega⟩
  let i1 : Fin 28 := ⟨2 * j.val + 1, by have := j.isLt; omega⟩
  have hset : bSupp (pairVec28 j) = {i0, i1} := by
    ext i
    rw [mem_pairVec28_bSupp, mem_insert, mem_singleton]
    constructor
    · intro hdiv
      have hmod : i.val % 2 = 0 ∨ i.val % 2 = 1 := Nat.mod_two_eq_zero_or_one _
      rcases hmod with h0 | h1
      · left
        apply Fin.ext
        have := Nat.div_add_mod i.val 2
        simp [i0]
        omega
      · right
        apply Fin.ext
        have := Nat.div_add_mod i.val 2
        simp [i1]
        omega
    · intro h
      rcases h with h | h
      · subst h; exact (pairIndex_div j).1
      · subst h; exact (pairIndex_div j).2
  have hne : i0 ≠ i1 := by
    intro h
    have := congrArg Fin.val h
    simp [i0, i1] at this
  simp [hset, hne]

lemma bSupp_pairSum (T : Finset (Fin 14)) :
    bSupp (blockSum pairVec28 T) = T.biUnion (fun j => bSupp (pairVec28 j)) := by
  classical
  have hdisj : ∀ a b, a ≠ b → Disjoint (bSupp (pairVec28 a)) (bSupp (pairVec28 b)) :=
    fun a b hab => pairVec28_disjoint hab
  ext i
  constructor
  · intro hi
    have hne : blockSum pairVec28 T i ≠ 0 := (mem_bSupp).mp hi
    rw [blockSum_apply] at hne
    obtain ⟨j, hjT, hj⟩ : ∃ j ∈ T, pairVec28 j i ≠ 0 := by
      by_contra hnone
      apply hne
      refine sum_eq_zero ?_
      intro j hj
      by_contra hne'
      exact hnone ⟨j, hj, hne'⟩
    exact mem_biUnion.mpr ⟨j, hjT, (mem_bSupp).mpr hj⟩
  · intro hi
    obtain ⟨j, hjT, hij⟩ := mem_biUnion.mp hi
    have : blockSum pairVec28 T i = pairVec28 j i :=
      blockSum_single pairVec28 hdisj hjT hij
    have hone : pairVec28 j i = 1 :=
      zmod2_eq_one_of_ne_zero ((mem_bSupp).mp hij)
    rw [mem_bSupp, this, hone]
    decide

lemma bSupp_pairSum_card (T : Finset (Fin 14)) :
    (bSupp (blockSum pairVec28 T)).card = 2 * T.card := by
  classical
  rw [bSupp_pairSum, card_biUnion]
  · simp [pairVec28_bSupp_card, mul_comm]
  · intro a _ b _ hab
    exact pairVec28_disjoint hab

lemma pairSum_coord (T : Finset (Fin 14)) (i : Fin 28) :
    blockSum pairVec28 T i = if (⟨i.val / 2, Nat.div_lt_of_lt_mul (by
        have := i.isLt; omega)⟩ : Fin 14) ∈ T then 1 else 0 := by
  classical
  let j : Fin 14 := ⟨i.val / 2, Nat.div_lt_of_lt_mul (by have := i.isLt; omega)⟩
  have hdisj : ∀ a b, a ≠ b → Disjoint (bSupp (pairVec28 a)) (bSupp (pairVec28 b)) :=
    fun a b hab => pairVec28_disjoint hab
  by_cases hj : j ∈ T
  · have hi : i ∈ bSupp (pairVec28 j) := (mem_pairVec28_bSupp j i).mpr rfl
    have := blockSum_single pairVec28 hdisj hj hi
    simp [hj, this, pairVec28, j]
  · have hzero : blockSum pairVec28 T i = 0 := by
      rw [blockSum_apply]
      refine sum_eq_zero ?_
      intro k hk
      have hne : k ≠ j := fun h => hj (h ▸ hk)
      have : pairVec28 k i = 0 := by
        simp [pairVec28]
        intro hdiv
        exact hne (Fin.ext hdiv.symm)
      simp [this]
    have hj' : (⟨i.val / 2, Nat.div_lt_of_lt_mul (by have := i.isLt; omega)⟩ : Fin 14) ∉ T := by
      simpa [j] using hj
    simp [hj', hzero]

lemma pairSum_A_card (T : Finset (Fin 14)) :
    ((bSupp (blockSum pairVec28 T)).filter (fun i : Fin 28 => i.val < 2)).card =
      if (0 : Fin 14) ∈ T then 2 else 0 := by
  classical
  let i0 : Fin 28 := ⟨0, by decide⟩
  let i1 : Fin 28 := ⟨1, by decide⟩
  have h0div : i0.val / 2 = 0 := by decide
  have h1div : i1.val / 2 = 0 := by decide
  by_cases h0 : (0 : Fin 14) ∈ T
  · have hi0 : i0 ∈ bSupp (blockSum pairVec28 T) := by
      rw [mem_bSupp, pairSum_coord]
      simp [h0div, h0]
    have hi1 : i1 ∈ bSupp (blockSum pairVec28 T) := by
      rw [mem_bSupp, pairSum_coord]
      simp [h1div, h0]
    have hset :
        (bSupp (blockSum pairVec28 T)).filter (fun i : Fin 28 => i.val < 2) =
          {i0, i1} := by
      ext i
      simp only [mem_filter, mem_insert, mem_singleton]
      constructor
      · intro ⟨_, hlt⟩
        have : i.val = 0 ∨ i.val = 1 := by omega
        rcases this with h | h
        · left; exact Fin.ext h
        · right; exact Fin.ext h
      · intro h
        rcases h with h | h <;> subst h
        · exact ⟨hi0, by decide⟩
        · exact ⟨hi1, by decide⟩
    have hne : i0 ≠ i1 := by decide
    have hcard : ({i0, i1} : Finset (Fin 28)).card = 2 := by simp [hne]
    have hpred : (fun i : Fin 28 => i.val < 2) = fun i => i.val ≤ 1 := by
      funext i
      exact propext Nat.lt_succ_iff
    rw [ite_eq_left h0, hset]
    exact hcard
  · have hempty :
        (bSupp (blockSum pairVec28 T)).filter (fun i : Fin 28 => i.val < 2) = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr ?_
      intro i hi
      have hlt : i.val < 2 := (mem_filter.mp hi).2
      have hmem : i ∈ bSupp (blockSum pairVec28 T) := (mem_filter.mp hi).1
      have hdiv : i.val / 2 = 0 := Nat.div_eq_of_lt hlt
      rw [mem_bSupp, pairSum_coord] at hmem
      have hj : (⟨i.val / 2, Nat.div_lt_of_lt_mul (by have := i.isLt; omega)⟩ : Fin 14) =
          0 := Fin.ext hdiv
      simp [hj, h0] at hmem
    have hpred : (fun i : Fin 28 => i.val < 2) = fun i => i.val ≤ 1 := by
      funext i
      exact propext Nat.lt_succ_iff
    rw [ite_eq_right h0, hempty]
    exact card_empty

lemma weightTwoShift_eq_pairVec : weightTwoShift = pairVec28 0 := by
  funext i
  simp only [weightTwoShift, pairVec28]
  by_cases h : i.val < 2
  · have : i.val / 2 = 0 := Nat.div_eq_of_lt h
    simp [h, this]
  · have hdiv : ¬ i.val / 2 = 0 := by
      intro h0
      rcases (Nat.div_eq_zero_iff).mp h0 with h2 | hlt
      · exact (by decide : (2 : ℕ) ≠ 0) h2
      · exact h hlt
    simp [h, hdiv]

lemma weightTwoShift_card : (bSupp weightTwoShift).card = 2 := by
  rw [weightTwoShift_eq_pairVec, pairVec28_bSupp_card]

lemma polyEval_e1e2e3_card {N : ℕ} (x : Fin N → ZMod 2) :
    polyEval (e1e2e3 N) x = if (bSupp x).card % 4 = 0 then 0 else 1 := by
  have hq : eval (e1e2e3 N) (bSupp x) =
      if (bSupp x).card % 4 = 0 then 0 else 1 := by
    rw [eval_e1PlusE2PlusE3 (e1e2e3_is N)]
  simpa [polyEval, bSupp_eq_quadSupport] using hq

lemma polyEval_e1e2e3_weightTwoShift :
    polyEval (e1e2e3 28) weightTwoShift = 1 := by
  rw [polyEval_e1e2e3_card, weightTwoShift_card]
  decide

lemma pairSum_add_shift (T : Finset (Fin 14)) (i : Fin 28) :
    (blockSum pairVec28 T + weightTwoShift) i =
      if i.val < 2 then blockSum pairVec28 T i + 1
      else blockSum pairVec28 T i := by
  simp [weightTwoShift]
  split_ifs <;> simp

lemma pairSum_add_shift_card (T : Finset (Fin 14)) :
    (bSupp (blockSum pairVec28 T + weightTwoShift)).card =
      if (0 : Fin 14) ∈ T then
        (bSupp (blockSum pairVec28 T)).card - 2
      else
        (bSupp (blockSum pairVec28 T)).card + 2 := by
  classical
  let x := blockSum pairVec28 T
  let i0 : Fin 28 := ⟨0, by decide⟩
  let i1 : Fin 28 := ⟨1, by decide⟩
  have hA := pairSum_A_card T
  by_cases h0 : (0 : Fin 14) ∈ T
  · have hx0 : x i0 = 1 := by
      simp [x, pairSum_coord, i0, h0]
    have hx1 : x i1 = 1 := by
      simp [x, pairSum_coord, i1, h0]
    have hsupp :
        bSupp (x + weightTwoShift) =
          (bSupp x).filter (fun i : Fin 28 => ¬ i.val < 2) := by
      ext i
      constructor
      · intro hi
        have hne : (x + weightTwoShift) i ≠ 0 := (mem_bSupp).mp hi
        by_cases hlt : i.val < 2
        · have : i = i0 ∨ i = i1 := by
            have : i.val = 0 ∨ i.val = 1 := by omega
            rcases this with h | h
            · left; exact Fin.ext h
            · right; exact Fin.ext h
          rcases this with h | h <;> subst h
          · have hzero : (x + weightTwoShift) i0 = 0 := by
              have hlt0 : i0.val < 2 := by decide
              rw [pairSum_add_shift, ite_eq_left hlt0]
              simpa [x] using (show blockSum pairVec28 T i0 + 1 = 0 by
                rw [show blockSum pairVec28 T i0 = 1 from hx0, zmod2_add_one_one])
            exact (hne hzero).elim
          · have hzero : (x + weightTwoShift) i1 = 0 := by
              have hlt1 : i1.val < 2 := by decide
              rw [pairSum_add_shift, ite_eq_left hlt1]
              simpa [x] using (show blockSum pairVec28 T i1 + 1 = 0 by
                rw [show blockSum pairVec28 T i1 = 1 from hx1, zmod2_add_one_one])
            exact (hne hzero).elim
        · refine mem_filter.mpr ⟨?_, hlt⟩
          have heq : (x + weightTwoShift) i = x i := by
            rw [pairSum_add_shift, ite_eq_right hlt]
          exact (mem_bSupp).mpr (heq ▸ hne)
      · intro hi
        have hlt : ¬ i.val < 2 := (mem_filter.mp hi).2
        have hxne : x i ≠ 0 := (mem_bSupp).mp (mem_filter.mp hi).1
        refine (mem_bSupp).mpr ?_
        have heq : (x + weightTwoShift) i = x i := by
          rw [pairSum_add_shift, ite_eq_right hlt]
        simpa [heq] using hxne
    have hA2 : ((bSupp x).filter (fun i : Fin 28 => i.val < 2)).card = 2 := by
      simpa [x, h0] using hA
    have hsplit :=
      card_filter_add_card_filter_not (s := bSupp x) (p := fun i : Fin 28 => i.val < 2)
    have hcard :
        ((bSupp x).filter (fun i : Fin 28 => ¬ i.val < 2)).card =
          (bSupp x).card - 2 := by
      omega
    have hgoal :
        (bSupp (blockSum pairVec28 T + weightTwoShift)).card =
          (bSupp (blockSum pairVec28 T)).card - 2 := by
      simpa [x] using (hsupp ▸ hcard)
    simpa [h0] using hgoal
  · have hx0 : x i0 = 0 := by
      simp [x, pairSum_coord, i0, h0]
    have hx1 : x i1 = 0 := by
      simp [x, pairSum_coord, i1, h0]
    have hnot0 : i0 ∉ bSupp x := by
      simp [mem_bSupp, hx0]
    have hnot1 : i1 ∉ bSupp x := by
      simp [mem_bSupp, hx1]
    have hsupp :
        bSupp (x + weightTwoShift) = bSupp x ∪ {i0, i1} := by
      ext i
      constructor
      · intro hi
        have hne : (x + weightTwoShift) i ≠ 0 := (mem_bSupp).mp hi
        by_cases hlt : i.val < 2
        · have : i = i0 ∨ i = i1 := by
            have : i.val = 0 ∨ i.val = 1 := by omega
            rcases this with h | h
            · left; exact Fin.ext h
            · right; exact Fin.ext h
          rcases this with h | h <;> subst h
          · exact mem_union_right _ (by simp)
          · exact mem_union_right _ (by simp)
        · refine mem_union_left _ ?_
          have heq : (x + weightTwoShift) i = x i := by
            rw [pairSum_add_shift, ite_eq_right hlt]
          exact (mem_bSupp).mpr (heq ▸ hne)
      · intro hi
        rcases mem_union.mp hi with hx | hp
        · have hlt : ¬ i.val < 2 := by
            intro hlt
            have : i = i0 ∨ i = i1 := by
              have : i.val = 0 ∨ i.val = 1 := by omega
              rcases this with h | h
              · left; exact Fin.ext h
              · right; exact Fin.ext h
            rcases this with h | h <;> subst h
            · exact hnot0 hx
            · exact hnot1 hx
          have hxne : x i ≠ 0 := (mem_bSupp).mp hx
          refine (mem_bSupp).mpr ?_
          have heq : (x + weightTwoShift) i = x i := by
            rw [pairSum_add_shift, ite_eq_right hlt]
          simpa [heq] using hxne
        · simp only [mem_insert, mem_singleton] at hp
          rcases hp with h | h <;> subst h
          · refine (mem_bSupp).mpr ?_
            have hlt0 : i0.val < 2 := by decide
            rw [pairSum_add_shift, ite_eq_left hlt0]
            simpa [x] using (show blockSum pairVec28 T i0 + 1 ≠ 0 by
              rw [show blockSum pairVec28 T i0 = 0 from hx0]; decide)
          · refine (mem_bSupp).mpr ?_
            have hlt1 : i1.val < 2 := by decide
            rw [pairSum_add_shift, ite_eq_left hlt1]
            simpa [x] using (show blockSum pairVec28 T i1 + 1 ≠ 0 by
              rw [show blockSum pairVec28 T i1 = 0 from hx1]; decide)
    have hdisj : Disjoint (bSupp x) ({i0, i1} : Finset (Fin 28)) := by
      refine disjoint_left.mpr ?_
      intro i hi hpair
      simp only [mem_insert, mem_singleton] at hpair
      rcases hpair with h | h <;> subst h
      · exact hnot0 hi
      · exact hnot1 hi
    have hne : i0 ≠ i1 := by decide
    have hcard2 : ({i0, i1} : Finset (Fin 28)).card = 2 := by simp [hne]
    have hcu := card_union_of_disjoint hdisj
    have hgoal :
        (bSupp (blockSum pairVec28 T + weightTwoShift)).card =
          (bSupp (blockSum pairVec28 T)).card + 2 := by
      change (bSupp (x + weightTwoShift)).card = (bSupp x).card + 2
      rw [hsupp, hcu, hcard2]
    simpa [h0] using hgoal

lemma even_mod_four_of_even {n : ℕ} (h : Even n) : n % 4 = 0 ∨ n % 4 = 2 := by
  obtain ⟨k, hk⟩ := h
  omega

lemma deriv_weightTwo_pairSum_zero (T : Finset (Fin 14)) :
    polyEval (derivPoly (e1e2e3 28) weightTwoShift) (blockSum pairVec28 T) = 0 := by
  rw [polyEval_derivPoly, polyEval_e1e2e3_weightTwoShift]
  let x := blockSum pairVec28 T
  have hcard : (bSupp x).card = 2 * T.card := bSupp_pairSum_card T
  have hxeven : Even (bSupp x).card := by
    rw [hcard]
    exact even_two_mul _
  have hshift := pairSum_add_shift_card T
  rw [polyEval_e1e2e3_card (x + weightTwoShift), polyEval_e1e2e3_card x]
  by_cases h0 : (0 : Fin 14) ∈ T
  · have hxa : (bSupp (x + weightTwoShift)).card = (bSupp x).card - 2 := by
      simpa [x, h0] using hshift
    have hge : 2 ≤ (bSupp x).card := by
      have hA : ((bSupp x).filter (fun i : Fin 28 => i.val < 2)).card = 2 := by
        simpa [x, h0] using pairSum_A_card T
      exact (hA ▸ card_filter_le (bSupp x) _)
    rw [hxa]
    rcases even_mod_four_of_even hxeven with hmod | hmod
    · have hmod' : ((bSupp x).card - 2) % 4 = 2 := by omega
      simp [hmod, hmod']
      decide
    · have hmod' : ((bSupp x).card - 2) % 4 = 0 := by omega
      simp [hmod, hmod']
      decide
  · have hxa : (bSupp (x + weightTwoShift)).card = (bSupp x).card + 2 := by
      simpa [x, h0] using hshift
    rw [hxa]
    rcases even_mod_four_of_even hxeven with hmod | hmod
    · have hmod' : ((bSupp x).card + 2) % 4 = 2 := by omega
      simp [hmod, hmod']
      decide
    · have hmod' : ((bSupp x).card + 2) % 4 = 0 := by omega
      simp [hmod, hmod']
      decide

/-- Every unrestricted origin separator of the weight-`2` derivative of
`e₁ + e₂ + e₃` at `N = 28` has degree at least `14`. -/
theorem e1e2e3_weightTwo_deriv_separator_degree_ge_fourteen {d : ℕ}
    (P : BoolPoly 28 d)
    (hsep : F3Sep P (derivPoly (e1e2e3 28) weightTwoShift)) : 14 ≤ d :=
  disjoint_zero_subcube_o_ge pairVec28 pairVec28_ne_zero
    (fun _ _ hjk => pairVec28_disjoint hjk)
    (derivPoly (e1e2e3 28) weightTwoShift)
    deriv_weightTwo_pairSum_zero P hsep

theorem e1e2e3_weightTwo_deriv_originDegree_ge_fourteen :
    14 ≤ CoupledEquiv.originDegree (derivPoly (e1e2e3 28) weightTwoShift) := by
  obtain ⟨P, hP⟩ :=
    CoupledEquiv.originDegree_spec (derivPoly (e1e2e3 28) weightTwoShift)
  exact e1e2e3_weightTwo_deriv_separator_degree_ge_fourteen P
    (f3Sep_of_originSep hP)

theorem e1e2e3_weightTwo_deriv_originDegree_gt_thirteen :
    13 < CoupledEquiv.originDegree (derivPoly (e1e2e3 28) weightTwoShift) :=
  Nat.lt_of_succ_le e1e2e3_weightTwo_deriv_originDegree_ge_fourteen

/-- Dual form: a pointed `F₃` certificate through degree `13` on the
weight-`2` derivative zeros. -/
theorem e1e2e3_weightTwo_deriv_certificate28 :
    ∃ μ, OriginSeparator.Certificate
      (derivPoly (e1e2e3 28) weightTwoShift) 13 μ :=
  (CoupledEquiv.lt_originDegree_iff_certificate
      (derivPoly (e1e2e3 28) weightTwoShift) 13).mp
    e1e2e3_weightTwo_deriv_originDegree_gt_thirteen

/-- The unrestricted hard-shift set is nonempty at `N = 28`: the weight-`2`
shift is positive and its derivative origin degree is at least `14`. -/
theorem e1e2e3_unrestricted_hardShift_nonempty_N28 :
    polyEval (e1e2e3 28) weightTwoShift = 1 ∧
      14 ≤ CoupledEquiv.originDegree (derivPoly (e1e2e3 28) weightTwoShift) :=
  ⟨polyEval_e1e2e3_weightTwoShift,
    e1e2e3_weightTwo_deriv_originDegree_ge_fourteen⟩

end Mod6Statements
