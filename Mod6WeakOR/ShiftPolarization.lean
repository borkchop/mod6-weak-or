import Mod6WeakOR.Basic

open Finset

namespace Mod6Statements

/-! ## Flat-hitting bound on the origin-separator degree -/

def bSupp {M : ℕ} (x : Fin M → ZMod 2) : Finset (Fin M) :=
  Finset.univ.filter (fun i => x i ≠ 0)

lemma mem_bSupp {M : ℕ} {x : Fin M → ZMod 2} {i : Fin M} :
    i ∈ bSupp x ↔ x i ≠ 0 := by
  simp [bSupp]

/-- Multilinear polynomial over `ZMod 3` of degree at most `d`. The constant
term is allowed. -/
structure BoolPoly (M d : ℕ) where
  coeff : Finset (Fin M) → ZMod 3
  deg_le : ∀ s : Finset (Fin M), d < s.card → coeff s = 0

def bpEval {M d : ℕ} (P : BoolPoly M d) (x : Fin M → ZMod 2) : ZMod 3 :=
  ∑ s ∈ (bSupp x).powerset, P.coeff s

def indicator {M : ℕ} (s : Finset (Fin M)) : Fin M → ZMod 2 :=
  fun i => if i ∈ s then 1 else 0

lemma bSupp_indicator {M : ℕ} (s : Finset (Fin M)) : bSupp (indicator s) = s := by
  ext i
  simp [bSupp, indicator]

lemma bpEval_indicator {M d : ℕ} (P : BoolPoly M d) (s : Finset (Fin M)) :
    bpEval P (indicator s) = ∑ t ∈ s.powerset, P.coeff t := by
  simp [bpEval, bSupp_indicator]

lemma coeff_eq_eval_sub {M d : ℕ} (P : BoolPoly M d) (s : Finset (Fin M)) :
    P.coeff s =
      bpEval P (indicator s) - ∑ t ∈ s.powerset.erase s, P.coeff t := by
  have hmem : s ∈ s.powerset := Finset.mem_powerset_self s
  have hnot : s ∉ s.powerset.erase s := Finset.notMem_erase s _
  have hinsert : insert s (s.powerset.erase s) = s.powerset := Finset.insert_erase hmem
  have hsplit := Finset.sum_insert (f := P.coeff) (s := s.powerset.erase s) hnot
  rw [hinsert] at hsplit
  rw [bpEval_indicator, hsplit]
  exact (add_sub_cancel_right (P.coeff s)
    (∑ t ∈ s.powerset.erase s, P.coeff t)).symm

theorem coeff_eq_zero_of_bpEval_eq_zero {M d : ℕ} (P : BoolPoly M d)
    (h : ∀ x, bpEval P x = 0) (s : Finset (Fin M)) : P.coeff s = 0 := by
  classical
  refine Finset.strongInductionOn s ?_
  intro s ih
  rw [coeff_eq_eval_sub, h]
  simp only [zero_sub, neg_eq_zero]
  apply Finset.sum_eq_zero
  intro t ht
  have hsub : t ⊆ s := Finset.mem_powerset.mp (Finset.mem_of_mem_erase ht)
  have hne : t ≠ s := Finset.ne_of_mem_erase ht
  exact ih t (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)

def partA {M d : ℕ} (P : BoolPoly M d) (i : Fin M) : BoolPoly M d where
  coeff s := if i ∈ s then 0 else P.coeff s
  deg_le := by
    intro s hs
    by_cases hi : i ∈ s <;> simp [hi, P.deg_le s hs]

def partB {M d : ℕ} (P : BoolPoly M d) (i : Fin M) : BoolPoly M d where
  coeff s := if i ∈ s then 0 else P.coeff (insert i s)
  deg_le := by
    intro s hs
    by_cases hi : i ∈ s
    · simp [hi]
    · simp [hi, P.deg_le _ (by rw [Finset.card_insert_of_notMem hi]; omega)]

lemma partB_of_mem {M d : ℕ} (P : BoolPoly M d) {i : Fin M} {s : Finset (Fin M)}
    (hi : i ∈ s) :
    (partB P i).coeff (s.erase i) = P.coeff s := by
  have hne : i ∉ s.erase i := Finset.notMem_erase i s
  simp [partB, hne, Finset.insert_erase hi]

lemma partB_deg_succ {M d : ℕ} (P : BoolPoly M (d + 1)) (i : Fin M)
    {s : Finset (Fin M)} (hs : d < s.card) :
    (partB P i).coeff s = 0 := by
  by_cases hi : i ∈ s
  · simp [partB, hi]
  · simp [partB, hi, P.deg_le _ (by rw [Finset.card_insert_of_notMem hi]; omega)]

def partBSucc {M d : ℕ} (P : BoolPoly M (d + 1)) (i : Fin M) : BoolPoly M d where
  coeff := (partB P i).coeff
  deg_le := fun _ hs => partB_deg_succ P i hs

lemma bpEval_partBSucc {M d : ℕ} (P : BoolPoly M (d + 1)) (i : Fin M) (x) :
    bpEval (partBSucc P i) x = bpEval (partB P i) x := rfl

lemma disjoint_insert_image {ι : Type} [DecidableEq ι] (i : ι) {rest : Finset ι}
    (hni : i ∉ rest) :
    Disjoint rest.powerset (rest.powerset.image (insert i)) := by
  rw [Finset.disjoint_left]
  intro s hs him
  obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp him
  exact hni ((Finset.mem_powerset.mp hs) (Finset.mem_insert_self _ _))

lemma insert_image_inj {ι : Type} [DecidableEq ι] (i : ι) {rest : Finset ι}
    (hni : i ∉ rest) {s t : Finset ι}
    (hs : s ∈ rest.powerset) (ht : t ∈ rest.powerset)
    (hst : insert i s = insert i t) : s = t := by
  have his : i ∉ s := fun h => hni ((Finset.mem_powerset.mp hs) h)
  have hit : i ∉ t := fun h => hni ((Finset.mem_powerset.mp ht) h)
  have := congrArg (fun u : Finset ι => Finset.erase u i) hst
  simpa [Finset.erase_insert his, Finset.erase_insert hit] using this

lemma supp_eq_insert_erase {M : ℕ} {x : Fin M → ZMod 2} {i : Fin M} (hx : x i ≠ 0) :
    bSupp x = insert i ((bSupp x).erase i) := by
  ext j
  by_cases hj : j = i
  · subst hj
    simp [mem_bSupp, hx]
  · simp [mem_bSupp, hj]

lemma bpEval_split {M d : ℕ} (P : BoolPoly M d) (i : Fin M) (x : Fin M → ZMod 2) :
    bpEval P x =
      bpEval (partA P i) x + if x i = 0 then 0 else bpEval (partB P i) x := by
  classical
  by_cases hxi : x i = 0
  · have hi : i ∉ bSupp x := by simpa [mem_bSupp] using hxi
    simp only [hxi, ite_true, add_zero]
    unfold bpEval
    refine Finset.sum_congr rfl ?_
    intro s hs
    have his : i ∉ s := fun h => hi ((Finset.mem_powerset.mp hs) h)
    simp [partA, his]
  · set rest := (bSupp x).erase i
    have hni : i ∉ rest := Finset.notMem_erase _ _
    have hsupp := supp_eq_insert_erase hxi
    have hdisj := disjoint_insert_image i hni
    have hP : bpEval P x =
        (∑ s ∈ rest.powerset, P.coeff s) +
          ∑ s ∈ rest.powerset, P.coeff (insert i s) := by
      unfold bpEval
      rw [hsupp, Finset.powerset_insert, Finset.sum_union hdisj]
      congr 1
      exact Finset.sum_image (fun s hs t ht hst =>
        insert_image_inj i hni hs ht hst)
    have hA : bpEval (partA P i) x = ∑ s ∈ rest.powerset, P.coeff s := by
      unfold bpEval
      rw [hsupp, Finset.powerset_insert, Finset.sum_union hdisj]
      have hzero : ∑ s ∈ rest.powerset.image (insert i), (partA P i).coeff s = 0 := by
        refine Finset.sum_eq_zero ?_
        intro s hs
        obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hs
        simp [partA]
      rw [hzero, add_zero]
      refine Finset.sum_congr rfl ?_
      intro s hs
      have his : i ∉ s := fun h => hni ((Finset.mem_powerset.mp hs) h)
      simp [partA, his]
    have hB : bpEval (partB P i) x = ∑ s ∈ rest.powerset, P.coeff (insert i s) := by
      unfold bpEval
      rw [hsupp, Finset.powerset_insert, Finset.sum_union hdisj]
      have hzero : ∑ s ∈ rest.powerset.image (insert i), (partB P i).coeff s = 0 := by
        refine Finset.sum_eq_zero ?_
        intro s hs
        obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hs
        simp [partB]
      rw [hzero, add_zero]
      refine Finset.sum_congr rfl ?_
      intro s hs
      have his : i ∉ s := fun h => hni ((Finset.mem_powerset.mp hs) h)
      simp [partB, his]
    rw [hP, hA, hB]
    simp [hxi]

lemma part_eval_erase {M d : ℕ} (_P : BoolPoly M d) (i : Fin M)
    (C : BoolPoly M d) (hC : ∀ s, i ∈ s → C.coeff s = 0) (y : Fin M → ZMod 2) :
    bpEval C y = ∑ s ∈ ((bSupp y).erase i).powerset, C.coeff s := by
  classical
  set rest := (bSupp y).erase i
  unfold bpEval
  by_cases hy : i ∈ bSupp y
  · have hni : i ∉ rest := Finset.notMem_erase _ _
    have hsupp : bSupp y = insert i rest := supp_eq_insert_erase (by simpa [mem_bSupp] using hy)
    have hdisj := disjoint_insert_image i hni
    rw [hsupp, Finset.powerset_insert, Finset.sum_union hdisj]
    have hzero : ∑ s ∈ rest.powerset.image (insert i), C.coeff s = 0 := by
      refine Finset.sum_eq_zero ?_
      intro s hs
      obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hs
      exact hC _ (Finset.mem_insert_self _ _)
    rw [hzero, add_zero]
  · have herase : (bSupp y).erase i = bSupp y := by
      ext j
      simp only [Finset.mem_erase, mem_bSupp]
      constructor
      · exact And.right
      · intro hj
        refine ⟨?_, hj⟩
        intro hji
        subst hji
        exact hy (by simpa [mem_bSupp] using hj)
    simp [herase, rest]

lemma partB_coeff_has_i {M d : ℕ} (P : BoolPoly M d) (i : Fin M) {s}
    (hi : i ∈ s) : (partB P i).coeff s = 0 := by
  simp [partB, hi]

lemma partA_coeff_has_i {M d : ℕ} (P : BoolPoly M d) (i : Fin M) {s}
    (hi : i ∈ s) : (partA P i).coeff s = 0 := by
  simp [partA, hi]

lemma erase_bSupp_flip {M : ℕ} (x : Fin M → ZMod 2) (i : Fin M) :
    (bSupp (Function.update x i (x i + 1))).erase i = (bSupp x).erase i := by
  ext j
  simp only [Finset.mem_erase, mem_bSupp, Function.update]
  by_cases hj : j = i
  · subst hj
    simp
  · simp [hj]

lemma partB_eval_flip {M d : ℕ} (P : BoolPoly M d) (i : Fin M) (x : Fin M → ZMod 2) :
    bpEval (partB P i) (Function.update x i (x i + 1)) = bpEval (partB P i) x := by
  rw [part_eval_erase P i (partB P i) (fun _ hi => partB_coeff_has_i P i hi),
    part_eval_erase P i (partB P i) (fun _ hi => partB_coeff_has_i P i hi),
    erase_bSupp_flip x i]

lemma partA_eval_flip {M d : ℕ} (P : BoolPoly M d) (i : Fin M) (x : Fin M → ZMod 2) :
    bpEval (partA P i) (Function.update x i (x i + 1)) = bpEval (partA P i) x := by
  rw [part_eval_erase P i (partA P i) (fun _ hi => partA_coeff_has_i P i hi),
    part_eval_erase P i (partA P i) (fun _ hi => partA_coeff_has_i P i hi),
    erase_bSupp_flip x i]

def nzSet {M d : ℕ} (P : BoolPoly M d) : Finset (Fin M → ZMod 2) :=
  Finset.univ.filter (fun x => bpEval P x ≠ 0)

lemma card_bool (M : ℕ) : Fintype.card (Fin M → ZMod 2) = 2 ^ M := by
  simp [Fintype.card_fun, ZMod.card]

lemma nz_card_of_everywhere {M d : ℕ} (P : BoolPoly M d) (h : ∀ x, bpEval P x ≠ 0) :
    (nzSet P).card = 2 ^ M := by
  classical
  have : nzSet P = Finset.univ := by
    ext x
    simp [nzSet, h x]
  simp [this, card_bool]

theorem bp_nonzero_card : ∀ d M (P : BoolPoly M d),
    (∃ x, bpEval P x ≠ 0) → 2 ^ (M - d) ≤ (nzSet P).card
  | 0, M, P, hP => by
      classical
      have hconst : ∀ x, bpEval P x = P.coeff ∅ := by
        intro x
        unfold bpEval
        have hterms : ∀ s ∈ (bSupp x).powerset, P.coeff s =
            if s = ∅ then P.coeff ∅ else 0 := by
          intro s hs
          by_cases hs0 : s = ∅
          · simp [hs0]
          · have hpos : 0 < s.card :=
              Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp hs0)
            simp [hs0, P.deg_le s (by omega)]
        rw [Finset.sum_congr rfl hterms]
        rw [Finset.sum_ite_eq' (bSupp x).powerset ∅ (fun _ => P.coeff ∅)]
        simp
      obtain ⟨x, hx⟩ := hP
      have hc : P.coeff ∅ ≠ 0 := by rwa [hconst] at hx
      have hall : ∀ y, bpEval P y ≠ 0 := by intro y; rwa [hconst]
      rw [nz_card_of_everywhere P hall]
      exact Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le M 0)
  | d + 1, M, P, hP => by
      classical
      by_cases hAll : ∀ i : Fin M, ∀ x, bpEval (partB P i) x = 0
      · have hconst : ∀ x, bpEval P x = P.coeff ∅ := by
          intro x
          unfold bpEval
          have hterms : ∀ s ∈ (bSupp x).powerset, P.coeff s =
              if s = ∅ then P.coeff ∅ else 0 := by
            intro s hs
            by_cases hs0 : s = ∅
            · simp [hs0]
            · obtain ⟨i, hi⟩ := Finset.ne_empty_iff_nonempty.mp hs0
              have hzero :=
                coeff_eq_zero_of_bpEval_eq_zero (partB P i) (hAll i) (s.erase i)
              rw [partB_of_mem P hi] at hzero
              simp [hs0, hzero]
          rw [Finset.sum_congr rfl hterms]
          rw [Finset.sum_ite_eq' (bSupp x).powerset ∅ (fun _ => P.coeff ∅)]
          simp
        obtain ⟨_, hx⟩ := hP
        have hall : ∀ y, bpEval P y ≠ 0 := by
          intro y
          have hc : P.coeff ∅ ≠ 0 := by rwa [hconst] at hx
          rwa [hconst]
        rw [nz_card_of_everywhere P hall]
        exact Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le _ _)
      · push Not at hAll
        obtain ⟨i, hi⟩ := hAll
        obtain ⟨xB, hxB⟩ := hi
        have hIH := bp_nonzero_card d M (partBSucc P i)
          ⟨xB, by simpa [bpEval_partBSucc] using hxB⟩
        let flip : (Fin M → ZMod 2) → Fin M → ZMod 2 :=
          fun y => Function.update y i (y i + 1)
        let S0 := Finset.univ.filter
          (fun y : Fin M → ZMod 2 => y i = 0 ∧ bpEval (partB P i) y ≠ 0)
        let S1 := Finset.univ.filter
          (fun y : Fin M → ZMod 2 => y i = 1 ∧ bpEval (partB P i) y ≠ 0)
        have hdisj : Disjoint S0 S1 := by
          rw [Finset.disjoint_left]
          intro y hy hy1
          have h0 : y i = 0 := (Finset.mem_filter.mp hy).2.1
          have h1 : y i = 1 := (Finset.mem_filter.mp hy1).2.1
          exact absurd (h0.symm.trans h1) (by decide)
        have hmemB {y : Fin M → ZMod 2} :
            y ∈ nzSet (partBSucc P i) ↔ bpEval (partB P i) y ≠ 0 := by
          simp only [nzSet]
          rw [Finset.mem_filter, bpEval_partBSucc]
          simp
        have hunion : nzSet (partBSucc P i) = S0 ∪ S1 := by
          ext y
          constructor
          · intro hy
            have hB : bpEval (partB P i) y ≠ 0 := hmemB.mp hy
            by_cases hyi : y i = 0
            · exact Finset.mem_union.mpr
                (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hyi, hB⟩))
            · have hy1 : y i = 1 := by
                have h01 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
                exact (h01 _).resolve_left hyi
              exact Finset.mem_union.mpr
                (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy1, hB⟩))
          · intro hy
            rcases Finset.mem_union.mp hy with hy0 | hy1
            · exact hmemB.mpr (Finset.mem_filter.mp hy0).2.2
            · exact hmemB.mpr (Finset.mem_filter.mp hy1).2.2
        have hflipS : S0.image flip = S1 := by
          ext y
          constructor
          · intro hy
            obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
            have hz0 : z i = 0 := (Finset.mem_filter.mp hz).2.1
            have hzB : bpEval (partB P i) z ≠ 0 := (Finset.mem_filter.mp hz).2.2
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
            · simp only [flip, Function.update_self]
              rw [hz0]
              decide
            · rwa [partB_eval_flip]
          · intro hy
            have hy1 : y i = 1 := (Finset.mem_filter.mp hy).2.1
            have hyB : bpEval (partB P i) y ≠ 0 := (Finset.mem_filter.mp hy).2.2
            have hpre : flip y ∈ S0 := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
              · simp only [flip, Function.update_self]
                rw [hy1]
                decide
              · rwa [partB_eval_flip]
            refine Finset.mem_image.mpr ⟨flip y, hpre, ?_⟩
            · funext j
              by_cases hj : j = i
              · subst hj
                simp only [flip, Function.update_self]
                rw [hy1]
                decide
              · simp [flip, Function.update, hj]
        have hinj : Set.InjOn flip (S0 : Set _) := by
          intro y hy z hz heq
          have hy0 : y i = 0 := (Finset.mem_filter.mp hy).2.1
          have hz0 : z i = 0 := (Finset.mem_filter.mp hz).2.1
          funext j
          by_cases hj : j = i
          · subst hj
            rw [hy0, hz0]
          · simpa [flip, Function.update, hj] using congrFun heq j
        have hcards : (nzSet (partBSucc P i)).card = 2 * S0.card := by
          rw [hunion, Finset.card_union_of_disjoint hdisj, ← hflipS,
            Finset.card_image_of_injOn hinj]
          ring
        have hS0 : 2 ^ (M - d) ≤ 2 * S0.card := by simpa [hcards] using hIH
        let emb (y : {y // y ∈ S0}) : Fin M → ZMod 2 :=
          if bpEval P y.1 = 0 then flip y.1 else y.1
        have hem : ∀ y : {y // y ∈ S0}, emb y ∈ nzSet P := by
          intro y
          by_cases hP0 : bpEval P y.1 = 0
          · have hy0 : y.1 i = 0 := (Finset.mem_filter.mp y.2).2.1
            have hBn : bpEval (partB P i) y.1 ≠ 0 := (Finset.mem_filter.mp y.2).2.2
            have hs0 := bpEval_split P i y.1
            rw [hy0] at hs0
            simp only [ite_true] at hs0
            have hA0 : bpEval (partA P i) y.1 = 0 := by
              simpa [hP0] using hs0.symm
            have hs1 := bpEval_split P i (flip y.1)
            have hfi : (flip y.1) i = 1 := by
              simp only [flip, Function.update_self]
              rw [hy0]
              decide
            rw [ite_eq_right (by simp [hfi] : (flip y.1) i ≠ 0)] at hs1
            have hA1 : bpEval (partA P i) (flip y.1) = 0 := by
              rw [partA_eval_flip, hA0]
            rw [hA1, partB_eval_flip, zero_add] at hs1
            have hPf : bpEval P (flip y.1) ≠ 0 := by rwa [hs1]
            simp [emb, nzSet, hP0, hPf]
          · simp [emb, nzSet, hP0]
        have hEmb : S0.card ≤ (nzSet P).card := by
          refine Finset.card_le_card_of_injOn (s := S0) (t := nzSet P)
            (f := fun y => if bpEval P y = 0 then flip y else y) ?_ ?_
          · intro y hy
            exact hem ⟨y, hy⟩
          · intro y hy z hz heq
            by_cases hy0 : bpEval P y = 0 <;> by_cases hz0 : bpEval P z = 0
            · have heq' : flip y = flip z := by simpa [hy0, hz0] using heq
              have hyi : y i = 0 := (Finset.mem_filter.mp hy).2.1
              have hzi : z i = 0 := (Finset.mem_filter.mp hz).2.1
              funext j
              by_cases hj : j = i
              · subst hj
                rw [hyi, hzi]
              · simpa [flip, Function.update, hj] using congrFun heq' j
            · have hyi : (flip y) i = 1 := by
                simp only [flip, Function.update_self]
                rw [(Finset.mem_filter.mp hy).2.1]
                decide
              have hzi : z i = 0 := (Finset.mem_filter.mp hz).2.1
              have hco : 1 = z i := by simpa [hy0, hz0, hyi] using congrFun heq i
              exact absurd (hco.trans hzi) (by decide)
            · have hzi : (flip z) i = 1 := by
                simp only [flip, Function.update_self]
                rw [(Finset.mem_filter.mp hz).2.1]
                decide
              have hyi : y i = 0 := (Finset.mem_filter.mp hy).2.1
              have hco : y i = 1 := by simpa [hy0, hz0, hzi] using congrFun heq i
              exact absurd (hco.symm.trans hyi) (by decide)
            · simpa [hy0, hz0] using heq
        have hhalf : 2 ^ (M - (d + 1)) ≤ S0.card := by
          by_cases hle : d + 1 ≤ M
          · have hpow : 2 ^ (M - d) = 2 * 2 ^ (M - (d + 1)) := by
              have : M - d = (M - (d + 1)) + 1 := by omega
              rw [this, pow_succ, mul_comm]
            have hmul : 2 * 2 ^ (M - (d + 1)) ≤ 2 * S0.card := by
              simpa [hpow] using hS0
            exact Nat.le_of_mul_le_mul_left hmul (by decide : 0 < 2)
          · rw [show M - (d + 1) = 0 by omega]
            change 1 ≤ S0.card
            have h1 : 1 ≤ 2 * S0.card := by
              have : M - d = 0 := by omega
              simpa [this] using hS0
            omega
        exact le_trans hhalf hEmb

end Mod6Statements
