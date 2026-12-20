import Mod6WeakOR.CutWeakOR
import Mod6WeakOR.QLinear
import Mod6WeakOR.CutM6Search
import Mod6WeakOR.CutM6Cert.Root5
import Mod6WeakOR.CutM6Cert.Keys5Cover
import Mod6WeakOR.CutM6Cert.Keys7Cover
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Exact `M = 6` graph-cut bound

A weighted cut that is never divisible by `6` on a nonempty set has at most
seven vertices. Combined with `cut_witness_six`, seven is optimal.
-/

open Finset

namespace Mod6Statements
namespace CutM6Exact

open CutWeakOR

/-! ## Degree-2 interpolation over `ZMod 3` -/

lemma zmod3_two_add_one : (2 + 1 : ZMod 3) = 0 := by decide

lemma zmod3_neg_two : (-2 : ZMod 3) = 1 := by decide

/-- Evaluation of a degree-`≤ 2` polynomial is the sum of singleton and pair
coefficients. -/
lemma eval_deg2 {N : ℕ} (F : Poly (ZMod 3) (Fin N) 2) (V : Finset (Fin N)) :
    eval F V =
      (∑ i ∈ V, F.coeff {i})
        + ∑ i ∈ V, ∑ j ∈ V.filter (fun j => i < j), F.coeff {i, j} := by
  induction V using Finset.induction with
  | empty =>
    simp [eval_empty]
  | insert a V ha ih =>
    have hpair :
        (∑ i ∈ insert a V, ∑ j ∈ (insert a V).filter (fun j => i < j), F.coeff {i, j})
          = (∑ i ∈ V, ∑ j ∈ V.filter (fun j => i < j), F.coeff {i, j})
            + ∑ j ∈ V, F.coeff {a, j} := by
      rw [Finset.sum_insert ha]
      have ha_term :
          (∑ j ∈ (insert a V).filter (fun j => a < j), F.coeff {a, j})
            = ∑ j ∈ V.filter (fun j => a < j), F.coeff {a, j} := by
        rw [Finset.filter_insert]; simp
      rw [ha_term]
      have hsplit : ∀ i ∈ V,
          (∑ j ∈ (insert a V).filter (fun j => i < j), F.coeff {i, j})
            = (∑ j ∈ V.filter (fun j => i < j), F.coeff {i, j})
              + (if i < a then F.coeff {i, a} else 0) := by
        intro i hi
        rw [Finset.filter_insert]
        by_cases hia : i < a
        · rw [if_pos hia, if_pos hia, Finset.sum_insert (by simp [ha]), add_comm]
        · rw [if_neg hia, if_neg hia, add_zero]
      rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
      have hC :
          (∑ i ∈ V, (if i < a then F.coeff {i, a} else 0))
            = ∑ i ∈ V.filter (fun i => ¬ a < i), F.coeff {a, i} := by
        rw [← Finset.sum_filter]
        apply Finset.sum_congr _ (fun i _ => by rw [Finset.pair_comm])
        ext i
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hi, hia⟩
          exact ⟨hi, not_lt.mpr (le_of_lt hia)⟩
        · rintro ⟨hi, hnot⟩
          refine ⟨hi, lt_of_le_of_ne (not_lt.mp hnot) ?_⟩
          intro hia
          exact ha (hia ▸ hi)
      have hD :
          (∑ j ∈ V, F.coeff {a, j})
            = (∑ j ∈ V.filter (fun j => a < j), F.coeff {a, j})
              + ∑ j ∈ V.filter (fun j => ¬ a < j), F.coeff {a, j} :=
        (Finset.sum_filter_add_sum_filter_not V _ _).symm
      rw [hC, hD]
      abel
    have hins :
        eval F (insert a V) = eval F V + F.coeff {a} + ∑ y ∈ V, F.coeff {a, y} := by
      -- same expansion as `eval_insert_quadratic`, over `ZMod 3`
      have hdisj : Disjoint V.powerset (V.powerset.image (insert a)) := by
        rw [Finset.disjoint_left]
        intro s hs himg
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp himg
        rw [Finset.mem_powerset] at hs
        exact ha (hs (Finset.mem_insert_self a t))
      have himage : ∑ s ∈ V.powerset.image (insert a), F.coeff s
          = F.coeff {a} + ∑ y ∈ V, F.coeff {a, y} := by
        rw [Finset.sum_image]
        · have hsub : insert ∅ (V.image (fun y => {y})) ⊆ V.powerset := by
            intro s hs
            rw [Finset.mem_insert] at hs
            rcases hs with rfl | hs
            · exact Finset.mem_powerset.mpr (Finset.empty_subset V)
            · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hs
              exact Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hy)
          refine (Finset.sum_subset hsub ?_).symm.trans ?_
          · intro s hsP hsnot
            have hsV : s ⊆ V := Finset.mem_powerset.mp hsP
            by_cases hs0 : s = ∅
            · exact absurd (Finset.mem_insert_self ∅ _) (hs0 ▸ hsnot)
            · by_cases hs1 : s.card = 1
              · obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hs1
                apply absurd _ hsnot
                rw [Finset.mem_insert]
                right
                rw [hy]
                exact Finset.mem_image.mpr
                  ⟨y, hsV (hy ▸ Finset.mem_singleton_self y), rfl⟩
              · apply F.coeff_eq_zero
                right
                by_cases hscard : s.card = 0
                · exact absurd (Finset.card_eq_zero.mp hscard) hs0
                · have has : a ∉ s := fun h => ha (hsV h)
                  rw [Finset.card_insert_of_notMem has]
                  omega
          · rw [Finset.sum_insert (by simp),
              Finset.sum_image (fun x _ y _ hxy => by simpa using hxy)]
            rfl
        · intro s hs t ht hst
          rw [Finset.mem_coe, Finset.mem_powerset] at hs ht
          have has : a ∉ s := fun h => ha (hs h)
          have hat : a ∉ t := fun h => ha (ht h)
          have := congrArg (Finset.erase · a) hst
          simpa [Finset.erase_insert has, Finset.erase_insert hat] using this
      unfold eval
      rw [Finset.powerset_insert, Finset.sum_union hdisj, himage]
      abel
    rw [hins, ih, Finset.sum_insert ha, hpair]
    abel

lemma eval_singleton_deg2 {N : ℕ} (F : Poly (ZMod 3) (Fin N) 2) (i : Fin N) :
    eval F {i} = F.coeff {i} := by
  rw [eval_deg2]
  have hempty : ({i} : Finset (Fin N)).filter (fun j => i < j) = ∅ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
    intro hj
    subst hj
    exact lt_irrefl _
  simp [hempty]

lemma filter_pair_lt {N : ℕ} {i j : Fin N} (hij : i < j) :
    ({i, j} : Finset (Fin N)).filter (fun x => i < x) = {j} := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hx, hlt⟩
    rcases hx with rfl | rfl
    · exact absurd hlt (lt_irrefl _)
    · rfl
  · rintro rfl
    exact ⟨Or.inr rfl, hij⟩

lemma filter_pair_lt_left {N : ℕ} {i j : Fin N} (hij : i < j) :
    ({i, j} : Finset (Fin N)).filter (fun x => j < x) = ∅ := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty,
    iff_false, not_and]
  intro hx hlt
  rcases hx with rfl | rfl
  · exact lt_asymm hij hlt
  · exact lt_irrefl _ hlt

lemma eval_pair_deg2 {N : ℕ} (F : Poly (ZMod 3) (Fin N) 2) {i j : Fin N} (hij : i ≠ j) :
    eval F {i, j} = F.coeff {i} + F.coeff {j} + F.coeff {i, j} := by
  rw [eval_deg2]
  rcases lt_or_gt_of_ne hij with h | h
  · have hi : ({i, j} : Finset (Fin N)).filter (fun x => i < x) = {j} := filter_pair_lt h
    have hj : ({i, j} : Finset (Fin N)).filter (fun x => j < x) = ∅ := filter_pair_lt_left h
    simp [hi, hj, hij, Finset.sum_insert, Finset.sum_singleton]
  · have hj : ({j, i} : Finset (Fin N)).filter (fun x => j < x) = {i} := filter_pair_lt h
    have hi : ({j, i} : Finset (Fin N)).filter (fun x => i < x) = ∅ := filter_pair_lt_left h
    simp [Finset.pair_comm i j, hj, hi, hij.symm, Finset.sum_insert, Finset.sum_singleton]
    ring_nf

/-- Interpolation: `b(S) = E(S) - (|S| - 2) c(S)` over `ZMod 3`. -/
lemma interp_deg2 {N : ℕ} (F : Poly (ZMod 3) (Fin N) 2) (V : Finset (Fin N)) :
    eval F V =
      (∑ i ∈ V, ∑ j ∈ V.filter (fun j => i < j), eval F {i, j})
        - ((V.card : ZMod 3) - 2) * ∑ i ∈ V, eval F {i} := by
  have hpairEval : ∀ i ∈ V, ∀ j ∈ V.filter (fun j => i < j),
      eval F {i, j} = F.coeff {i} + F.coeff {j} + F.coeff {i, j} := by
    intro i _ j hj
    exact eval_pair_deg2 F (ne_of_lt (Finset.mem_filter.mp hj).2)
  have hE :
      (∑ i ∈ V, ∑ j ∈ V.filter (fun j => i < j), eval F {i, j})
        = (∑ i ∈ V, ∑ j ∈ V.filter (fun j => i < j), (F.coeff {i} + F.coeff {j}))
          + ∑ i ∈ V, ∑ j ∈ V.filter (fun j => i < j), F.coeff {i, j} := by
    simp_rw [Finset.sum_congr rfl (fun i hi =>
      Finset.sum_congr rfl (fun j hj => hpairEval i hi j hj))]
    simp_rw [Finset.sum_add_distrib]
  have hcross :
      (∑ i ∈ V, ∑ j ∈ V.filter (fun j => i < j), (F.coeff {i} + F.coeff {j}))
        = ((V.card : ZMod 3) - 1) * ∑ i ∈ V, F.coeff {i} := by
    have hleft :
        (∑ i ∈ V, ∑ j ∈ V.filter (fun j => i < j), F.coeff {i})
          = ∑ i ∈ V, ((V.filter (fun j => i < j)).card : ZMod 3) * F.coeff {i} := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_const, nsmul_eq_mul]
    have hright :
        (∑ i ∈ V, ∑ j ∈ V.filter (fun j => i < j), F.coeff {j})
          = ∑ j ∈ V, ((V.filter (fun i => i < j)).card : ZMod 3) * F.coeff {j} := by
      have hif : ∀ i ∈ V, ∀ j ∈ V,
          (if i < j then F.coeff {j} else 0)
            = if i < j then F.coeff {j} else 0 := fun _ _ _ _ => rfl
      calc
        (∑ i ∈ V, ∑ j ∈ V.filter (fun j => i < j), F.coeff {j})
            = ∑ i ∈ V, ∑ j ∈ V, (if i < j then F.coeff {j} else 0) := by
              apply Finset.sum_congr rfl
              intro i _
              rw [Finset.sum_filter]
        _ = ∑ j ∈ V, ∑ i ∈ V, (if i < j then F.coeff {j} else 0) := Finset.sum_comm
        _ = ∑ j ∈ V, ∑ i ∈ V.filter (fun i => i < j), F.coeff {j} := by
              apply Finset.sum_congr rfl
              intro j _
              rw [Finset.sum_filter]
        _ = ∑ j ∈ V, ((V.filter (fun i => i < j)).card : ZMod 3) * F.coeff {j} := by
              apply Finset.sum_congr rfl
              intro j _
              rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : ∀ i ∈ V,
        ((V.filter (fun j => i < j)).card : ZMod 3)
          + ((V.filter (fun j => j < i)).card : ZMod 3)
          = (V.card : ZMod 3) - 1 := by
      intro i hi
      have hsplit : V.filter (fun j => i < j) ∪ V.filter (fun j => j < i) = V.erase i := by
        ext j
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro (⟨hj, hlt⟩ | ⟨hj, hlt⟩)
          · exact ⟨ne_of_gt hlt, hj⟩
          · exact ⟨ne_of_lt hlt, hj⟩
        · rintro ⟨hne, hj⟩
          rcases lt_or_gt_of_ne hne with hlt | hlt
          · exact Or.inr ⟨hj, hlt⟩
          · exact Or.inl ⟨hj, hlt⟩
      have hdisj : Disjoint (V.filter (fun j => i < j)) (V.filter (fun j => j < i)) := by
        refine Finset.disjoint_left.mpr ?_
        intro j hj1 hj2
        exact lt_asymm (Finset.mem_filter.mp hj1).2 (Finset.mem_filter.mp hj2).2
      have hcardErase : (V.erase i).card = V.card - 1 := Finset.card_erase_of_mem hi
      have hsum : (V.filter (fun j => i < j)).card + (V.filter (fun j => j < i)).card
          = V.card - 1 := by
        rw [← Finset.card_union_of_disjoint hdisj, hsplit, hcardErase]
      have hpos : 1 ≤ V.card := Finset.card_pos.mpr ⟨i, hi⟩
      rw [← Nat.cast_add, hsum, Nat.cast_sub hpos, Nat.cast_one]
    simp_rw [Finset.sum_add_distrib]
    rw [hleft, hright]
    -- reindex the second sum so both run over the same vertex
    have hre :
        (∑ j ∈ V, ((V.filter (fun i => i < j)).card : ZMod 3) * F.coeff {j})
          = ∑ i ∈ V, ((V.filter (fun j => j < i)).card : ZMod 3) * F.coeff {i} := rfl
    rw [hre, ← Finset.sum_add_distrib]
    have hpt : ∀ i ∈ V,
        ((V.filter (fun j => i < j)).card : ZMod 3) * F.coeff {i}
          + ((V.filter (fun j => j < i)).card : ZMod 3) * F.coeff {i}
          = ((V.card : ZMod 3) - 1) * F.coeff {i} := by
      intro i hi
      rw [← add_mul, hcard i hi]
    rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum]
  rw [eval_deg2, hE, hcross]
  simp_rw [eval_singleton_deg2]
  ring

/-! ## The cut function modulo `3` is quadratic -/

variable {N : ℕ}

/-- Coefficient of the quadratic representing `cutVal` modulo `3`. -/
def cutCoeff (a : Fin N → ℕ) (wt : Fin N → Fin N → ℕ) (s : Finset (Fin N)) : ZMod 3 :=
  if s.card = 1 then
    ∑ i ∈ s, ((a i : ZMod 3) + ∑ j ∈ univ.erase i, (wt i j : ZMod 3))
  else if s.card = 2 then
    ∑ i ∈ s, ∑ j ∈ s.erase i, (wt i j : ZMod 3) / 2
  else 0

-- The `/ 2` above is unnecessary if we use symmetry: each unordered pair contributes `wt i j`.
def cutCoeff' (a : Fin N → ℕ) (wt : Fin N → Fin N → ℕ) (s : Finset (Fin N)) : ZMod 3 :=
  if hs : s.card = 1 then
    let i := s.min' (card_pos.mp (by omega))
    (a i : ZMod 3) + ∑ j ∈ univ.erase i, (wt i j : ZMod 3)
  else if hs : s.card = 2 then
    let i := s.min' (card_pos.mp (by omega))
    let j := (s.erase i).min' (card_pos.mp (by
      rw [card_erase_of_mem (min'_mem _ _)]
      omega))
    (wt i j : ZMod 3)
  else 0

lemma cutCoeff'_eq_zero (a : Fin N → ℕ) (wt : Fin N → Fin N → ℕ) (s : Finset (Fin N))
    (hs : s.card = 0 ∨ 2 < s.card) : cutCoeff' a wt s = 0 := by
  unfold cutCoeff'
  rcases hs with hs | hs
  · simp [hs]
  · have h1 : s.card ≠ 1 := by omega
    have h2 : s.card ≠ 2 := by omega
    simp [h1, h2]

def cutPoly (a : Fin N → ℕ) (wt : Fin N → Fin N → ℕ) : Poly (ZMod 3) (Fin N) 2 where
  coeff := cutCoeff' a wt
  coeff_eq_zero := cutCoeff'_eq_zero a wt

lemma min'_pair_left {i j : Fin N} (hij : i < j) :
    ({i, j} : Finset (Fin N)).min' (by simp) = i := by
  apply le_antisymm
  · exact min'_le _ _ (by simp)
  · refine le_min' _ _ _ ?_
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact le_rfl
    · exact le_of_lt hij

lemma erase_pair_left {i j : Fin N} (hij : i ≠ j) :
    ({i, j} : Finset (Fin N)).erase i = {j} := by
  ext x
  simp only [mem_erase, mem_insert, mem_singleton]
  constructor
  · rintro ⟨hne, hx⟩
    rcases hx with rfl | rfl
    · exact absurd rfl hne
    · rfl
  · rintro rfl
    exact ⟨hij.symm, Or.inr rfl⟩

lemma min'_pair_erase {i j : Fin N} (hij : i < j)
    (h : (({i, j} : Finset (Fin N)).erase i).Nonempty) :
    (({i, j} : Finset (Fin N)).erase i).min' h = j := by
  have herase := erase_pair_left (ne_of_lt hij)
  simp [herase]

lemma cutPoly_singleton (a : Fin N → ℕ) (wt : Fin N → Fin N → ℕ) (i : Fin N) :
    (cutPoly a wt).coeff {i} =
      (a i : ZMod 3) + ∑ j ∈ univ.erase i, (wt i j : ZMod 3) := by
  have hcard : ({i} : Finset (Fin N)).card = 1 := card_singleton i
  have hmin : ({i} : Finset (Fin N)).min' (card_pos.mp (by omega)) = i := by simp
  simp [cutPoly, cutCoeff', hcard, hmin]

lemma cutPoly_pair (a : Fin N → ℕ) (wt : Fin N → Fin N → ℕ) {i j : Fin N} (hij : i < j) :
    (cutPoly a wt).coeff {i, j} = (wt i j : ZMod 3) := by
  have hcard : ({i, j} : Finset (Fin N)).card = 2 := by
    rw [card_insert_of_notMem (by simp [ne_of_lt hij]), card_singleton]
  have hne1 : ({i, j} : Finset (Fin N)).card ≠ 1 := by omega
  unfold cutPoly cutCoeff'
  simp [hcard, hne1]
  have hmin : ({i, j} : Finset (Fin N)).min' (card_pos.mp (by omega)) = i := by
    apply le_antisymm
    · exact min'_le _ _ (by simp)
    · refine le_min' _ _ _ ?_
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact le_rfl
      · exact le_of_lt hij
  -- after identifying the minimum, the erased minimum is `j`
  have hmin' : min i j = i := min_eq_left (le_of_lt hij)
  refine congrArg (fun t : ℕ => (t : ZMod 3)) ?_
  -- both arguments of `wt` are determined by the pair
  have herase : ({i, j} : Finset (Fin N)).erase i = {j} := erase_pair_left (ne_of_lt hij)
  simp [hmin', herase]

/-- Crossing contribution of one vertex. -/
lemma cutVal_mod3_expand (a : Fin N → ℕ) (wt : Fin N → Fin N → ℕ)
    (hsym : ∀ i j, wt i j = wt j i) (S : Finset (Fin N)) :
    (cutVal a wt S : ZMod 3) =
      ∑ i ∈ S, ((a i : ZMod 3) + ∑ j ∈ Sᶜ, (wt i j : ZMod 3)) := by
  unfold cutVal
  simp only [Nat.cast_add, Nat.cast_sum]
  rw [Finset.sum_add_distrib]

lemma sum_erase_split (S : Finset (Fin N)) {i : Fin N} (hi : i ∈ S) (wt : Fin N → Fin N → ℕ) :
    ∑ j ∈ univ.erase i, (wt i j : ZMod 3) =
      ∑ j ∈ S.erase i, (wt i j : ZMod 3) + ∑ j ∈ Sᶜ, (wt i j : ZMod 3) := by
  have hdisj : Disjoint (S.erase i) Sᶜ := by
    refine Finset.disjoint_left.mpr ?_
    intro j hj hjc
    exact (mem_compl.mp hjc) (mem_of_mem_erase hj)
  have hunion : S.erase i ∪ Sᶜ = univ.erase i := by
    ext j
    simp only [mem_union, mem_erase, mem_compl, mem_univ]
    constructor
    · rintro (⟨hne, _⟩ | hnc)
      · exact ⟨hne, trivial⟩
      · refine ⟨?_, trivial⟩
        intro hji
        subst hji
        exact hnc hi
    · rintro ⟨hne, _⟩
      by_cases hjS : j ∈ S
      · exact Or.inl ⟨hne, hjS⟩
      · exact Or.inr hjS
  rw [← hunion, Finset.sum_union hdisj]

lemma cutPoly_eval_eq (a : Fin N → ℕ) (wt : Fin N → Fin N → ℕ)
    (hsym : ∀ i j, wt i j = wt j i) (S : Finset (Fin N)) :
    eval (cutPoly a wt) S = (cutVal a wt S : ZMod 3) := by
  rw [eval_deg2, cutVal_mod3_expand a wt hsym]
  have hsing :
      (∑ i ∈ S, (cutPoly a wt).coeff {i})
        = ∑ i ∈ S, ((a i : ZMod 3) + ∑ j ∈ univ.erase i, (wt i j : ZMod 3)) := by
    apply sum_congr rfl
    intro i _
    exact cutPoly_singleton a wt i
  have hpairs :
      (∑ i ∈ S, ∑ j ∈ S.filter (fun j => i < j), (cutPoly a wt).coeff {i, j})
        = ∑ i ∈ S, ∑ j ∈ S.filter (fun j => i < j), (wt i j : ZMod 3) := by
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j hj
    exact cutPoly_pair a wt (mem_filter.mp hj).2
  rw [hsing, hpairs]
  -- expand singleton sums into internal plus crossing edges
  have hsplit :
      (∑ i ∈ S, ((a i : ZMod 3) + ∑ j ∈ univ.erase i, (wt i j : ZMod 3)))
        = (∑ i ∈ S, ((a i : ZMod 3) + ∑ j ∈ Sᶜ, (wt i j : ZMod 3)))
          + ∑ i ∈ S, ∑ j ∈ S.erase i, (wt i j : ZMod 3) := by
    have hpt : ∀ i ∈ S,
        (a i : ZMod 3) + ∑ j ∈ univ.erase i, (wt i j : ZMod 3)
          = ((a i : ZMod 3) + ∑ j ∈ Sᶜ, (wt i j : ZMod 3))
            + ∑ j ∈ S.erase i, (wt i j : ZMod 3) := by
      intro i hi
      rw [sum_erase_split S hi wt]
      ring
    rw [sum_congr rfl hpt, Finset.sum_add_distrib]
  -- the internal double count equals twice the ordered upper pairs, hence equals the pair sum mod 3
  have hinternal :
      (∑ i ∈ S, ∑ j ∈ S.erase i, (wt i j : ZMod 3))
        = (2 : ZMod 3) * ∑ i ∈ S, ∑ j ∈ S.filter (fun j => i < j), (wt i j : ZMod 3) := by
    have hhalf : ∀ i ∈ S,
        ∑ j ∈ S.erase i, (wt i j : ZMod 3)
          = ∑ j ∈ S.filter (fun j => i < j), (wt i j : ZMod 3)
            + ∑ j ∈ S.filter (fun j => j < i), (wt i j : ZMod 3) := by
      intro i hi
      have hsplit' : S.erase i = S.filter (fun j => i < j) ∪ S.filter (fun j => j < i) := by
        ext j
        simp only [mem_erase, mem_union, mem_filter]
        constructor
        · rintro ⟨hne, hj⟩
          rcases lt_or_gt_of_ne hne with h | h
          · exact Or.inr ⟨hj, h⟩
          · exact Or.inl ⟨hj, h⟩
        · rintro (⟨hj, hlt⟩ | ⟨hj, hlt⟩)
          · exact ⟨ne_of_gt hlt, hj⟩
          · exact ⟨ne_of_lt hlt, hj⟩
      have hdisj : Disjoint (S.filter (fun j => i < j)) (S.filter (fun j => j < i)) := by
        refine Finset.disjoint_left.mpr ?_
        intro j hj1 hj2
        exact lt_asymm (mem_filter.mp hj1).2 (mem_filter.mp hj2).2
      rw [hsplit', Finset.sum_union hdisj]
    have hswap :
        (∑ i ∈ S, ∑ j ∈ S.filter (fun j => j < i), (wt i j : ZMod 3))
          = ∑ i ∈ S, ∑ j ∈ S.filter (fun j => i < j), (wt i j : ZMod 3) := by
      calc
        (∑ i ∈ S, ∑ j ∈ S.filter (fun j => j < i), (wt i j : ZMod 3))
            = ∑ i ∈ S, ∑ j ∈ S, (if j < i then (wt i j : ZMod 3) else 0) := by
              apply sum_congr rfl; intro i _; rw [Finset.sum_filter]
        _ = ∑ j ∈ S, ∑ i ∈ S, (if j < i then (wt i j : ZMod 3) else 0) := Finset.sum_comm
        _ = ∑ j ∈ S, ∑ i ∈ S, (if j < i then (wt j i : ZMod 3) else 0) := by
              apply sum_congr rfl; intro j _
              apply sum_congr rfl; intro i _
              by_cases h : j < i
              · simp [h, hsym]
              · simp [h]
        _ = ∑ i ∈ S, ∑ j ∈ S.filter (fun j => i < j), (wt i j : ZMod 3) := by
              apply sum_congr rfl; intro i _; rw [Finset.sum_filter]
    rw [sum_congr rfl hhalf, Finset.sum_add_distrib, hswap]
    ring
  rw [hsplit, hinternal]
  have hcancel :
      (2 : ZMod 3) * (∑ i ∈ S, ∑ j ∈ S.filter (fun j => i < j), (wt i j : ZMod 3))
        + ∑ i ∈ S, ∑ j ∈ S.filter (fun j => i < j), (wt i j : ZMod 3) = 0 := by
    have hmul :
        (2 : ZMod 3) * (∑ i ∈ S, ∑ j ∈ S.filter (fun j => i < j), (wt i j : ZMod 3))
          + ∑ i ∈ S, ∑ j ∈ S.filter (fun j => i < j), (wt i j : ZMod 3)
          = (2 + 1 : ZMod 3) * (∑ i ∈ S, ∑ j ∈ S.filter (fun j => i < j), (wt i j : ZMod 3)) := by
      ring
    rw [hmul, show (2 + 1 : ZMod 3) = 0 from by decide, zero_mul]
  calc
    (∑ i ∈ S, ((a i : ZMod 3) + ∑ j ∈ Sᶜ, (wt i j : ZMod 3)))
        + (2 : ZMod 3) * (∑ i ∈ S, ∑ j ∈ S.filter (fun j => i < j), (wt i j : ZMod 3))
        + ∑ i ∈ S, ∑ j ∈ S.filter (fun j => i < j), (wt i j : ZMod 3)
      = (∑ i ∈ S, ((a i : ZMod 3) + ∑ j ∈ Sᶜ, (wt i j : ZMod 3)))
        + ((2 : ZMod 3) * (∑ i ∈ S, ∑ j ∈ S.filter (fun j => i < j), (wt i j : ZMod 3))
          + ∑ i ∈ S, ∑ j ∈ S.filter (fun j => i < j), (wt i j : ZMod 3)) := by ring
    _ = ∑ i ∈ S, ((a i : ZMod 3) + ∑ j ∈ Sᶜ, (wt i j : ZMod 3)) := by rw [hcancel, add_zero]

/-! ## Certificate coverage -/

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

lemma key_div_mod (labs bits : Nat) (hbits : bits < 2 ^ 28) :
    (keyOf labs bits) / 2 ^ 28 = labs ∧ (keyOf labs bits) % 2 ^ 28 = bits := by
  unfold keyOf
  constructor
  · rw [Nat.mul_comm, Nat.mul_add_div (by decide : 0 < 2 ^ 28), Nat.div_eq_of_lt hbits, add_zero]
  · rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hbits]

/-! ## No degree-2 obstruction on eight sorted vertices -/

lemma no_rawValid_B8
    (c : Nat → Nat) (e : Nat → Nat → Nat)
    (hc : ∀ i < 8, c i ≤ 2)
    (hsort : ∀ i, i + 1 < 8 → c i ≤ c (i + 1))
    (he : ∀ i j, i < j → j < 8 → e i j = 1 ∨ e i j = 2)
    (hsym : ∀ i j, e i j = e j i)
    (hraw : RawValid c e 8) : False := by
  have hraw7 : RawValid c e 7 :=
    rawValid_mono (by decide) (by decide) (fun i hi => hc i (by omega))
      (fun i j hij hj => he i j hij (by omega)) hsym hraw
  have hcover5 : coverUntil 5 keys5 6 0 0 0 0 = true := cover_root5
  have hkey5 : keyOf (packLabs c 5) (packBits e 5) ∈ keys5 :=
    coverUntil_complete c e 5 keys5 6 0 (by decide) (by decide) (by decide)
      (fun i hi => hc i (by omega))
      (fun i hi => hsort i (by omega))
      (fun i j hij hj => he i j hij (by omega))
      hsym
      (rawValid_mono (by decide) (by decide) (fun i hi => hc i (by omega))
        (fun i j hij hj => he i j hij (by omega)) hsym hraw)
      (by
        have hL0 : packLabs c 0 = 0 := by simp [packLabs]
        have hB0 : packBits e 0 = 0 := by simp [packBits]
        simpa [hL0, hB0] using hcover5)
  have hbits5 : packBits e 5 < 2 ^ 28 := packBits_bound e 5 (by decide)
  have hdec := key_div_mod (packLabs c 5) (packBits e 5) hbits5
  have hcov7 : coverUntil 7 keys7 3 5 (packLabs c 5) (packBits e 5)
      (labAt (packLabs c 5) 4) = true := by
    have := keys5_cover _ hkey5
    -- `labAt` of the packed labels is `c 4`
    have hlab : labAt (packLabs c 5) 4 = c 4 :=
      labAt_packLabs (by decide) (by decide) (hc 4 (by decide))
    rw [hdec.1, hdec.2, hlab] at this
    rw [hlab]
    exact this
  have hkey7 : keyOf (packLabs c 7) (packBits e 7) ∈ keys7 :=
    coverUntil_complete c e 7 keys7 3 5 (by decide) (by decide) (by decide)
      (fun i hi => hc i (by omega))
      (fun i hi => hsort i (by omega))
      (fun i j hij hj => he i j hij (by omega))
      hsym hraw7
      (by
        have hprev : (if (5 : Nat) = 0 then 0 else c (5 - 1)) = c 4 := by simp
        have hlab : labAt (packLabs c 5) 4 = c 4 :=
          labAt_packLabs (by decide) (by decide) (hc 4 (by decide))
        simpa [hprev, hlab] using hcov7)
  have hbits7 : packBits e 7 < 2 ^ 28 := packBits_bound e 7 (by decide)
  have hdec7 := key_div_mod (packLabs c 7) (packBits e 7) hbits7
  have hext : extendB8 (packLabs c 7) (packBits e 7) (labAt (packLabs c 7) 6) = false := by
    have := keys7_ext _ hkey7
    rw [hdec7.1, hdec7.2] at this
    exact this
  have hext' : extendB8 (packLabs c 7) (packBits e 7) (c 6) = true :=
    extendB8_complete c e hc hsort he hsym hraw
  have hlab6 : labAt (packLabs c 7) 6 = c 6 :=
    labAt_packLabs (by decide) (by decide) (hc 6 (by decide))
  simp [hlab6, hext'] at hext

lemma no_A1Valid
    (c : Nat → Nat) (e : Nat → Nat → Nat) (eA : Nat → Nat)
    (hsort : ∀ i, i + 1 < 7 → c i ≤ c (i + 1))
    (hsym : ∀ i j, e i j = e j i)
    (hval : A1Valid c e eA) : False := by
  have hc7 : ∀ i < 7, c i ≤ 2 := fun i hi => hval.2.1 i (by omega)
  have hcover5 : coverUntil 5 keys5 6 0 0 0 0 = true := cover_root5
  have hkey5 : keyOf (packLabs c 5) (packBits e 5) ∈ keys5 :=
    coverUntil_complete c e 5 keys5 6 0 (by decide) (by decide) (by decide)
      (fun i hi => hc7 i (by omega))
      (fun i hi => hsort i (by omega))
      (fun i j hij hj => hval.2.2.1 i j hij (by omega))
      hsym
      (rawValid_mono (by decide) (by decide) hc7
        (fun i j hij hj => hval.2.2.1 i j hij hj) hsym hval.1)
      (by
        have hL0 : packLabs c 0 = 0 := by simp [packLabs]
        have hB0 : packBits e 0 = 0 := by simp [packBits]
        simpa [hL0, hB0] using hcover5)
  have hbits5 : packBits e 5 < 2 ^ 28 := packBits_bound e 5 (by decide)
  have hdec := key_div_mod (packLabs c 5) (packBits e 5) hbits5
  have hlab : labAt (packLabs c 5) 4 = c 4 :=
    labAt_packLabs (by decide) (by decide) (hc7 4 (by decide))
  have hcov7 : coverUntil 7 keys7 3 5 (packLabs c 5) (packBits e 5) (c 4) = true := by
    have := keys5_cover _ hkey5
    rw [hdec.1, hdec.2, hlab] at this
    exact this
  have hkey7 : keyOf (packLabs c 7) (packBits e 7) ∈ keys7 :=
    coverUntil_complete c e 7 keys7 3 5 (by decide) (by decide) (by decide)
      hc7 hsort hval.2.2.1 hsym hval.1
      (by
        have hprev : (if (5 : Nat) = 0 then 0 else c (5 - 1)) = c 4 := by simp
        simpa [hprev] using hcov7)
  have hbits7 : packBits e 7 < 2 ^ 28 := packBits_bound e 7 (by decide)
  have hdec7 := key_div_mod (packLabs c 7) (packBits e 7) hbits7
  have hext : extendA1 (packLabs c 7) (packBits e 7) = false := by
    have := keys7_a1 _ hkey7
    rw [hdec7.1, hdec7.2] at this
    exact this
  have hext' : extendA1 (packLabs c 7) (packBits e 7) = true :=
    extendA1_complete c e eA hval
  simp [hext'] at hext

/-! ## From a degree-2 form to the packed obstruction -/

lemma zmod3_val_le_two (x : ZMod 3) : x.val ≤ 2 :=
  Nat.le_of_lt_succ (ZMod.val_lt x)

lemma zmod3_val_eq_one_or_two {x : ZMod 3} (hx : x ≠ 0) : x.val = 1 ∨ x.val = 2 := by
  have hle := zmod3_val_le_two x
  have hne : x.val ≠ 0 := by
    intro h
    apply hx
    rw [← ZMod.natCast_zmod_val x, h, Nat.cast_zero]
  omega

lemma zmod2_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  have hlt : x.val < 2 := ZMod.val_lt x
  have hx : (x.val : ZMod 2) = x := ZMod.natCast_zmod_val x
  interval_cases h : x.val
  · left; rw [← hx]; simp
  · right; rw [← hx]; simp

lemma even_iff_zmod2_card (n : ℕ) : Even n ↔ (n : ZMod 2) = 0 := by
  rw [even_iff_two_dvd, ZMod.natCast_eq_zero_iff]

lemma not_three_dvd_of_two_dvd_of_not_six {m : ℕ} (h2 : 2 ∣ m) (h6 : ¬ 6 ∣ m) : ¬ 3 ∣ m := by
  intro h3
  exact h6 (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 2 3) h2 h3)

/-- Degree-`≤ 2` lift, so interpolation applies to any lower-degree form. -/
def polyLift2 {N d : ℕ} (hd : d ≤ 2) (F : Poly (ZMod 3) (Fin N) d) :
    Poly (ZMod 3) (Fin N) 2 where
  coeff := F.coeff
  coeff_eq_zero := by
    intro s hs
    refine F.coeff_eq_zero s ?_
    rcases hs with hs | hs
    · exact Or.inl hs
    · exact Or.inr (lt_of_le_of_lt hd hs)

lemma eval_polyLift2 {N d : ℕ} (hd : d ≤ 2) (F : Poly (ZMod 3) (Fin N) d)
    (V : Finset (Fin N)) : eval (polyLift2 hd F) V = eval F V :=
  rfl

lemma eval_empty3 {N d : ℕ} (F : Poly (ZMod 3) (Fin N) d) : eval F ∅ = 0 :=
  eval_empty F

/-! ### Mixed bound from a degree-2 form that is nonzero on even `B`-cuts -/

lemma mixed_bound_of_deg2 {N : ℕ}
    (F : Poly (ZMod 3) (Fin N) 2) (B : Finset (Fin N))
    (hB : ∀ V : Finset (Fin N), V.Nonempty → Even (V ∩ B).card → eval F V ≠ 0) :
    (univ \ B).card + B.card / 2 ≤ 4 := by
  set A := univ \ B
  have hdisj : Disjoint A B := (Finset.disjoint_sdiff : Disjoint B (univ \ B)).symm
  have hAB : A ∪ B = univ := by
    ext i
    simp [A]
  have hdeg : ∀ s : Finset (Fin N), 4 < s.card → oneSubSqCoeff F s = 0 :=
    fun s hs => oneSubSqCoeff_eq_zero_of_lt F (by omega)
  have heval : ∀ V : Finset (Fin N), V ⊆ A ∪ B → Even (V ∩ B).card →
      (∑ s ∈ V.powerset, oneSubSqCoeff F s) = if V = ∅ then 1 else 0 := by
    intro V _ hEven
    rw [sum_oneSubSqCoeff]
    by_cases hV : V = ∅
    · subst hV
      simp [eval_empty3]
    · rw [if_neg hV]
      have hne : eval F V ≠ 0 := hB V (nonempty_iff_ne_empty.mpr hV) hEven
      have hsq : (eval F V) ^ 2 = 1 := by
        have h : ∀ x : ZMod 3, x ≠ 0 → x ^ 2 = 1 := by decide
        exact h _ hne
      rw [hsq]
      simp
  have hmix := card_add_half_le_of_mixed_indicator B.card A B 4
    (oneSubSqCoeff F) rfl hdisj hdeg heval
  simpa [A] using hmix

lemma card_split_of_compl {N : ℕ} (B : Finset (Fin N)) :
    (univ \ B).card + B.card = N := by
  have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ B)
  simpa [card_univ, Fintype.card_fin] using h

/-- The mixed bound forces at least seven points of `B` once `N ≥ 8`. -/
lemma seven_le_card_B_of_mixed {N : ℕ} {A B : Finset (Fin N)}
    (hpart : A.card + B.card = N) (hmix : A.card + B.card / 2 ≤ 4) (hN : 8 ≤ N) :
    7 ≤ B.card := by
  have hceil : B.card - B.card / 2 ≤ (B.card + 1) / 2 := by omega
  have hNle : N ≤ 4 + (B.card - B.card / 2) := by omega
  have : 4 ≤ B.card - B.card / 2 := by omega
  omega

lemma card_A_le_one_of_B_seven {N : ℕ} {A B : Finset (Fin N)}
    (hpart : A.card + B.card = N) (hmix : A.card + B.card / 2 ≤ 4)
    (hB : B.card = 7) (hN : 8 ≤ N) : A.card = 1 ∧ N = 8 := by
  have : A.card + 3 ≤ 4 := by
    simpa [hB] using hmix
  have hA : A.card ≤ 1 := by omega
  have hNle : N ≤ 8 := by omega
  omega

/-! ### Linear `q` vanishes exactly on even `B`-weight -/

lemma eval_linear_eq_card_inter {N d : ℕ} {q : Poly (ZMod 2) (Fin N) d}
    (hq : IsLinear q) (S : Finset (Fin N)) :
    eval q S = ((S.filter (fun i => q.coeff {i} = 1)).card : ZMod 2) := by
  rw [eval_linear hq]
  have hpt : ∀ i ∈ S, q.coeff {i} = if q.coeff {i} = 1 then 1 else 0 := by
    intro i _
    rcases zmod2_zero_or_one (q.coeff {i}) with h | h <;> simp [h]
  rw [sum_congr rfl hpt, Finset.sum_boole]

lemma eval_linear_eq_zero_iff_even {N d : ℕ} {q : Poly (ZMod 2) (Fin N) d}
    (hq : IsLinear q) (S : Finset (Fin N)) :
    eval q S = 0 ↔ Even (S.filter (fun i => q.coeff {i} = 1)).card := by
  rw [eval_linear_eq_card_inter hq, even_iff_zmod2_card]

/-! ### Cut parity -/

lemma cutVal_zmod2 {N : ℕ} (a : Fin N → ℕ) (wt : Fin N → Fin N → ℕ)
    (hsym : ∀ i j, wt i j = wt j i) (S : Finset (Fin N)) :
    (cutVal a wt S : ZMod 2) = ∑ i ∈ S, (cutVal a wt {i} : ZMod 2) := by
  rw [← colWeight_cutCols a wt hsym S, colWeight_zmod2]
  apply sum_congr rfl
  intro i _
  rw [colWeight_cutCols a wt hsym]

lemma cutVal_even_iff {N : ℕ} (a : Fin N → ℕ) (wt : Fin N → Fin N → ℕ)
    (hsym : ∀ i j, wt i j = wt j i) (S : Finset (Fin N)) :
    Even (cutVal a wt S) ↔
      Even (S.filter (fun i => Odd (cutVal a wt {i}))).card := by
  have hcast : (cutVal a wt S : ZMod 2)
      = ((S.filter (fun i => Odd (cutVal a wt {i}))).card : ZMod 2) := by
    rw [cutVal_zmod2 a wt hsym]
    have hpt : ∀ i ∈ S, (cutVal a wt {i} : ZMod 2)
        = if Odd (cutVal a wt {i}) then 1 else 0 := by
      intro i _
      exact natCast_zmod2_odd _
    rw [sum_congr rfl hpt, Finset.sum_boole]
  rw [even_iff_zmod2_card, even_iff_zmod2_card, hcast]

lemma cutPoly_ne_zero_of_even {N : ℕ} (a : Fin N → ℕ) (wt : Fin N → Fin N → ℕ)
    (hsym : ∀ i j, wt i j = wt j i)
    (hcut : ∀ S : Finset (Fin N), S.Nonempty → ¬ 6 ∣ cutVal a wt S)
    {S : Finset (Fin N)} (hS : S.Nonempty)
    (hEven : Even (S.filter (fun i => Odd (cutVal a wt {i}))).card) :
    eval (cutPoly a wt) S ≠ 0 := by
  rw [cutPoly_eval_eq a wt hsym]
  have h2 : 2 ∣ cutVal a wt S :=
    even_iff_two_dvd.mp ((cutVal_even_iff a wt hsym S).mpr hEven)
  have h3 : ¬ 3 ∣ cutVal a wt S :=
    not_three_dvd_of_two_dvd_of_not_six h2 (hcut S hS)
  intro h0
  exact h3 ((ZMod.natCast_eq_zero_iff _ 3).mp h0)

/-! ### Index embeddings -/

def embFun {N n : ℕ} (hn : 0 < n) (f : Fin n → Fin N) (i : Nat) : Fin N :=
  if h : i < n then f ⟨i, h⟩ else f ⟨0, hn⟩

lemma embFun_lt {N n : ℕ} (hn : 0 < n) (f : Fin n → Fin N) {i : Nat} (hi : i < n) :
    embFun hn f i = f ⟨i, hi⟩ := by
  simp [embFun, hi]

lemma embFun_inj {N n : ℕ} (hn : 0 < n) {f : Fin n → Fin N}
    (hf : Function.Injective f) {i j : Nat} (hi : i < n) (hj : j < n)
    (h : embFun hn f i = embFun hn f j) : i = j := by
  rw [embFun_lt hn f hi, embFun_lt hn f hj] at h
  exact Fin.val_eq_of_eq (hf h)

def labOf {N n : ℕ} (hn : 0 < n) (F : Poly (ZMod 3) (Fin N) 2)
    (f : Fin n → Fin N) (i : Nat) : Nat :=
  (eval F {embFun hn f i}).val

def edgeOf {N n : ℕ} (hn : 0 < n) (F : Poly (ZMod 3) (Fin N) 2)
    (f : Fin n → Fin N) (i j : Nat) : Nat :=
  (eval F {embFun hn f i, embFun hn f j}).val

lemma labOf_le_two {N n : ℕ} (hn : 0 < n) (F : Poly (ZMod 3) (Fin N) 2)
    (f : Fin n → Fin N) (i : Nat) : labOf hn F f i ≤ 2 :=
  zmod3_val_le_two _

lemma edgeOf_le_two {N n : ℕ} (hn : 0 < n) (F : Poly (ZMod 3) (Fin N) 2)
    (f : Fin n → Fin N) (i j : Nat) : edgeOf hn F f i j ≤ 2 :=
  zmod3_val_le_two _

lemma edgeOf_symm {N n : ℕ} (hn : 0 < n) (F : Poly (ZMod 3) (Fin N) 2)
    (f : Fin n → Fin N) (i j : Nat) : edgeOf hn F f i j = edgeOf hn F f j i := by
  simp [edgeOf, Finset.pair_comm]

lemma labOf_cast {N n : ℕ} (hn : 0 < n) (F : Poly (ZMod 3) (Fin N) 2)
    (f : Fin n → Fin N) (i : Nat) :
    (labOf hn F f i : ZMod 3) = eval F {embFun hn f i} :=
  ZMod.natCast_zmod_val _

lemma edgeOf_cast {N n : ℕ} (hn : 0 < n) (F : Poly (ZMod 3) (Fin N) 2)
    (f : Fin n → Fin N) (i j : Nat) :
    (edgeOf hn F f i j : ZMod 3) = eval F {embFun hn f i, embFun hn f j} :=
  ZMod.natCast_zmod_val _

def imageIdx {N n : ℕ} (hn : 0 < n) (f : Fin n → Fin N) (S : List Nat) :
    Finset (Fin N) :=
  S.toFinset.image (embFun hn f)

lemma imageIdx_card {N n : ℕ} (hn : 0 < n) {f : Fin n → Fin N}
    (hf : Function.Injective f) {S : List Nat} (hS : ∀ i ∈ S, i < n) (hnodup : S.Nodup) :
    (imageIdx hn f S).card = S.length := by
  unfold imageIdx
  rw [Finset.card_image_of_injOn, List.toFinset_card_of_nodup hnodup]
  intro i hi j hj hij
  exact embFun_inj hn hf (hS i (List.mem_toFinset.mp hi)) (hS j (List.mem_toFinset.mp hj)) hij

lemma mem_imageIdx {N n : ℕ} (hn : 0 < n) (f : Fin n → Fin N) {S : List Nat} {x : Fin N} :
    x ∈ imageIdx hn f S ↔ ∃ i ∈ S, embFun hn f i = x := by
  simp [imageIdx, Finset.mem_image, List.mem_toFinset]

/-! ### List sums versus finset sums -/

lemma foldl_add_eq_sum_acc (S : List Nat) (g : Nat → Nat) (acc : Nat) :
    S.foldl (fun a i => a + g i) acc = acc + (S.map g).sum := by
  induction S generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp [List.foldl_cons, ih, List.sum_cons, Nat.add_assoc]

lemma foldl_add_eq_sum (S : List Nat) (g : Nat → Nat) :
    S.foldl (fun acc i => acc + g i) 0 = (S.map g).sum := by
  simpa using foldl_add_eq_sum_acc S g 0

lemma sum_map_toFinset (S : List Nat) (hnodup : S.Nodup) (g : Nat → Nat) :
    (S.map g).sum = ∑ i ∈ S.toFinset, g i := by
  induction S with
  | nil => simp
  | cons x xs ih =>
    have hx : x ∉ xs := (List.nodup_cons.mp hnodup).1
    have hxs : xs.Nodup := (List.nodup_cons.mp hnodup).2
    have hxset : x ∉ xs.toFinset := by simpa using hx
    simp [List.toFinset_cons, Finset.sum_insert hxset, ih hxs, List.sum_cons]

lemma foldl_add_toFinset (S : List Nat) (hnodup : S.Nodup) (g : Nat → Nat) :
    S.foldl (fun acc i => acc + g i) 0 = ∑ i ∈ S.toFinset, g i := by
  rw [foldl_add_eq_sum, sum_map_toFinset S hnodup]

lemma foldl_ite_sum_acc (S : List Nat) (p : Nat → Prop) [DecidablePred p]
    (g : Nat → Nat) (acc : Nat) :
    S.foldl (fun a j => if p j then a + g j else a) acc
      = acc + ((S.filter (fun j => decide (p j))).map g).sum := by
  induction S generalizing acc with
  | nil => simp
  | cons x xs ih =>
    by_cases hx : p x
    · simp [List.foldl_cons, hx, ih, List.sum_cons, Nat.add_assoc]
    · simp [List.foldl_cons, hx, ih]

lemma foldl_ite_sum (S : List Nat) (p : Nat → Prop) [DecidablePred p] (g : Nat → Nat) :
    S.foldl (fun acc j => if p j then acc + g j else acc) 0
      = ((S.filter (fun j => decide (p j))).map g).sum := by
  simpa using foldl_ite_sum_acc S p g 0

lemma filter_lt_toFinset (S : List Nat) (hnodup : S.Nodup) (i : Nat) :
    (S.filter (fun j => decide (i < j))).toFinset = S.toFinset.filter (fun j => i < j) := by
  ext j
  simp [List.mem_toFinset, List.mem_filter, Finset.mem_filter]

lemma inner_pair_sum (S : List Nat) (hnodup : S.Nodup) (i : Nat) (e : Nat → Nat → Nat) :
    S.foldl (fun acc j => if i < j then acc + e i j else acc) 0
      = ∑ j ∈ S.toFinset.filter (fun j => i < j), e i j := by
  have hnodup' : (S.filter (fun j => decide (i < j))).Nodup := hnodup.filter _
  rw [foldl_ite_sum, sum_map_toFinset _ hnodup', filter_lt_toFinset S hnodup]

lemma pair_foldl_sum (S : List Nat) (hnodup : S.Nodup) (e : Nat → Nat → Nat) :
    S.foldl (fun acc i =>
        acc + S.foldl (fun acc2 j => if i < j then acc2 + e i j else acc2) 0) 0
      = ∑ i ∈ S.toFinset, ∑ j ∈ S.toFinset.filter (fun j => i < j), e i j := by
  rw [foldl_add_toFinset S hnodup]
  apply Finset.sum_congr rfl
  intro i _
  exact inner_pair_sum S hnodup i e

/-! ### `bRaw` as a `ZMod 3` interpolation value -/

lemma natCast_mod3 (n : Nat) : ((n % 3 : Nat) : ZMod 3) = n := by
  rw [ZMod.natCast_eq_natCast_iff]
  exact Nat.mod_modEq n 3

lemma bRaw_cast (c : Nat → Nat) (e : Nat → Nat → Nat) (S : List Nat) :
    (bRaw c e S : ZMod 3) =
      ((S.foldl (fun acc i =>
          acc + S.foldl (fun acc2 j => if i < j then acc2 + e i j else acc2) 0) 0 : Nat) : ZMod 3)
        - (((S.length + 1) % 3 : Nat) : ZMod 3)
          * ((S.foldl (fun acc i => acc + c i) 0 : Nat) : ZMod 3) := by
  set cs := S.foldl (fun acc i => acc + c i) 0
  set es := S.foldl (fun acc i =>
      acc + S.foldl (fun acc2 j => if i < j then acc2 + e i j else acc2) 0) 0
  set km2 := (S.length + 1) % 3
  have hprod : (km2 * (cs % 3)) % 3 < 3 := Nat.mod_lt _ (by decide)
  have hle : (km2 * (cs % 3)) % 3 ≤ (es % 3) + 3 := by omega
  have hb : bRaw c e S =
      ((es % 3) + 3 - (km2 * (cs % 3)) % 3) % 3 := rfl
  rw [hb, natCast_mod3, Nat.cast_sub hle, Nat.cast_add, natCast_mod3]
  have h3 : ((3 : Nat) : ZMod 3) = 0 := by decide
  rw [h3, add_zero, natCast_mod3, Nat.cast_mul, natCast_mod3, natCast_mod3]

lemma km2_eq_card_sub_two (k : Nat) :
    (((k + 1) % 3 : Nat) : ZMod 3) = (k : ZMod 3) - 2 := by
  have h : ((k + 1 : Nat) : ZMod 3) = (k : ZMod 3) - 2 := by
    have h2 : (2 : ZMod 3) = -1 := by decide
    rw [Nat.cast_add, Nat.cast_one, h2]
    ring
  rw [← h, natCast_mod3]

/-! ### Pair sums reindex along an injective embedding -/

lemma two_mul_two_zmod3 : (2 : ZMod 3) * 2 = 1 := by decide

lemma erase_eq_filter_lt_union {ι : Type} [DecidableEq ι] [LinearOrder ι]
    {V : Finset ι} {x : ι} (hx : x ∈ V) :
    V.erase x = V.filter (fun y => y < x) ∪ V.filter (fun y => x < y) := by
  ext y
  simp only [mem_erase, mem_union, mem_filter]
  constructor
  · rintro ⟨hne, hy⟩
    rcases lt_or_gt_of_ne hne with h | h
    · exact Or.inl ⟨hy, h⟩
    · exact Or.inr ⟨hy, h⟩
  · rintro (⟨hy, hlt⟩ | ⟨hy, hlt⟩)
    · exact ⟨ne_of_lt hlt, hy⟩
    · exact ⟨ne_of_gt hlt, hy⟩

lemma disjoint_lt_filters {ι : Type} [DecidableEq ι] [LinearOrder ι]
    (V : Finset ι) (x : ι) :
    Disjoint (V.filter (fun y => y < x)) (V.filter (fun y => x < y)) := by
  refine Finset.disjoint_left.mpr ?_
  intro y hy1 hy2
  exact lt_asymm (mem_filter.mp hy1).2 (mem_filter.mp hy2).2

lemma sum_erase_eq_two_mul_pairs {ι : Type} [DecidableEq ι] [LinearOrder ι]
    (V : Finset ι) (g : ι → ι → ZMod 3) (hsym : ∀ x y, g x y = g y x) :
    ∑ x ∈ V, ∑ y ∈ V.erase x, g x y
      = 2 * ∑ x ∈ V, ∑ y ∈ V.filter (fun y => x < y), g x y := by
  have hsplit : ∀ x ∈ V,
      ∑ y ∈ V.erase x, g x y
        = ∑ y ∈ V.filter (fun y => y < x), g x y
          + ∑ y ∈ V.filter (fun y => x < y), g x y := by
    intro x hx
    rw [erase_eq_filter_lt_union hx, Finset.sum_union (disjoint_lt_filters V x)]
  have hswap :
      ∑ x ∈ V, ∑ y ∈ V.filter (fun y => y < x), g x y
        = ∑ x ∈ V, ∑ y ∈ V.filter (fun y => x < y), g x y := by
    calc
      ∑ x ∈ V, ∑ y ∈ V.filter (fun y => y < x), g x y
          = ∑ x ∈ V, ∑ y ∈ V, (if y < x then g x y else 0) := by
            apply sum_congr rfl; intro x _; rw [Finset.sum_filter]
      _ = ∑ y ∈ V, ∑ x ∈ V, (if y < x then g x y else 0) := Finset.sum_comm
      _ = ∑ y ∈ V, ∑ x ∈ V, (if y < x then g y x else 0) := by
            apply sum_congr rfl; intro y _
            apply sum_congr rfl; intro x _
            by_cases h : y < x
            · simp [h, hsym]
            · simp [h]
      _ = ∑ x ∈ V, ∑ y ∈ V.filter (fun y => x < y), g x y := by
            apply sum_congr rfl; intro x _; rw [Finset.sum_filter]
  rw [sum_congr rfl hsplit, Finset.sum_add_distrib, hswap]
  ring

lemma image_erase_emb {N n : ℕ} (hn : 0 < n) {f : Fin n → Fin N}
    (hf : Function.Injective f) {S : Finset Nat} (hS : ∀ i ∈ S, i < n) {i : Nat}
    (hi : i ∈ S) :
    (S.image (embFun hn f)).erase (embFun hn f i) = (S.erase i).image (embFun hn f) := by
  ext y
  simp only [Finset.mem_erase, Finset.mem_image]
  constructor
  · rintro ⟨hne, j, hj, rfl⟩
    refine ⟨j, ⟨?_, hj⟩, rfl⟩
    intro hji
    subst hji
    exact hne rfl
  · rintro ⟨j, ⟨hji, hj⟩, rfl⟩
    refine ⟨?_, j, hj, rfl⟩
    intro heq
    exact hji (embFun_inj hn hf (hS j hj) (hS i hi) heq)

lemma sum_erase_reindex {N n : ℕ} (hn : 0 < n) {f : Fin n → Fin N}
    (hf : Function.Injective f) {S : Finset Nat} (hS : ∀ i ∈ S, i < n)
    (g : Fin N → Fin N → ZMod 3) :
    ∑ i ∈ S, ∑ j ∈ S.erase i, g (embFun hn f i) (embFun hn f j)
      = ∑ x ∈ S.image (embFun hn f), ∑ y ∈ (S.image (embFun hn f)).erase x, g x y := by
  have hinj : Set.InjOn (embFun hn f) S := by
    intro a ha b hb hab
    exact embFun_inj hn hf (hS a ha) (hS b hb) hab
  rw [Finset.sum_image hinj]
  apply Finset.sum_congr rfl
  intro i hi
  have hinj' : Set.InjOn (embFun hn f) (S.erase i) :=
    hinj.mono (Finset.erase_subset _ _)
  rw [image_erase_emb hn hf hS hi, Finset.sum_image hinj']

lemma pair_sum_reindex {N n : ℕ} (hn : 0 < n) {f : Fin n → Fin N}
    (hf : Function.Injective f) {S : Finset Nat} (hS : ∀ i ∈ S, i < n)
    (g : Fin N → Fin N → ZMod 3) (hsym : ∀ x y, g x y = g y x) :
    ∑ i ∈ S, ∑ j ∈ S.filter (fun j => i < j), g (embFun hn f i) (embFun hn f j)
      = ∑ x ∈ S.image (embFun hn f), ∑ y ∈ (S.image (embFun hn f)).filter (fun y => x < y),
          g x y := by
  have hL := sum_erase_eq_two_mul_pairs S
    (fun i j => g (embFun hn f i) (embFun hn f j)) (fun i j => hsym _ _)
  have hR := sum_erase_eq_two_mul_pairs (S.image (embFun hn f)) g hsym
  have hEq := sum_erase_reindex hn hf hS g
  have h2 : (2 : ZMod 3) *
      (∑ i ∈ S, ∑ j ∈ S.filter (fun j => i < j), g (embFun hn f i) (embFun hn f j))
      = 2 * ∑ x ∈ S.image (embFun hn f),
          ∑ y ∈ (S.image (embFun hn f)).filter (fun y => x < y), g x y := by
    rw [← hL, ← hR, hEq]
  -- multiply by `2`, using `2 * 2 = 1`
  have := congrArg (fun t : ZMod 3 => (2 : ZMod 3) * t) h2
  simpa [← mul_assoc, two_mul_two_zmod3] using this

lemma singleton_sum_reindex {N n : ℕ} (hn : 0 < n) {f : Fin n → Fin N}
    (hf : Function.Injective f) {S : Finset Nat} (hS : ∀ i ∈ S, i < n)
    (F : Poly (ZMod 3) (Fin N) 2) :
    ∑ i ∈ S, eval F {embFun hn f i}
      = ∑ x ∈ S.image (embFun hn f), eval F {x} := by
  have hinj : Set.InjOn (embFun hn f) S := by
    intro a ha b hb hab
    exact embFun_inj hn hf (hS a ha) (hS b hb) hab
  rw [Finset.sum_image hinj]

/-! ### Interpolation along an embedding recovers `bRaw` -/

lemma bRaw_eq_eval_val {N n : ℕ} (hn : 0 < n) (F : Poly (ZMod 3) (Fin N) 2)
    {f : Fin n → Fin N} (hf : Function.Injective f)
    {S : List Nat} (hS : ∀ i ∈ S, i < n) (hnodup : S.Nodup) :
    bRaw (labOf hn F f) (edgeOf hn F f) S = (eval F (imageIdx hn f S)).val := by
  have hSfin : ∀ i ∈ S.toFinset, i < n := fun i hi => hS i (List.mem_toFinset.mp hi)
  have hinterp := interp_deg2 F (imageIdx hn f S)
  have hpairs :
      ∑ x ∈ imageIdx hn f S, ∑ y ∈ (imageIdx hn f S).filter (fun y => x < y),
          eval F {x, y}
        = ∑ i ∈ S.toFinset, ∑ j ∈ S.toFinset.filter (fun j => i < j),
            eval F {embFun hn f i, embFun hn f j} := by
    simpa [imageIdx] using
      (pair_sum_reindex hn hf hSfin (fun x y => eval F {x, y})
        (fun x y => by rw [Finset.pair_comm])).symm
  have hsing :
      ∑ x ∈ imageIdx hn f S, eval F {x}
        = ∑ i ∈ S.toFinset, eval F {embFun hn f i} := by
    simpa [imageIdx] using (singleton_sum_reindex hn hf hSfin F).symm
  have hcard : ((imageIdx hn f S).card : ZMod 3) = (S.length : ZMod 3) := by
    rw [imageIdx_card hn hf hS hnodup]
  have hcs :
      ((S.foldl (fun acc i => acc + labOf hn F f i) 0 : Nat) : ZMod 3)
        = ∑ i ∈ S.toFinset, eval F {embFun hn f i} := by
    rw [foldl_add_toFinset S hnodup]
    simp_rw [Nat.cast_sum, labOf_cast]
  have hes :
      ((S.foldl (fun acc i =>
          acc + S.foldl (fun acc2 j =>
            if i < j then acc2 + edgeOf hn F f i j else acc2) 0) 0 : Nat) : ZMod 3)
        = ∑ i ∈ S.toFinset, ∑ j ∈ S.toFinset.filter (fun j => i < j),
            eval F {embFun hn f i, embFun hn f j} := by
    rw [pair_foldl_sum S hnodup]
    simp_rw [Nat.cast_sum, edgeOf_cast]
  have hb := bRaw_cast (labOf hn F f) (edgeOf hn F f) S
  have hval : (bRaw (labOf hn F f) (edgeOf hn F f) S : ZMod 3)
      = eval F (imageIdx hn f S) := by
    rw [hb, hes, hcs, km2_eq_card_sub_two, hinterp, hpairs, hsing, hcard]
  have hlt : bRaw (labOf hn F f) (edgeOf hn F f) S < 3 := by
    unfold bRaw
    exact Nat.mod_lt _ (by decide)
  rw [← hval, ZMod.val_natCast_of_lt hlt]

lemma bRaw_ne_zero_of_eval {N n : ℕ} (hn : 0 < n) (F : Poly (ZMod 3) (Fin N) 2)
    {f : Fin n → Fin N} (hf : Function.Injective f)
    {S : List Nat} (hS : ∀ i ∈ S, i < n) (hnodup : S.Nodup)
    (hne : eval F (imageIdx hn f S) ≠ 0) :
    bRaw (labOf hn F f) (edgeOf hn F f) S ≠ 0 := by
  intro h0
  apply hne
  have := bRaw_eq_eval_val hn F hf hS hnodup
  rw [h0] at this
  have hval0 : (eval F (imageIdx hn f S)).val = 0 := this.symm
  rw [← ZMod.natCast_zmod_val (eval F (imageIdx hn f S)), hval0, Nat.cast_zero]

/-! ### Mask lists -/

lemma vertsOf_nodup (n mask : Nat) : (vertsOf n mask).Nodup :=
  (List.nodup_range).filter _

lemma vertsOf_all_lt {n mask : Nat} : ∀ i ∈ vertsOf n mask, i < n :=
  fun _ hi => vertsOf_lt hi

lemma vertsOf_ne_nil {v mask : Nat} (hm : mask < 2 ^ v) (hne : mask ≠ 0) :
    vertsOf v mask ≠ [] := by
  intro hnil
  apply hne
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < v
  · have : i ∉ vertsOf v mask := by simp [hnil]
    have hbit : bitOn mask i = false := by
      cases h : bitOn mask i
      · rfl
      · exact absurd (mem_vertsOf.mpr ⟨hi, h⟩) this
    have : mask.testBit i = false := by
      cases ht : mask.testBit i
      · rfl
      · exact absurd ((bitOn_iff mask i).mpr ht) (by simp [hbit])
    simp [this]
  · have hle : v ≤ i := Nat.le_of_not_gt hi
    have : mask.testBit i = false :=
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) hle))
    simp [this]

lemma imageIdx_verts_subset_B {N n : ℕ} (hn : 0 < n) {f : Fin n → Fin N}
    {B : Finset (Fin N)} (hfB : ∀ i, f i ∈ B) {mask : Nat} :
    imageIdx hn f (vertsOf n mask) ⊆ B := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := (mem_imageIdx hn f).mp hx
  have hi' : i < n := vertsOf_lt hi
  rw [embFun_lt hn f hi']
  exact hfB _

lemma imageIdx_verts_inter_B {N n : ℕ} (hn : 0 < n) {f : Fin n → Fin N}
    {B : Finset (Fin N)} (hfB : ∀ i, f i ∈ B) {mask : Nat} :
    imageIdx hn f (vertsOf n mask) ∩ B = imageIdx hn f (vertsOf n mask) :=
  Finset.inter_eq_left.mpr (imageIdx_verts_subset_B hn hfB)

lemma even_card_imageIdx {N n : ℕ} (hn : 0 < n) {f : Fin n → Fin N}
    (hf : Function.Injective f) {S : List Nat} (hS : ∀ i ∈ S, i < n) (hnodup : S.Nodup)
    (heven : S.length % 2 = 0) :
    Even (imageIdx hn f S).card := by
  rw [imageIdx_card hn hf hS hnodup]
  exact Nat.even_iff.mpr heven

lemma even_card_image_verts {N n : ℕ} (hn : 0 < n) {f : Fin n → Fin N}
    (hf : Function.Injective f) {mask : Nat}
    (heven : (vertsOf n mask).length % 2 = 0) :
    Even (imageIdx hn f (vertsOf n mask)).card :=
  even_card_imageIdx hn hf vertsOf_all_lt (vertsOf_nodup n mask) heven

/-! ### Sorted embeddings -/

lemma injective_comp_sort {N n : ℕ} {f : Fin n → Fin N} (hf : Function.Injective f)
    (lab : Fin n → Nat) : Function.Injective (f ∘ Tuple.sort lab) :=
  hf.comp (Tuple.sort lab).injective

lemma mem_comp_sort {N n : ℕ} {T : Finset (Fin N)} (hT : T.card = n)
    (lab : Fin n → Nat) (i : Fin n) :
    (T.orderEmbOfFin hT ∘ Tuple.sort lab) i ∈ T :=
  Finset.orderEmbOfFin_mem T hT _

lemma lab_monotone_sort {n : ℕ} (lab : Fin n → Nat) :
    Monotone (lab ∘ Tuple.sort lab) :=
  Tuple.monotone_sort lab

lemma sorted_labOf {N n : ℕ} (hn : 0 < n) (F : Poly (ZMod 3) (Fin N) 2)
    {f : Fin n → Fin N}
    (hmono : Monotone (fun i : Fin n => (eval F {f i}).val)) :
    ∀ i, i + 1 < n → labOf hn F f i ≤ labOf hn F f (i + 1) := by
  intro i hi
  have hi' : i < n := Nat.lt_of_succ_lt hi
  have hle : (⟨i, hi'⟩ : Fin n) ≤ ⟨i + 1, hi⟩ := Nat.le_succ i
  have := hmono hle
  simpa [labOf, embFun, hi', hi] using this

/-! ### Eight odd vertices are impossible -/

lemma edgeOf_one_or_two {N n : ℕ} (hn : 0 < n) (F : Poly (ZMod 3) (Fin N) 2)
    (f : Fin n → Fin N) {i j : Nat}
    (hne : eval F {embFun hn f i, embFun hn f j} ≠ 0) :
    edgeOf hn F f i j = 1 ∨ edgeOf hn F f i j = 2 :=
  zmod3_val_eq_one_or_two hne

lemma rawValid_of_nonzero {N n : ℕ} (hn : 0 < n) (F : Poly (ZMod 3) (Fin N) 2)
    {f : Fin n → Fin N} (hf : Function.Injective f)
    (hF : ∀ V : Finset (Fin N), V.Nonempty → V ⊆ Finset.univ.image f →
      Even V.card → eval F V ≠ 0) :
    RawValid (labOf hn F f) (edgeOf hn F f) n := by
  intro mask hmask hne heven
  have hS : ∀ i ∈ vertsOf n mask, i < n := vertsOf_all_lt
  have hnodup := vertsOf_nodup n mask
  have hnil : vertsOf n mask ≠ [] := vertsOf_ne_nil hmask hne
  have hVne : (imageIdx hn f (vertsOf n mask)).Nonempty := by
    obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil _ hnil
    exact ⟨embFun hn f i, (mem_imageIdx hn f).mpr ⟨i, hi, rfl⟩⟩
  have hsub : imageIdx hn f (vertsOf n mask) ⊆ Finset.univ.image f := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := (mem_imageIdx hn f).mp hx
    have hi' : i < n := vertsOf_lt hi
    refine Finset.mem_image.mpr ⟨⟨i, hi'⟩, Finset.mem_univ _, ?_⟩
    exact (embFun_lt hn f hi').symm
  have hEven : Even (imageIdx hn f (vertsOf n mask)).card :=
    even_card_image_verts hn hf heven
  exact bRaw_ne_zero_of_eval hn F hf hS hnodup (hF _ hVne hsub hEven)

lemma no_deg2_eight_B {N : ℕ} (F : Poly (ZMod 3) (Fin N) 2) (B : Finset (Fin N))
    (hB8 : 8 ≤ B.card)
    (hF : ∀ V : Finset (Fin N), V.Nonempty → Even (V ∩ B).card → eval F V ≠ 0) :
    False := by
  obtain ⟨T, hTB, hTcard⟩ := Finset.exists_subset_card_eq hB8
  let emb0 : Fin 8 → Fin N := T.orderEmbOfFin hTcard
  let lab : Fin 8 → Nat := fun i => (eval F {emb0 i}).val
  let f : Fin 8 → Fin N := emb0 ∘ Tuple.sort lab
  have hf : Function.Injective f :=
    injective_comp_sort (T.orderEmbOfFin hTcard).injective lab
  have hfB : ∀ i, f i ∈ B := fun i => hTB (mem_comp_sort hTcard lab i)
  have hmono : Monotone (fun i : Fin 8 => (eval F {f i}).val) :=
    lab_monotone_sort lab
  have hn : 0 < 8 := by decide
  let c := labOf hn F f
  let e := edgeOf hn F f
  have hc : ∀ i < 8, c i ≤ 2 := fun i _ => labOf_le_two hn F f i
  have hsort : ∀ i, i + 1 < 8 → c i ≤ c (i + 1) := sorted_labOf hn F hmono
  have he : ∀ i j, i < j → j < 8 → e i j = 1 ∨ e i j = 2 := by
    intro i j hij hj
    have hi : i < 8 := lt_trans hij hj
    have hne : f ⟨i, hi⟩ ≠ f ⟨j, hj⟩ := fun h =>
      Nat.ne_of_lt hij (Fin.val_eq_of_eq (hf h))
    have hpair : eval F {embFun hn f i, embFun hn f j} ≠ 0 := by
      have hsub : ({f ⟨i, hi⟩, f ⟨j, hj⟩} : Finset (Fin N)) ⊆ B := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hfB _
        · exact hfB _
      have hcard : ({f ⟨i, hi⟩, f ⟨j, hj⟩} : Finset (Fin N)).card = 2 := by
        rw [Finset.card_insert_of_notMem (by simp [hne]), Finset.card_singleton]
      have hVne : ({f ⟨i, hi⟩, f ⟨j, hj⟩} : Finset (Fin N)).Nonempty := by
        simp
      have hEven : Even (({f ⟨i, hi⟩, f ⟨j, hj⟩} : Finset (Fin N)) ∩ B).card := by
        rw [Finset.inter_eq_left.mpr hsub, hcard]
        exact even_two
      have := hF _ hVne hEven
      simpa [embFun_lt hn f hi, embFun_lt hn f hj] using this
    exact edgeOf_one_or_two hn F f hpair
  have hsym : ∀ i j, e i j = e j i := fun i j => edgeOf_symm hn F f i j
  have hraw : RawValid c e 8 := by
    refine rawValid_of_nonzero hn F hf ?_
    intro V hV hsub hEven
    have hVB : V ⊆ B := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hsub hx)
      exact hfB i
    have : Even (V ∩ B).card := by
      rwa [Finset.inter_eq_left.mpr hVB]
    exact hF V hV this
  exact no_rawValid_B8 c e hc hsort he hsym hraw

/-! ### Seven odd vertices plus one even vertex are impossible -/

def a1Emb {N : ℕ} (b : Fin 7 → Fin N) (a : Fin N) : Fin 8 → Fin N :=
  fun i => if h : i.val < 7 then b ⟨i.val, h⟩ else a

lemma a1Emb_lt {N : ℕ} (b : Fin 7 → Fin N) (a : Fin N) {i : Fin 8} (hi : i.val < 7) :
    a1Emb b a i = b ⟨i.val, hi⟩ := by
  simp [a1Emb, hi]

lemma a1Emb_seven {N : ℕ} (b : Fin 7 → Fin N) (a : Fin N) :
    a1Emb b a ⟨7, by decide⟩ = a := by
  simp [a1Emb]

lemma a1Emb_inj {N : ℕ} {b : Fin 7 → Fin N} {a : Fin N}
    (hb : Function.Injective b) (ha : a ∉ Set.range b) :
    Function.Injective (a1Emb b a) := by
  intro i j hij
  by_cases hi : i.val < 7
  · by_cases hj : j.val < 7
    · have : b ⟨i.val, hi⟩ = b ⟨j.val, hj⟩ := by
        simpa [a1Emb_lt b a hi, a1Emb_lt b a hj] using hij
      exact Fin.ext (congrArg (fun t : Fin 7 => t.val) (hb this))
    · have hj7 : j.val = 7 := by omega
      have : b ⟨i.val, hi⟩ = a := by
        have hj' : j = ⟨7, by decide⟩ := Fin.ext hj7
        have hij' : a1Emb b a i = a1Emb b a j := hij
        rw [a1Emb_lt b a hi, hj', a1Emb_seven] at hij'
        exact hij'
      exact absurd ⟨⟨i.val, hi⟩, this⟩ ha
  · have hi7 : i.val = 7 := by omega
    by_cases hj : j.val < 7
    · have : a = b ⟨j.val, hj⟩ := by
        have hi' : i = ⟨7, by decide⟩ := Fin.ext hi7
        have hij' : a1Emb b a i = a1Emb b a j := hij
        rw [hi', a1Emb_seven, a1Emb_lt b a hj] at hij'
        exact hij'
      exact absurd ⟨⟨j.val, hj⟩, this.symm⟩ ha
    · have hj7 : j.val = 7 := by omega
      exact Fin.ext (hi7.trans hj7.symm)

lemma vertsOf_append_seven_nodup (mask : Nat) :
    (vertsOf 7 mask ++ [7]).Nodup := by
  refine List.nodup_append.mpr ⟨vertsOf_nodup 7 mask, List.nodup_singleton _, ?_⟩
  intro x hx y hy
  have hx7 : x < 7 := vertsOf_lt hx
  have hy7 : y = 7 := by simpa using hy
  omega

lemma vertsOf_append_seven_lt (mask : Nat) :
    ∀ i ∈ vertsOf 7 mask ++ [7], i < 8 := by
  intro i hi
  rcases List.mem_append.mp hi with hi | hi
  · exact Nat.lt_succ_of_lt (vertsOf_lt hi)
  · simp at hi; omega

lemma imageIdx_append_seven {N : ℕ} (hn : 0 < 8) (f : Fin 8 → Fin N) (mask : Nat) :
    imageIdx hn f (vertsOf 7 mask ++ [7])
      = insert (embFun hn f 7) (imageIdx hn f (vertsOf 7 mask)) := by
  ext x
  simp only [mem_imageIdx, Finset.mem_insert, List.mem_append, List.mem_singleton]
  constructor
  · rintro ⟨i, hi | hi, rfl⟩
    · exact Or.inr ⟨i, hi, rfl⟩
    · subst hi; exact Or.inl rfl
  · rintro (rfl | ⟨i, hi, rfl⟩)
    · exact ⟨7, Or.inr rfl, rfl⟩
    · exact ⟨i, Or.inl hi, rfl⟩

lemma seven_not_mem_vertsOf (mask : Nat) : 7 ∉ vertsOf 7 mask := by
  intro h
  exact Nat.lt_irrefl 7 (vertsOf_lt h)

lemma foldl_ite_congr (S : List Nat) (p : Nat → Prop) [DecidablePred p]
    (g g' : Nat → Nat) (h : ∀ j ∈ S, p j → g j = g' j) (acc : Nat) :
    S.foldl (fun a j => if p j then a + g j else a) acc
      = S.foldl (fun a j => if p j then a + g' j else a) acc := by
  induction S generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    by_cases hx : p x
    · simp [hx, h x (by simp) hx]
      exact ih (fun j hj hp => h j (by simp [hj]) hp) _
    · simp [hx]
      exact ih (fun j hj hp => h j (by simp [hj]) hp) _

lemma foldl_add_congr (S : List Nat) (g g' : Nat → Nat)
    (h : ∀ i ∈ S, g i = g' i) (acc : Nat) :
    S.foldl (fun a i => a + g i) acc = S.foldl (fun a i => a + g' i) acc := by
  induction S generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons, h x (by simp)]
    exact ih (fun i hi => h i (by simp [hi])) _

lemma bRawA1_eq_bRaw (c : Nat → Nat) (e : Nat → Nat → Nat) (eA : Nat → Nat)
    (he : ∀ i < 7, e i 7 = eA i) (_hsym : ∀ i j, e i j = e j i)
    (S : List Nat) (hS : ∀ x ∈ S, x ≤ 7) :
    bRawA1 c e eA S = bRaw c e S := by
  have hinner : ∀ i ∈ S,
      S.foldl (fun acc2 j =>
          if i < j then acc2 + (if j = 7 then eA i else e i j) else acc2) 0
        = S.foldl (fun acc2 j => if i < j then acc2 + e i j else acc2) 0 := by
    intro i hi
    refine foldl_ite_congr S (fun j => i < j)
      (fun j => if j = 7 then eA i else e i j) (e i) ?_ 0
    intro j hj hij
    by_cases hj7 : j = 7
    · have hi7 : i < 7 := by
        have := hS i hi
        omega
      simp [hj7, he i hi7]
    · simp [hj7]
  have hfold :
      S.foldl (fun acc i =>
          acc + S.foldl (fun acc2 j =>
            if i < j then acc2 + (if j = 7 then eA i else e i j) else acc2) 0) 0
        = S.foldl (fun acc i =>
          acc + S.foldl (fun acc2 j => if i < j then acc2 + e i j else acc2) 0) 0 :=
    foldl_add_congr S _ _ hinner 0
  simp [bRawA1, bRaw, hfold]

lemma no_deg2_seven_B_one_A {N : ℕ} (F : Poly (ZMod 3) (Fin N) 2)
    (B : Finset (Fin N)) (hB : B.card = 7) (hA : (univ \ B).card = 1)
    (hF : ∀ V : Finset (Fin N), V.Nonempty → Even (V ∩ B).card → eval F V ≠ 0) :
    False := by
  let emb0 : Fin 7 → Fin N := B.orderEmbOfFin hB
  let lab : Fin 7 → Nat := fun i => (eval F {emb0 i}).val
  let b : Fin 7 → Fin N := emb0 ∘ Tuple.sort lab
  have hb : Function.Injective b :=
    injective_comp_sort (B.orderEmbOfFin hB).injective lab
  have hbB : ∀ i, b i ∈ B := fun i => Finset.orderEmbOfFin_mem B hB _
  have hAne : (univ \ B).Nonempty := by
    rw [← Finset.card_pos, hA]
    decide
  let a : Fin N := (univ \ B).min' hAne
  have haA : a ∈ univ \ B := Finset.min'_mem _ _
  have haB : a ∉ B := (Finset.mem_sdiff.mp haA).2
  have haRange : a ∉ Set.range b := by
    rintro ⟨i, hi⟩
    exact haB (hi ▸ hbB i)
  let f : Fin 8 → Fin N := a1Emb b a
  have hf : Function.Injective f := a1Emb_inj hb haRange
  have hmono : Monotone (fun i : Fin 7 => (eval F {b i}).val) :=
    lab_monotone_sort lab
  have hn8 : 0 < 8 := by decide
  have hn7 : 0 < 7 := by decide
  let c := labOf hn8 F f
  let e := edgeOf hn8 F f
  let eA : Nat → Nat := fun i => edgeOf hn8 F f i 7
  have hsort : ∀ i, i + 1 < 7 → c i ≤ c (i + 1) := by
    intro i hi
    have hi' : i < 7 := Nat.lt_of_succ_lt hi
    have hle : (⟨i, hi'⟩ : Fin 7) ≤ ⟨i + 1, hi⟩ := Nat.le_succ i
    have hmono' := hmono hle
    have hf_i : f ⟨i, by omega⟩ = b ⟨i, hi'⟩ := a1Emb_lt b a hi'
    have hf_s : f ⟨i + 1, by omega⟩ = b ⟨i + 1, hi⟩ := a1Emb_lt b a hi
    simp [c, labOf, embFun, show i < 8 by omega, show i + 1 < 8 by omega, hf_i, hf_s]
    exact hmono'
  have hraw : RawValid c e 7 := by
    intro mask hmask hne heven
    have hS : ∀ i ∈ vertsOf 7 mask, i < 8 := fun i hi =>
      Nat.lt_succ_of_lt (vertsOf_lt hi)
    have hnodup := vertsOf_nodup 7 mask
    have hnil : vertsOf 7 mask ≠ [] := vertsOf_ne_nil hmask hne
    have hVne : (imageIdx hn8 f (vertsOf 7 mask)).Nonempty := by
      obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil _ hnil
      exact ⟨embFun hn8 f i, (mem_imageIdx hn8 f).mpr ⟨i, hi, rfl⟩⟩
    have hVB : imageIdx hn8 f (vertsOf 7 mask) ⊆ B := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := (mem_imageIdx hn8 f).mp hx
      have hi7 : i < 7 := vertsOf_lt hi
      have : embFun hn8 f i = b ⟨i, hi7⟩ := by
        rw [embFun_lt hn8 f (Nat.lt_succ_of_lt hi7)]
        exact a1Emb_lt b a hi7
      rw [this]
      exact hbB _
    have hEven : Even (imageIdx hn8 f (vertsOf 7 mask)).card :=
      even_card_imageIdx hn8 hf
        (fun i hi => Nat.lt_succ_of_lt (vertsOf_lt hi)) (vertsOf_nodup 7 mask) heven
    have hEvenB : Even ((imageIdx hn8 f (vertsOf 7 mask)) ∩ B).card := by
      rwa [Finset.inter_eq_left.mpr hVB]
    exact bRaw_ne_zero_of_eval hn8 F hf hS hnodup (hF _ hVne hEvenB)
  have hc : ∀ i < 8, c i ≤ 2 := fun i _ => labOf_le_two hn8 F f i
  have he : ∀ i j, i < j → j < 7 → e i j = 1 ∨ e i j = 2 := by
    intro i j hij hj
    have hi : i < 8 := by omega
    have hj8 : j < 8 := by omega
    have hne : f ⟨i, hi⟩ ≠ f ⟨j, hj8⟩ := fun h =>
      Nat.ne_of_lt hij (Fin.val_eq_of_eq (hf h))
    have hi7 : i < 7 := lt_trans hij hj
    have hsub : ({f ⟨i, hi⟩, f ⟨j, hj8⟩} : Finset (Fin N)) ⊆ B := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · simpa [f, a1Emb_lt b a (i := ⟨i, hi⟩) hi7] using hbB ⟨i, hi7⟩
      · simpa [f, a1Emb_lt b a (i := ⟨j, hj8⟩) hj] using hbB ⟨j, hj⟩
    have hcard : ({f ⟨i, hi⟩, f ⟨j, hj8⟩} : Finset (Fin N)).card = 2 := by
      rw [Finset.card_insert_of_notMem (by simp [hne]), Finset.card_singleton]
    have hpair : eval F {embFun hn8 f i, embFun hn8 f j} ≠ 0 := by
      have := hF ({f ⟨i, hi⟩, f ⟨j, hj8⟩}) (by simp)
        (by rw [Finset.inter_eq_left.mpr hsub, hcard]; exact even_two)
      simpa [embFun_lt hn8 f hi, embFun_lt hn8 f hj8] using this
    exact edgeOf_one_or_two hn8 F f hpair
  have heA : ∀ i < 7, eA i ≤ 2 := fun i _ => edgeOf_le_two hn8 F f i 7
  have hsym : ∀ i j, e i j = e j i := fun i j => edgeOf_symm hn8 F f i j
  have hA1 : ∀ mask < 2 ^ 7, (vertsOf 7 mask).length % 2 = 0 →
      bRawA1 c e eA (vertsOf 7 mask ++ [7]) ≠ 0 := by
    intro mask hmask heven
    have hS : ∀ i ∈ vertsOf 7 mask ++ [7], i < 8 := vertsOf_append_seven_lt mask
    have hnodup := vertsOf_append_seven_nodup mask
    have hVne : (imageIdx hn8 f (vertsOf 7 mask ++ [7])).Nonempty := by
      refine ⟨embFun hn8 f 7, (mem_imageIdx hn8 f).mpr ⟨7, by simp, rfl⟩⟩
    have himgB : imageIdx hn8 f (vertsOf 7 mask) ⊆ B := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := (mem_imageIdx hn8 f).mp hx
      have hi7 : i < 7 := vertsOf_lt hi
      have : embFun hn8 f i = b ⟨i, hi7⟩ := by
        rw [embFun_lt hn8 f (Nat.lt_succ_of_lt hi7)]
        exact a1Emb_lt b a hi7
      rw [this]
      exact hbB _
    have ha_eq : embFun hn8 f 7 = a := by
      rw [embFun_lt hn8 f (by decide)]
      exact a1Emb_seven b a
    have hinter :
        imageIdx hn8 f (vertsOf 7 mask ++ [7]) ∩ B
          = imageIdx hn8 f (vertsOf 7 mask) := by
      rw [imageIdx_append_seven hn8 f mask, ha_eq]
      ext x
      simp only [Finset.mem_inter, Finset.mem_insert]
      constructor
      · rintro ⟨hx | hx, hxB⟩
        · subst hx; exact absurd hxB haB
        · exact hx
      · intro hx
        exact ⟨Or.inr hx, himgB hx⟩
    have hEvenB :
        Even ((imageIdx hn8 f (vertsOf 7 mask ++ [7])) ∩ B).card := by
      rw [hinter]
      exact even_card_imageIdx hn8 hf
        (fun i hi => Nat.lt_succ_of_lt (vertsOf_lt hi)) (vertsOf_nodup 7 mask) heven
    have hbRaw : bRaw c e (vertsOf 7 mask ++ [7]) ≠ 0 :=
      bRaw_ne_zero_of_eval hn8 F hf hS hnodup (hF _ hVne hEvenB)
    have hle : ∀ x ∈ vertsOf 7 mask ++ [7], x ≤ 7 := by
      intro x hx
      have := vertsOf_append_seven_lt mask x hx
      omega
    have heq : ∀ i < 7, e i 7 = eA i := fun _ _ => rfl
    rwa [bRawA1_eq_bRaw c e eA heq hsym _ hle]
  exact no_A1Valid c e eA hsort hsym ⟨hraw, hc, he, heA, hA1⟩

/-! ### Exact `M = 6` cut bound -/

lemma cut_nonzero_on_even {N : ℕ} (a : Fin N → ℕ) (wt : Fin N → Fin N → ℕ)
    (hsym : ∀ i j, wt i j = wt j i)
    (hcut : ∀ S : Finset (Fin N), S.Nonempty → ¬ 6 ∣ cutVal a wt S)
    (B : Finset (Fin N))
    (hB : B = univ.filter (fun i => Odd (cutVal a wt {i}))) :
    ∀ V : Finset (Fin N), V.Nonempty → Even (V ∩ B).card →
      eval (cutPoly a wt) V ≠ 0 := by
  intro V hV hEven
  refine cutPoly_ne_zero_of_even a wt hsym hcut hV ?_
  have : V.filter (fun i => Odd (cutVal a wt {i})) = V ∩ B := by
    ext i
    simp [hB]
  rwa [this]

/-- **Exact `M = 6` cut cap.** A symmetric weighted cut that is never divisible
by `6` on a nonempty set has at most seven vertices. -/
theorem cut_m6_card_le_seven {N : ℕ} (a : Fin N → ℕ) (wt : Fin N → Fin N → ℕ)
    (hsym : ∀ i j, wt i j = wt j i)
    (hcut : ∀ S : Finset (Fin N), S.Nonempty → ¬ 6 ∣ cutVal a wt S) :
    N ≤ 7 := by
  by_contra hle
  have hN : 8 ≤ N := Nat.succ_le_of_lt (Nat.lt_of_not_ge hle)
  set B := univ.filter (fun i : Fin N => Odd (cutVal a wt {i}))
  set A := univ \ B
  have hpart : A.card + B.card = N := card_split_of_compl B
  have hF := cut_nonzero_on_even a wt hsym hcut B rfl
  have hmix : A.card + B.card / 2 ≤ 4 := mixed_bound_of_deg2 (cutPoly a wt) B hF
  have hB7 : 7 ≤ B.card := seven_le_card_B_of_mixed hpart hmix hN
  by_cases hB8 : 8 ≤ B.card
  · exact no_deg2_eight_B (cutPoly a wt) B hB8 hF
  · have hB7' : B.card = 7 := by omega
    have hA1 : A.card = 1 ∧ N = 8 := card_A_le_one_of_B_seven hpart hmix hB7' hN
    exact no_deg2_seven_B_one_A (cutPoly a wt) B hB7' (by simpa [A] using hA1.1) hF

/-- Seven is the exact maximum number of vertices of an `M = 6` graph cut. -/
theorem cut_m6_max_eq_seven :
    (∃ (a : Fin 7 → ℕ) (wt : Fin 7 → Fin 7 → ℕ),
        (∀ i j, wt i j = wt j i) ∧
        ∀ S : Finset (Fin 7), S.Nonempty → ¬ 6 ∣ cutVal a wt S) ∧
      ∀ (N : ℕ) (a : Fin N → ℕ) (wt : Fin N → Fin N → ℕ),
        (∀ i j, wt i j = wt j i) →
        (∀ S : Finset (Fin N), S.Nonempty → ¬ 6 ∣ cutVal a wt S) →
        N ≤ 7 := by
  refine ⟨⟨witA, witW, witW_symm, ?_⟩, ?_⟩
  · intro S hS
    simpa using witness_six S hS
  · intro N a wt hsym hcut
    exact cut_m6_card_le_seven a wt hsym hcut

/-! ### Bonus: linear `q` and degree `≤ 2` partner -/

lemma linear_nonzero_on_even {N a d : ℕ}
    (q : Poly (ZMod 2) (Fin N) a) (F : Poly (ZMod 3) (Fin N) d)
    (hpair : WeakORPair q F) (hq : IsLinear q)
    (B : Finset (Fin N))
    (hB : B = univ.filter (fun i => q.coeff {i} = 1)) :
    ∀ V : Finset (Fin N), V.Nonempty → Even (V ∩ B).card → eval F V ≠ 0 := by
  intro V hV hEven
  have hfilter : V.filter (fun i => q.coeff {i} = 1) = V ∩ B := by
    ext i
    simp [hB]
  have hq0 : eval q V = 0 :=
    (eval_linear_eq_zero_iff_even hq V).mpr (by rwa [hfilter])
  intro hF0
  exact hpair V hV ⟨hq0, hF0⟩

/-- A weak-OR pair with linear `q` and partner of degree `≤ 2` has at most
seven points, tightening `qLinear_card_le` from `13` to `7` at degree `2`. -/
theorem qLinear_deg2_card_le_seven {N a d : ℕ}
    (q : Poly (ZMod 2) (Fin N) a) (F0 : Poly (ZMod 3) (Fin N) d)
    (hpair : WeakORPair q F0) (hq : IsLinear q) (hd : d ≤ 2) :
    N ≤ 7 := by
  by_contra hle
  have hN : 8 ≤ N := Nat.succ_le_of_lt (Nat.lt_of_not_ge hle)
  let F := polyLift2 hd F0
  have hpairF : WeakORPair q F := by
    intro V hV h
    exact hpair V hV ⟨h.1, by simpa [F, eval_polyLift2] using h.2⟩
  set B := univ.filter (fun i : Fin N => q.coeff {i} = 1)
  set A := univ \ B
  have hpart : A.card + B.card = N := card_split_of_compl B
  have hF := linear_nonzero_on_even q F hpairF hq B rfl
  have hmix : A.card + B.card / 2 ≤ 4 := mixed_bound_of_deg2 F B hF
  have hB7 : 7 ≤ B.card := seven_le_card_B_of_mixed hpart hmix hN
  by_cases hB8 : 8 ≤ B.card
  · exact no_deg2_eight_B F B hB8 hF
  · have hB7' : B.card = 7 := by omega
    have hA1 : A.card = 1 ∧ N = 8 := card_A_le_one_of_B_seven hpart hmix hB7' hN
    exact no_deg2_seven_B_one_A F B hB7' (by simpa [A] using hA1.1) hF

end CutM6Exact
end Mod6Statements


