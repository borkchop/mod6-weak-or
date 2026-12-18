import Mod6WeakOR.CubicExtremals
import Mod6WeakOR.CubicShift

open Finset

namespace Mod6Statements

/-! ### `e₁ + e₄` has origin degree at least `⌊M / 8⌋` for every `M` -/

def symE14 (M : ℕ) : Poly (ZMod 2) (Fin M) 4 where
  coeff s := if s.card = 1 ∨ s.card = 4 then 1 else 0
  coeff_eq_zero := by
    intro s hs
    rcases hs with h0 | hhi
    · simp [h0]
    · have hne : ¬ (s.card = 1 ∨ s.card = 4) := by omega
      simp [hne]

lemma eval_symE14 (M : ℕ) (V : Finset (Fin M)) :
    eval (symE14 M) V =
      ((Nat.choose V.card 1 + Nat.choose V.card 4 : ℕ) : ZMod 2) := by
  classical
  unfold eval symE14
  have hsplit :
      ∑ s ∈ V.powerset, (if s.card = 1 ∨ s.card = 4 then (1 : ZMod 2) else 0) =
        ∑ s ∈ V.powerset.filter fun s => s.card = 1, (1 : ZMod 2) +
        ∑ s ∈ V.powerset.filter fun s => s.card = 4, (1 : ZMod 2) := by
    have hdisj : Disjoint
        (V.powerset.filter fun s => s.card = 1)
        (V.powerset.filter fun s => s.card = 4) := by
      rw [Finset.disjoint_filter]
      intro s _ h1 h4
      omega
    have hunion :
        V.powerset.filter (fun s => s.card = 1 ∨ s.card = 4) =
          (V.powerset.filter fun s => s.card = 1) ∪
          (V.powerset.filter fun s => s.card = 4) := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨hs, hcard⟩
        rcases hcard with h1 | h4
        · exact Or.inl ⟨hs, h1⟩
        · exact Or.inr ⟨hs, h4⟩
      · rintro (⟨hs, h1⟩ | ⟨hs, h4⟩)
        · exact ⟨hs, Or.inl h1⟩
        · exact ⟨hs, Or.inr h4⟩
    rw [Finset.sum_ite]
    simp only [Finset.sum_const_zero, add_zero]
    rw [hunion, Finset.sum_union hdisj]
  rw [hsplit, Finset.sum_const, Finset.sum_const]
  simp only [nsmul_eq_mul, mul_one]
  have h1 : (V.powerset.filter fun s => s.card = 1) = V.powersetCard 1 := by
    rw [Finset.powersetCard_eq_filter]
  have h4 : (V.powerset.filter fun s => s.card = 4) = V.powersetCard 4 := by
    rw [Finset.powersetCard_eq_filter]
  rw [h1, h4, Finset.card_powersetCard, Finset.card_powersetCard]
  simp [Nat.cast_add]

lemma choose_eight_mul_four_even (s : ℕ) : Even (Nat.choose (8 * s) 4) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hstep {n k : ℕ} (hn : n % 2 = 0) (hk : k % 2 = 0) :
      Nat.choose n k ≡ Nat.choose (n / 2) (k / 2) [MOD 2] := by
    have hmod :=
      Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := n) (k := k) (p := 2)
    simpa [hn, hk, Nat.choose_zero_right, Nat.one_mul] using hmod
  have hdiv8 : 8 * s / 2 = 4 * s := by
    have : 8 * s = (4 * s) * 2 := by ring
    rw [this, Nat.mul_div_left _ (by decide : 0 < 2)]
  have hdiv4 : 4 * s / 2 = 2 * s := by
    have : 4 * s = (2 * s) * 2 := by ring
    rw [this, Nat.mul_div_left _ (by decide : 0 < 2)]
  have h42 : (4 : ℕ) / 2 = 2 := by decide
  have h21 : (2 : ℕ) / 2 = 1 := by decide
  have h1 : Nat.choose (8 * s) 4 ≡ Nat.choose (4 * s) 2 [MOD 2] := by
    simpa [hdiv8, h42] using hstep (n := 8 * s) (k := 4) (by omega) (by decide)
  have h2 : Nat.choose (4 * s) 2 ≡ Nat.choose (2 * s) 1 [MOD 2] := by
    simpa [hdiv4, h21] using hstep (n := 4 * s) (k := 2) (by omega) (by decide)
  have h3 : Nat.choose (2 * s) 1 ≡ 0 [MOD 2] := by
    rw [Nat.choose_one_right, Nat.modEq_zero_iff_dvd]
    exact ⟨s, by ring⟩
  rw [Nat.even_iff]
  simpa [Nat.ModEq] using (h1.trans (h2.trans h3))

def blockIndex {M : ℕ} (j : Fin (M / 8)) (t : Fin 8) : Fin M :=
  ⟨j.val * 8 + t.val, by
    have hj := j.isLt
    have ht := t.isLt
    have hbound : 8 * (M / 8) ≤ M := Nat.mul_div_le M 8
    have hcomm : (M / 8) * 8 = 8 * (M / 8) := Nat.mul_comm _ _
    omega⟩

def blockCoords {M : ℕ} (j : Fin (M / 8)) : Finset (Fin M) :=
  Finset.univ.image (blockIndex j)

lemma mem_blockCoords {M : ℕ} (j : Fin (M / 8)) (i : Fin M) :
    i ∈ blockCoords j ↔ j.val * 8 ≤ i.val ∧ i.val < j.val * 8 + 8 := by
  constructor
  · intro hi
    obtain ⟨t, _, rfl⟩ := mem_image.mp hi
    simp only [blockIndex]
    omega
  · intro ⟨hlo, hhi⟩
    refine mem_image.mpr ⟨⟨i.val - j.val * 8, by omega⟩, mem_univ _, ?_⟩
    apply Fin.ext
    simp [blockIndex]
    omega

lemma blockCoords_card {M : ℕ} (j : Fin (M / 8)) : (blockCoords j).card = 8 := by
  rw [blockCoords, Finset.card_image_of_injective]
  · simp
  · intro t₁ t₂ h
    apply Fin.ext
    have := congrArg Fin.val h
    simp only [blockIndex] at this
    omega

lemma blockCoords_disjoint {M : ℕ} {j j' : Fin (M / 8)} (h : j ≠ j') :
    Disjoint (blockCoords j) (blockCoords j') := by
  rw [Finset.disjoint_left]
  intro i hi hi'
  have hij := (mem_blockCoords j i).mp hi
  have hij' := (mem_blockCoords j' i).mp hi'
  have h8 : 0 < 8 := by decide
  have hdiv : i.val / 8 = j.val := by
    have hle : j.val ≤ i.val / 8 := (Nat.le_div_iff_mul_le h8).mpr hij.1
    have hlt : i.val / 8 < j.val + 1 := by
      rw [Nat.div_lt_iff_lt_mul h8]
      have : j.val * 8 + 8 = (j.val + 1) * 8 := by ring
      omega
    omega
  have hdiv' : i.val / 8 = j'.val := by
    have hle : j'.val ≤ i.val / 8 := (Nat.le_div_iff_mul_le h8).mpr hij'.1
    have hlt : i.val / 8 < j'.val + 1 := by
      rw [Nat.div_lt_iff_lt_mul h8]
      omega
    omega
  exact h (Fin.ext (hdiv.symm.trans hdiv'))

def activeSupport {M : ℕ} (T : Finset (Fin (M / 8))) : Finset (Fin M) :=
  T.biUnion blockCoords

lemma activeSupport_card {M : ℕ} (T : Finset (Fin (M / 8))) :
    (activeSupport T).card = 8 * T.card := by
  have hpw : (T : Set (Fin (M / 8))).PairwiseDisjoint blockCoords := by
    intro a _ b _ hab
    exact blockCoords_disjoint hab
  rw [activeSupport, Finset.card_biUnion hpw]
  simp [blockCoords_card, Finset.sum_const, mul_comm]

lemma activeSupport_subset {M : ℕ} (T : Finset (Fin (M / 8))) :
    activeSupport T ⊆ Finset.univ.biUnion (blockCoords (M := M)) := by
  intro i hi
  obtain ⟨j, hj, hi⟩ := mem_biUnion.mp hi
  exact mem_biUnion.mpr ⟨j, mem_univ _, hi⟩

lemma eval_activeSupport {M : ℕ} (T : Finset (Fin (M / 8))) :
    eval (symE14 M) (activeSupport T) = 0 := by
  rw [eval_symE14, activeSupport_card, ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero,
    Nat.add_mod, Nat.choose_one_right]
  have h1 : (8 * T.card) % 2 = 0 := by omega
  have h4 : Nat.choose (8 * T.card) 4 % 2 = 0 := by
    rw [← Nat.even_iff]
    exact choose_eight_mul_four_even T.card
  simp [h1, h4]

def blocksHit {M : ℕ} (S : Finset (Fin M)) : Finset (Fin (M / 8)) :=
  Finset.univ.filter (fun j => (blockCoords j ∩ S).Nonempty)

lemma blocksHit_card_le {M : ℕ} (hM : 0 < M) (S : Finset (Fin M)) :
    (blocksHit S).card ≤ S.card := by
  classical
  let f : Fin (M / 8) → Fin M := fun j =>
    if h : (blockCoords j ∩ S).Nonempty then h.choose else ⟨0, hM⟩
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro j hj
    have hne : (blockCoords j ∩ S).Nonempty := (mem_filter.mp hj).2
    simp only [f, hne]
    exact mem_of_mem_inter_right hne.choose_spec
  · intro j hj j' hj' heq
    by_contra hne
    have hdj := blockCoords_disjoint (M := M) hne
    have hjm : f j ∈ blockCoords j := by
      have hne' : (blockCoords j ∩ S).Nonempty := (mem_filter.mp hj).2
      simp only [f, hne']
      exact mem_of_mem_inter_left hne'.choose_spec
    have hjm' : f j' ∈ blockCoords j' := by
      have hne' : (blockCoords j' ∩ S).Nonempty := (mem_filter.mp hj').2
      simp only [f, hne']
      exact mem_of_mem_inter_left hne'.choose_spec
    exact Finset.disjoint_left.mp hdj hjm (by simpa [heq] using hjm')

lemma subset_active_iff {M : ℕ} (S : Finset (Fin M)) (T : Finset (Fin (M / 8)))
    (hS : S ⊆ Finset.univ.biUnion (blockCoords (M := M))) :
    S ⊆ activeSupport T ↔ blocksHit S ⊆ T := by
  constructor
  · intro h j hj
    obtain ⟨i, hi⟩ := (mem_filter.mp hj).2
    have hiS : i ∈ S := mem_of_mem_inter_right hi
    have hiB : i ∈ blockCoords j := mem_of_mem_inter_left hi
    obtain ⟨j', hj', hi'⟩ := mem_biUnion.mp (h hiS)
    have : j = j' := by
      by_contra hne
      exact Finset.disjoint_left.mp (blockCoords_disjoint hne) hiB hi'
    simpa [this] using hj'
  · intro h i hi
    obtain ⟨j, _, hj⟩ := mem_biUnion.mp (hS hi)
    have hjhit : j ∈ blocksHit S := by
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      exact ⟨i, mem_inter.mpr ⟨hj, hi⟩⟩
    exact mem_biUnion.mpr ⟨j, h hjhit, hj⟩

lemma moment_outside {M : ℕ} (S : Finset (Fin M))
    (hS : ¬ S ⊆ Finset.univ.biUnion (blockCoords (M := M))) :
    ∑ T ∈ (Finset.univ : Finset (Fin (M / 8))).powerset,
      (if S ⊆ activeSupport T then (-1 : ZMod 3) ^ T.card else 0) = 0 := by
  apply Finset.sum_eq_zero
  intro T _
  have hnot : ¬ S ⊆ activeSupport T := fun hsub => hS (hsub.trans (activeSupport_subset T))
  simp [hnot]

/-- A cast that does not reduce through sums, so the integer alternating sum
can be moved into `ZMod 3` before it is expanded. -/
def zmod3Cast (n : ℤ) : ZMod 3 := n

lemma zmod3Cast_zero : zmod3Cast 0 = 0 := rfl

lemma zmod3Cast_mul (m n : ℤ) : zmod3Cast (m * n) = zmod3Cast m * zmod3Cast n := by
  simp [zmod3Cast, Int.cast_mul]

lemma zmod3Cast_neg_one : zmod3Cast (-1) = (-1 : ZMod 3) := by
  simp [zmod3Cast]

lemma zmod3Cast_sum {α : Type} [DecidableEq α] (s : Finset α) (g : α → ℤ) :
    zmod3Cast (∑ i ∈ s, g i) = ∑ i ∈ s, zmod3Cast (g i) := by
  induction s using Finset.induction with
  | empty => simp [zmod3Cast]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    simp [zmod3Cast, Int.cast_add]

lemma zmod3Cast_neg_pow (n : ℕ) :
    zmod3Cast ((-1 : ℤ) ^ n) = (-1 : ZMod 3) ^ n := by
  induction n with
  | zero => simp [zmod3Cast]
  | succ n ih =>
    rw [pow_succ, pow_succ, zmod3Cast_mul, ih, zmod3Cast_neg_one]

lemma cover_moment {M : ℕ} (H : Finset (Fin (M / 8))) (hH : H ≠ Finset.univ) :
    ∑ T ∈ (Finset.univ : Finset (Fin (M / 8))).powerset.filter (fun T => H ⊆ T),
      ((-1 : ZMod 3) ^ T.card) = 0 := by
  classical
  let R := (Finset.univ : Finset (Fin (M / 8))) \ H
  have hR : R.Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    intro hempty
    have hsub : (Finset.univ : Finset (Fin (M / 8))) ⊆ H :=
      (Finset.sdiff_eq_empty_iff_subset).mp hempty
    exact hH ((Finset.univ_subset_iff).mp hsub)
  have hdisj : ∀ U ∈ R.powerset, Disjoint H U := by
    intro U hU
    rw [Finset.disjoint_left]
    intro i hi hiU
    exact (Finset.mem_sdiff.mp ((Finset.mem_powerset.mp hU) hiU)).2 hi
  have hcard : ∀ U ∈ R.powerset, (H ∪ U).card = H.card + U.card := by
    intro U hU
    rw [Finset.card_union_of_disjoint (hdisj U hU)]
  have hsum : ∑ U ∈ R.powerset, ((-1 : ZMod 3) ^ (H ∪ U).card) =
      ∑ T ∈ (Finset.univ : Finset (Fin (M / 8))).powerset.filter (fun T => H ⊆ T),
        (-1 : ZMod 3) ^ T.card := by
    refine Finset.sum_bij (fun U _ => H ∪ U) ?_ ?_ ?_ ?_
    · intro U _
      exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
        Finset.subset_union_left⟩
    · intro U hU V hV hUV
      apply Finset.Subset.antisymm
      · intro i hi
        have hiV : i ∈ H ∪ V := by simpa [hUV] using (Finset.mem_union_right H hi)
        rcases Finset.mem_union.mp hiV with hiH | hiV
        · exact absurd hiH ((Finset.mem_sdiff.mp ((Finset.mem_powerset.mp hU) hi)).2)
        · exact hiV
      · intro i hi
        have hiU : i ∈ H ∪ U := by simpa [hUV] using (Finset.mem_union_right H hi)
        rcases Finset.mem_union.mp hiU with hiH | hiU
        · exact absurd hiH ((Finset.mem_sdiff.mp ((Finset.mem_powerset.mp hV) hi)).2)
        · exact hiU
    · intro T hT
      refine ⟨T \ H, ?_, ?_⟩
      · rw [Finset.mem_powerset]
        intro i hi
        rcases Finset.mem_sdiff.mp hi with ⟨_, hniH⟩
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hniH⟩
      · ext i
        simp only [Finset.mem_union, Finset.mem_sdiff]
        constructor
        · rintro (hiH | ⟨hiT, _⟩)
          · exact (Finset.mem_filter.mp hT).2 hiH
          · exact hiT
        · intro hiT
          by_cases hiH : i ∈ H
          · exact Or.inl hiH
          · exact Or.inr ⟨hiT, hiH⟩
    · intro _ _
      rfl
  have hfactor : ∑ U ∈ R.powerset, ((-1 : ZMod 3) ^ (H ∪ U).card) =
      (-1 : ZMod 3) ^ H.card * ∑ U ∈ R.powerset, (-1 : ZMod 3) ^ U.card := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro U hU
    rw [hcard U hU, pow_add]
  have hzero : ∑ U ∈ R.powerset, ((-1 : ZMod 3) ^ U.card) = 0 := by
    have hZ := Finset.sum_powerset_neg_one_pow_card_of_nonempty hR
    have hcast := congrArg zmod3Cast hZ
    rw [zmod3Cast_zero] at hcast
    rw [zmod3Cast_sum] at hcast
    simp only [zmod3Cast_neg_pow] at hcast
    exact hcast
  rw [← hsum, hfactor, hzero, mul_zero]

lemma moment_inside {M : ℕ} (S : Finset (Fin M))
    (hS : S ⊆ Finset.univ.biUnion (blockCoords (M := M)))
    (hH : blocksHit S ≠ Finset.univ) :
    ∑ T ∈ (Finset.univ : Finset (Fin (M / 8))).powerset,
      (if S ⊆ activeSupport T then (-1 : ZMod 3) ^ T.card else 0) = 0 := by
  have hiff : ∀ T : Finset (Fin (M / 8)), S ⊆ activeSupport T ↔ blocksHit S ⊆ T :=
    fun T => subset_active_iff S T hS
  have hrew : ∑ T ∈ (Finset.univ : Finset (Fin (M / 8))).powerset,
      (if S ⊆ activeSupport T then (-1 : ZMod 3) ^ T.card else 0) =
      ∑ T ∈ (Finset.univ : Finset (Fin (M / 8))).powerset.filter (fun T => blocksHit S ⊆ T),
        (-1 : ZMod 3) ^ T.card := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl ?_
    intro T _
    by_cases hsub : blocksHit S ⊆ T
    · simp [hsub, (hiff T).mpr hsub]
    · have hnot : ¬ S ⊆ activeSupport T := fun hSsub => hsub ((hiff T).mp hSsub)
      simp [hsub, hnot]
  rw [hrew]
  exact cover_moment (blocksHit S) hH

def blockChar {M : ℕ} (T : Finset (Fin (M / 8))) : ZMod 3 :=
  (-1) ^ T.card

theorem e1e4_origin_ge_eighth {M k : ℕ}
    (h : Embedding.OriginLE (Embedding.zeros (symE14 M)) k) : M / 8 ≤ k := by
  by_contra hlt
  have hk : k < M / 8 := Nat.lt_of_not_ge hlt
  have hM : 0 < M := by omega
  obtain ⟨P, hsep⟩ := originSep_of_originLE (symE14 M) h
  let U : Finset (Fin (M / 8)) := Finset.univ
  have hsepSum : ∑ T ∈ U.powerset, blockChar T * bpEval P (indicator (activeSupport T)) = 1 := by
    have hempty : (∅ : Finset (Fin (M / 8))) ∈ U.powerset := by simp [U]
    refine Eq.trans (Finset.sum_eq_single (∅ : Finset (Fin (M / 8))) ?_ ?_) ?_
    · intro T _ hne
      have hcard : 0 < T.card := by
        rw [Finset.card_pos, ← Finset.ne_empty_iff_nonempty]
        exact hne
      have hsup : (activeSupport T).Nonempty := by
        rw [← Finset.card_pos, activeSupport_card]
        omega
      have hx : indicator (activeSupport T) ≠ 0 := by
        intro h0
        obtain ⟨i, hi⟩ := hsup
        have hone : indicator (activeSupport T) i = 1 := by simp [indicator, hi]
        rw [h0, Pi.zero_apply] at hone
        exact zero_ne_one hone
      have hq : eval (symE14 M) (bSupp (indicator (activeSupport T))) = 0 := by
        rw [bSupp_indicator, eval_activeSupport]
      have hbp := hsep.2 (indicator (activeSupport T)) hx hq
      simp [hbp]
    · intro hnot
      exact (hnot hempty).elim
    · rw [show activeSupport (∅ : Finset (Fin (M / 8))) = (∅ : Finset (Fin M)) by
        simp [activeSupport]]
      rw [show indicator (∅ : Finset (Fin M)) = (0 : Fin M → ZMod 2) by
        funext i; simp [indicator]]
      rw [blockChar, Finset.card_empty, pow_zero, one_mul]
      exact hsep.1
  have hkill : ∑ T ∈ U.powerset, blockChar T * bpEval P (indicator (activeSupport T)) = 0 := by
    classical
    simp_rw [bpEval_indicator]
    have hL : ∑ T ∈ U.powerset, blockChar T * ∑ S ∈ (activeSupport T).powerset, P.coeff S =
        ∑ T ∈ U.powerset, ∑ S ∈ (Finset.univ : Finset (Fin M)).powerset,
          (if S ⊆ activeSupport T then blockChar T * P.coeff S else 0) := by
      refine Finset.sum_congr rfl ?_
      intro T _
      rw [Finset.mul_sum]
      symm
      rw [← Finset.sum_filter]
      have hfilt : ((Finset.univ : Finset (Fin M)).powerset.filter
          (fun S => S ⊆ activeSupport T)) = (activeSupport T).powerset := by
        ext S
        simp [Finset.mem_powerset]
      rw [hfilt]
    rw [hL, Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro S _
    by_cases hdeg : k < S.card
    · apply Finset.sum_eq_zero
      intro T _
      by_cases hsub : S ⊆ activeSupport T
      · simp [hsub, P.deg_le S hdeg]
      · simp [hsub]
    · have hcard : S.card ≤ k := by omega
      have hmom : ∑ T ∈ U.powerset, (if S ⊆ activeSupport T then blockChar T else 0) = 0 := by
        by_cases hcover : S ⊆ Finset.univ.biUnion (blockCoords (M := M))
        · have hne : blocksHit S ≠ Finset.univ := by
            intro heq
            have hle := blocksHit_card_le hM S
            have hcardU : (Finset.univ : Finset (Fin (M / 8))).card = M / 8 := by simp
            rw [heq, hcardU] at hle
            omega
          simpa [blockChar, U] using moment_inside S hcover hne
        · simpa [blockChar, U] using moment_outside S hcover
      have hpull : ∑ T ∈ U.powerset,
          (if S ⊆ activeSupport T then blockChar T * P.coeff S else 0) =
          P.coeff S * ∑ T ∈ U.powerset, (if S ⊆ activeSupport T then blockChar T else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro T _
        by_cases hsub : S ⊆ activeSupport T <;> simp [hsub, mul_comm]
      rw [hpull, hmom, mul_zero]
  exact one_ne_zero (hsepSum.symm.trans hkill)

/-- A weak-OR pair whose binary polynomial is `e₁ + e₄` satisfies `M ≤ 16b + 7`. -/
theorem e1e4_weakOR_eighth {M b : ℕ} (F : Poly (ZMod 3) (Fin M) b)
    (hpair : WeakORPair (symE14 M) F) : M ≤ 16 * b + 7 := by
  have hsep := originSep_of_weakOR (symE14 M) F hpair
  have hle := originLE_of_originSep (symE14 M) (separatorOf F) hsep
  have hdiv : M / 8 ≤ 2 * b := e1e4_origin_ge_eighth hle
  have hM := fraction_ground_le (t := 8) (by omega) hdiv
  have hsub : 8 - 1 = 7 := by decide
  rw [hsub] at hM
  have hcoeff : 8 * (2 * b) + 7 = 16 * b + 7 := by ring
  rwa [hcoeff] at hM

end Mod6Statements
