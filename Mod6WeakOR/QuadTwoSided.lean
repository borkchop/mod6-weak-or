import Mod6WeakOR.QuarticEighth

open Finset

namespace Mod6Statements.QuadTwoSided

/-! ## Two-sided universal bound for `e₂`

`e₂(x) = ∑_{i < j} x_i x_j` over `ZMod 2` is the clique quadratic. Its zero
set is `Z(e₂) = {x : wt(x) % 4 ∈ {0, 1}}`.

* Disjoint 4-blocks give the universal lower bound `o(Z(e₂)) ≥ ⌊n / 4⌋`,
  and therefore `n ≤ 8b + 3` for a weak-OR partner of degree `b`.
* The symmetric truncation `∑_{i=0}^{K} (-1)^i e_i` with
  `K = 3^{2m+1} - 1` and `n = 3^{2m+2} - 1` is an origin separator, so
  `o(e₂(n)) ≤ K` and `lim inf o(e₂(n)) / n ≤ 1/3`. At `m = 1` this is
  degree `26` on `80` variables.
-/

def symE2 (M : ℕ) : Poly (ZMod 2) (Fin M) 2 where
  coeff s := if s.card = 2 then 1 else 0
  coeff_eq_zero := by
    intro s hs
    rcases hs with h0 | hhi
    · simp [h0]
    · have hne : ¬ s.card = 2 := by omega
      simp [hne]

lemma eval_symE2 (M : ℕ) (V : Finset (Fin M)) :
    eval (symE2 M) V = (V.card.choose 2 : ZMod 2) := by
  classical
  unfold eval symE2
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
  have hfilt : V.powerset.filter (fun s => s.card = 2) = V.powersetCard 2 := by
    rw [Finset.powersetCard_eq_filter]
  rw [hfilt, Finset.sum_const, Finset.card_powersetCard]
  simp [nsmul_eq_mul]

/-- `C(4s, 2) = 2s(4s - 1)` is even, so every union of disjoint 4-blocks
lies in `Z(e₂)`. -/
lemma choose_four_mul_two_even (s : ℕ) : Even (Nat.choose (4 * s) 2) := by
  rw [Nat.choose_two_right]
  have hmul : 4 * s * (4 * s - 1) = (2 * s * (4 * s - 1)) * 2 := by
    rw [show 4 * s = 2 * (2 * s) by ring]
    ring
  rw [hmul, Nat.mul_div_left _ (by decide : 0 < 2)]
  have : 2 * s * (4 * s - 1) = 2 * (s * (4 * s - 1)) := by ring
  rw [this]
  exact even_two_mul _

/-! ### Disjoint 4-blocks -/

def blockIndex {M : ℕ} (j : Fin (M / 4)) (t : Fin 4) : Fin M :=
  ⟨j.val * 4 + t.val, by
    have hj := j.isLt
    have ht := t.isLt
    have hbound : 4 * (M / 4) ≤ M := Nat.mul_div_le M 4
    have hcomm : (M / 4) * 4 = 4 * (M / 4) := Nat.mul_comm _ _
    omega⟩

def blockCoords {M : ℕ} (j : Fin (M / 4)) : Finset (Fin M) :=
  Finset.univ.image (blockIndex j)

lemma mem_blockCoords {M : ℕ} (j : Fin (M / 4)) (i : Fin M) :
    i ∈ blockCoords j ↔ j.val * 4 ≤ i.val ∧ i.val < j.val * 4 + 4 := by
  constructor
  · intro hi
    obtain ⟨t, _, rfl⟩ := mem_image.mp hi
    simp only [blockIndex]
    omega
  · intro ⟨hlo, hhi⟩
    refine mem_image.mpr ⟨⟨i.val - j.val * 4, by omega⟩, mem_univ _, ?_⟩
    apply Fin.ext
    simp [blockIndex]
    omega

lemma blockCoords_card {M : ℕ} (j : Fin (M / 4)) : (blockCoords j).card = 4 := by
  rw [blockCoords, Finset.card_image_of_injective]
  · simp
  · intro t₁ t₂ h
    apply Fin.ext
    have := congrArg Fin.val h
    simp only [blockIndex] at this
    omega

lemma blockCoords_disjoint {M : ℕ} {j j' : Fin (M / 4)} (h : j ≠ j') :
    Disjoint (blockCoords j) (blockCoords j') := by
  rw [Finset.disjoint_left]
  intro i hi hi'
  have hij := (mem_blockCoords j i).mp hi
  have hij' := (mem_blockCoords j' i).mp hi'
  have h4 : 0 < 4 := by decide
  have hdiv : i.val / 4 = j.val := by
    have hle : j.val ≤ i.val / 4 := (Nat.le_div_iff_mul_le h4).mpr hij.1
    have hlt : i.val / 4 < j.val + 1 := by
      rw [Nat.div_lt_iff_lt_mul h4]
      have : j.val * 4 + 4 = (j.val + 1) * 4 := by ring
      omega
    omega
  have hdiv' : i.val / 4 = j'.val := by
    have hle : j'.val ≤ i.val / 4 := (Nat.le_div_iff_mul_le h4).mpr hij'.1
    have hlt : i.val / 4 < j'.val + 1 := by
      rw [Nat.div_lt_iff_lt_mul h4]
      omega
    omega
  exact h (Fin.ext (hdiv.symm.trans hdiv'))

def activeSupport {M : ℕ} (T : Finset (Fin (M / 4))) : Finset (Fin M) :=
  T.biUnion blockCoords

lemma activeSupport_card {M : ℕ} (T : Finset (Fin (M / 4))) :
    (activeSupport T).card = 4 * T.card := by
  have hpw : (T : Set (Fin (M / 4))).PairwiseDisjoint blockCoords := by
    intro a _ b _ hab
    exact blockCoords_disjoint hab
  rw [activeSupport, Finset.card_biUnion hpw]
  simp [blockCoords_card, Finset.sum_const, mul_comm]

lemma activeSupport_subset {M : ℕ} (T : Finset (Fin (M / 4))) :
    activeSupport T ⊆ Finset.univ.biUnion (blockCoords (M := M)) := by
  intro i hi
  obtain ⟨j, hj, hi⟩ := mem_biUnion.mp hi
  exact mem_biUnion.mpr ⟨j, mem_univ _, hi⟩

lemma eval_activeSupport {M : ℕ} (T : Finset (Fin (M / 4))) :
    eval (symE2 M) (activeSupport T) = 0 := by
  rw [eval_symE2, activeSupport_card]
  exact Even.natCast_zmod_two (choose_four_mul_two_even T.card)


def blocksHit {M : ℕ} (S : Finset (Fin M)) : Finset (Fin (M / 4)) :=
  Finset.univ.filter (fun j => (blockCoords j ∩ S).Nonempty)

lemma blocksHit_card_le {M : ℕ} (hM : 0 < M) (S : Finset (Fin M)) :
    (blocksHit S).card ≤ S.card := by
  classical
  let f : Fin (M / 4) → Fin M := fun j =>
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

lemma subset_active_iff {M : ℕ} (S : Finset (Fin M)) (T : Finset (Fin (M / 4)))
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
    ∑ T ∈ (Finset.univ : Finset (Fin (M / 4))).powerset,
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

lemma cover_moment {M : ℕ} (H : Finset (Fin (M / 4))) (hH : H ≠ Finset.univ) :
    ∑ T ∈ (Finset.univ : Finset (Fin (M / 4))).powerset.filter (fun T => H ⊆ T),
      ((-1 : ZMod 3) ^ T.card) = 0 := by
  classical
  let R := (Finset.univ : Finset (Fin (M / 4))) \ H
  have hR : R.Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    intro hempty
    have hsub : (Finset.univ : Finset (Fin (M / 4))) ⊆ H :=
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
      ∑ T ∈ (Finset.univ : Finset (Fin (M / 4))).powerset.filter (fun T => H ⊆ T),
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
    ∑ T ∈ (Finset.univ : Finset (Fin (M / 4))).powerset,
      (if S ⊆ activeSupport T then (-1 : ZMod 3) ^ T.card else 0) = 0 := by
  have hiff : ∀ T : Finset (Fin (M / 4)), S ⊆ activeSupport T ↔ blocksHit S ⊆ T :=
    fun T => subset_active_iff S T hS
  have hrew : ∑ T ∈ (Finset.univ : Finset (Fin (M / 4))).powerset,
      (if S ⊆ activeSupport T then (-1 : ZMod 3) ^ T.card else 0) =
      ∑ T ∈ (Finset.univ : Finset (Fin (M / 4))).powerset.filter (fun T => blocksHit S ⊆ T),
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

def blockChar {M : ℕ} (T : Finset (Fin (M / 4))) : ZMod 3 :=
  (-1) ^ T.card

/-- Every origin separator of `Z(e₂)` on `M` variables has degree at least `⌊M / 4⌋`. -/
theorem e2_origin_ge_fourth {M k : ℕ}
    (h : Embedding.OriginLE (Embedding.zeros (symE2 M)) k) : M / 4 ≤ k := by
  by_contra hlt
  have hk : k < M / 4 := Nat.lt_of_not_ge hlt
  have hM : 0 < M := by omega
  obtain ⟨P, hsep⟩ := originSep_of_originLE (symE2 M) h
  let U : Finset (Fin (M / 4)) := Finset.univ
  have hsepSum : ∑ T ∈ U.powerset, blockChar T * bpEval P (indicator (activeSupport T)) = 1 := by
    have hempty : (∅ : Finset (Fin (M / 4))) ∈ U.powerset := by simp [U]
    refine Eq.trans (Finset.sum_eq_single (∅ : Finset (Fin (M / 4))) ?_ ?_) ?_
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
      have hq : eval (symE2 M) (bSupp (indicator (activeSupport T))) = 0 := by
        rw [bSupp_indicator, eval_activeSupport]
      have hbp := hsep.2 (indicator (activeSupport T)) hx hq
      simp [hbp]
    · intro hnot
      exact (hnot hempty).elim
    · rw [show activeSupport (∅ : Finset (Fin (M / 4))) = (∅ : Finset (Fin M)) by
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
            have hcardU : (Finset.univ : Finset (Fin (M / 4))).card = M / 4 := by simp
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

/-- A weak-OR pair `(e₂, F)` with `deg F ≤ b` satisfies `M ≤ 8b + 3`. -/
theorem e2_weakOR_fourth {M b : ℕ} (F : Poly (ZMod 3) (Fin M) b)
    (hpair : WeakORPair (symE2 M) F) : M ≤ 8 * b + 3 := by
  have hsep := originSep_of_weakOR (symE2 M) F hpair
  have hle := originLE_of_originSep (symE2 M) (separatorOf F) hsep
  have hdiv : M / 4 ≤ 2 * b := e2_origin_ge_fourth hle
  have hM := fraction_ground_le (t := 4) (by omega) hdiv
  have hsub : 4 - 1 = 3 := by decide
  rw [hsub] at hM
  have hcoeff : 4 * (2 * b) + 3 = 8 * b + 3 := by ring
  rwa [hcoeff] at hM

/-! ### Lucas truncation -/

/-- `C(w, 2)` is even if and only if `w % 4 ∈ {0, 1}`. -/
lemma choose_two_even_iff (w : ℕ) :
    Even (Nat.choose w 2) ↔ w % 4 = 0 ∨ w % 4 = 1 := by
  rw [Nat.choose_two_right]
  set q := w / 4 with hq
  have hsplit : w = 4 * q + w % 4 := by
    simpa [hq] using (Nat.div_add_mod w 4).symm
  have hlt : w % 4 < 4 := Nat.mod_lt _ (by decide)
  interval_cases w % 4
  · have hw : w = 4 * q := by simpa using hsplit
    rw [hw]
    have hmul : (4 * q) * (4 * q - 1) = (2 * q * (4 * q - 1)) * 2 := by
      rw [show 4 * q = 2 * (2 * q) by ring]
      ring
    rw [hmul, Nat.mul_div_left _ (by decide : 0 < 2)]
    have : 2 * q * (4 * q - 1) = 2 * (q * (4 * q - 1)) := by ring
    rw [this]
    exact iff_of_true (even_two_mul _) (Or.inl rfl)
  · have hw : w = 4 * q + 1 := by simpa using hsplit
    rw [hw]
    have hsub : 4 * q + 1 - 1 = 4 * q := by omega
    have hmul : (4 * q + 1) * (4 * q + 1 - 1) =
        ((4 * q + 1) * (2 * q)) * 2 := by
      rw [hsub]
      ring
    rw [hmul, Nat.mul_div_left _ (by decide : 0 < 2)]
    have : (4 * q + 1) * (2 * q) = 2 * ((4 * q + 1) * q) := by ring
    rw [this]
    exact iff_of_true (even_two_mul _) (Or.inr rfl)
  · have hw : w = 4 * q + 2 := by simpa using hsplit
    rw [hw]
    have hsub : 4 * q + 2 - 1 = 4 * q + 1 := by omega
    have hmul : (4 * q + 2) * (4 * q + 2 - 1) =
        ((2 * q + 1) * (4 * q + 1)) * 2 := by
      rw [hsub]
      ring
    rw [hmul, Nat.mul_div_left _ (by decide : 0 < 2)]
    refine iff_of_false ?_ (by decide)
    rw [Nat.even_mul, not_or]
    refine ⟨Nat.not_even_two_mul_add_one q, ?_⟩
    have : 4 * q + 1 = 2 * (2 * q) + 1 := by ring
    rw [this]
    exact Nat.not_even_two_mul_add_one (2 * q)
  · have hw : w = 4 * q + 3 := by simpa using hsplit
    rw [hw]
    have hsub : 4 * q + 3 - 1 = 4 * q + 2 := by omega
    have hmul : (4 * q + 3) * (4 * q + 3 - 1) =
        ((4 * q + 3) * (2 * q + 1)) * 2 := by
      rw [hsub]
      ring
    rw [hmul, Nat.mul_div_left _ (by decide : 0 < 2)]
    refine iff_of_false ?_ (by decide)
    rw [Nat.even_mul, not_or]
    refine ⟨?_, Nat.not_even_two_mul_add_one q⟩
    have : 4 * q + 3 = 2 * (2 * q + 1) + 1 := by ring
    rw [this]
    exact Nat.not_even_two_mul_add_one (2 * q + 1)

lemma eval_symE2_eq_zero_iff (M : ℕ) (V : Finset (Fin M)) :
    eval (symE2 M) V = 0 ↔ V.card % 4 = 0 ∨ V.card % 4 = 1 := by
  rw [eval_symE2, ZMod.natCast_eq_zero_iff_even, choose_two_even_iff]

lemma three_pow_sub_one_even (t : ℕ) : Even (3 ^ t - 1) := by
  have hle : 1 ≤ 3 ^ t := Nat.one_le_pow t 3 (by decide)
  have h3 : ¬ Even (3 ^ t) := by
    intro h
    rw [Nat.even_pow] at h
    exact absurd h.1 (by decide : ¬ Even (3 : ℕ))
  have h1 : ¬ Even (1 : ℕ) := Nat.not_even_one
  rw [Nat.even_sub hle]
  simp [h3, h1]

lemma three_pow_succ_sub_one (e : ℕ) :
    3 ^ (e + 1) - 1 = 3 * (3 ^ e - 1) + 2 := by
  have hpos : 1 ≤ 3 ^ e := Nat.one_le_pow e 3 (by decide)
  have hmul : 3 * (3 ^ e - 1) = 3 * 3 ^ e - 3 := Nat.mul_sub_left_distrib _ _ _
  have hle : 3 ≤ 3 * 3 ^ e := Nat.mul_le_mul_left 3 hpos
  calc
    3 ^ (e + 1) - 1 = 3 * 3 ^ e - 1 := by rw [pow_succ, Nat.mul_comm]
    _ = 3 * 3 ^ e - 3 + 2 := by omega
    _ = 3 * (3 ^ e - 1) + 2 := by rw [← hmul]

lemma three_pow_succ_div (e : ℕ) : (3 ^ (e + 1) - 1) / 3 = 3 ^ e - 1 := by
  rw [three_pow_succ_sub_one, Nat.add_comm]
  rw [show 3 * (3 ^ e - 1) = (3 ^ e - 1) * 3 by ring]
  rw [Nat.add_mul_div_right _ _ (by decide : 0 < 3)]
  simp

lemma three_pow_succ_mod (e : ℕ) : (3 ^ (e + 1) - 1) % 3 = 2 := by
  rw [three_pow_succ_sub_one, Nat.add_comm]
  rw [show 3 * (3 ^ e - 1) = (3 ^ e - 1) * 3 by ring]
  rw [Nat.add_mul_mod_self_right]

/-- If `C(n, 3^e - 1)` is nonzero mod `3`, then `3^e` divides `n + 1`.
`3^e - 1` is a string of `e` base-`3` digits equal to `2`, so Lucas's
one-step recurrence forces every low digit of `n` to be `2`. -/
lemma choose_three_pow_sub_one_mod (e n : ℕ)
    (hne : Nat.choose n (3 ^ e - 1) % 3 ≠ 0) : 3 ^ e ∣ n + 1 := by
  induction e generalizing n with
  | zero => exact one_dvd _
  | succ e ih =>
      have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      have hstep :=
        Choose.choose_modEq_choose_mod_mul_choose_div_nat
          (n := n) (k := 3 ^ (e + 1) - 1) (p := 3)
      rw [three_pow_succ_mod e, three_pow_succ_div e] at hstep
      rw [Nat.ModEq] at hstep
      have hprod :
          (Nat.choose (n % 3) 2 * Nat.choose (n / 3) (3 ^ e - 1)) % 3 ≠ 0 := by
        rw [← hstep]
        exact hne
      have hdigit : Nat.choose (n % 3) 2 % 3 ≠ 0 := by
        intro h0
        apply hprod
        rw [Nat.mul_mod, h0, zero_mul, Nat.zero_mod]
      have hrest : Nat.choose (n / 3) (3 ^ e - 1) % 3 ≠ 0 := by
        intro h0
        apply hprod
        rw [Nat.mul_mod, h0, mul_zero, Nat.zero_mod]
      have hn2 : n % 3 = 2 := by
        have hlt : n % 3 < 3 := Nat.mod_lt _ (by decide)
        interval_cases n % 3
        · exfalso
          apply hdigit
          simp
        · exfalso
          apply hdigit
          simp
        · rfl
      obtain ⟨t, ht⟩ := ih (n / 3) hrest
      refine ⟨t, ?_⟩
      have hsplit : n = 3 * (n / 3) + n % 3 := (Nat.div_add_mod n 3).symm
      have hsum : n + 1 = 3 * (n / 3 + 1) := by
        conv_lhs => rw [hsplit, hn2]
        ring
      rw [hsum, ht, pow_succ]
      ring

lemma pow_three_mod_four_of_odd_exp (m : ℕ) : 3 ^ (2 * m + 1) % 4 = 3 := by
  induction m with
  | zero => decide
  | succ m ih =>
      have hexp : 2 * (m + 1) + 1 = 2 * m + 1 + 2 := by ring
      have hsq : 3 ^ 2 % 4 = 1 := by decide
      rw [hexp, pow_add, Nat.mul_mod, ih, hsq]

lemma two_mul_three_pow_mod_four (m : ℕ) : (2 * 3 ^ (2 * m + 1)) % 4 = 2 := by
  set e := 3 ^ (2 * m + 1) with he
  have hmod : e % 4 = 3 := by rw [he, pow_three_mod_four_of_odd_exp]
  have hrepr : e = 4 * (e / 4) + 3 := by
    simpa [hmod] using (Nat.div_add_mod e 4).symm
  have hmul : 2 * (4 * (e / 4) + 3) = 6 + (2 * (e / 4)) * 4 := by ring
  rw [hrepr, hmul, Nat.add_mul_mod_self_right]

lemma dvd_weight_cases (e w : ℕ) (hw1 : 1 ≤ w) (hwN : w ≤ 3 * 3 ^ e - 1)
    (hdvd : 3 ^ e ∣ w) : w = 3 ^ e ∨ w = 2 * 3 ^ e := by
  obtain ⟨q, hq⟩ := hdvd
  have hqpos : 0 < q := by
    have hq0 : q ≠ 0 := by
      intro hq0
      rw [hq0, Nat.mul_zero] at hq
      omega
    exact Nat.pos_of_ne_zero hq0
  have hqlt : q < 3 := by
    by_contra hge
    have hge : 3 ≤ q := by omega
    have hwge : 3 * 3 ^ e ≤ w := by
      rw [hq]
      calc
        3 * 3 ^ e = 3 ^ e * 3 := by ring
        _ ≤ 3 ^ e * q := Nat.mul_le_mul_left _ hge
    omega
  have hqeq : q = 1 ∨ q = 2 := by omega
  rcases hqeq with rfl | rfl
  · left
    rw [hq]
    simp
  · right
    rw [hq]
    ring

/-- `∑_{i=0}^{K} (-1)^i C(w, i) = (-1)^K C(w - 1, K)` for `w ≥ 1`. -/
lemma alt_choose_trunc (K w : ℕ) (hw : 0 < w) :
    (∑ i ∈ Finset.range (K + 1), (-1 : ℤ) ^ i * (w.choose i : ℤ)) =
      (-1 : ℤ) ^ K * ((w - 1).choose K : ℤ) := by
  induction K with
  | zero => simp [Finset.range_one]
  | succ K ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      have hpascal : (w.choose (K + 1) : ℤ) =
          ((w - 1).choose K : ℤ) + ((w - 1).choose (K + 1) : ℤ) := by
        have hw1 : w = (w - 1) + 1 := by omega
        rw [hw1]
        exact_mod_cast Nat.choose_succ_succ (w - 1) K
      rw [hpascal]
      ring

lemma altSum_zmod (K w : ℕ) (hw : 0 < w) (hK : Even K) :
    (∑ i ∈ Finset.range (K + 1), (-1 : ZMod 3) ^ i * (w.choose i : ZMod 3)) =
      ((w - 1).choose K : ZMod 3) := by
  have h := alt_choose_trunc K w hw
  rw [Even.neg_one_pow hK, one_mul] at h
  have hcast := congrArg zmod3Cast h
  rw [zmod3Cast_sum] at hcast
  have hL :
      (∑ i ∈ Finset.range (K + 1), (-1 : ZMod 3) ^ i * (w.choose i : ZMod 3)) =
        ∑ i ∈ Finset.range (K + 1),
          zmod3Cast ((-1 : ℤ) ^ i * (w.choose i : ℤ)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [zmod3Cast_mul, zmod3Cast_neg_pow]
    simp [zmod3Cast]
  have hR : zmod3Cast (((w - 1).choose K : ℕ) : ℤ) =
      ((w - 1).choose K : ZMod 3) := by
    simp [zmod3Cast]
  exact hL.trans (hcast.trans hR)

lemma sum_choose_cutoff {w K : ℕ} (g : ℕ → ZMod 3) :
    (∑ i ∈ Finset.range (w + 1),
        (w.choose i : ZMod 3) * (if i ≤ K then g i else 0)) =
      ∑ i ∈ Finset.range (K + 1), (w.choose i : ZMod 3) * g i := by
  classical
  by_cases hle : K ≤ w
  · have hsub : Finset.range (K + 1) ⊆ Finset.range (w + 1) := by
      intro i hi
      simp only [Finset.mem_range] at hi ⊢
      omega
    have hlarge :
        (∑ i ∈ Finset.range (w + 1),
            (w.choose i : ZMod 3) * (if i ≤ K then g i else 0)) =
          ∑ i ∈ Finset.range (K + 1),
            (w.choose i : ZMod 3) * (if i ≤ K then g i else 0) := by
      symm
      exact Finset.sum_subset hsub fun i hi hnot => by
        have hgt : ¬ i ≤ K := by
          simp only [Finset.mem_range] at hnot
          omega
        simp [hgt]
    rw [hlarge]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hiK : i ≤ K := by
      simp only [Finset.mem_range] at hi
      omega
    simp [hiK]
  · have hlt : w < K := by omega
    have hsub : Finset.range (w + 1) ⊆ Finset.range (K + 1) := by
      intro i hi
      simp only [Finset.mem_range] at hi ⊢
      omega
    have hsmall :
        (∑ i ∈ Finset.range (w + 1),
            (w.choose i : ZMod 3) * (if i ≤ K then g i else 0)) =
          ∑ i ∈ Finset.range (w + 1), (w.choose i : ZMod 3) * g i := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hiK : i ≤ K := by
        simp only [Finset.mem_range] at hi
        omega
      simp [hiK]
    rw [hsmall]
    exact Finset.sum_subset hsub fun i hi hnot => by
      have hiw : w < i := by
        simp only [Finset.mem_range] at hnot
        omega
      simp [Nat.choose_eq_zero_of_lt hiw]

lemma indicator_bSupp_self {M : ℕ} (x : Fin M → ZMod 2) :
    indicator (bSupp x) = x := by
  funext i
  have h01 : x i = 0 ∨ x i = 1 := by
    have hall : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
    exact hall (x i)
  rcases h01 with h0 | h1
  · simp [indicator, mem_bSupp, h0]
  · simp [indicator, mem_bSupp, h1]

lemma bSupp_card_pos {M : ℕ} {x : Fin M → ZMod 2} (hx : x ≠ 0) :
    0 < (bSupp x).card := by
  rw [Finset.card_pos, ← Finset.ne_empty_iff_nonempty]
  intro hempty
  apply hx
  funext i
  have hi : ¬ x i ≠ 0 := by
    rw [← mem_bSupp]
    simp [hempty]
  simpa using hi

lemma bpEval_altSum {M K : ℕ} (P : BoolPoly M K)
    (hcoeff : ∀ s, P.coeff s =
      if s.card ≤ K then (-1 : ZMod 3) ^ s.card else 0)
    (x : Fin M → ZMod 2) :
    bpEval P x =
      ∑ i ∈ Finset.range (K + 1),
        (-1 : ZMod 3) ^ i * ((bSupp x).card.choose i : ZMod 3) := by
  classical
  conv_lhs => rw [← indicator_bSupp_self x]
  rw [bpEval_indicator]
  have hrew : ∑ t ∈ (bSupp x).powerset, P.coeff t =
      ∑ t ∈ (bSupp x).powerset,
        (if t.card ≤ K then (-1 : ZMod 3) ^ t.card else 0) := by
    refine Finset.sum_congr rfl fun t _ => hcoeff t
  have hpow := Finset.sum_powerset_apply_card
    (f := fun m : ℕ => if m ≤ K then (-1 : ZMod 3) ^ m else 0)
    (x := bSupp x)
  rw [hrew, hpow]
  have hsmul :
      (∑ m ∈ Finset.range ((bSupp x).card + 1),
          (bSupp x).card.choose m •
            (if m ≤ K then (-1 : ZMod 3) ^ m else 0)) =
        ∑ m ∈ Finset.range ((bSupp x).card + 1),
          ((bSupp x).card.choose m : ZMod 3) *
            (if m ≤ K then (-1 : ZMod 3) ^ m else 0) := by
    refine Finset.sum_congr rfl fun _ _ => by rw [nsmul_eq_mul]
  rw [hsmul, sum_choose_cutoff (g := fun m => (-1 : ZMod 3) ^ m)]
  refine Finset.sum_congr rfl fun _ _ => mul_comm _ _

def lucasK (m : ℕ) : ℕ := 3 ^ (2 * m + 1) - 1

def lucasN (m : ℕ) : ℕ := 3 ^ (2 * m + 2) - 1

lemma lucasN_mul (m : ℕ) : lucasN m = 3 * 3 ^ (2 * m + 1) - 1 := by
  unfold lucasN
  congr 1
  rw [show 2 * m + 2 = (2 * m + 1) + 1 by ring, pow_succ, Nat.mul_comm]

def lucasSep (m : ℕ) : BoolPoly (lucasN m) (lucasK m) where
  coeff s := if s.card ≤ lucasK m then (-1 : ZMod 3) ^ s.card else 0
  deg_le s hs := by
    have hnot : ¬ s.card ≤ lucasK m := not_le.mpr hs
    simp [hnot]

lemma lucasK_ge_26 (m : ℕ) (hm : 1 ≤ m) : 26 ≤ 3 ^ (2 * m + 1) - 1 := by
  have hexp : 3 ≤ 2 * m + 1 := by omega
  have hpow : 3 ^ 3 ≤ 3 ^ (2 * m + 1) := Nat.pow_le_pow_right (by decide) hexp
  have h27 : 3 ^ 3 = 27 := by decide
  rw [h27] at hpow
  omega

/-- `3K ≤ n` for `K = 3^{2m+1} - 1` and `n = 3^{2m+2} - 1`, so the
separator degree is at most one third of the number of variables. -/
lemma e2_lucas_ratio (m : ℕ) :
    3 * (3 ^ (2 * m + 1) - 1) ≤ 3 ^ (2 * m + 2) - 1 := by
  have hpos : 1 ≤ 3 ^ (2 * m + 1) := Nat.one_le_pow _ _ (by decide)
  have hmul : 3 * (3 ^ (2 * m + 1) - 1) = 3 ^ (2 * m + 2) - 3 := by
    have hexp : 2 * m + 2 = (2 * m + 1) + 1 := by ring
    have h3 : 3 * 3 ^ (2 * m + 1) = 3 ^ (2 * m + 2) := by
      rw [hexp, pow_succ]
      exact Nat.mul_comm _ _
    rw [Nat.mul_sub_left_distrib, h3]
  omega

lemma lucasSep_spec (m : ℕ) : OriginSep (lucasSep m) (symE2 (lucasN m)) := by
  constructor
  · rw [bpEval_zero]
    simp [lucasSep, Finset.card_empty, pow_zero]
  · intro x hx hq
    have hpos : 0 < (bSupp x).card := bSupp_card_pos hx
    have hwN : (bSupp x).card ≤ 3 * 3 ^ (2 * m + 1) - 1 := by
      have hc : (bSupp x).card ≤ lucasN m := by
        simpa [Fintype.card_fin] using Finset.card_le_univ (bSupp x)
      simpa [lucasN_mul] using hc
    rw [bpEval_altSum (lucasSep m) (fun s => rfl) x]
    rw [altSum_zmod (lucasK m) (bSupp x).card hpos (three_pow_sub_one_even (2 * m + 1))]
    rw [ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]
    by_contra hne
    have hdvd :=
      choose_three_pow_sub_one_mod (2 * m + 1) ((bSupp x).card - 1) hne
    have hdvdW : 3 ^ (2 * m + 1) ∣ (bSupp x).card := by
      simpa [Nat.sub_add_cancel hpos] using hdvd
    rcases dvd_weight_cases (2 * m + 1) (bSupp x).card hpos hwN hdvdW with hw | hw
    · have hmod4 : (bSupp x).card % 4 = 3 := by
        simpa [hw] using pow_three_mod_four_of_odd_exp m
      have hzero : (bSupp x).card % 4 = 0 ∨ (bSupp x).card % 4 = 1 :=
        (eval_symE2_eq_zero_iff (lucasN m) (bSupp x)).mp hq
      omega
    · have hmod4 : (bSupp x).card % 4 = 2 := by
        simpa [hw] using two_mul_three_pow_mod_four m
      have hzero : (bSupp x).card % 4 = 0 ∨ (bSupp x).card % 4 = 1 :=
        (eval_symE2_eq_zero_iff (lucasN m) (bSupp x)).mp hq
      omega

/-- For every `m ≥ 1` there is an origin separator of `Z(e₂)` on
`n = 3^{2m+2} - 1` variables of degree `K = 3^{2m+1} - 1`. -/
theorem e2_lucas_upper (m : ℕ) (hm : 1 ≤ m) :
    ∃ P : BoolPoly (3 ^ (2 * m + 2) - 1) (3 ^ (2 * m + 1) - 1),
      OriginSep P (symE2 (3 ^ (2 * m + 2) - 1)) := by
  have _hK : 26 ≤ 3 ^ (2 * m + 1) - 1 := lucasK_ge_26 m hm
  exact ⟨lucasSep m, lucasSep_spec m⟩

/-- At `m = 1`, `e₂` on `80` variables has an origin separator of degree `26`. -/
theorem e2_eighty_upper :
    ∃ P : BoolPoly 80 26, OriginSep P (symE2 80) := by
  have h := e2_lucas_upper 1 (by decide)
  have hN : 3 ^ (2 * 1 + 2) - 1 = 80 := by decide
  have hK : 3 ^ (2 * 1 + 1) - 1 = 26 := by decide
  rw [hN, hK] at h
  exact h

end Mod6Statements.QuadTwoSided
