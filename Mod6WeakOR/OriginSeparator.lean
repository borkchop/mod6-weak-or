import Mod6WeakOR.FlatHitting

open Finset

namespace Mod6Statements

lemma list_prod_ne_zero {l : List (ZMod 3)} (h : ∀ a ∈ l, a ≠ 0) : l.prod ≠ 0 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.prod_cons, mul_ne_zero_iff]
    exact ⟨h a (List.mem_cons.mpr (Or.inl rfl)),
      ih (fun b hb => h b (List.mem_cons.mpr (Or.inr hb)))⟩

lemma list_factor_ne_zero {l : List (ZMod 3)} (h : l.prod ≠ 0) {a : ZMod 3}
    (ha : a ∈ l) : a ≠ 0 := by
  induction l with
  | nil => cases ha
  | cons b t ih =>
    rw [List.prod_cons, mul_ne_zero_iff] at h
    rw [List.mem_cons] at ha
    rcases ha with rfl | ha
    · exact h.1
    · exact ih h.2 ha

lemma bp_eval_product_list {M d : ℕ} (P : BoolPoly M d) (l : List (Fin M → ZMod 2)) :
    ∃ R : BoolPoly M (l.length * d),
      ∀ x, bpEval R x = (l.map (fun v => bpEval P (x + v))).prod := by
  induction l with
  | nil =>
    refine ⟨bpCast (Nat.zero_mul d).symm (bpConst 1), ?_⟩
    intro x
    simp [bpEval_cast, bpEval_const]
  | cons v t ih =>
    obtain ⟨R, hR⟩ := ih
    refine ⟨bpCast ?_ (bpMul (bpTranslate P v) R), ?_⟩
    · show d + t.length * d = (t.length + 1) * d
      rw [Nat.succ_mul, Nat.add_comm]
    · intro x
      rw [bpEval_cast, bpEval_mul, bpEval_translate, hR, List.map_cons, List.prod_cons]

lemma exists_coset {M d : ℕ} (P : BoolPoly M d) (S : Finset (Fin M → ZMod 2))
    (hS : ∀ v ∈ S, bpEval P v ≠ 0)
    (hcard : S.card < 2 ^ (M - S.card * d)) :
    ∃ w, w ∉ S ∧ ∀ v ∈ S, bpEval P (w + v) ≠ 0 := by
  classical
  obtain ⟨R0, hR0⟩ := bp_eval_product_list P S.toList
  have hlen : S.toList.length = S.card := Finset.length_toList S
  let R : BoolPoly M (S.card * d) := bpCast (by rw [hlen]) R0
  have hR : ∀ x, bpEval R x =
      (S.toList.map (fun v => bpEval P (x + v))).prod := by
    intro x
    rw [bpEval_cast]
    exact hR0 x
  have hprod0 : (S.toList.map (fun v => bpEval P v)).prod ≠ 0 := by
    refine list_prod_ne_zero ?_
    intro a ha
    simp only [List.mem_map] at ha
    obtain ⟨v, hv, rfl⟩ := ha
    simpa using hS v (Finset.mem_toList.mp hv)
  have hRnz : bpEval R 0 ≠ 0 := by
    rw [hR]
    simpa using hprod0
  have hnz := bp_nonzero_card (S.card * d) M R ⟨0, hRnz⟩
  have hlt : S.card < (nzSet R).card := lt_of_lt_of_le hcard hnz
  obtain ⟨w, hw, hwS⟩ : ∃ w ∈ nzSet R, w ∉ S := by
    by_contra h
    push Not at h
    have hsub : nzSet R ⊆ S := fun w hw => h w hw
    exact (lt_irrefl _ (lt_of_lt_of_le hlt (Finset.card_le_card hsub)))
  refine ⟨w, hwS, ?_⟩
  intro v hv
  have hpw : bpEval R w ≠ 0 := by
    simpa [nzSet, Finset.mem_filter] using hw
  rw [hR] at hpw
  refine list_factor_ne_zero hpw ?_
  simp only [List.mem_map]
  exact ⟨v, Finset.mem_toList.mpr hv, rfl⟩

structure NZSpan (M d r : ℕ) (P : BoolPoly M d) where
  φ : (Fin r → ZMod 2) →ₗ[ZMod 2] (Fin M → ZMod 2)
  inj : Function.Injective φ
  nz : ∀ ε, bpEval P (φ ε) ≠ 0

def nzSpanZero {M d : ℕ} (P : BoolPoly M d) (h0 : bpEval P 0 = 1) : NZSpan M d 0 P where
  φ := 0
  inj := by
    intro ε₁ ε₂ _
    funext i
    exact i.elim0
  nz := by
    intro ε
    rw [LinearMap.zero_apply, h0]
    decide

noncomputable def nzSpanSucc {M d r : ℕ} (P : BoolPoly M d)
    (hM : 2 ^ r * d + r + 1 ≤ M) (S : NZSpan M d r P) : NZSpan M d (r + 1) P := by
  classical
  let Sset : Finset (Fin M → ZMod 2) := Finset.univ.image (⇑S.φ)
  have hcard : Sset.card = 2 ^ r := by
    rw [Finset.card_image_of_injective _ S.inj, Finset.card_univ]
    simp [Fintype.card_fun, ZMod.card]
  have hnzS : ∀ v ∈ Sset, bpEval P v ≠ 0 := by
    intro v hv
    obtain ⟨ε, -, rfl⟩ := Finset.mem_image.mp hv
    exact S.nz ε
  have hpow : Sset.card < 2 ^ (M - Sset.card * d) := by
    rw [hcard]
    have hle : r + 1 ≤ M - 2 ^ r * d := by omega
    exact Nat.pow_lt_pow_right (by decide) hle
  let wex := exists_coset P Sset hnzS hpow
  let w : Fin M → ZMod 2 := Classical.choose wex
  have hwS : w ∉ Sset := (Classical.choose_spec wex).1
  have hw : ∀ v ∈ Sset, bpEval P (w + v) ≠ 0 := (Classical.choose_spec wex).2
  let φ' : (Fin (r + 1) → ZMod 2) →ₗ[ZMod 2] (Fin M → ZMod 2) :=
    { toFun := fun ε => S.φ (fun i => ε i.castSucc) + ε (Fin.last r) • w
      map_add' := by
        intro ε ε'
        funext j
        have hdrop : (fun i : Fin r => (ε + ε') (Fin.castSucc i)) =
            (fun i : Fin r => ε (Fin.castSucc i)) +
              fun i : Fin r => ε' (Fin.castSucc i) := rfl
        rw [hdrop, map_add]
        have hlast : (ε + ε') (Fin.last r) = ε (Fin.last r) + ε' (Fin.last r) := rfl
        rw [hlast, add_smul]
        simp only [Pi.add_apply, smul_eq_mul]
        ring
      map_smul' := by
        intro c ε
        funext j
        have hdrop : (fun i : Fin r => (c • ε) (Fin.castSucc i)) =
            c • fun i : Fin r => ε (Fin.castSucc i) := rfl
        rw [hdrop, map_smul]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          mul_add, mul_assoc] }
  refine ⟨φ', ?inj, ?nz⟩
  · intro ε₁ ε₂ h
    have hker : ∀ ε, φ' ε = 0 → ε = 0 := by
      intro ε hε
      let ε' : Fin r → ZMod 2 := fun i => ε i.castSucc
      by_cases hb : ε (Fin.last r) = 0
      · have hφ : S.φ ε' = 0 := by
          change S.φ ε' + ε (Fin.last r) • w = 0 at hε
          rw [hb, zero_smul, add_zero] at hε
          exact hε
        have hε' : ε' = 0 := by
          apply S.inj
          rw [hφ, map_zero]
        funext i
        by_cases hi : i = Fin.last r
        · subst hi
          exact hb
        · obtain ⟨j, hj⟩ := Fin.eq_castSucc_of_ne_last hi
          rw [← hj]
          exact congrFun hε' j
      · have hb1 : ε (Fin.last r) = 1 := by
          have h01 : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
          exact (h01 _).resolve_left hb
        have hbit : ∀ u v : Fin M → ZMod 2, u + v = 0 → v = u := by
          intro u v huv
          funext j
          have hcoord : ∀ a b : ZMod 2, a + b = 0 → b = a := by decide
          exact hcoord _ _ (congrFun huv j)
        have hw0 : w = S.φ ε' := by
          have : S.φ ε' + w = 0 := by
            change S.φ ε' + ε (Fin.last r) • w = 0 at hε
            rw [hb1, one_smul] at hε
            exact hε
          exact hbit _ _ this
        exact absurd (Finset.mem_image.mpr ⟨ε', Finset.mem_univ _, hw0.symm⟩) hwS
    have hsum : φ' (ε₁ + ε₂) = 0 := by
      rw [map_add, h]
      funext j
      have : ∀ c : ZMod 2, c + c = 0 := by decide
      exact this _
    have h0 : ε₁ + ε₂ = 0 := hker _ hsum
    funext j
    have hcoord : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
    exact hcoord _ _ (congrFun h0 j)
  · intro ε
    by_cases hb : ε (Fin.last r) = 0
    · have : φ' ε = S.φ (fun i => ε i.castSucc) := by
        change S.φ (fun i => ε i.castSucc) + ε (Fin.last r) • w =
          S.φ (fun i => ε i.castSucc)
        rw [hb, zero_smul, add_zero]
      rw [this]
      exact S.nz _
    · have hb1 : ε (Fin.last r) = 1 := by
        have h01 : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
        exact (h01 _).resolve_left hb
      have : φ' ε = S.φ (fun i => ε i.castSucc) + w := by
        change S.φ (fun i => ε i.castSucc) + ε (Fin.last r) • w =
          S.φ (fun i => ε i.castSucc) + w
        rw [hb1, one_smul]
      rw [this]
      rw [add_comm]
      exact hw (S.φ (fun i => ε i.castSucc))
        (Finset.mem_image.mpr ⟨fun i => ε i.castSucc, Finset.mem_univ _, rfl⟩)

lemma steps_of_last {k d M : ℕ} (hk : 0 < k) (h : 2 ^ (k - 1) * d + k ≤ M)
    {r : ℕ} (hr : r < k) : 2 ^ r * d + r + 1 ≤ M := by
  have hr' : r ≤ k - 1 := by omega
  have hpow : 2 ^ r ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by decide) hr'
  have hmul : 2 ^ r * d ≤ 2 ^ (k - 1) * d := Nat.mul_le_mul_right _ hpow
  omega

theorem nzSpan_nonempty {M d k : ℕ} (P : BoolPoly M d) (h0 : bpEval P 0 = 1)
    (hstep : ∀ r, r < k → 2 ^ r * d + r + 1 ≤ M) : Nonempty (NZSpan M d k P) := by
  induction k with
  | zero => exact ⟨nzSpanZero P h0⟩
  | succ r ih =>
    obtain ⟨S⟩ := ih (fun r' hr => hstep r' (Nat.lt_succ_of_lt hr))
    exact ⟨nzSpanSucc P (hstep r (Nat.lt_succ_self _)) S⟩

def dotL {k : ℕ} (c : Fin k → ZMod 2) : (Fin k → ZMod 2) →ₗ[ZMod 2] ZMod 2 where
  toFun ε := ∑ t, c t * ε t
  map_add' ε ε' := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' r ε := by simp [Finset.mul_sum, smul_eq_mul, mul_assoc, mul_left_comm, mul_comm]

lemma exists_common_kernel {k M : ℕ} {s : Finset (Fin M)}
    (c : {j // j ∈ s} → Fin k → ZMod 2) (hs : s.card < k) :
    ∃ δ : Fin k → ZMod 2, δ ≠ 0 ∧ ∀ j, dotL (c j) δ = 0 := by
  let f : (Fin k → ZMod 2) →ₗ[ZMod 2] ({j // j ∈ s} → ZMod 2) :=
    LinearMap.pi fun j => dotL (c j)
  have hlt : Module.finrank (ZMod 2) ({j // j ∈ s} → ZMod 2) <
      Module.finrank (ZMod 2) (Fin k → ZMod 2) := by
    simp [Module.finrank_pi, Fintype.card_fun, ZMod.card, Fintype.card_coe, hs]
  have hker := LinearMap.ker_ne_bot_of_finrank_lt (f := f) hlt
  obtain ⟨δ, hδmem, hδ⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  refine ⟨δ, hδ, ?_⟩
  intro j
  have hf : f δ = 0 := by simpa [LinearMap.mem_ker] using hδmem
  have := congrFun hf j
  simpa [f, LinearMap.pi_apply, dotL] using this

lemma sum_invariant_add {k : ℕ} (f : (Fin k → ZMod 2) → ZMod 2) {δ : Fin k → ZMod 2}
    (hδ : δ ≠ 0) (hinv : ∀ ε, f (ε + δ) = f ε) : ∑ ε, f ε = 0 := by
  classical
  obtain ⟨t, ht⟩ : ∃ t, δ t = 1 := by
    obtain ⟨t, ht0⟩ : ∃ t, δ t ≠ 0 := by
      contrapose! hδ
      funext t
      exact hδ t
    have h01 : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
    exact ⟨t, (h01 (δ t)).resolve_left ht0⟩
  let S0 := Finset.univ.filter (fun ε : Fin k → ZMod 2 => ε t = 0)
  let S1 := Finset.univ.filter (fun ε : Fin k → ZMod 2 => ε t ≠ 0)
  have hU : S0 ∪ S1 = Finset.univ := by
    ext ε
    by_cases hε : ε t = 0
    · simp [S0, S1, hε]
    · simp [S0, S1, hε]
  have hD : Disjoint S0 S1 := by
    rw [Finset.disjoint_left]
    intro ε h0 h1
    exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h0).2
  have hadd2 : δ + δ = 0 := by
    funext j
    simp only [Pi.add_apply, Pi.zero_apply]
    have : ∀ c : ZMod 2, c + c = 0 := by decide
    exact this _
  have hS1 : S1 = S0.image (fun ε => ε + δ) := by
    ext ε
    constructor
    · intro hε
      have hε1 : ε t = 1 := by
        have h01 : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
        exact (h01 (ε t)).resolve_left (Finset.mem_filter.mp hε).2
      refine Finset.mem_image.mpr ⟨ε + δ, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        simp only [Pi.add_apply, hε1, ht]
        decide
      · funext j
        simp only [Pi.add_apply]
        have h2 : δ j + δ j = 0 := by
          simpa [Pi.add_apply, Pi.zero_apply] using congrFun hadd2 j
        rw [add_assoc, h2, add_zero]
    · intro hε
      obtain ⟨η, hη, rfl⟩ := Finset.mem_image.mp hε
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simp only [Pi.add_apply, (Finset.mem_filter.mp hη).2, ht]
      decide
  rw [← hU, Finset.sum_union hD]
  have hinj : Set.InjOn (fun ε => ε + δ) (↑S0) := by
    intro a _ b _ hab
    funext j
    have hcoord : ∀ u v w : ZMod 2, u + w = v + w → u = v := by decide
    exact hcoord _ _ _ (congrFun hab j)
  have hre : ∑ ε ∈ S1, f ε = ∑ ε ∈ S0, f (ε + δ) := by
    rw [hS1, Finset.sum_image hinj]
  rw [hre, ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro ε _
  rw [hinv]
  have : ∀ c : ZMod 2, c + c = 0 := by decide
  exact this _

lemma pi_eq_sum_single {k : ℕ} (ε : Fin k → ZMod 2) :
    ε = ∑ t : Fin k, ε t • Pi.single t (1 : ZMod 2) := by
  funext i
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  rw [Finset.sum_eq_single i
    (fun t _ ht => by rw [ite_eq_right (Ne.symm ht), mul_zero])
    (fun hi => absurd (Finset.mem_univ i) hi)]
  rw [ite_eq_left rfl, mul_one]

lemma sum_prod_coords {k M : ℕ} (φ : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin M → ZMod 2))
    {s : Finset (Fin M)} (hs : s.card < k) :
    ∑ ε, ∏ j ∈ s, (φ ε) j = 0 := by
  classical
  obtain ⟨δ, hδ, hann⟩ := exists_common_kernel
    (c := fun j : {j // j ∈ s} => fun t => (φ (Pi.single t 1)) j.1) hs
  apply sum_invariant_add (f := fun ε => ∏ j ∈ s, (φ ε) j) hδ
  intro ε
  refine Finset.prod_congr rfl ?_
  intro j hj
  have hlin : (φ (ε + δ)) j = (φ ε) j + (φ δ) j := by simp
  have hδlin : φ δ = ∑ t, δ t • φ (Pi.single t 1) := by
    conv_lhs => rw [pi_eq_sum_single δ]
    rw [map_sum]
    simp [map_smul]
  have hδj : (φ δ) j = 0 := by
    have hdot : ∑ t, (φ (Pi.single t 1)) j * δ t = 0 := by
      simpa [dotL] using hann ⟨j, hj⟩
    rw [hδlin]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [← hdot]
    refine Finset.sum_congr rfl ?_
    intro t _
    ring
  rw [hlin, hδj, add_zero]

lemma eval_as_monomials {M a : ℕ} (q : Poly (ZMod 2) (Fin M) a) (x : Fin M → ZMod 2) :
    eval q (bSupp x) =
      ∑ s ∈ (Finset.univ : Finset (Fin M)).powerset, q.coeff s * ∏ j ∈ s, x j := by
  classical
  have hprod : ∀ s : Finset (Fin M),
      (∏ j ∈ s, x j) = if s ⊆ bSupp x then 1 else 0 := by
    intro s
    by_cases hs : s ⊆ bSupp x
    · simp only [hs, ite_true]
      refine Finset.prod_eq_one ?_
      intro j hj
      have hxj : x j ≠ 0 := by simpa [mem_bSupp] using hs hj
      have hx1 : x j = 1 := by
        have h01 : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
        exact (h01 _).resolve_left hxj
      simp [hx1]
    · simp only [hs, ite_false]
      obtain ⟨j, hj, hjn⟩ := Finset.not_subset.mp hs
      have hxj : x j = 0 := by simpa [mem_bSupp] using hjn
      rw [Finset.prod_eq_zero hj]
      simp [hxj]
  have hsmall : eval q (bSupp x) =
      ∑ s ∈ (bSupp x).powerset, q.coeff s * ∏ j ∈ s, x j := by
    unfold eval
    refine Finset.sum_congr rfl ?_
    intro s hs
    have hs' : s ⊆ bSupp x := Finset.mem_powerset.mp hs
    simp [hprod s, hs']
  rw [hsmall]
  refine Finset.sum_subset (Finset.powerset_mono.mpr (Finset.subset_univ _)) ?_
  intro s _ hsnot
  have hnot : ¬ s ⊆ bSupp x := by simpa [Finset.mem_powerset] using hsnot
  simp [hprod s, hnot]

theorem subspace_sum_low_degree {M k a : ℕ} (q : Poly (ZMod 2) (Fin M) a)
    (ha : a < k) (φ : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin M → ZMod 2)) :
    ∑ ε, eval q (bSupp (φ ε)) = 0 := by
  classical
  have hswap : ∑ ε, eval q (bSupp (φ ε)) =
      ∑ s ∈ (Finset.univ : Finset (Fin M)).powerset,
        q.coeff s * ∑ ε, ∏ j ∈ s, (φ ε) j := by
    simp_rw [eval_as_monomials q]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro s _
    rw [Finset.mul_sum]
  rw [hswap]
  apply Finset.sum_eq_zero
  intro s _
  by_cases hzero : s.card = 0 ∨ a < s.card
  · rw [q.coeff_eq_zero s hzero, zero_mul]
  · have hlt : s.card < k := by
      push Not at hzero
      omega
    rw [sum_prod_coords φ hlt, mul_zero]

theorem exists_flat_zero {M k a : ℕ} (q : Poly (ZMod 2) (Fin M) a) (ha : a < k)
    (φ : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin M → ZMod 2)) :
    ∃ ε, ε ≠ 0 ∧ eval q (bSupp (φ ε)) = 0 := by
  have hk : k ≠ 0 := by omega
  by_contra h
  push Not at h
  have hone : ∀ ε, eval q (bSupp (φ ε)) = if ε = 0 then 0 else 1 := by
    intro ε
    by_cases hε : ε = 0
    · subst hε
      rw [map_zero, bSupp_zero]
      unfold eval
      simp [q.coeff_eq_zero ∅ (Or.inl rfl)]
    · have hne : eval q (bSupp (φ ε)) ≠ 0 := h ε hε
      have h01 : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
      have h1 : eval q (bSupp (φ ε)) = 1 := (h01 _).resolve_left hne
      simp [hε, h1]
  have hsum0 := subspace_sum_low_degree q ha φ
  have hconst : ∑ ε : Fin k → ZMod 2, (1 : ZMod 2) = 0 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_one]
    simp [Fintype.card_fun, ZMod.card, show (2 : ZMod 2) = 0 by decide,
      zero_pow hk]
  have hpoint : ∑ ε : Fin k → ZMod 2, (if ε = 0 then (1 : ZMod 2) else 0) = 1 := by
    rw [Finset.sum_ite_eq' Finset.univ 0 (fun _ => (1 : ZMod 2))]
    simp
  have hsplit : ∀ ε : Fin k → ZMod 2, (if ε = 0 then (0 : ZMod 2) else 1) =
      1 - if ε = 0 then 1 else 0 := by
    intro ε
    by_cases hε : ε = 0 <;> simp [hε]
  have hsum1 : ∑ ε, eval q (bSupp (φ ε)) = 1 := by
    have hrew : ∑ ε : Fin k → ZMod 2, eval q (bSupp (φ ε)) =
        ∑ ε : Fin k → ZMod 2, (1 - if ε = 0 then (1 : ZMod 2) else 0) := by
      refine Finset.sum_congr rfl ?_
      intro ε _
      rw [hone ε, hsplit ε]
    rw [hrew, Finset.sum_sub_distrib, hconst, hpoint]
    decide
  rw [hsum0] at hsum1
  exact absurd hsum1 (by decide)

/-- `P` is `1` at the origin and vanishes at every other zero of `q`. -/
def OriginSep {M a d : ℕ} (P : BoolPoly M d) (q : Poly (ZMod 2) (Fin M) a) : Prop :=
  bpEval P 0 = 1 ∧ ∀ x, x ≠ 0 → eval q (bSupp x) = 0 → bpEval P x = 0

theorem no_origin_separator {M a d : ℕ} (q : Poly (ZMod 2) (Fin M) a)
    (P : BoolPoly M d) (hsep : OriginSep P q)
    (hM : 2 ^ a * d + (a + 1) ≤ M) : False := by
  have hk : 0 < a + 1 := by omega
  have hstep : ∀ r, r < a + 1 → 2 ^ r * d + r + 1 ≤ M :=
    fun r hr => steps_of_last hk hM hr
  obtain ⟨S⟩ := nzSpan_nonempty P hsep.1 hstep
  obtain ⟨ε, hε, hq⟩ := exists_flat_zero q (Nat.lt_succ_self a) S.φ
  have hx : S.φ ε ≠ 0 := by
    intro h0
    exact hε (S.inj (by simpa [h0] using (map_zero S.φ).symm))
  have hP0 : bpEval P (S.φ ε) = 0 := hsep.2 (S.φ ε) hx hq
  exact S.nz ε hP0

def separatorOf {M b : ℕ} (F : Poly (ZMod 3) (Fin M) b) : BoolPoly M (2 * b) where
  coeff := oneSubSqCoeff F
  deg_le := fun s hs => oneSubSqCoeff_eq_zero_of_lt F hs

lemma originSep_of_weakOR {M a b : ℕ} (q : Poly (ZMod 2) (Fin M) a)
    (F : Poly (ZMod 3) (Fin M) b) (hpair : WeakORPair q F) :
    OriginSep (separatorOf F) q := by
  constructor
  · have h := sum_oneSubSqCoeff_eq_indicator hpair (V := (∅ : Finset (Fin M))) (Or.inl rfl)
    simpa [bpEval, separatorOf, bSupp_zero] using h
  · intro x hx hq
    have hne : bSupp x ≠ ∅ := by
      intro hempty
      apply hx
      funext i
      have : ¬ x i ≠ 0 := by
        rw [← mem_bSupp]
        simp [hempty]
      simpa using this
    have h := sum_oneSubSqCoeff_eq_indicator hpair (V := bSupp x) (Or.inr hq)
    have h0 : ∑ s ∈ (bSupp x).powerset, oneSubSqCoeff F s = 0 := by
      simpa [hne] using h
    simpa [bpEval, separatorOf] using h0

/-- A weak-OR pair on `M` points, with `deg q ≤ a` and `deg F ≤ b`, satisfies
`M ≤ 2^{a+1} b + a`. For `a = 2` this is `M ≤ 8b + 2`; for `a = 3` it is
`M ≤ 16b + 3`. -/
theorem weakOR_ground_le {M a b : ℕ} (q : Poly (ZMod 2) (Fin M) a)
    (F : Poly (ZMod 3) (Fin M) b) (hpair : WeakORPair q F) :
    M ≤ 2 ^ (a + 1) * b + a := by
  by_contra h
  have hM : 2 ^ (a + 1) * b + a + 1 ≤ M := by omega
  have hdeg : 2 ^ a * (2 * b) + (a + 1) = 2 ^ (a + 1) * b + a + 1 := by
    have hpow : 2 ^ a * 2 = 2 ^ (a + 1) := by rw [pow_succ, mul_comm]
    calc
      2 ^ a * (2 * b) + (a + 1) = 2 ^ a * 2 * b + (a + 1) := by ring
      _ = 2 ^ (a + 1) * b + a + 1 := by rw [hpow]; ring
  exact no_origin_separator q (separatorOf F) (originSep_of_weakOR q F hpair)
    (by simpa [hdeg] using hM)

theorem quadratic_no_low_degree_origin_separator {M d : ℕ}
    (q : Poly (ZMod 2) (Fin M) 2) (P : BoolPoly M d) (hsep : OriginSep P q)
    (hM : 4 * d + 3 ≤ M) : False := by
  have h : 2 ^ 2 * d + (2 + 1) ≤ M := by simpa using hM
  exact no_origin_separator q P hsep h

theorem cubic_no_low_degree_origin_separator {M d : ℕ}
    (q : Poly (ZMod 2) (Fin M) 3) (P : BoolPoly M d) (hsep : OriginSep P q)
    (hM : 8 * d + 4 ≤ M) : False := by
  have h : 2 ^ 3 * d + (3 + 1) ≤ M := by simpa using hM
  exact no_origin_separator q P hsep h

theorem quadratic_origin_separator_degree_ge {M d : ℕ}
    (q : Poly (ZMod 2) (Fin M) 2) (P : BoolPoly M d) (hsep : OriginSep P q)
    (hM : 3 ≤ M) : (M - 3) / 4 + 1 ≤ d := by
  by_contra hlt
  have hd : d ≤ (M - 3) / 4 := by omega
  have hmul : 4 * d ≤ M - 3 := by
    have hdiv : 4 * ((M - 3) / 4) ≤ M - 3 := Nat.mul_div_le _ 4
    have := Nat.mul_le_mul_left 4 hd
    omega
  have hbad : 4 * d + 3 ≤ M := by omega
  exact quadratic_no_low_degree_origin_separator q P hsep hbad

theorem cubic_origin_separator_degree_ge {M d : ℕ}
    (q : Poly (ZMod 2) (Fin M) 3) (P : BoolPoly M d) (hsep : OriginSep P q)
    (hM : 4 ≤ M) : (M - 4) / 8 + 1 ≤ d := by
  by_contra hlt
  have hd : d ≤ (M - 4) / 8 := by omega
  have hmul : 8 * d ≤ M - 4 := by
    have hdiv : 8 * ((M - 4) / 8) ≤ M - 4 := Nat.mul_div_le _ 8
    have := Nat.mul_le_mul_left 8 hd
    omega
  have hbad : 8 * d + 4 ≤ M := by omega
  exact cubic_no_low_degree_origin_separator q P hsep hbad

theorem quadratic_weakOR_ground_le {M b : ℕ} (q : Poly (ZMod 2) (Fin M) 2)
    (F : Poly (ZMod 3) (Fin M) b) (hpair : WeakORPair q F) : M ≤ 8 * b + 2 := by
  simpa using weakOR_ground_le q F hpair

theorem cubic_weakOR_ground_le {M b : ℕ} (q : Poly (ZMod 2) (Fin M) 3)
    (F : Poly (ZMod 3) (Fin M) b) (hpair : WeakORPair q F) : M ≤ 16 * b + 3 := by
  simpa using weakOR_ground_le q F hpair

/-! ## Polarization supports

For quadratic `g`, `g(x+a) + g(x) = g(a) + B(x,a)`, and `B(x,a) = ∑_i x_i c(a)_i`
with `c(a)_i = B(e_i, a)`. Bilinearity gives `c(a+b) = c(a) + c(b)`. Each
coordinate contributes `0` or `2` to `wt(c(a)) + wt(c(b)) + wt(c(a+b))`, so the
three supports sum to at most `2M` and cannot all exceed `2M/3`. -/

def hamWt {M : ℕ} (u : Fin M → ZMod 2) : ℕ :=
  (Finset.univ.filter (fun i => u i ≠ 0)).card

lemma hamWt_eq_sum {M : ℕ} (u : Fin M → ZMod 2) :
    hamWt u = ∑ i, if u i ≠ 0 then 1 else 0 :=
  (Finset.sum_boole (fun i : Fin M => u i ≠ 0) Finset.univ).symm

def derivVec {M : ℕ} (q : Poly (ZMod 2) (Fin M) 2) :
    (Fin M → ZMod 2) →ₗ[ZMod 2] (Fin M → ZMod 2) where
  toFun a i := quadBilin q (Pi.single i 1) a
  map_add' a b := by
    funext i
    rw [Pi.add_apply, quadBilin_apply, quadBilin_apply, quadBilin_apply,
      quadBilinFun_add_right]
  map_smul' c a := by
    funext i
    rw [Pi.smul_apply, smul_eq_mul, quadBilin_apply, quadBilin_apply,
      quadBilinFun_smul_right, smul_eq_mul, RingHom.id_apply]

lemma hamWt_additive_triple {M : ℕ} (u v : Fin M → ZMod 2) :
    hamWt u + hamWt v + hamWt (u + v) ≤ 2 * M := by
  have hcoord : ∀ a b : ZMod 2,
      (if a ≠ 0 then 1 else 0) + (if b ≠ 0 then 1 else 0) +
        (if a + b ≠ 0 then 1 else 0) ≤ 2 := by decide
  calc
    hamWt u + hamWt v + hamWt (u + v)
      = (∑ i, if u i ≠ 0 then 1 else 0) + (∑ i, if v i ≠ 0 then 1 else 0) +
          ∑ i, if (u + v) i ≠ 0 then 1 else 0 := by
        simp [hamWt_eq_sum]
    _ = ∑ i, ((if u i ≠ 0 then 1 else 0) + (if v i ≠ 0 then 1 else 0) +
          (if (u + v) i ≠ 0 then 1 else 0)) := by
        simp [Finset.sum_add_distrib, add_assoc]
    _ ≤ ∑ i, 2 := Finset.sum_le_sum (fun i _ => hcoord (u i) (v i))
    _ = 2 * M := by simp [Finset.sum_const, Finset.card_univ, mul_comm]

theorem quadratic_derivative_supports_not_all_heavy {M : ℕ}
    (q : Poly (ZMod 2) (Fin M) 2) :
    ¬ ∃ a b : Fin M → ZMod 2,
      2 * M / 3 < hamWt (derivVec q a) ∧
      2 * M / 3 < hamWt (derivVec q b) ∧
      2 * M / 3 < hamWt (derivVec q (a + b)) := by
  intro ⟨a, b, ha, hb, hab⟩
  have hsum := hamWt_additive_triple (derivVec q a) (derivVec q b)
  have hlin : derivVec q (a + b) = derivVec q a + derivVec q b := by simp
  rw [← hlin] at hsum
  have hgt : 2 * M < 3 * (2 * M / 3 + 1) := by
    have hdiv := Nat.div_add_mod (2 * M) 3
    have hmod : (2 * M) % 3 < 3 := Nat.mod_lt _ (by decide)
    omega
  have hthree : 3 * (2 * M / 3 + 1) ≤
      hamWt (derivVec q a) + hamWt (derivVec q b) + hamWt (derivVec q (a + b)) := by
    omega
  omega

/-! ## Origin separators and their dual certificates

The cube is written in bits. A monomial indexed by T is the indicator
of T being a subset of the support. In particular the empty monomial
is the constant one. The two field degrees need not agree.
-/
namespace OriginSeparator

variable {N a b k : ℕ}
abbrev Cube (N : ℕ) := Fin N → ZMod 2

/-- The separator is the actual degree-bounded polynomial, with its value
specified on the entire cube as well as on the binary zero set. -/
theorem of_weakOR {q : Poly (ZMod 2) (Fin N) a} {F : Poly (ZMod 3) (Fin N) b}
    (h : WeakORPair q F) :
    ∃ P : BoolPoly N (2 * b), OriginSep P q ∧
      ∀ x, bpEval P x = 1 - eval F (bSupp x) ^ 2 :=
  ⟨separatorOf F, originSep_of_weakOR q F h, fun x => sum_oneSubSqCoeff F (bSupp x)⟩

section Moments
variable {R : Type} [CommRing R]

/-- Vanishing of squarefree moments, including the mass. -/
def Annihilates (μ : Cube N → R) (k : ℕ) : Prop :=
  ∀ T : Finset (Fin N), T.card ≤ k →
    ∑ x, (if T ⊆ bSupp x then μ x else 0) = 0

/-- Switch the order of summation between inputs and monomials. -/
lemma sum_eval (μ : Cube N → R) (c : Finset (Fin N) → R)
    (hc : ∀ T, k < T.card → c T = 0)
    (hm : ∀ T : Finset (Fin N), T.card ≤ k → c T ≠ 0 →
      ∑ x, (if T ⊆ bSupp x then μ x else 0) = 0) :
    ∑ x, μ x * (∑ T ∈ (bSupp x).powerset, c T) = 0 := by
  have expand (x : Cube N) :
      μ x * (∑ T ∈ (bSupp x).powerset, c T) =
        ∑ T : Finset (Fin N), (if T ⊆ bSupp x then μ x else 0) * c T := by
    rw [Finset.mul_sum]
    have h : (bSupp x).powerset = univ.filter (fun T => T ⊆ bSupp x) := by
      ext T
      simp
    rw [h, sum_filter]
    simp only [ite_mul, zero_mul]
  simp_rw [expand]
  rw [sum_comm]
  apply sum_eq_zero
  intro T _
  rw [← sum_mul]
  by_cases hz : c T = 0
  · exact mul_eq_zero_of_right _ hz
  exact mul_eq_zero_of_left (hm T (le_of_not_gt (fun h => hz (hc T h))) hz) _

end Moments

/-- A weighted relation in the restricted ternary evaluation matrix. -/
structure Certificate (q : Poly (ZMod 2) (Fin N) a) (k : ℕ) (μ : Cube N → ZMod 3) : Prop where
  origin : μ 0 ≠ 0
  support : ∀ x, μ x ≠ 0 → eval q (bSupp x) = 0
  moments : Annihilates μ k

theorem Certificate.excludes {q : Poly (ZMod 2) (Fin N) a} {μ : Cube N → ZMod 3}
    (h : Certificate q k μ) {j : ℕ} (hj : j ≤ k) (P : BoolPoly N j) :
    ¬ OriginSep P q := by
  intro hs
  have hsum : ∑ x, μ x * bpEval P x = 0 :=
    sum_eval μ P.coeff P.deg_le (fun T hT _ => h.moments T (hT.trans hj))
  rw [sum_eq_single_of_mem 0 (mem_univ _), hs.1, mul_one] at hsum
  · exact h.origin hsum
  intro x _ hx
  by_cases hz : μ x = 0
  · simp [hz]
  exact mul_eq_zero_of_right _ (hs.2 x hx (h.support x hz))

theorem Certificate.no_partner {q : Poly (ZMod 2) (Fin N) a} {μ : Cube N → ZMod 3}
    (h : Certificate q (2 * b) μ) (F : Poly (ZMod 3) (Fin N) b) : ¬ WeakORPair q F :=
  fun hp => h.excludes le_rfl (separatorOf F) (originSep_of_weakOR q F hp)

/-- The converse is linear separation over F₃. Projecting onto the zero
set first keeps the weights on the full cube and forces their support. -/
theorem no_separator_iff (q : Poly (ZMod 2) (Fin N) a) (k : ℕ) :
    (¬ ∃ P : BoolPoly N k, OriginSep P q) ↔ ∃ μ, Certificate q k μ := by
  classical
  constructor
  · intro hn
    let mask (x : Cube N) : ZMod 3 := if eval q (bSupp x) = 0 then 1 else 0
    have h0 : mask 0 = 1 := by simp [mask, bSupp_zero, eval_empty]
    let E : (Finset (Fin N) → ZMod 3) →ₗ[ZMod 3] (Cube N → ZMod 3) :=
      { toFun := fun c x =>
          mask x * ∑ T ∈ (bSupp x).powerset, if T.card ≤ k then c T else 0
        map_add' := by
          intro c d
          funext x
          simp [ite_add_ite, ← sum_add_distrib, ← mul_add]
        map_smul' := by
          intro r c
          funext x
          simp [Finset.mul_sum, mul_ite, mul_left_comm] }
    let e : Cube N → Cube N → ZMod 3 := fun x => Pi.single x 1
    have hnot : e 0 ∉ LinearMap.range E := by
      rintro ⟨c, he⟩
      let P : BoolPoly N k :=
        ⟨fun T => if T.card ≤ k then c T else 0, fun T h => by simp [not_le.mpr h]⟩
      have hval (x : Cube N) : mask x * bpEval P x = e 0 x := congrFun he x
      apply hn
      refine ⟨P, ?_, ?_⟩
      · simpa [h0, e] using hval 0
      · intro x hx hq
        simpa [mask, hq, e, Pi.single_eq_of_ne hx] using hval x
    obtain ⟨L, hL, hker⟩ := Submodule.exists_le_ker_of_notMem hnot
    refine ⟨fun x => mask x * L (e x), ?_, ?_, ?_⟩
    · simpa [h0] using hL
    · intro x hx
      by_contra he
      simp [mask, he] at hx
    · intro T hT
      let c : Finset (Fin N) → ZMod 3 := Pi.single T 1
      have he : E c = ∑ x : Cube N, (if T ⊆ bSupp x then mask x else 0) • e x := by
        funext y
        have hc (U : Finset (Fin N)) : (if U.card ≤ k then c U else 0) =
            if U = T then 1 else 0 := by
          by_cases hu : U = T
          · subst U
            simp [hT, c]
          simp [c, hu]
        simp only [E, LinearMap.coe_mk, AddHom.coe_mk, hc, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, e, Pi.single_apply, mul_ite, mul_one, mul_zero]
        simp
      have hzero : L (E c) = 0 := LinearMap.mem_ker.mp (hker (LinearMap.mem_range_self E c))
      rw [he, map_sum] at hzero
      simpa only [map_smul, smul_eq_mul, ite_mul, zero_mul] using hzero
  · rintro ⟨μ, h⟩ ⟨P, hp⟩
    exact h.excludes le_rfl P hp

/-- Binary dual with the origin included. -/
theorem no_binary_partner {F : Poly (ZMod 3) (Fin N) b} {μ : Cube N → ZMod 2}
    (h0 : μ 0 ≠ 0) (hs : ∀ x, μ x ≠ 0 → eval F (bSupp x) = 0)
    (hm : Annihilates μ a) (q : Poly (ZMod 2) (Fin N) a) : ¬ WeakORPair q F := by
  intro hp
  have hz : ∑ x, μ x * eval q (bSupp x) = 0 :=
    sum_eval μ q.coeff (k := a) (fun T h => q.coeff_eq_zero T (Or.inr h))
      (fun T h _ => hm T h)
  have mass : ∑ x, μ x = 0 := by simpa using hm ∅ (by simp)
  have hsum : ∑ x, (μ x - μ x * eval q (bSupp x)) = 0 := by
    rw [sum_sub_distrib, mass, hz, sub_zero]
  rw [sum_eq_single_of_mem 0 (mem_univ _), bSupp_zero, eval_empty, mul_zero, sub_zero] at hsum
  · exact h0 hsum
  intro x _ hx
  by_cases h : μ x = 0
  · simp [h]
  have hne : (bSupp x).Nonempty := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    exact ⟨i, mem_bSupp.mpr hi⟩
  have hq : eval q (bSupp x) ≠ 0 := fun e => hp _ hne ⟨e, hs x h⟩
  have hone := (by decide : ∀ v : ZMod 2, v ≠ 0 → v = 1) _ hq
  simp [hone]

/-- Equivalent punctured form for checking a list of nonzero ternary roots.
Only the nonconstant monomials are required to have even incidence. -/
theorem no_binary_partner_of_odd {F : Poly (ZMod 3) (Fin N) b}
    (S : Finset (Cube N)) (h0 : 0 ∉ S) (ho : Odd S.card)
    (hs : ∀ x ∈ S, eval F (bSupp x) = 0)
    (he : ∀ T : Finset (Fin N), T.Nonempty → T.card ≤ a →
      Even (S.filter fun x => T ⊆ bSupp x).card)
    (q : Poly (ZMod 2) (Fin N) a) : ¬ WeakORPair q F := by
  apply no_binary_partner (μ := fun x => if x ∈ insert 0 S then 1 else 0)
  · simp
  · intro x hx
    by_cases h : x = 0
    · simp [h, bSupp_zero, eval_empty]
    exact hs x (by simpa [h] using hx)
  · intro T hT
    have hi : Even ((insert 0 S).filter fun x => T ⊆ bSupp x).card := by
      rcases T.eq_empty_or_nonempty with rfl | ht
      · simpa [card_insert_of_notMem h0] using (Nat.even_add_one.mpr (Nat.not_even_iff_odd.mpr ho))
      · simpa [filter_insert, bSupp_zero, ht.ne_empty] using he T ht hT
    have hh := Even.natCast_zmod_two hi
    have heq : ((insert 0 S).filter fun x => T ⊆ bSupp x) =
        univ.filter (fun x => T ⊆ bSupp x ∧ x ∈ insert 0 S) := by
      ext x
      simp only [mem_filter, mem_univ, true_and, and_comm]
    rw [heq] at hh
    simpa only [← ite_and, Finset.sum_boole] using hh

end OriginSeparator
end Mod6Statements
