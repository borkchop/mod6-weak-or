import Mod6WeakOR.Basic

open Finset

namespace Mod6Statements

/-! ## 10. The counting engine: translation deltas and monomial dimension

For `S ⊆ (Fin N → Bool)` and `F` of degree `≤ d` over `ZMod 3` with
`F(s ⊕ t) = 0 ↔ s = t` on `S`, the functions
`δ_c(s) = 1 - F(s ⊕ c)²` are the delta functions at `c ∈ S`.  Translation
preserves degree, so each `δ_c` lies in the span of the monomial functions
of degree `≤ 2d` restricted to `S`.  Linear independence of the deltas
then bounds `|S|` by the number of such monomials,
`∑_{j ≤ 2d} C(N, j)`. -/

/-- Support of a Boolean vector, as a finset of coordinates. -/
def boolSupport {N : ℕ} (x : Fin N → Bool) : Finset (Fin N) :=
  Finset.univ.filter (fun i => x i = true)

/-- Pointwise xor of Boolean vectors. -/
def boolXor {N : ℕ} (x y : Fin N → Bool) : Fin N → Bool :=
  fun i => xor (x i) (y i)

lemma mem_boolSupport {N : ℕ} {x : Fin N → Bool} {i : Fin N} :
    i ∈ boolSupport x ↔ x i = true := by
  simp [boolSupport]

/-- The monomial function `∏_{i ∈ T} x_i` restricted to `S`, over `ZMod 3`. -/
def monomialFn {N : ℕ} (S : Finset (Fin N → Bool)) (T : Finset (Fin N)) :
    S → ZMod 3 :=
  fun s => if T ⊆ boolSupport s.1 then 1 else 0

/-- Span of the monomial functions of degree `≤ D` restricted to `S`. -/
def monomialSpan {N : ℕ} (S : Finset (Fin N → Bool)) (D : ℕ) :
    Submodule (ZMod 3) (S → ZMod 3) :=
  Submodule.span (ZMod 3)
    (Set.range (fun T : {T : Finset (Fin N) // T.card ≤ D} =>
      monomialFn S T.1))

lemma monomialFn_mem_monomialSpan {N : ℕ} (S : Finset (Fin N → Bool))
    {D : ℕ} {T : Finset (Fin N)} (hT : T.card ≤ D) :
    monomialFn S T ∈ monomialSpan S D :=
  Submodule.subset_span ⟨⟨T, hT⟩, rfl⟩

lemma monomialSpan_mono {N : ℕ} (S : Finset (Fin N → Bool))
    {D E : ℕ} (h : D ≤ E) :
    monomialSpan S D ≤ monomialSpan S E := by
  apply Submodule.span_mono
  rintro _ ⟨T, rfl⟩
  exact ⟨⟨T.1, le_trans T.2 h⟩, rfl⟩

lemma monomialFn_mul {N : ℕ} (S : Finset (Fin N → Bool))
    (T U : Finset (Fin N)) :
    monomialFn S T * monomialFn S U = monomialFn S (T ∪ U) := by
  funext s
  by_cases hT : T ⊆ boolSupport s.1 <;> by_cases hU : U ⊆ boolSupport s.1 <;>
    simp [monomialFn, Pi.mul_apply, hT, hU, Finset.union_subset_iff]

lemma mul_mem_monomialSpan {N : ℕ} (S : Finset (Fin N → Bool))
    {a b : ℕ} {f g : S → ZMod 3}
    (hf : f ∈ monomialSpan S a) (hg : g ∈ monomialSpan S b) :
    f * g ∈ monomialSpan S (a + b) := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
      obtain ⟨T, rfl⟩ := hf
      induction hg using Submodule.span_induction with
      | mem g hg =>
          obtain ⟨U, rfl⟩ := hg
          rw [monomialFn_mul]
          exact monomialFn_mem_monomialSpan S
            (le_trans (Finset.card_union_le T.1 U.1) (add_le_add T.2 U.2))
      | zero => simp
      | add g₁ g₂ _ _ ih₁ ih₂ =>
          rw [mul_add]
          exact Submodule.add_mem _ ih₁ ih₂
      | smul r g _ ih =>
          have : monomialFn S T.1 * (r • g) = r • (monomialFn S T.1 * g) := by
            funext s
            simp [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, mul_assoc,
              mul_comm r]
          rw [this]
          exact Submodule.smul_mem _ r ih
  | zero => simp
  | add f₁ f₂ _ _ ih₁ ih₂ =>
      rw [add_mul]
      exact Submodule.add_mem _ ih₁ ih₂
  | smul r f _ ih =>
      have : (r • f) * g = r • (f * g) := by
        funext s
        simp [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, mul_assoc]
      rw [this]
      exact Submodule.smul_mem _ r ih

lemma one_mem_monomialSpan {N : ℕ} (S : Finset (Fin N → Bool)) (D : ℕ) :
    (1 : S → ZMod 3) ∈ monomialSpan S D := by
  have h : (1 : S → ZMod 3) = monomialFn S ∅ := by
    funext s
    simp [monomialFn]
  rw [h]
  exact monomialFn_mem_monomialSpan S (Nat.zero_le D)

/-- One translated coordinate factor: `x_i` if `c i = false`,
`1 - x_i` if `c i = true`, as a function on `S`. -/
def translatedFactor {N : ℕ} (S : Finset (Fin N → Bool))
    (c : Fin N → Bool) (i : Fin N) : S → ZMod 3 :=
  if c i then 1 - monomialFn S {i} else monomialFn S {i}

lemma translatedFactor_mem {N : ℕ} (S : Finset (Fin N → Bool))
    (c : Fin N → Bool) (i : Fin N) :
    translatedFactor S c i ∈ monomialSpan S 1 := by
  by_cases hci : c i = true
  · simp only [translatedFactor, hci, if_true]
    exact Submodule.sub_mem _ (one_mem_monomialSpan S 1)
      (monomialFn_mem_monomialSpan S (by simp))
  · have hci' : c i = false := Bool.eq_false_iff.mpr (by simpa using hci)
    simp only [translatedFactor, hci', Bool.false_eq_true, if_false]
    exact monomialFn_mem_monomialSpan S (by simp)

lemma translatedFactor_apply {N : ℕ} (S : Finset (Fin N → Bool))
    (c : Fin N → Bool) (i : Fin N) (s : S) :
    translatedFactor S c i s =
      if boolXor s.1 c i = true then 1 else 0 := by
  by_cases hci : c i = true <;> by_cases hsi : s.1 i = true <;>
    simp [translatedFactor, monomialFn, boolXor, boolSupport, hci, hsi]

lemma prod_translatedFactor_mem {N : ℕ} (S : Finset (Fin N → Bool))
    (c : Fin N → Bool) (A : Finset (Fin N)) :
    (∏ i ∈ A, translatedFactor S c i) ∈ monomialSpan S A.card := by
  induction A using Finset.induction with
  | empty =>
      simp only [Finset.prod_empty, Finset.card_empty]
      exact one_mem_monomialSpan S 0
  | insert i A hi ih =>
      rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
      have h := mul_mem_monomialSpan S (translatedFactor_mem S c i) ih
      rwa [Nat.add_comm] at h

lemma prod_translatedFactor_apply {N : ℕ} (S : Finset (Fin N → Bool))
    (c : Fin N → Bool) (A : Finset (Fin N)) (s : S) :
    (∏ i ∈ A, translatedFactor S c i) s =
      if A ⊆ boolSupport (boolXor s.1 c) then 1 else 0 := by
  rw [Finset.prod_apply]
  by_cases hA : A ⊆ boolSupport (boolXor s.1 c)
  · rw [if_pos hA]
    apply Finset.prod_eq_one
    intro i hi
    rw [translatedFactor_apply]
    exact if_pos (mem_boolSupport.mp (hA hi))
  · rw [if_neg hA]
    obtain ⟨i, hiA, hi⟩ : ∃ i ∈ A, i ∉ boolSupport (boolXor s.1 c) := by
      by_contra h
      push_neg at h
      exact hA h
    apply Finset.prod_eq_zero hiA
    rw [translatedFactor_apply]
    exact if_neg (fun h => hi (mem_boolSupport.mpr h))

/-- The translated evaluation `s ↦ F(s ⊕ c)` lies in the degree-`≤ d`
monomial span: translation preserves degree. -/
lemma translatedEval_mem {N d : ℕ} (S : Finset (Fin N → Bool))
    (F : Poly (ZMod 3) (Fin N) d) (c : Fin N → Bool) :
    (fun s : S => eval F (boolSupport (boolXor s.1 c))) ∈
      monomialSpan S d := by
  have hexp : (fun s : S => eval F (boolSupport (boolXor s.1 c))) =
      ∑ A ∈ Finset.univ.powerset,
        F.coeff A • ∏ i ∈ A, translatedFactor S c i := by
    funext s
    rw [Finset.sum_apply]
    unfold eval
    rw [← Finset.sum_subset (Finset.powerset_mono.mpr (Finset.subset_univ _))]
    · apply Finset.sum_congr rfl
      intro A hA
      rw [Finset.mem_powerset] at hA
      rw [Pi.smul_apply, prod_translatedFactor_apply, if_pos hA]
      simp [smul_eq_mul]
    · intro A _ hA
      rw [Finset.mem_powerset] at hA
      rw [Pi.smul_apply, prod_translatedFactor_apply, if_neg hA]
      simp
  rw [hexp]
  apply Submodule.sum_mem
  intro A _
  by_cases hcoeff : F.coeff A = 0
  · rw [hcoeff]
    simp
  · have hcard : A.card ≤ d := by
      by_contra h
      push_neg at h
      exact hcoeff (F.coeff_eq_zero A (Or.inr h))
    exact Submodule.smul_mem _ _
      (monomialSpan_mono S hcard (prod_translatedFactor_mem S c A))

/-- The delta function at `c`, written as `1 - F(· ⊕ c)²`, lies in the
degree-`≤ 2d` monomial span. -/
lemma delta_mem_monomialSpan {N d : ℕ} (S : Finset (Fin N → Bool))
    (F : Poly (ZMod 3) (Fin N) d) (c : Fin N → Bool) :
    (fun s : S => 1 - (eval F (boolSupport (boolXor s.1 c))) ^ 2) ∈
      monomialSpan S (2 * d) := by
  have hg := translatedEval_mem S F c
  have hsq : (fun s : S => (eval F (boolSupport (boolXor s.1 c))) ^ 2) ∈
      monomialSpan S (2 * d) := by
    have h := mul_mem_monomialSpan S hg hg
    rw [← two_mul] at h
    convert h using 1
    funext s
    simp [Pi.mul_apply, pow_two]
  exact Submodule.sub_mem _ (one_mem_monomialSpan S (2 * d)) hsq

lemma card_monomial_index {N D : ℕ} :
    Fintype.card {T : Finset (Fin N) // T.card ≤ D} =
      ∑ j ∈ Finset.range (D + 1), Nat.choose N j := by
  rw [Fintype.card_subtype]
  have hfilter : Finset.univ.filter (fun T : Finset (Fin N) => T.card ≤ D) =
      (Finset.range (D + 1)).biUnion
        (fun j => Finset.powersetCard j Finset.univ) := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_range, Finset.mem_powersetCard]
    constructor
    · intro h
      exact ⟨T.card, Nat.lt_succ_of_le h, Finset.subset_univ T, rfl⟩
    · rintro ⟨j, hj, -, hcard⟩
      omega
  rw [hfilter, Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro j _
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  · intro i _ j _ hij
    show Disjoint _ _
    rw [Finset.disjoint_left]
    intro T hTi hTj
    rw [Finset.mem_powersetCard] at hTi hTj
    exact hij (hTi.2.symm.trans hTj.2)

/-- **Counting engine.** If `F` of degree `≤ d` over `ZMod 3` satisfies
`F(s ⊕ t) = 0 ↔ s = t` for `s, t ∈ S`, then
`|S| ≤ ∑_{j ≤ 2d} C(N, j)`. -/
theorem counting_engine {N d : ℕ} (S : Finset (Fin N → Bool))
    (_h0 : (fun _ => false) ∈ S) (F : Poly (ZMod 3) (Fin N) d)
    (hF : ∀ s ∈ S, ∀ t ∈ S,
      eval F (boolSupport (boolXor s t)) = 0 ↔ s = t) :
    S.card ≤ ∑ j ∈ Finset.range (2 * d + 1), Nat.choose N j := by
  classical
  -- The delta functions on `S`.
  set delta : S → (S → ZMod 3) := fun c s => if s = c then 1 else 0 with hdelta
  have hdelta_eq : ∀ c : S, delta c =
      fun s : S => 1 - (eval F (boolSupport (boolXor s.1 c.1))) ^ 2 := by
    intro c
    funext s
    by_cases hsc : s = c
    · subst hsc
      have hzero : eval F (boolSupport (boolXor s.1 s.1)) = 0 :=
        (hF s.1 s.2 s.1 s.2).mpr rfl
      simp [hdelta, hzero]
    · have hne : eval F (boolSupport (boolXor s.1 c.1)) ≠ 0 := by
        intro hzero
        exact hsc (Subtype.ext ((hF s.1 s.2 c.1 c.2).mp hzero))
      have hsq : (eval F (boolSupport (boolXor s.1 c.1))) ^ 2 = 1 := by
        have h : ∀ x : ZMod 3, x ≠ 0 → x ^ 2 = 1 := by decide
        exact h _ hne
      simp [hdelta, hsc, hsq]
  have hmem : ∀ c : S, delta c ∈ monomialSpan S (2 * d) := by
    intro c
    rw [hdelta_eq c]
    exact delta_mem_monomialSpan S F c.1
  have hindep : LinearIndependent (ZMod 3) delta := by
    have h : delta = fun c : S => Pi.basisFun (ZMod 3) S c := by
      funext c s
      simp [hdelta, Pi.basisFun_apply, Pi.single_apply, eq_comm]
    rw [h]
    exact (Pi.basisFun (ZMod 3) S).linearIndependent
  have hindep' : LinearIndependent (ZMod 3)
      (fun c : S => (⟨delta c, hmem c⟩ : monomialSpan S (2 * d))) :=
    LinearIndependent.of_comp (monomialSpan S (2 * d)).subtype (by
      convert hindep using 1
      funext c s
      rfl)
  calc S.card = Fintype.card S := (Fintype.card_coe S).symm
    _ ≤ Module.finrank (ZMod 3) (monomialSpan S (2 * d)) :=
        hindep'.fintype_card_le_finrank
    _ ≤ Fintype.card {T : Finset (Fin N) // T.card ≤ 2 * d} := by
        unfold monomialSpan
        exact finrank_range_le_card _
    _ = ∑ j ∈ Finset.range (2 * d + 1), Nat.choose N j :=
        card_monomial_index

/-- Boolean vector of a `ZMod 2` vector: `true` exactly at nonzero
coordinates. -/
def zmod2ToBool {N : ℕ} (v : Fin N → ZMod 2) : Fin N → Bool :=
  fun i => decide (v i ≠ 0)

/-- **Corollary.** If `q` is quadratic over `ZMod 2`, `(q, F)` is a weak-OR
pair with `deg F ≤ d`, and `q` vanishes on a linear subspace `V` of
dimension `k` (evaluation on supports), then
`2^k ≤ ∑_{j ≤ 2d} C(N, j)`. -/
theorem quadratic_q_subspace_card_le {N d k : ℕ}
    (q : Poly (ZMod 2) (Fin N) 2) (F : Poly (ZMod 3) (Fin N) d)
    (hpair : WeakORPair q F)
    (V : Submodule (ZMod 2) (Fin N → ZMod 2))
    (hk : Module.finrank (ZMod 2) V = k)
    (hqV : ∀ v ∈ V,
      eval q (Finset.univ.filter (fun i => v i ≠ 0)) = 0) :
    2 ^ k ≤ ∑ j ∈ Finset.range (2 * d + 1), Nat.choose N j := by
  classical
  set S : Finset (Fin N → Bool) :=
    Finset.univ.image (fun v : V => zmod2ToBool v.1) with hS
  have hinj : Function.Injective (fun v : V => zmod2ToBool v.1) := by
    intro v w hvw
    apply Subtype.ext
    funext i
    have hi := congrFun hvw i
    simp only [zmod2ToBool, decide_eq_decide] at hi
    have h : ∀ a b : ZMod 2, (a ≠ 0 ↔ b ≠ 0) → a = b := by decide
    exact h _ _ hi
  have hcardS : S.card = 2 ^ k := by
    rw [hS, Finset.card_image_of_injective _ hinj, Finset.card_univ]
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have b := Module.finBasisOfFinrankEq (ZMod 2) V hk
    rw [Fintype.card_congr b.equivFun.toEquiv]
    simp [Fintype.card_fun]
  have h0 : (fun _ => false) ∈ S := by
    rw [hS]
    refine Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, ?_⟩
    funext i
    simp [zmod2ToBool]
  have hF : ∀ s ∈ S, ∀ t ∈ S,
      eval F (boolSupport (boolXor s t)) = 0 ↔ s = t := by
    intro s hs t ht
    rw [hS] at hs ht
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp ht
    -- The support of the xor is the support of `v - w ∈ V`.
    have hsupp : boolSupport (boolXor (zmod2ToBool v.1) (zmod2ToBool w.1)) =
        Finset.univ.filter (fun i => (v.1 - w.1) i ≠ 0) := by
      ext i
      simp only [mem_boolSupport, boolXor, zmod2ToBool, Finset.mem_filter,
        Finset.mem_univ, true_and, Pi.sub_apply]
      have h : ∀ a b : ZMod 2,
          (xor (decide (a ≠ 0)) (decide (b ≠ 0)) = true) ↔ a - b ≠ 0 := by
        decide
      exact h _ _
    constructor
    · intro hzero
      by_contra hne
      have hnonempty :
          (boolSupport (boolXor (zmod2ToBool v.1) (zmod2ToBool w.1))).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        apply hne
        funext i
        by_contra hi
        have : i ∈ boolSupport (boolXor (zmod2ToBool v.1) (zmod2ToBool w.1)) := by
          rw [mem_boolSupport]
          simp only [boolXor]
          cases h1 : zmod2ToBool v.1 i <;> cases h2 : zmod2ToBool w.1 i <;>
            simp [h1, h2] at hi ⊢
        rw [hempty] at this
        exact Finset.notMem_empty i this
      have hqzero : eval q
          (boolSupport (boolXor (zmod2ToBool v.1) (zmod2ToBool w.1))) = 0 := by
        rw [hsupp]
        exact hqV (v.1 - w.1) (V.sub_mem v.2 w.2)
      exact hpair _ hnonempty ⟨hqzero, hzero⟩
    · intro hst
      have hempty :
          boolSupport (boolXor (zmod2ToBool v.1) (zmod2ToBool w.1)) = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro i hi
        rw [mem_boolSupport] at hi
        have hi' := congrFun hst i
        simp only [boolXor] at hi
        cases h1 : zmod2ToBool v.1 i <;> cases h2 : zmod2ToBool w.1 i <;>
          simp [h1, h2] at hi hi'
      rw [hempty]
      simp [eval, F.coeff_eq_zero ∅ (Or.inl rfl)]
  rw [← hcardS]
  exact counting_engine S h0 F hF


end Mod6Statements
