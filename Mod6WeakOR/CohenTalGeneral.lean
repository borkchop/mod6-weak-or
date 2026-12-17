import Mod6WeakOR.ChevalleySum
import Mod6WeakOR.CubicSkeleton

/-!
# Linear zero subspaces in arbitrary degree

For a basis indexed by `Fin m`, impose one difference equation per subset
of basis vectors on a linear complement. The equations of order at least
`r` have degree zero and vanish at zero. Keeping them in the family lets
us reconstruct every translate without a separate top-degree argument.
-/

open Finset

namespace Mod6Statements

namespace CW

variable {m n N r : ℕ}
local notation "𝔽" => ZMod 2
local notation "E" n:max => (Fin n → 𝔽)

/-- In characteristic two a mixed discrete derivative is an unsigned cube sum. -/
def diff (w : Fin m → E N) (s : Finset (Fin m)) (f : E N → 𝔽) (x : E N) : 𝔽 :=
  ∑ t ∈ s.powerset, f (x + ∑ i ∈ t, w i)

theorem diff_insert (w : Fin m → E N) {s : Finset (Fin m)} {i : Fin m} (hi : i ∉ s)
    (f : E N → 𝔽) : diff w (insert i s) f = diff w s (dd (w i) f) := by
  funext x
  rw [diff, Finset.sum_powerset_insert hi, ← sum_add_distrib, diff]
  refine sum_congr rfl fun t ht => ?_
  rw [sum_insert (fun h => hi (mem_powerset.mp ht h)), dd, add_comm (w i), ← add_assoc]
  exact (by decide : ∀ a b : ZMod 2, a + b = b - a) _ _

theorem diff_sum {α : Type} (w : Fin m → E N) (s : Finset (Fin m))
    (u : Finset α) (c : α → 𝔽) (f : α → E N → 𝔽) (x : E N) :
    diff w s (fun y => ∑ i ∈ u, c i * f i y) x = ∑ i ∈ u, c i * diff w s (f i) x := by
  simp only [diff, mul_sum]
  rw [sum_comm]

/-- A monomial restricted along a linear map is a product of linear forms. -/
theorem rep_mono_map (L : E n →ₗ[𝔽] E N) (t : Finset (Fin N)) (ht : t.card ≤ r) :
    Rep r (fun x => mono t (L x)) := by
  let ℓ (i : Fin N) : E n →ₗ[𝔽] 𝔽 := (LinearMap.proj i).comp L
  choose P hP he using fun i => rep_linear (ℓ i)
  refine ⟨∏ i ∈ t, P i, ?_, fun x => ?_⟩
  · refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    exact (sum_le_sum (s := t) fun i _ => hP i).trans (by simpa using ht)
  · rw [map_prod]
    exact prod_congr rfl fun i _ => he i x

/-- Each differencing step replaces every monomial by proper subsets of its support. -/
theorem rep_diff_mono (w : Fin m → E N) (L : E n →ₗ[𝔽] E N)
    (s : Finset (Fin m)) (t : Finset (Fin N)) (ht : t.card ≤ r + s.card) :
    Rep r (fun x => diff w s (mono t) (L x)) := by
  induction s using Finset.induction_on generalizing t with
  | empty =>
    simpa [diff] using rep_mono_map L t (r := r) (by simpa using ht)
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi] at ht
    simp_rw [diff_insert w hi, dd_mono, diff_sum]
    refine rep_sum r _ _ fun u hu => rep_const_mul _ (ih u ?_)
    obtain ⟨hne,hs⟩ := mem_erase.mp hu
    have := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp hs,hne⟩)
    omega

theorem rep_diff (q : Poly 𝔽 (Fin N) r) (w : Fin m → E N) (L : E n →ₗ[𝔽] E N)
    (s : Finset (Fin m)) : Rep (r - s.card) (fun x => diff w s (polyEval q) (L x)) := by
  rw [show polyEval q = fun v => ∑ t : Finset (Fin N), q.coeff t * mono t v from
    funext (polyEval_eq_sum q)]
  simp_rw [diff_sum]
  refine rep_sum _ _ _ fun t _ => ?_
  by_cases ht : t.card ≤ r
  · exact rep_const_mul _ (rep_diff_mono w L s t (by omega))
  · simp only [q.coeff_eq_zero t (Or.inr (by omega)), zero_mul]
    exact rep_zero _

theorem diff_zero (V : Submodule 𝔽 (E N)) (f : E N → 𝔽) (hf : ∀ v ∈ V, f v = 0)
    (w : Fin m → E N) (hw : ∀ i, w i ∈ V) (s : Finset (Fin m)) : diff w s f 0 = 0 :=
  sum_eq_zero fun _ _ => hf _ (V.add_mem V.zero_mem (V.sum_mem fun i _ => hw i))

/-- Invert the differences by removing the term indexed by the full subset. -/
theorem shift_zero (w : Fin m → E N) (f : E N → 𝔽) (x : E N)
    (h : ∀ s, diff w s f x = 0) (s : Finset (Fin m)) : f (x + ∑ i ∈ s, w i) = 0 := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    have he := h s
    rw [diff, ← add_sum_erase _ _ (mem_powerset_self s)] at he
    have hz : ∑ t ∈ s.powerset.erase s, f (x + ∑ i ∈ t, w i) = 0 := by
      refine sum_eq_zero fun t ht => ih t ?_
      exact Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp (mem_of_mem_erase ht),ne_of_mem_erase ht⟩
    rwa [hz, add_zero] at he

theorem basis_subsets (V : Submodule 𝔽 (E N)) :
    ∃ w : Fin (Module.finrank 𝔽 V) → E N, (∀ i, w i ∈ V) ∧
      ∀ v ∈ V, ∃ s : Finset (Fin (Module.finrank 𝔽 V)), v = ∑ i ∈ s, w i := by
  let b := Module.finBasis 𝔽 V
  let w := fun i => (b i : E N)
  refine ⟨w,fun i => (b i).2,fun v hv => ?_⟩
  let c := b.repr ⟨v,hv⟩
  refine ⟨univ.filter (fun i => c i = 1),?_⟩
  have he : v = ∑ i, c i • w i := by
    have h := congrArg Subtype.val (b.sum_repr ⟨v,hv⟩)
    rw [Submodule.coe_sum] at h
    exact h.symm
  rw [he, sum_filter]
  refine sum_congr rfl fun i _ => ?_
  rcases zmod2_cases (c i) with hz | hz <;> simp [hz]


/-- Chevalley–Warning on the complement coordinates. Zero is already a solution,
so the even solution count gives a second point. -/
theorem common_zero (f : Finset (Fin m) → E n → 𝔽)
    (hf : ∀ s, Rep (r - s.card) (f s)) (h0 : ∀ s, f s 0 = 0)
    (hlt : cwSum r m < n) : ∃ y : E n, y ≠ 0 ∧ ∀ s, f s y = 0 := by
  classical
  choose P hP he using hf
  have hdeg : ∑ s, (P s).totalDegree < Fintype.card (Fin n) := by
    rw [Fintype.card_fin]
    rw [← cwSum_eq] at hlt
    exact (sum_le_sum (fun s _ => hP s)).trans_lt hlt
  let Z := {y : E n // ∀ s, MvPolynomial.eval y (P s) = 0}
  let z : Z := ⟨0,fun s => (he s 0).trans (h0 s)⟩
  have hd : 2 ∣ Fintype.card Z := char_dvd_card_solutions_of_fintype_sum_lt 2 hdeg
  have hp : 0 < Fintype.card Z := Fintype.card_pos_iff.mpr ⟨z⟩
  obtain ⟨y,hy⟩ := Fintype.exists_ne_of_one_lt_card (show 1 < Fintype.card Z by omega) z
  exact ⟨y.val, fun h => hy (Subtype.ext h),fun s => (he s y.val).symm.trans (y.property s)⟩

/-- Restrict the differences to an actual complement W of V. -/
theorem extend_in_complement (q : Poly 𝔽 (Fin N) r) (V W : Submodule 𝔽 (E N))
    (hVW : IsCompl V W) (hV : ∀ v ∈ V, polyEval q v = 0)
    (hlt : cwSum r (Module.finrank 𝔽 V) < Module.finrank 𝔽 W) :
    ∃ x ∈ W, x ∉ V ∧ ∀ v ∈ V, polyEval q (x + v) = 0 := by
  classical
  obtain ⟨w, hw, hspan⟩ := basis_subsets V
  let e := (Module.finBasis 𝔽 W).equivFun.symm
  let L := W.subtype.comp e.toLinearMap
  obtain ⟨y,hy,hz⟩ := common_zero (fun s y => diff w s (polyEval q) (L y))
    (rep_diff q w L) (fun s => by rw [map_zero]; exact diff_zero V _ hV w hw s) hlt
  have hW : L y ∈ W := (e y).property
  refine ⟨L y,hW,fun h => hy ?_,fun v hv => ?_⟩
  · have hzero : L y = 0 := Submodule.disjoint_def.mp hVW.disjoint _ h hW
    exact e.injective (by rw [map_zero]; exact Subtype.ext hzero)
  · obtain ⟨s,rfl⟩ := hspan v hv
    exact shift_zero w _ _ hz s

theorem step (q : Poly 𝔽 (Fin N) r) (V : Submodule 𝔽 (E N))
    (hV : ∀ v ∈ V, polyEval q v = 0)
    (hlt : Module.finrank 𝔽 V + cwSum r (Module.finrank 𝔽 V) < Module.finrank 𝔽 (E N)) :
    ∃ x, x ∉ V ∧ ∀ v ∈ V ⊔ Submodule.span 𝔽 {x}, polyEval q v = 0 := by
  obtain ⟨W, hVW⟩ := V.exists_isCompl
  have he := Submodule.finrank_add_eq_of_isCompl hVW
  obtain ⟨x,_,hx,hshift⟩ := extend_in_complement q V W hVW hV (by omega)
  refine ⟨x,hx,fun v hv => ?_⟩
  obtain ⟨u,hu,z,hz,rfl⟩ := mem_sup_span_singleton_cases hv
  rcases hz with rfl | rfl
  · rw [add_zero]; exact hV _ hu
  · rw [add_comm]; exact hshift _ hu

end CW

/-- The exact stopping dimension, with all earlier extension steps certified. -/
theorem cohen_tal_general {N r : ℕ} (q : Poly (ZMod 2) (Fin N) r) :
    ∃ V : Submodule (ZMod 2) (Fin N → ZMod 2),
      (∀ v ∈ V, polyEval q v = 0) ∧
      N ≤ Module.finrank (ZMod 2) V + cwSum r (Module.finrank (ZMod 2) V) ∧
      ∀ j < Module.finrank (ZMod 2) V, j + cwSum r j < N := by
  classical
  have hE : Module.finrank (ZMod 2) (Fin N → ZMod 2) = N := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hex : ∃ m, N ≤ m + cwSum r m := ⟨N,Nat.le_add_right _ _⟩
  have hmin (j) (hj : j < Nat.find hex) : j + cwSum r j < N :=
    lt_of_not_ge (Nat.find_min hex hj)
  obtain ⟨V,hV,hdim⟩ := greedy_chain (fun V => ∀ v ∈ V, polyEval q v = 0) (cwSum r)
    (fun v hv => by rw [Submodule.mem_bot] at hv; subst v; exact polyEval_zero q)
    (CW.step q) (Nat.find hex) (fun j hj => by rw [hE]; exact hmin j hj)
  refine ⟨V,hV,?_⟩
  rw [hdim]
  exact ⟨Nat.find_spec hex,hmin⟩

/-- The exact binomial-sum obstruction from the existing counting engine. -/
theorem weakORPair_cwSum {N r d : ℕ} (q : Poly (ZMod 2) (Fin N) r)
    (F : Poly (ZMod 3) (Fin N) d) (hp : WeakORPair q F) :
    ∃ m, N ≤ m + cwSum r m ∧ m ≤ 2 * d * (Nat.log 2 N + 2) := by
  obtain ⟨V,hV,hdim,_⟩ := cohen_tal_general q
  exact ⟨_,hdim,poly_q_subspace_dim_le_of_weakORPair q F hp V rfl hV⟩

end Mod6Statements
