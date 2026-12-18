import Mod6WeakOR.KernelAcid

open Finset

namespace Mod6Statements.Design

/-! Ternary gate duality on the Boolean cube. All binary sets are allowed.
A gate lives on the zeros, a separator lives on the ones plus the origin. -/

variable {N k r : ℕ} {q : Point N → ZMod 2}
abbrev Idx (N : ℕ) := Finset (Fin N)

def GateAt (q : Point N → ZMod 2) (k : ℕ) : Prop :=
  ∃ f ∈ low N k, f 0 ≠ 0 ∧ ∀ x, q x ≠ 0 → f x = 0

def PointSep (q : Point N → ZMod 2) (k : ℕ) : Prop :=
  ∃ f ∈ low N k, Isolates univ q f

/-- Design expressed on supports. The last sum is the moment of monomial T. -/
def GateDual (q : Point N → ZMod 2) (k : ℕ) : Prop :=
  ∃ w : Idx N → ZMod 3, w ∅ ≠ 0 ∧
    (∀ s, s ≠ ∅ → q (vec s) = 0 → w s = 0) ∧
    ∀ T : Idx N, T.card ≤ k → ∑ s, (if T ⊆ s then w s else 0) = 0

@[simp] lemma supp_vec (s : Idx N) : quadSupport (vec s) = s := by
  ext i
  simp [vec,quadSupport]

@[simp] lemma vec_supp (x : Point N) : vec (quadSupport x) = x := by
  funext i
  simp [vec,quadSupport]
  exact (by decide : ∀ v : ZMod 2, (if v = 0 then 0 else 1) = v) _

@[simp] lemma vec_nil : vec (∅ : Idx N) = 0 := by ext i; simp [vec]

/-- The signed subset transform is its own inverse. -/
def mob (u : Idx N → ZMod 3) (T : Idx N) :=
  ∑ s ∈ T.powerset, (-1 : ZMod 3)^s.card * u s

lemma mob_insert (u : Idx N → ZMod 3) {i : Fin N} {T : Idx N} (hi : i ∉ T) :
    mob u (insert i T) = mob (fun s => u s - u (insert i s)) T := by
  unfold mob
  erw [Finset.sum_powerset_insert hi,← sum_add_distrib]
  apply sum_congr rfl
  intro s hs
  have his : i ∉ s := fun h => hi (mem_powerset.mp hs h)
  rw [card_insert_of_notMem his,pow_succ]
  ring

lemma mob_inv (u : Idx N → ZMod 3) (T : Idx N) : mob (mob u) T = u T := by
  induction T using Finset.induction_on generalizing u with
  | empty => simp [mob]
  | @insert i T hi ih =>
    rw [mob_insert _ hi]
    apply Eq.trans _ (ih (fun s => u (insert i s)))
    apply sum_congr rfl
    intro s hs
    have his : i ∉ s := fun h => hi (mem_powerset.mp hs h)
    dsimp only
    rw [mob_insert u his]
    simp [mob,mul_sub,sum_sub_distrib]

lemma low_of_mob {f : Point N → ZMod 3}
    (h : ∀ T : Idx N, k < T.card → mob (fun s => f (vec s)) T = 0) : f ∈ low N k := by
  let u := fun s => f (vec s)
  have he : f = ∑ T : Idx N, ((-1 : ZMod 3)^T.card * mob u T) • mon T := by
    funext x
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mon,mul_ite,mul_one,mul_zero]
    rw [← sum_filter,show univ.filter (fun T => T ⊆ quadSupport x) =
      (quadSupport x).powerset by ext; simp]
    simpa only [u,vec_supp,mob] using (mob_inv u (quadSupport x)).symm
  rw [he]
  apply Submodule.sum_mem
  intro T _
  by_cases ht : T.card ≤ k
  · exact Submodule.smul_mem _ _ (mon_low ht)
  simp [u,h T (by omega)]

/-- Restriction to the origin and the ones, padded with zeros. -/
def gateMap (q : Point N → ZMod 2) : (Point N → ZMod 3) →ₗ[ZMod 3] (Idx N → ZMod 3) where
  toFun f s := if s = ∅ ∨ q (vec s) ≠ 0 then f (vec s) else 0
  map_add' f g := by ext s; simp; split <;> simp
  map_smul' c f := by ext s; simp

lemma gate_farkas (hq0 : q 0 = 0) (h : ¬ GateAt q k) : GateDual q k := by
  let b := fun s : Idx N => (Pi.single s (1 : ZMod 3) : Idx N → ZMod 3)
  have hn : b ∅ ∉ (low N k).map (gateMap q) := by
    rintro ⟨f,hf,he⟩
    have h0 := congrFun he ∅
    simp [b,gateMap] at h0
    apply h
    refine ⟨f,hf,ne_zero_of_eq_one h0,?_⟩
    intro x hx
    have ht := congrFun he (quadSupport x)
    have hx0 : x ≠ 0 := fun e => hx (e.symm ▸ hq0)
    have hs : quadSupport x ≠ ∅ := fun e => hx0 (by simpa using congrArg vec e)
    simpa [gateMap,b,hx,Pi.single_apply,hs,Ne.symm hs] using ht
  obtain ⟨L,hL,hker⟩ := Submodule.exists_le_ker_of_notMem hn
  let w := fun s => if s = ∅ ∨ q (vec s) ≠ 0 then L (b s) else 0
  refine ⟨w,by simpa [w] using hL,fun s hs hq => by simp [w,hs,hq],?_⟩
  intro T ht
  have hz : L (gateMap q (mon T)) = 0 :=
    LinearMap.mem_ker.mp (hker (Submodule.mem_map_of_mem (mon_low ht)))
  have he : gateMap q (mon T) = ∑ s : Idx N, (gateMap q (mon T) s) • b s := by
    funext t
    simp [b,Pi.single_apply,mul_ite]
  rw [he,map_sum] at hz
  apply Eq.trans _ hz
  apply sum_congr rfl
  intro s _
  simp [w,gateMap,mon]
  split_ifs <;> simp

lemma zero_moment {w : Idx N → ZMod 3}
    (hw : ∀ T : Idx N, T.card ≤ k → ∑ s, (if T ⊆ s then w s else 0) = 0)
    (U : Idx N) (hu : Uᶜ.card ≤ k) : ∑ s ∈ U.powerset, w s = 0 := by
  have he (s : Idx N) : (if s ⊆ U then w s else 0) =
      ∑ T ∈ Uᶜ.powerset, (-1 : ZMod 3)^T.card * (if T ⊆ s then w s else 0) := by
    simp only [mul_ite,mul_zero]
    rw [← sum_filter, show Uᶜ.powerset.filter (fun T => T ⊆ s) =
      (Uᶜ ∩ s).powerset by ext; simp, ← sum_mul]
    by_cases hs : s ⊆ U
    · have h : Uᶜ ∩ s = ∅ := by
        ext i
        simp
        exact fun h hi => h (hs hi)
      simp [hs,h]
    obtain ⟨i,hi,hn⟩ := not_subset.mp hs
    rw [Embedding.alternating ⟨i,mem_inter.mpr ⟨mem_compl.mpr hn,hi⟩⟩,zero_mul]
    simp [hs]
  rw [show U.powerset = univ.filter (fun s => s ⊆ U) by ext; simp, sum_filter]
  simp_rw [he]
  rw [sum_comm]
  apply sum_eq_zero
  intro T ht
  rw [← mul_sum,hw T ((card_le_card (mem_powerset.mp ht)).trans hu),mul_zero]

theorem dual_to_separator (hq : q 0 = 0) (h : GateDual q k) (hr : N ≤ k+r+1) :
    PointSep q r := by
  obtain ⟨w,h0,hs,hw⟩ := h
  let f := fun x : Point N => (-1 : ZMod 3)^(quadSupport x).card * w (quadSupport x)
  refine ⟨f,low_of_mob ?_,hq,?_,?_⟩
  · intro T ht
    have hsign (s : Idx N) :
        (-1 : ZMod 3)^s.card * f (vec s) = w s := by
      simp only [f,supp_vec,← mul_assoc,← mul_pow,neg_mul_neg,one_mul,one_pow]
    unfold mob
    simp_rw [hsign]
    exact zero_moment hw T (by rw [card_compl,Fintype.card_fin]; omega)
  · simpa [f,quadSupport] using h0
  · intro x _ hn hx
    have ht : quadSupport x ≠ ∅ := fun e => hn (by simpa using congrArg vec e)
    exact mul_eq_zero_of_right _ (hs _ ht (by simpa))

theorem gate_obstruction (hg : GateAt q k) (hs : PointSep q r) : N ≤ k+r := by
  obtain ⟨g,hg,hg0,hgz⟩ := hg
  obtain ⟨f,hf,hi⟩ := hs
  have h := delta_bound (U := univ) (mixed_product hg hf) (mul_ne_zero hg0 hi.value)
    (fun x hx hn => by
      rw [Pi.mul_apply]
      by_cases he : q x = 0
      · rw [hi.vanishes x hx hn he,mul_zero]
      rw [hgz x he,zero_mul])
  simpa using h

/-- Complementary degrees for arbitrary binary sets through zero. -/
theorem gate_duality (hq : q 0 = 0) (hr : k+r+1 = N) :
    (¬ GateAt q k) ↔ PointSep q r :=
  ⟨fun h => dual_to_separator hq (gate_farkas hq h) hr.ge,
   fun hs hg => by have := gate_obstruction hg hs; omega⟩

theorem gate_design_iff (hq : q 0 = 0) (hk : k < N) :
    (¬ GateAt q k) ↔ GateDual q k := by
  refine ⟨gate_farkas hq,fun hd hg => ?_⟩
  have := gate_obstruction hg (dual_to_separator (r := N-k-1) hq hd (by omega))
  omega

end Mod6Statements.Design
