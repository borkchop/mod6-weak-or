import Mod6WeakOR.PinnedWitt
import Mod6WeakOR.FlatWeight
import Mod6WeakOR.CoupledEquiv
import Mod6WeakOR.CubicExtremals

/-!
# Two pinned units and seven cubic derivatives

A costly derivative of polar rank at most four cannot have two mutually
orthogonal zero units. Its zero units thus form a clique of size at most
five under the polar pairing. On an active three-flat, a unit that is
zero for just one direction is orthogonal to the whole flat for that
direction. This leaves room for at most three such units per direction.
-/

open Finset Module

namespace Mod6Statements.Design.PolarPlane

noncomputable section
open scoped Classical
variable {N : ℕ} {q : Point N → ZMod 2}

private abbrev unitVec (i : Fin N) : Point N := Pi.single i 1

/-- Pin a second vector orthogonal to a previously pinned vector. -/
lemma keep_first (hq : DegLE 3 q) {a u v : Point N} (huv : shiftBilin hq a v u = 0)
    (W : Submodule (ZMod 2) (Point N)) (hu : u ∈ W)
    (hw : ∀ x ∈ W, ∀ y ∈ W, shiftBilin hq a x y = 0) :
    ∃ U : Submodule (ZMod 2) (Point N), u ∈ U ∧ v ∈ U ∧ finrank (ZMod 2) W ≤ finrank (ZMod 2) U ∧
      ∀ x ∈ U, ∀ y ∈ U, shiftBilin hq a x y = 0 := by
  by_cases hv : v ∈ W
  · exact ⟨W,hu,hv,le_rfl,hw⟩
  let B := shiftBilin hq a
  let T := W ⊓ LinearMap.ker (B v)
  let U := T ⊔ Submodule.span (ZMod 2) {v}
  have hvU : v ∈ U := Submodule.mem_sup_right (Submodule.subset_span (by simp))
  have ht : finrank (ZMod 2) T < finrank (ZMod 2) U := by
    apply Submodule.finrank_lt_finrank_of_lt
    exact lt_of_le_not_ge le_sup_left (fun h => hv (h hvU).1)
  have hdim : finrank (ZMod 2) W ≤ finrank (ZMod 2) U := by
    have hk := finrank_ker_ge (B v)
    rw [Module.finrank_self] at hk
    have hs := Submodule.finrank_sup_add_finrank_inf_eq W (LinearMap.ker (B v))
    have hl := Submodule.finrank_le (W ⊔ LinearMap.ker (B v))
    unfold T at ht
    omega
  refine ⟨U,Submodule.mem_sup_left (show u ∈ T from ⟨hu,huv⟩),hvU,hdim,?_⟩
  intro x hx y hy
  obtain ⟨p,hp,s,hs,rfl⟩ := mem_sup_span_singleton_cases hx
  obtain ⟨r,hr,t,ht',rfl⟩ := mem_sup_span_singleton_cases hy
  have hpr := hw p hp.1 r hr.1
  have hvr : shiftBilin hq a v r = 0 := hr.2
  have hpv : shiftBilin hq a p v = 0 := (shiftBilin_symm hq a p v).trans hp.2
  rcases hs with rfl | rfl <;> rcases ht' with rfl | rfl <;>
    simp [map_add,LinearMap.add_apply,hpr,hvr,hpv,shiftBilin_self]

lemma clique (hq : DegLE 3 q) (h0 : q 0 = 0) {a : Point N}
    (hr : polarRank hq a ≤ 4) (hc : Costly q a)
    {i j : Fin N} (hne : i ≠ j)
    (hi : polarD q a (unitVec i) = 0) (hj : polarD q a (unitVec j) = 0) :
    shiftBilin hq a (unitVec i) (unitVec j) = 1 := by
  apply (zmod2_cases _).resolve_left
  intro h
  obtain ⟨s,hs⟩ := deriv_polar_rank_even hq a
  have he : polarRank hq a = 2*s := by rw [polarRank,hs,two_mul]
  obtain ⟨W,_,hd,hw⟩ := witt_deriv_isotropic hq a s he
  obtain ⟨U,hjU,hu,hiso⟩ := pin_isotropic hq a (unitVec j) W hw
  obtain ⟨V,hjV,hiV,hv,hiso'⟩ := keep_first hq h U hjU hiso
  obtain ⟨ℓ,hℓ,hz,hk,_⟩ := isotropic_deriv_linear hq h0 V hiso'
  obtain ⟨L,hL⟩ := quotient_forms (m := 3) (V ⊓ LinearMap.ker ℓ) (by omega)
  apply hc.2
  refine three_parity_gate L _ (fun x hx => hz x ((hL x).mp hx)) (.inl ?_)
  have hmi : i ∈ typeSet L 0 := mem_filter.mpr ⟨mem_univ _, funext
    ((hL _).mpr ⟨hiV,LinearMap.mem_ker.mpr ((hℓ _ hiV).trans hi)⟩)⟩
  have hmj : j ∈ typeSet L 0 := mem_filter.mpr ⟨mem_univ _, funext
    ((hL _).mpr ⟨hjV,LinearMap.mem_ker.mpr ((hℓ _ hjV).trans hj)⟩)⟩
  exact one_lt_card.mpr ⟨i,hmi,j,hmj,hne⟩

/-- Each even block has off-diagonal entries one and diagonal zero.
The sum of coordinates on any block of a kernel vector must vanish. -/
lemma block_rank (hq : DegLE 3 q) (a : Point N) {ι : Type} [Fintype ι] [DecidableEq ι]
    (v : ι → Point N) (color : ι → Bool)
    (he : ∀ i, Even (univ.filter (fun j => color j = color i)).card)
    (hg : ∀ i j, shiftBilin hq a (v i) (v j) =
      if color i = color j then (if i = j then 0 else 1) else 0) :
    Fintype.card ι ≤ polarRank hq a := by
  let R := bilinRadical (shiftBilin hq a)
  let L : (ι → ZMod 2) →ₗ[ZMod 2] Point N :=
    { toFun := fun x => ∑ i, x i • v i
      map_add' := by intro x y; simp [add_smul, sum_add_distrib]
      map_smul' := by intro c x; simp [Finset.smul_sum, mul_smul] }
  have hinj : Function.Injective (R.mkQ.comp L) := by
    apply LinearMap.ker_eq_bot.mp
    rw [eq_bot_iff]
    intro x hx
    have hm : L x ∈ R := by
      exact (Submodule.Quotient.mk_eq_zero R).mp (LinearMap.mem_ker.mp hx)
    have hval (j : ι) : ∑ i ∈ univ.filter (fun i => color i = color j), x i = x j := by
      have hz : shiftBilin hq a (L x) (v j) = 0 := hm (v j)
      change shiftBilin hq a (∑ i, x i • v i) (v j) = 0 at hz
      rw [sum_filter]
      apply sub_eq_zero.mp
      refine Eq.trans ?_ hz
      rw [map_sum, LinearMap.sum_apply, ← (show (∑ i, if i = j then x i else 0) = x j by simp),
        ← sum_sub_distrib]
      apply sum_congr rfl
      intro i _
      rw [map_smul,LinearMap.smul_apply,smul_eq_mul,hg]
      by_cases hij : i = j
      · subst i; simp
      by_cases h : color i = color j <;> simp [hij,h]
    change x = 0
    funext j
    rw [← hval j, sum_eq_card_nsmul (b := x j) (fun i hi => by
      rw [← hval i, (mem_filter.mp hi).2, hval j])]
    rw [nsmul_eq_mul, Even.natCast_zmod_two (he j), zero_mul]
    rfl
  have hdim := LinearMap.finrank_le_finrank_of_injective hinj
  rw [finrank_fintype_fun_eq_card] at hdim
  have hqdim := R.finrank_quotient_add_finrank
  change Fintype.card ι ≤ finrank (ZMod 2) (Point N) - finrank (ZMod 2) R
  omega

lemma five (hq : DegLE 3 q) {a : Point N} (hr : polarRank hq a ≤ 4)
    (Z : Finset (Fin N))
    (hZ : ∀ i ∈ Z, ∀ j ∈ Z, i ≠ j → shiftBilin hq a (unitVec i) (unitVec j) = 1) :
    Z.card ≤ 5 := by
  by_contra! h
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin 6) ≤ Fintype.card Z by simp only [Fintype.card_coe, Fintype.card_fin]; omega)
  have hg := block_rank hq a (fun i => unitVec (f i)) (fun _ => false)
    (fun _ => by simp; decide) (by
      intro i j
      by_cases e : i = j
      · subst j; simp [shiftBilin_self]
      simp [e]
      exact hZ _ (f i).property _ (f j).property (fun he => e (f.injective (Subtype.ext he))))
  simp only [Fintype.card_fin] at hg
  omega

/-- Four mutually paired units orthogonal to a hyperbolic pair
would already give polar rank at least six. -/
lemma three (hq : DegLE 3 q) {a : Point N} (hr : polarRank hq a ≤ 4)
    (Z : Finset (Fin N))
    (hZ : ∀ i ∈ Z, ∀ j ∈ Z, i ≠ j → shiftBilin hq a (unitVec i) (unitVec j) = 1)
    (u v : Point N) (huv : shiftBilin hq a u v = 1)
    (ho : ∀ i ∈ Z, shiftBilin hq a (unitVec i) u = 0 ∧ shiftBilin hq a (unitVec i) v = 0) :
    Z.card ≤ 3 := by
  by_contra! h
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin 4) ≤ Fintype.card Z by simp only [Fintype.card_coe, Fintype.card_fin]; omega)
  let g : Fin 4 ⊕ Bool → Point N :=
    Sum.elim (fun i => unitVec (f i)) (fun b => if b then u else v)
  let p : Fin 4 ⊕ Bool → Bool := Sum.elim (fun _ => false) (fun _ => true)
  have he : ∀ i, Even (univ.filter (fun j => p j = p i)).card := by
    intro i
    cases i with
    | inl i => change Even (univ.filter (fun j => p j = false)).card; decide
    | inr i => change Even (univ.filter (fun j => p j = true)).card; decide
  have hg := block_rank hq a g p he (by
    rintro (i|i) (j|j)
    · by_cases e : i = j
      · subst j; simp [shiftBilin_self]
      simpa [p,g,e] using hZ _ (f i).property _ (f j).property
        (fun he => e (f.injective (Subtype.ext he)))
    · cases j <;> simp [p,g,(ho _ (f i).property).1,(ho _ (f i).property).2]
    · rw [shiftBilin_symm]
      cases i <;> simp [p,g,(ho _ (f j).property).1,(ho _ (f j).property).2]
    · have hvu := (shiftBilin_symm hq a v u).trans huv
      cases i <;> cases j <;> simp [p,g,huv,hvu,shiftBilin_self])
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_bool] at hg
  omega

def directions : Finset (Point 3) := univ.erase 0

@[simp] lemma mem_directions {a : Point 3} : a ∈ directions ↔ a ≠ 0 := by
  simp [directions]

lemma directions_card : directions.card = 7 := by
  rw [directions, card_erase_of_mem (mem_univ _), card_univ, card_bool]
  decide

variable (φ : Point 3 →ₗ[ZMod 2] Point N)

def misses (q : Point N → ZMod 2) (i : Fin N) : Finset (Point 3) :=
  directions.filter (fun v => polarD q (φ v) (unitVec i) = 0)

lemma misses_odd (hq : DegLE 3 q) (h0 : q 0 = 0) (i : Fin N) :
    Odd (misses φ q i).card := by
  let D := fun v => polarD q (φ v) (unitVec i)
  have hd : DegLE 2 D := by
    have hD : D = fun v => polarD q (unitVec i) (φ v) := by
      funext v
      simp [D,polarD,add_comm,add_left_comm]
    rw [hD]
    exact binary_pullback (polarD_degree hq _) φ (map_add φ)
  have hz : ∑ v ∈ directions, D v = 0 := by
    rw [directions,sum_erase_eq_sub (mem_univ _),cube_parity hd (by decide)]
    simp [D,polarD,h0,z2_self]
  have hc : ((misses φ q i).card : ZMod 2) = 1 := by
    unfold misses
    rw [← sum_boole]
    have eq (v : Point 3) : (if polarD q (φ v) (unitVec i) = 0 then (1:ZMod 2) else 0) =
        1 - D v := (by decide : ∀ t : ZMod 2, (if t = 0 then 1 else 0) = 1-t) _
    simp_rw [eq]
    rw [sum_sub_distrib, hz, sub_zero, sum_const,directions_card]
    decide
  exact Nat.not_even_iff_odd.mp (fun he => zero_ne_one (he.natCast_zmod_two.symm.trans hc))

lemma single_orthogonal (hq : DegLE 3 q) (h0 : q 0 = 0) {a : Point 3} {i : Fin N}
    (ha : a ∈ misses φ q i) (hs : (misses φ q i).card = 1) (v : Point 3) :
    shiftBilin hq (φ a) (unitVec i) (φ v) = 0 := by
  have hx := (mem_filter.mp ha).2
  have hD (b : Point 3) (hb : b ≠ 0) (hn : b ≠ a) :
      polarD q (φ b) (unitVec i) = 1 := by
    apply (zmod2_cases _).resolve_left
    intro he
    exact hn (card_eq_one.mp hs |>.elim fun z hz => by
      have ht : b ∈ misses φ q i := mem_filter.mpr ⟨mem_directions.mpr hb, he⟩
      rw [hz, mem_singleton] at ht ha
      exact ht.trans ha.symm)
  by_cases hv : v = 0
  · simp [hv]
  by_cases hv' : v = a
  · subst v
    rw [shiftBilin_symm]
    exact shift_in_radical hq _ _
  have hne : v+a ≠ 0 := fun h => hv' (add_right_cancel (h.trans (bit_cancel a).symm))
  have hna : v+a ≠ a := fun h => hv (add_right_cancel (h.trans (zero_add _).symm))
  change T3 q (φ a) (unitVec i) (φ v) = 0
  rw [T3_cycle,← polarD_second h0]
  have flip (x : Point N) : polarD q (unitVec i) x = polarD q x (unitVec i) := by
    simp [polarD,add_comm,add_left_comm]
  rw [polarD,flip,flip,flip,← map_add,add_comm a v,hD _ hne hna,hx,hD _ hv hv']
  decide

/-- The restriction of the polar pairing at a nonzero shift to an
active three-flat contains a hyperbolic pair. -/
lemma paired (hq : DegLE 3 q) (h0 : q 0 = 0) (hone : ∀ v ≠ 0, q (φ v) = 1)
    {a : Point 3} (ha : a ≠ 0) :
    ∃ b c : Point 3, shiftBilin hq (φ a) (φ b) (φ c) = 1 := by
  obtain ⟨b,_,hb⟩ := exists_mem_notMem_of_card_lt_card
    (show ({0,a} : Finset (Point 3)).card < (univ : Finset (Point 3)).card by
      rw [card_univ,card_bool]; exact lt_of_le_of_lt (card_insert_le _ _) (by simp))
  obtain ⟨c,_,hc⟩ := exists_mem_notMem_of_card_lt_card
    (show ({0,a,b,b+a} : Finset (Point 3)).card < (univ : Finset (Point 3)).card by
      rw [card_univ,card_bool]
      have ht := card_insert_le 0 ({a,b,b+a} : Finset (Point 3))
      have hu := card_insert_le a ({b,b+a} : Finset (Point 3))
      have hv := card_insert_le b ({b+a} : Finset (Point 3))
      rw [card_singleton] at hv
      omega)
  simp only [mem_insert, mem_singleton, not_or] at hb hc
  have hp (v : Point 3) (hv : v ≠ 0) (hn : v ≠ a) : polarD q (φ a) (φ v) = 1 := by
    rw [polarD, ← map_add, hone _ (fun e => hn (add_right_cancel (e.trans (bit_cancel a).symm))), hone v hv, hone a ha]
    decide
  have hcb : c+b ≠ 0 := fun e => hc.2.2.1 (add_right_cancel (e.trans (bit_cancel b).symm))
  have hca : c+b ≠ a := by
    intro e
    apply hc.2.2.2
    rw [← e,add_left_comm,bit_cancel,add_zero]
  refine ⟨b,c,?_⟩
  change T3 q (φ a) (φ b) (φ c) = 1
  rw [← polarD_second h0, polarD, ← map_add, hp _ hcb hca, hp _ hc.1 hc.2.1, hp _ hb.1 hb.2]
  decide

lemma incidences {X Y : Type} [Fintype X] [DecidableEq Y]
    (D : Finset Y) (M : X → Finset Y) (h : ∀ x, M x ⊆ D) (p : X → Prop) [DecidablePred p] :
    ∑ y ∈ D, (univ.filter fun x => y ∈ M x ∧ p x).card =
      ∑ x, if p x then (M x).card else 0 := by
  have hb (y : Y) : (univ.filter fun x => y ∈ M x ∧ p x).card =
      ∑ x, if y ∈ M x ∧ p x then 1 else 0 := by rw [sum_boole, Nat.cast_id]
  simp_rw [hb]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  by_cases hp : p x
  · simp [hp, Finset.inter_eq_right.mpr (h x)]
  simp [hp]

theorem plane_bound (hq : DegLE 3 q) (h0 : q 0 = 0)
    (hone : ∀ v ≠ 0, q (φ v) = 1) (hc : ∀ v ≠ 0, Costly q (φ v))
    (hr : ∀ v ≠ 0, polarRank hq (φ v) ≤ 4) : 3*N ≤ 77 := by
  let M := misses φ q
  let Z := fun v => univ.filter (fun i => v ∈ M i ∧ True)
  let S := fun v => univ.filter (fun i => v ∈ M i ∧ (M i).card = 1)
  have hd (i : Fin N) : M i ⊆ directions := filter_subset _ _
  have bound (v) (hv : v ∈ directions) : (Z v).card + 2*(S v).card ≤ 11 := by
    have hne := mem_directions.mp hv
    have hC (i) (hi : v ∈ M i) (j) (hj : v ∈ M j) (hneij : i ≠ j) :
        shiftBilin hq (φ v) (unitVec i) (unitVec j) = 1 :=
      clique hq h0 (hr v hne) (hc v hne) hneij (mem_filter.mp hi).2 (mem_filter.mp hj).2
    have h5 := five hq (hr v hne) (Z v)
      (fun i hi j hj => hC i (mem_filter.mp hi).2.1 j (mem_filter.mp hj).2.1)
    obtain ⟨b,c,hbc⟩ := paired φ hq h0 hone hne
    have h3 := three hq (hr v hne) (S v)
      (fun i hi j hj => hC i (mem_filter.mp hi).2.1 j (mem_filter.mp hj).2.1)
      _ _ hbc (fun i hi => by
        obtain ⟨hm,hs⟩ := (mem_filter.mp hi).2
        exact ⟨single_orthogonal φ hq h0 hm hs b,single_orthogonal φ hq h0 hm hs c⟩)
    omega
  have lower (i : Fin N) : 3 ≤ (M i).card + 2 * (if (M i).card = 1 then 1 else 0) := by
    obtain ⟨t,ht⟩ := (show Odd (M i).card from misses_odd φ hq h0 i)
    split <;> omega
  have hZ : ∑ v ∈ directions, (Z v).card = ∑ i, (M i).card := by
    simpa only [ite_true] using incidences directions M hd (fun _ => True)
  have hS := incidences directions M hd (fun i => (M i).card = 1)
  calc
    3*N = ∑ _ : Fin N, 3 := by simp [mul_comm]
    _ ≤ ∑ i, ((M i).card + 2 * (if (M i).card = 1 then 1 else 0)) :=
      sum_le_sum (fun i _ => lower i)
    _ = ∑ v ∈ directions, ((Z v).card + 2*(S v).card) := by
      rw [sum_add_distrib,sum_add_distrib,hZ,← mul_sum,← mul_sum]
      unfold S
      rw [hS]
      congr 2
      exact sum_congr rfl (fun i _ => by by_cases h : (M i).card = 1 <;> simp [h])
    _ ≤ ∑ _ ∈ directions, 11 := sum_le_sum bound
    _ = 77 := by simp [directions_card]

/-- Every active three-flat at this scale contains a derivative of
polar rank at least six. No rank hypothesis is needed elsewhere. -/
theorem high_direction {k : ℕ} {f : Point N → ZMod 3}
    (hq : DegLE 3 q) (hf : f ∈ low N k) (h : Isolates univ q f)
    (hn : 26 ≤ N) (hk : k < N/4) (hinj : Function.Injective φ)
    (hφ : ∀ v, f (φ v) ≠ 0) : ∃ v ≠ 0, 6 ≤ polarRank hq (φ v) := by
  have ha (v) (hv : v ≠ 0) : active f (φ v) :=
    ⟨fun e => hv (hinj (e.trans (map_zero φ).symm)), hφ v⟩
  by_contra! hh
  have hr (v) (hv : v ≠ 0) : polarRank hq (φ v) ≤ 4 := by
    obtain ⟨s,hs⟩ := deriv_polar_rank_even hq (φ v)
    have he : polarRank hq (φ v) = 2*s := by rw [polarRank,hs,two_mul]
    have := hh v hv
    omega
  have := plane_bound φ hq h.origin (fun v hv => active_one h (ha v hv))
    (fun v hv => active_costly hf h hk _ (ha v hv)) hr
  omega

theorem rank_four_separator {k : ℕ} {f : Point N → ZMod 3}
    (hq : DegLE 3 q) (hf : f ∈ low N k) (h : Isolates univ q f)
    (hn : 26 ≤ N) (hr : ∀ a, q a = 1 → polarRank hq a ≤ 4) : N / 4 ≤ k := by
  by_contra! hk
  obtain ⟨φ,hi,hφ⟩ := active_d_flat (d := 3) hf h.value (by decide) (by norm_num; omega)
  obtain ⟨v,hv,h6⟩ := high_direction φ hq hf h hn hk hi hφ
  have ha : active f (φ v) := ⟨fun e => hv (hi (e.trans (map_zero φ).symm)), hφ v⟩
  have := hr _ (active_one h ha)
  omega

/-- The rank-four bound on the least separator degree. -/
theorem rank_four_origin (Q : Cubic N) (hn : 26 ≤ N)
    (hr : ∀ a, polyEval Q a = 1 → polarRank (degLE_polyEval Q) a ≤ 4) :
    N / 4 ≤ CoupledEquiv.originDegree Q := by
  obtain ⟨P, hsep⟩ := CoupledEquiv.originDegree_spec Q
  obtain ⟨f,hf,he⟩ := Embedding.lift_origin_columns (originLE_of_originSep Q P hsep)
  apply rank_four_separator (degLE_polyEval Q) hf _ hn hr
  refine ⟨polyEval_zero Q,?_,?_⟩
  · rw [he 0 (mem_filter.mpr ⟨mem_univ _,polyEval_zero Q⟩)]
    simp [quadSupport]
  intro x _ hx hq
  have hx' : quadSupport x ≠ ∅ := fun e => hx (by simpa using congrArg vec e)
  rw [he x (mem_filter.mpr ⟨mem_univ _,hq⟩)]
  simp [hx']

/-- At 28 variables the obstruction has a ternary dual killing all
monomials of degree at most six, including the constant. -/
theorem certificate28 (Q : Cubic 28)
    (hr : ∀ a, polyEval Q a = 1 → polarRank (degLE_polyEval Q) a ≤ 4) :
    ∃ μ, OriginSeparator.Certificate Q 6 μ := by
  apply (CoupledEquiv.lt_originDegree_iff_certificate Q 6).mp
  exact lt_of_lt_of_le (by decide : 6 < 28 / 4) (rank_four_origin Q (by decide) hr)

/-- In particular a cubic pair on 28 inputs has a positive derivative
of rank at least six. -/
theorem rank_four_weakOR {b : ℕ} {Q : Cubic N} {F : Poly (ZMod 3) (Fin N) b}
    (h : WeakORPair Q F) (hn : 26 ≤ N)
    (hr : ∀ a, polyEval Q a = 1 → polarRank (degLE_polyEval Q) a ≤ 4) :
    N ≤ 8*b+3 := by
  obtain ⟨f,hf,hi⟩ := weakOR_pointSep h
  have := rank_four_separator (degLE_polyEval Q) hf hi hn hr
  omega

end
end Mod6Statements.Design.PolarPlane
