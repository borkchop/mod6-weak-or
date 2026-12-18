import Mod6WeakOR.FourParity
import Mod6WeakOR.PinnedWitt

open Finset
namespace Mod6Statements.Design
open FourParity

/-! A four-equation zero space gives sixteen classes of coordinates.
One can keep all zero units in any one class free, or force a second
active shift into any class that is too large. -/

variable {N k : ℕ} {q : Point N → ZMod 2} {f : Point N → ZMod 3}

/-- The rank hypothesis is only needed on the ones of q. -/
def positiveSix (hq : DegLE 3 q) : Prop :=
  ∀ a, q a = 1 → polarRank hq a ≤ 6

lemma six_kernel (hq : DegLE 3 q) (h0 : q 0 = 0) (a : Point N)
    (hr : polarRank hq a ≤ 6) :
    ∃ L : Point N →ₗ[ZMod 2] V, ∀ x, L x = 0 → polarD q a x = 0 := by
  obtain ⟨L,_,hl⟩ := pinned_deriv_forms (m := 4) hq h0 a 0 (polarD_origin h0 a) (by omega)
  exact ⟨LinearMap.pi L,fun x hx => hl x (fun i => congrFun hx i)⟩

theorem pinned_six_gate (hq : DegLE 3 q) (h0 : q 0 = 0) (a : Point N)
    (hr : polarRank hq a ≤ 6) {i : Fin N} (hi : polarD q a (Pi.single i 1) = 0) :
    GateAt (polarD q a) ((N+4)/2) := by
  obtain ⟨L,hL,hz⟩ := pinned_deriv_forms (m := 4) hq h0 a _ hi (by omega)
  let A := LinearMap.pi L
  have hh : 0 < (fiber A 0).card :=
    card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,funext hL⟩⟩
  have he (x) (hx : A x = 0) := hz x (fun j => congrFun hx j)
  exact gateAt_mono (by omega) (four_parity_gate A he)

theorem six_pinned_separator (hq : DegLE 3 q) (hr : positiveSix hq)
    (hf : f ∈ low N k) (h : Isolates univ q f) : N ≤ 4*k+6 := by
  by_contra! ht
  obtain ⟨a,b,c,hp⟩ := active_plane hf h.value (by omega)
  let i : Fin N := ⟨0,by omega⟩
  apply fano_cover h.origin hq a b c (Pi.single i 1)
  apply plane_mono hp
  intro v hv he
  have hg := pinned_six_gate hq h.origin v (hr v (active_one h hv)) he
  have hs := (active_short hf h (Nat.lt_succ_self k) v hv).2
  have := gate_obstruction hg hs
  omega

/-- When no overlapping pair of active points lies in the kernel,
the parity gate times the two translates is supported on {0,a}. -/
lemma kernel_capacity (hf : f ∈ low N k) (h : Isolates univ q f)
    {a : Point N} (ha : active f a) (L : Point N →ₗ[ZMod 2] V)
    (ho : ∀ b, active f b → active f (b+a) → L b ≠ 0) :
    N + (fiber L 0).card ≤ 4*k+7 := by
  obtain ⟨g,hg,hg0,hzero⟩ := four_parity_gate L
    (Q := fun x => if L x = 0 then 0 else 1) (by intro x hx; simp [hx])
  have hz : (f * fun x => f (x+a)) 0 ≠ 0 := by
    simpa using mul_ne_zero h.value ha.2
  have hs : ({0,a} : Finset (Point N)).card ≤ 2^1 := by simp [ha.1.symm]
  have hb := low_small_support (mixed_product (product hf (translate a hf)) hg)
    (mul_ne_zero hz hg0) hs
  have he : N ≤ k+k+(N+5-(fiber L 0).card)/2+1 := by
    apply hb
    intro b hv
    simp only [Pi.mul_apply,mul_ne_zero_iff] at hv
    by_contra hn
    simp only [mem_insert,mem_singleton,not_or] at hn
    have hba : b+a ≠ 0 := fun e => hn.2 (by
      simpa [add_assoc,bit_cancel] using congrArg (· + a) e)
    have ht := ho b ⟨hn.1,hv.1.1⟩ ⟨hba,hv.1.2⟩
    exact hv.2 (hzero b (by simp [ht]))
  have : (fiber L 0).card ≤ N := by simpa using card_le_univ (fiber L 0)
  omega

lemma active_derivative_one (h : Isolates univ q f) {a b : Point N}
    (ha : active f a) (hb : active f b) (hba : active f (b+a)) : polarD q a b = 1 := by
  rw [polarD,active_one h ha,active_one h hb,active_one h hba]
  decide

lemma zero_capacity (hf : f ∈ low N k) (h : Isolates univ q f)
    {a : Point N} (ha : active f a) (L : Point N →ₗ[ZMod 2] V)
    (hz : ∀ x, L x = 0 → polarD q a x = 0) :
    N + (fiber L 0).card ≤ 4*k+7 := by
  apply kernel_capacity hf h ha
  intro b hb hba he
  exact one_ne_zero ((active_derivative_one h ha hb hba).symm.trans (hz b he))

/-- Clear the j-th pivot and store one linear equation in its place. -/
def repivot (L : Point N →ₗ[ZMod 2] V) (u : V) (j : Fin 4) (s : Form N) :
    Point N →ₗ[ZMod 2] V :=
  L + (((LinearMap.proj j).comp L + s).smulRight u)

lemma repivot_zero {L : Point N →ₗ[ZMod 2] V} {u : V} {j : Fin 4} {s : Form N}
    {x : Point N} (hu : u j = 1) (hx : L x = u) (hs : s x = 0) :
    repivot L u j s x = 0 := by
  change L x + (L x j + s x) • u = 0
  rw [hx,hs,hu,add_zero,one_smul,bit_cancel]

lemma repivot_cases {L : Point N →ₗ[ZMod 2] V} {u : V} {j : Fin 4} {s : Form N}
    {x : Point N} (hu : u j = 1) (hx : repivot L u j s x = 0) :
    L x = 0 ∨ (L x = u ∧ s x = 0) := by
  change L x + (L x j + s x) • u = 0 at hx
  rcases zmod2_cases (L x j + s x) with he | he
  · left
    simpa [he] using hx
  rw [he,one_smul] at hx
  have ht : L x = u := by simpa [add_assoc,bit_cancel] using congrArg (· + u) hx
  rw [ht,hu] at he
  exact .inr ⟨ht,add_left_cancel (he.trans (add_zero _).symm)⟩

/-- On a fiber containing a zero v, the derivative agrees with its
polarization against v, since x+v belongs to the zero kernel. -/
lemma value_on_fiber (hq : DegLE 3 q) (h0 : q 0 = 0) {a v x : Point N}
    {L : Point N →ₗ[ZMod 2] V} (hz : ∀ y, L y = 0 → polarD q a y = 0)
    (hv : polarD q a v = 0) (hx : L x = L v) :
    shiftBilin hq a v x = polarD q a x := by
  change T3 q a v x = _
  rw [← polarD_second h0,polarD,hv,hz (x+v) (by rw [map_add,hx,bit_cancel]),
    zero_add,add_zero]

lemma zero_fiber_capacity (hq : DegLE 3 q) (hf : f ∈ low N k) (h : Isolates univ q f)
    {a : Point N} (ha : active f a) (L : Point N →ₗ[ZMod 2] V)
    (hz : ∀ x, L x = 0 → polarD q a x = 0) (u : V) :
    ((zeroBits (polarD q a)).filter fun i => col L i = u).card ≤ 4*k+7-N := by
  by_cases hu : u = 0
  · subst u
    have hc := zero_capacity hf h ha L hz
    apply le_trans _ (show (fiber L 0).card ≤ 4*k+7-N by omega)
    exact card_le_card fun i hi => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩
  by_cases he : ((zeroBits (polarD q a)).filter fun i => col L i = u).Nonempty
  · obtain ⟨i,hi⟩ := he
    have hv : polarD q a (Pi.single i 1) = 0 := (mem_filter.mp (mem_filter.mp hi).1).2
    have hvu : L (Pi.single i 1) = u := (mem_filter.mp hi).2
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hu
    have huj : u j = 1 := (zmod2_cases _).resolve_left hj
    let R := repivot L u j (shiftBilin hq a (Pi.single i 1))
    have hr (x) (hx : R x = 0) : polarD q a x = 0 := by
      rcases repivot_cases huj hx with ht | ⟨ht,hs⟩
      · exact hz x ht
      exact (value_on_fiber hq h.origin hz hv (ht.trans hvu.symm)).symm.trans hs
    have hc := zero_capacity hf h ha R hr
    apply le_trans _ (show (fiber R 0).card ≤ 4*k+7-N by omega)
    apply card_le_card
    intro r hmem
    have hx : L (Pi.single r 1) = u := (mem_filter.mp hmem).2
    have hx0 : polarD q a (Pi.single r 1) = 0 := (mem_filter.mp (mem_filter.mp hmem).1).2
    exact mem_filter.mpr ⟨mem_univ _,repivot_zero huj hx
      ((value_on_fiber hq h.origin hz hv (hx.trans hvu.symm)).trans hx0)⟩
  simp [not_nonempty_iff_eq_empty.mp he]

theorem six_zero_bits (hq : DegLE 3 q) (hr : positiveSix hq)
    (hf : f ∈ low N k) (h : Isolates univ q f)
    {a : Point N} (ha : active f a) : (zeroBits (polarD q a)).card ≤ 16*(4*k+7-N) := by
  obtain ⟨L,hz⟩ := six_kernel hq h.origin a (hr a (active_one h ha))
  have hm : Set.MapsTo (col L) ↑(zeroBits (polarD q a)) ↑(univ : Finset V) :=
    fun i _ => mem_univ _
  rw [card_eq_sum_card_fiberwise hm]
  apply le_trans (sum_le_card_nsmul _ _ (4*k+7-N) (fun u _ => zero_fiber_capacity hq hf h ha L hz u))
  rw [card_univ,card_bool,smul_eq_mul]
  exact le_rfl

/-- If a label is over capacity, the two translates must be active
together somewhere with that label. Only the zero and target labels
are allowed by the auxiliary kernel. -/
lemma hit_large_fiber (hf : f ∈ low N k) (h : Isolates univ q f)
    {a : Point N} (ha : active f a) (L : Point N →ₗ[ZMod 2] V)
    (hz : ∀ x, L x = 0 → polarD q a x = 0) {u : V}
    (hu : u ≠ 0) (hl : 4*k+7-N < (fiber L u).card) :
    ∃ b, active f b ∧ active f (b+a) ∧ L b = u := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hu
  have huj : u j = 1 := (zmod2_cases _).resolve_left hj
  let R := repivot L u j 0
  have hs : fiber L u ⊆ fiber R 0 := by
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _,repivot_zero huj (mem_filter.mp hi).2 rfl⟩
  by_contra! hn
  have hc : N + (fiber R 0).card ≤ 4*k+7 := by
    apply kernel_capacity hf h ha
    intro b hb hba he
    rcases repivot_cases huj he with ht | ⟨ht,_⟩
    · exact one_ne_zero ((active_derivative_one h ha hb hba).symm.trans (hz b ht))
    exact hn b hb hba ht
  have := card_le_card hs
  omega

lemma fiber_cover (h : Isolates univ q f) {a b : Point N}
    (ha : active f a) (hb : active f b) (hba : active f (b+a))
    (L : Point N →ₗ[ZMod 2] V) (hz : ∀ x, L x = 0 → polarD q a x = 0) :
    fiber L (L b) ⊆ zeroBits (polarD q b) ∪ zeroBits (polarD q (b+a)) := by
  intro i hi
  let x : Point N := Pi.single i 1
  have he : L x = L b := (mem_filter.mp hi).2
  have ht := hz (x+b) (by rw [map_add,he,bit_cancel])
  rw [polarD,active_one h ha,add_assoc x b a] at ht
  have hc : polarD q b x = 0 ∨ polarD q (b+a) x = 0 := by
    rw [polarD,polarD,active_one h hb,active_one h hba]
    exact (by decide : ∀ r s t : ZMod 2, t+s+1=0 → s+r+1=0 ∨ t+r+1=0) _ _ _ ht
  exact hc.elim (fun e => mem_union_left _ (mem_filter.mpr ⟨mem_univ _,e⟩))
    (fun e => mem_union_right _ (mem_filter.mpr ⟨mem_univ _,e⟩))

/-- A large nonzero fiber is covered by two sets of zero units. -/
lemma six_fiber_bound (hq : DegLE 3 q) (hr : positiveSix hq)
    (hf : f ∈ low N k) (h : Isolates univ q f)
    {a : Point N} (ha : active f a) (L : Point N →ₗ[ZMod 2] V)
    (hz : ∀ x, L x = 0 → polarD q a x = 0) {u : V} (hu : u ≠ 0) :
    (fiber L u).card ≤ 32*(4*k+7-N) := by
  by_cases hl : 4*k+7-N < (fiber L u).card
  · obtain ⟨b,hb,hba,he⟩ := hit_large_fiber hf h ha L hz hu hl
    rw [← he]
    apply le_trans (card_le_card (fiber_cover h ha hb hba L hz))
    apply le_trans (card_union_le _ _)
    have := six_zero_bits hq hr hf h hb
    have := six_zero_bits hq hr hf h hba
    omega
  omega

/-- The zero fiber costs one allowance. The fifteen remaining fibers
cost at most thirty-two each. This count only needs one active shift. -/
theorem six_density_separator (hq : DegLE 3 q) (hr : positiveSix hq)
    (hf : f ∈ low N k) (h : Isolates univ q f) : 482*N ≤ 481*(4*k+7) := by
  by_cases hn : k < N
  · obtain ⟨a,_,ha,hf'⟩ := next_point hf h.value (U := univ) (by simpa)
    have hv : active f a := ⟨ha,hf'⟩
    obtain ⟨L,hz⟩ := six_kernel hq h.origin a (hr a (active_one h hv))
    have hc := zero_capacity hf h hv L hz
    let S := univ.erase (0 : V)
    have hs : S.card = 15 := by simp [S,V,Point,ZMod.card]
    have ht : ∑ u ∈ S, (fiber L u).card ≤ 15*(32*(4*k+7-N)) := by
      apply le_trans (sum_le_card_nsmul _ _ (32*(4*k+7-N)) ?_) (by rw [hs,smul_eq_mul])
      exact fun u hu => six_fiber_bound hq hr hf h hv L hz (mem_erase.mp hu).1
    have he : (∑ u ∈ S, (fiber L u).card) + (fiber L 0).card = N := by
      unfold S
      rw [sum_erase_add _ _ (mem_univ _)]
      simpa using fiber_sum L univ
    omega
  omega

theorem polar_rank_six_weakOR {Q : Cubic N} {F : Poly (ZMod 3) (Fin N) k}
    (h : WeakORPair Q F) (hr : positiveSix (degLE_polyEval Q)) :
    N ≤ 8*k+6 := by
  obtain ⟨f,hf,hi⟩ := weakOR_pointSep h
  have := six_pinned_separator (degLE_polyEval Q) hr hf hi
  omega

theorem polar_rank_six_density_weakOR {Q : Cubic N} {F : Poly (ZMod 3) (Fin N) k}
    (h : WeakORPair Q F) (hr : positiveSix (degLE_polyEval Q)) :
    482*N ≤ 3848*k+3367 := by
  obtain ⟨f,hf,hi⟩ := weakOR_pointSep h
  have := six_density_separator (degLE_polyEval Q) hr hf hi
  omega

end Mod6Statements.Design
