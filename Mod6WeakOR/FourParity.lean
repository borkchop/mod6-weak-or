import Mod6WeakOR.PolarRankFour

open Finset
open scoped symmDiff

namespace Mod6Statements.Design.FourParity

/-! Four parity equations. Pair equal nonzero columns and balance the odd
remainders. For at most ten odd types a union of sixteen Hamming tails
leaves a good shift. Above ten the unshifted rows already suffice. -/

abbrev V := Point 4

def tailCount (s : ℕ) : ℕ :=
  ∑ j ∈ range (s+1), s.choose j * (if s+5 < 2*j then 1 else 0)

lemma tail_small (s : ℕ) (hs : s ≤ 10) : 16 * tailCount s < 2^s := by
  interval_cases s <;> decide

def bad (O B : Finset V) :=
  O.powerset.filter fun T => O.card+5 < 2*(T ∆ B).card

lemma bad_card {O B : Finset V} (hb : B ⊆ O) : (bad O B).card ≤ tailCount O.card := by
  let A := O.powerset.filter fun T => O.card+5 < 2*T.card
  have ha : A.card = tailCount O.card := by
    unfold A
    rw [card_filter]
    exact sum_powerset_apply_card (x := O)
      (fun j => if O.card+5 < 2*j then (1:ℕ) else 0)
  rw [← ha]
  apply card_le_card_of_injOn (fun T => T ∆ B)
  · intro T ht
    obtain ⟨hs,hd⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨mem_powerset.mpr
      (symmDiff_subset_union.trans (union_subset (mem_powerset.mp hs) hb)),hd⟩
  intro T _ U _ he
  simpa only [symmDiff_symmDiff_cancel_right] using congrArg (· ∆ B) he

theorem shift_exists (O : Finset V) (B : V → Finset V) (hb : ∀ u, B u ⊆ O)
    (hw : ∀ u, (B u).card ≤ 8) :
    ∃ T ⊆ O, ∀ u, 2*(T ∆ B u).card ≤ O.card+5 := by
  by_cases hs : O.card ≤ 10
  · have hlt : (univ.biUnion fun u => bad O (B u)).card < O.powerset.card := by
      apply lt_of_le_of_lt card_biUnion_le
      apply lt_of_le_of_lt (sum_le_card_nsmul _ _ (tailCount O.card)
        (fun u _ => bad_card (hb u)))
      rw [card_univ,card_bool,smul_eq_mul,card_powerset]
      exact tail_small _ hs
    obtain ⟨T,ht,hg⟩ := exists_mem_notMem_of_card_lt_card hlt
    refine ⟨T,mem_powerset.mp ht,fun u => ?_⟩
    exact le_of_not_gt fun e => hg (mem_biUnion.mpr ⟨u,mem_univ _,mem_filter.mpr ⟨ht,e⟩⟩)
  refine ⟨∅,empty_subset _,fun u => ?_⟩
  have he : (∅ : Finset V) ∆ B u = B u := by ext; simp [Finset.mem_symmDiff]
  rw [he]
  have := hw u
  omega

def hit (O : Finset V) (u : V) := O.filter fun v => dotL u v = 1

lemma hit_small (O : Finset V) (u : V) : (hit O u).card ≤ 8 := by
  by_cases hu : u = 0
  · simp [hit,hu,dotL]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hu
  have he : dotL u (Pi.single i 1) ≠ 0 := by simpa [dotL,Pi.single_apply] using hi
  apply le_trans _ (balanced_count (by decide : 0 < 4) _ (map_add (dotL u)) he).2.le
  apply card_le_card
  intro v hv
  exact mem_filter.mpr ⟨mem_univ _,by rw [(mem_filter.mp hv).2]; exact one_ne_zero⟩

variable {N : ℕ}

def row (L : Point N →ₗ[ZMod 2] V) (u : V) : Idx N :=
  univ.filter fun j => dotL u (L (Pi.single j 1)) = 1

lemma char_cancel {w : V} (hw : w ≠ 0) :
    (∑ u : V, if dotL u w = 0 then (1:ZMod 3) else -1) = 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hw
  have hi' : w i = 1 := (zmod2_cases _).resolve_left hi
  let p := fun u : V => if dotL u w = 0 then (1:ZMod 3) else -1
  have he : (∑ u, p u) = ∑ u, -p u := by
    apply Fintype.sum_equiv (Equiv.addRight (Pi.single i 1))
    intro u
    have hs : dotL (u + Pi.single i 1) w = dotL u w + 1 := by
      simp [dotL,add_mul,sum_add_distrib,Pi.single_apply,ite_mul,hi']
    simp only [p,Equiv.coe_addRight,hs]
    exact (by decide : ∀ c : ZMod 2, (if c=0 then (1:ZMod 3) else -1) =
      -(if c+1=0 then 1 else -1)) _
  rw [sum_neg_distrib] at he
  exact (by decide : ∀ a : ZMod 3, a = -a → a = 0) _ he

lemma gate_from_rows (L : Point N →ₗ[ZMod 2] V) (Q : Point N → ZMod 2)
    (hz : ∀ x, L x = 0 → Q x = 0) (H : Idx N) {k : ℕ}
    (hd : ∀ u, (H ∆ row L u).card ≤ k) : GateAt Q k := by
  let f := fun x => ∑ u : V, signSum (H ∆ row L u) x
  have hf : f ∈ low N k := by
    change (∑ u : V, signSum (H ∆ row L u)) ∈ low N k
    exact sum_mem fun u _ => sign_low (hd u)
  refine ⟨f,hf,?_,?_⟩
  · simp only [f,signSum,Pi.zero_apply,sum_const_zero,ite_true,sum_const,
      card_univ,card_bool,nsmul_eq_mul]
    decide
  intro x hx
  have hw : L x ≠ 0 := fun h => hx (hz x h)
  have he (u : V) : signSum (H ∆ row L u) x = signSum H x *
      (if dotL u (L x) = 0 then 1 else -1) := by
    have h := form_coords ((dotL u).comp L) x
    rw [← sign_mul]
    exact congrArg (fun b : ZMod 2 => signSum H x * (if b=0 then 1 else -1)) h.symm
  simp only [f,he,← mul_sum,char_cancel hw,mul_zero]

def col (L : Point N →ₗ[ZMod 2] V) (i : Fin N) := L (Pi.single i 1)

def fiber (L : Point N →ₗ[ZMod 2] V) (v : V) := univ.filter fun i => col L i = v

def oddSet (L : Point N →ₗ[ZMod 2] V) :=
  univ.filter fun v => v ≠ 0 ∧ (fiber L v).card % 2 = 1

variable (L : Point N →ₗ[ZMod 2] V)

lemma fiber_sum (D : Idx N) : ∑ v, (D ∩ fiber L v).card = D.card := by
  have h (v) : D ∩ fiber L v = D.filter fun i => col L i = v := by
    ext i
    simp [fiber]
  simp only [h]
  exact (card_eq_sum_card_fiberwise (f := col L) (t := univ)
    (s := D) (fun _ _ => mem_univ _)).symm

def takeCount (T : Finset V) (v : V) : ℕ :=
  if v = 0 then 0 else (fiber L v).card/2 + if v ∈ T then 1 else 0

lemma split_fibers {T : Finset V} (ht : T ⊆ oddSet L) :
    ∃ H : Idx N, ∀ v, (H ∩ fiber L v).card = takeCount L T v := by
  have hw (v) : takeCount L T v ≤ (fiber L v).card := by
    unfold takeCount
    by_cases h : v ∈ T
    · obtain ⟨hv,ho⟩ := (mem_filter.mp (ht h)).2
      rw [ite_eq_right hv,ite_eq_left h]
      omega
    rw [ite_eq_right h]
    split <;> omega
  choose P hp hc using fun v => exists_subset_card_eq (hw v)
  refine ⟨univ.filter fun i => i ∈ P (col L i),fun v => ?_⟩
  rw [← hc]
  apply congrArg Finset.card
  ext i
  constructor
  · intro h
    obtain ⟨hi,hv⟩ := mem_inter.mp h
    have he := (mem_filter.mp hv).2
    exact he ▸ (mem_filter.mp hi).2
  intro h
  have hv := hp v h
  refine mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,hv⟩
  rwa [(mem_filter.mp hv).2]

lemma shifted_piece (H : Idx N) (u v : V) :
    (H ∆ row L u) ∩ fiber L v =
      if dotL u v = 1 then fiber L v \ H else H ∩ fiber L v := by
  ext i
  by_cases hv : col L i = v
  · have hi : i ∈ row L u ↔ dotL u v = 1 := by
      change i ∈ univ.filter (fun j => dotL u (col L j) = 1) ↔ _
      simp [hv]
    split <;> simp_all [mem_symmDiff,fiber]
  split <;> simp [fiber,hv]

lemma piece_count {T : Finset V} (ht : T ⊆ oddSet L) {H : Idx N}
    (hs : ∀ v, (H ∩ fiber L v).card = takeCount L T v) (u v : V) :
    2*((H ∆ row L u) ∩ fiber L v).card + (if v ∈ oddSet L then 1 else 0) +
      (if v = 0 then (fiber L v).card else 0) =
      (fiber L v).card + 2*(if v ∈ T ∆ hit (oddSet L) u then 1 else 0) := by
  have hdiff : (fiber L v \ H).card = (fiber L v).card - takeCount L T v := by
    rw [card_sdiff,hs]
  rw [shifted_piece]
  by_cases hv : v = 0
  · subst v
    have hn : (0 : V) ∉ T := fun h => (mem_filter.mp (ht h)).2.1 rfl
    simp [hn,hit,oddSet,mem_symmDiff,hs,takeCount]
  have hh : v ∈ oddSet L ↔ (fiber L v).card % 2 = 1 := by simp [oddSet,hv]
  have he : v ∈ T → (fiber L v).card % 2 = 1 := fun h => hh.mp (ht h)
  by_cases ht' : v ∈ T
  · have ho := he ht'
    by_cases hb : dotL u v = 1 <;>
      simp [hv,hb,hs,hdiff,mem_symmDiff,hit,ht',hh,ho,takeCount] <;> omega
  by_cases hb : dotL u v = 1 <;> by_cases ho : (fiber L v).card % 2 = 1 <;>
    simp [hv,hb,hs,hdiff,mem_symmDiff,hit,ht',hh,ho,takeCount] <;> omega

/-- With z zero columns, the signed kernel indicator costs at most
floor((N-z+5)/2). -/
theorem four_parity_gate {Q : Point N → ZMod 2}
    (hz : ∀ x, L x = 0 → Q x = 0) :
    GateAt Q ((N+5-(fiber L 0).card)/2) := by
  obtain ⟨T,ht,hgood⟩ := shift_exists (oddSet L) (hit (oddSet L))
    (fun _ => filter_subset _ _) (hit_small _)
  obtain ⟨H,hs⟩ := split_fibers L ht
  apply gate_from_rows L Q hz H
  intro u
  have he := sum_congr (s₁ := univ) rfl (fun v _ => piece_count L ht hs u v)
  have hsum : ∑ v, (fiber L v).card = N := by simpa using fiber_sum L univ
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,
    fiber_sum,hsum,sum_ite_eq',ite_eq_left (mem_univ _)] at he
  have hu (s : Finset V) : univ.filter (fun i => i ∈ s) = s := by ext; simp
  simp only [sum_boole,hu,Nat.cast_id] at he
  have := hgood u
  omega

end Mod6Statements.Design.FourParity
