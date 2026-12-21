import Mod6WeakOR.ActiveShiftReduction
import Mod6WeakOR.FourParity
import Mod6WeakOR.MultiParity
import Mod6WeakOR.PolarRankTwoComplete

/-!
# Hard shifts from a quadratic restriction

Suppose a cubic agrees with a quadratic R on a binary subspace W.
For a ∈ W the normalized derivative vanishes on W ∩ ker B_R(a, ·).
Pinning coordinate units in this latter kernel costs one linear equation
on a per unit. This gives a whole subspace of shifts inside Z ∪ S, even
when derivatives outside W have unbounded polar rank.
-/

open Finset
open scoped symmDiff

namespace Mod6Statements.QuadraticRestriction
open Design CoupledEquiv

variable {N k d m : ℕ}

/-- The crossing set uses the unrestricted origin degree. -/
def enlarged (q : Cubic N) (k : ℕ) : Set (Point N) :=
  {a | polyEval q a = 0 ∨
    (polyEval q a = 1 ∧ 2*k+2 ≤ originDegree (derivPoly q a))}

/-- Equality of the feasible sets holds even below the degree cap, and
continues to hold under any further constraint on the same P. -/
theorem separator_iff (q : Cubic N) (P : BoolPoly N d) (hd : d ≤ k) :
    OriginSep P q ↔ bpEval P 0 = 1 ∧
      ∀ a, a ≠ 0 → a ∈ enlarged q k → bpEval P a = 0 := by
  constructor
  · intro hp
    refine ⟨hp.1, ?_⟩
    rintro a ha (hz | ⟨_, h⟩)
    · exact (f3Sep_of_originSep hp).2 a ha hz
    · exact hard_shift_originDegree q ha (by omega) P hp
  · rintro ⟨h0,h⟩
    refine ⟨h0, fun a ha hz => h a ha (.inl ?_)⟩
    simpa [polyEval, bSupp_eq_quadSupport] using hz

/-- A gate supported on E gives a pointed measure by multiplying by the
alternating sign. The moment formula quantifies over all coordinate sets. -/
def Cover (E : Set (Point N)) (k : ℕ) : Prop :=
  ∃ d, d+k < N ∧ ∃ f ∈ low N d, f 0 ≠ 0 ∧ ∀ x, f x ≠ 0 → x ∈ E

theorem Cover.moments {E : Set (Point N)} (h : Cover E k) :
    ∃ μ : Idx N → ZMod 3, μ ∅ ≠ 0 ∧ (∀ s, μ s ≠ 0 → vec s ∈ E) ∧
      ∀ T : Idx N, T.card ≤ k → ∑ s, (if T ⊆ s then μ s else 0) = 0 := by
  obtain ⟨d, hd, f, hf, h0, hs⟩ := h
  refine ⟨fun s => (-1)^s.card * f (vec s), by simpa using h0, ?_, ?_⟩
  · exact fun s hn => hs _ (right_ne_zero_of_mul hn)
  intro T hT
  let g : Point N → ZMod 3 := fun x => if T ⊆ quadSupport x then 1 else 0
  have hg : g ∈ low N k := by
    refine Submodule.subset_span ⟨T, hT, fun x y hxy => ?_⟩
    have hiff : T ⊆ quadSupport x ↔ T ⊆ quadSupport y := by
      simp only [subset_iff, quadSupport, mem_filter, mem_univ, true_and]
      exact forall_congr' fun i => forall_congr' fun hi => by rw [hxy i hi]
    simp [g,hiff]
  have he := alt_zero (U := univ) (mixed_product hf hg) (by simpa using hd)
  simpa [alt, g, Pi.mul_apply, mul_ite] using he

private lemma gate_bound {E : Set (Point N)} {f : Point N → ZMod 3}
    (hf : f ∈ low N k) (h0 : f 0 ≠ 0) (hs : ∀ x, f x ≠ 0 → x ∈ E)
    (P : BoolPoly N d) (hp : bpEval P 0 = 1)
    (hz : ∀ x, x ≠ 0 → x ∈ E → bpEval P x = 0) : N ≤ d+k := by
  obtain ⟨G, rfl⟩ := low_representation hf
  apply boolPoly_delta_degree (bpMul P G)
  · rwa [bpEval_mul, hp, one_mul]
  intro x hx
  rw [bpEval_mul]
  by_cases hg : bpEval G x = 0
  · rw [hg, mul_zero]
  · exact mul_eq_zero_of_left (hz x hx (hs x hg)) _

theorem Cover.lower {q : Cubic N} (h : Cover (enlarged q k) k) :
    k < originDegree q := by
  obtain ⟨d, hd, f, hf, h0, hs⟩ := h
  obtain ⟨P, hp⟩ := originDegree_spec q
  by_contra! hle
  have hvan := (separator_iff q P hle).mp hp
  have := gate_bound hf h0 hs P hvan.1 hvan.2
  omega

lemma crossing (q : Cubic N) (a : Point N) (hn : 4*k+4 ≤ N)
    (hg : GateAt (polyEval (derivPoly q a)) (gateBudget N)) :
    a ∈ enlarged q k := by
  rcases zmod2_cases (polyEval q a) with hz | ho
  · exact .inl hz
  refine .inr ⟨ho, ?_⟩
  obtain ⟨f,hf,h0,hs⟩ := hg
  obtain ⟨P,hp⟩ := originDegree_spec (derivPoly q a)
  have hsup : ∀ x, f x ≠ 0 → x ∈ {x | polyEval (derivPoly q a) x = 0} :=
    fun x hx => by_contra fun h => hx (hs x h)
  have := gate_bound hf h0 hsup P hp.1 (f3Sep_of_originSep hp).2
  unfold gateBudget at this
  omega

/-- A single pin works for every second form M that kills it. For the
full parity L use the all-ones vector, forcing the 11 class to be even. -/
private lemma pin (L : Form N) :
    ∃ z : Point N, ∀ M : Form N, M z = 0 → GateAt (orTwo L M) (gateBudget N) := by
  by_cases h : ∃ i, L (Pi.single i 1) = 0
  · obtain ⟨i, hi⟩ := h
    refine ⟨Pi.single i 1, fun M hm => orTwo_within_budget L M ?_⟩
    intro hb
    have hp : 0 < (jointBits L M 0 0).card :=
      card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hi, hm⟩⟩
    exact hp.ne' hb.1
  push Not at h
  refine ⟨fun _ => 1, fun M hm => orTwo_within_budget L M ?_⟩
  rintro ⟨h00, hodd, h4⟩
  have h01 : jointBits L M 0 1 = ∅ := by ext i; simp [jointBits, h i]
  have h10 : jointBits M L 1 0 = ∅ := by ext i; simp [jointBits, h i]
  have h11 : jointBits M L 1 1 = jointBits L M 1 1 := by ext; simp [jointBits, and_comm]
  rw [joint_eval M L, h10, h11] at hm
  have he : ((jointBits L M 1 1).card : ZMod 2) = 0 := by simpa using hm
  have := Nat.even_iff.mp (ZMod.natCast_eq_zero_iff_even.mp he)
  have ht := columns_card L M
  simp only [columnOdd, h01, card_empty] at ht hodd
  omega

private lemma deriv_zero (q : Cubic N) (R : Quad N) (x a : Point N)
    (hx : polyEval q x = quadEval R x) (ha : polyEval q a = quadEval R a)
    (hxa : polyEval q (x+a) = quadEval R (x+a)) (hb : quadBilin R a x = 0) :
    polyEval (derivPoly q a) x = 0 := by
  rw [polyEval_derivPoly, hxa, hx, ha, quadEval_add, quadBilin_symm, hb, add_zero]
  exact (by decide : ∀ u v : ZMod 2, u+v+u+v = 0) _ _

/-- Arbitrary quadratic restriction to one binary hyperplane. -/
theorem hyperplane (q : Cubic N) (L : Form N) (R : Quad N)
    (h : ∀ x, L x = 0 → polyEval q x = quadEval R x) (hn : 4*k+4 ≤ N) :
    Cover (enlarged q k) k := by
  obtain ⟨z, hz⟩ := pin L
  obtain ⟨f,hf,h0,hs⟩ := hz (quadBilin R z) (quadBilin_self R z)
  refine ⟨gateBudget N, by unfold gateBudget; omega, f, hf, h0, fun a ha => ?_⟩
  have he : orTwo L (quadBilin R z) a = 0 := by_contra fun e => ha (hs a e)
  obtain ⟨hl, hb⟩ := (orTwo_eq_zero_iff _ _ _).mp he
  apply crossing q a hn
  apply gate_on_kernel (hz (quadBilin R a) ((quadBilin_symm R a z).trans hb))
  intro x hx
  obtain ⟨hlx, hbx⟩ := (orTwo_eq_zero_iff _ _ _).mp hx
  exact deriv_zero q R x a (h x hlx) (h a hl) (h _ (by rw [map_add, hlx, hl, add_zero])) hbx

/-- Number of subsets too large for a degree N-k-1 gate. -/
def tail (N k : ℕ) := ∑ j ∈ range (N+1), N.choose j * (if N ≤ j+k then 1 else 0)

private lemma bad_count (B : Idx N) :
    (univ.filter fun H : Idx N => N ≤ (H ∆ B).card+k).card ≤ tail N k := by
  let A := (univ : Idx N).powerset.filter fun H => N ≤ H.card+k
  have ha : A.card = tail N k := by
    unfold A
    rw [card_filter, sum_powerset_apply_card (x := (univ : Idx N))
      (fun j => if N ≤ j+k then (1:ℕ) else 0)]
    simp [tail]
  rw [← ha]
  apply card_le_card_of_injOn (fun H => H ∆ B)
  · exact fun H h => mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), (mem_filter.mp h).2⟩
  · intro H _ T _ he
    simpa only [symmDiff_symmDiff_cancel_right] using congrArg (· ∆ B) he

/-- A shift avoiding all the large Hamming tails simultaneously turns
the kernel indicator into a gate of degree strictly less than N-k. -/
theorem kernel_cover (L : Fin m → Form N) {E : Set (Point N)}
    (h : ∀ a, (∀ i, L i a = 0) → a ∈ E)
    (hs : 2^m * tail N k < 2^N) (hk : k < N) : Cover E k := by
  classical
  let A : Point N →ₗ[ZMod 2] Point m := LinearMap.pi L
  let bad := fun u => univ.filter fun H : Idx N => N ≤ (H ∆ MultiParity.row A u).card+k
  have hlt : (univ.biUnion bad).card < (univ : Finset (Idx N)).card := by
    apply lt_of_le_of_lt card_biUnion_le
    apply lt_of_le_of_lt (sum_le_card_nsmul _ _ (tail N k) (fun u _ => bad_count _))
    rw [card_univ, card_bool, smul_eq_mul, card_univ]
    simpa [Idx, Point] using hs
  obtain ⟨H,ht,hg⟩ := exists_mem_notMem_of_card_lt_card hlt
  have hd (u : Point m) : (H ∆ MultiParity.row A u).card ≤ N-k-1 := by
    have hnot : ¬ N ≤ (H ∆ MultiParity.row A u).card+k :=
      fun e => hg (mem_biUnion.mpr ⟨u,mem_univ _,mem_filter.mpr ⟨ht,e⟩⟩)
    omega
  obtain ⟨f,hf,h0,hf'⟩ := MultiParity.gate_from_rows A (fun a => if a ∈ E then 0 else 1)
    (fun a ha => ite_eq_left (h a fun i => congrFun ha i)) H hd
  refine ⟨N-k-1, by omega, f,hf,h0,fun a ha => ?_⟩
  by_contra he
  exact ha (hf' a (by simp [he]))

/-- The number of equations allowed by the Hamming tail bound at each size. -/
theorem tail_sizes :
    2^5 * tail 12 2 < 2^12 ∧ 2^6 * tail 16 3 < 2^16 ∧
    2^7 * tail 20 4 < 2^20 ∧ 2^8 * tail 24 5 < 2^24 ∧ 2^9 * tail 28 6 < 2^28 := by
  decide +kernel

/-- A cubic in m arbitrary linear forms plus an unrestricted quadratic.
The nonlinear summand cancels in every direction in the common kernel. -/
theorem linear_pullback (q : Cubic N) (L : Fin m → Form N) (R : Quad N)
    (g : Point m → ZMod 2) (hg : g 0 = 0)
    (h : ∀ x, polyEval q x = quadEval R x + g (fun i => L i x))
    (hn : 4*k+4 ≤ N) (hs : 2^m * tail N k < 2^N) :
    Cover (enlarged q k) k := by
  apply kernel_cover L _ hs (by omega)
  intro a ha
  apply crossing q a hn
  obtain ⟨z,hz⟩ := pin (quadBilin R a)
  apply gate_on_kernel (hz 0 rfl)
  intro x hx
  have hb := ((orTwo_eq_zero_iff _ _ _).mp hx).1
  have hxa : (fun i => L i (x+a)) = (fun i => L i x) := by
    funext i
    rw [map_add, ha, add_zero]
  rw [polyEval_derivPoly, h, h, h, hxa, show (fun i => L i a) = 0 from funext ha,
    hg, add_zero, quadEval_add, quadBilin_symm, hb, add_zero]
  exact (by decide : ∀ u v w : ZMod 2, u+v+w+(u+w)+v = 0) _ _ _

/-- Each pinned coordinate adds one equation on the shift. The derivative
gate only needs to work for forms vanishing at all pins. -/
private lemma pinned {r s : ℕ} (q : Cubic N) (L : Fin r → Form N) (R : Quad N)
    (h : ∀ x, (∀ j, L j x = 0) → polyEval q x = quadEval R x)
    (p : Fin s → Fin N)
    (hg : ∀ (M : Form N), (∀ i, M (Pi.single (p i) 1) = 0) →
      ∀ Q : Point N → ZMod 2, (∀ x, (∀ j, L j x = 0) → M x = 0 → Q x = 0) →
        GateAt Q (gateBudget N))
    (hn : 4*k+4 ≤ N) (hs : 2^(r+s) * tail N k < 2^N) :
    Cover (enlarged q k) k := by
  let B := fun i => quadBilin R (Pi.single (p i) 1)
  apply kernel_cover (Fin.append L B) _ hs (by omega)
  intro a ha
  have hl (i) : L i a = 0 := by simpa only [Fin.append_left] using ha (Fin.castAdd s i)
  have hb (i) : quadBilin R a (Pi.single (p i) 1) = 0 := by
    rw [quadBilin_symm]
    simpa only [Fin.append_right, B] using ha (Fin.natAdd r i)
  apply crossing q a hn
  apply hg (quadBilin R a) hb
  intro x hx hm
  exact deriv_zero q R x a (h x hx) (h a hl)
    (h _ fun i => by rw [map_add, hx, hl, add_zero]) hm

/-- Two equations with two common zero columns. -/
theorem two_forms (q : Cubic N) (L : Fin 2 → Form N) (R : Quad N)
    (h : ∀ x, (∀ j, L j x = 0) → polyEval q x = quadEval R x)
    (p : Fin 2 ↪ Fin N) (hp : ∀ i j, L j (Pi.single (p i) 1) = 0)
    (hn : 4*k+4 ≤ N) (hs : 2^4 * tail N k < 2^N) : Cover (enlarged q k) k := by
  refine pinned q L R h p ?_ hn hs
  intro M hm Q hQ
  let A : Fin 3 → Form N := Fin.cons M L
  have hcol (i) : p i ∈ typeSet A 0 := by
    refine mem_filter.mpr ⟨mem_univ _, funext ?_⟩
    intro j
    cases j using Fin.cases with
    | zero => exact hm i
    | succ j => exact hp i j
  exact three_parity_gate A Q (fun x hx => hQ x (fun j => hx j.succ) (hx 0))
    (.inl (one_lt_card.mpr ⟨_,hcol 0,_,hcol 1,p.injective.ne (by decide)⟩))

/-- Three equations with four common zero columns. The four-equation
derivative gate has cost at most floor((N+1)/2). -/
theorem three_forms (q : Cubic N) (L : Fin 3 → Form N) (R : Quad N)
    (h : ∀ x, (∀ j, L j x = 0) → polyEval q x = quadEval R x)
    (p : Fin 4 ↪ Fin N) (hp : ∀ i j, L j (Pi.single (p i) 1) = 0)
    (hn : 4*k+4 ≤ N) (hs : 2^7 * tail N k < 2^N) : Cover (enlarged q k) k := by
  refine pinned q L R h p ?_ hn hs
  intro M hm Q hQ
  let A : Point N →ₗ[ZMod 2] FourParity.V := LinearMap.pi (Fin.cons M L : Fin 4 → Form N)
  have hcol (i) : p i ∈ FourParity.fiber A 0 := by
    refine mem_filter.mpr ⟨mem_univ _, funext ?_⟩
    intro j
    cases j using Fin.cases with
    | zero => exact hm i
    | succ j => exact hp i j
  have hc : 4 ≤ (FourParity.fiber A 0).card := by
    simpa using card_le_card_of_injOn (s := univ) p (fun i _ => hcol i) p.injective.injOn
  have hg : ∀ x, A x = 0 → Q x = 0 :=
    fun x hx => hQ x (fun j => congrFun hx j.succ) (congrFun hx 0)
  exact gateAt_mono (by unfold gateBudget; omega) (FourParity.four_parity_gate A hg)

end Mod6Statements.QuadraticRestriction
