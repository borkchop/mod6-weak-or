import Mod6WeakOR.FanoTwo

open Finset

namespace Mod6Statements.Design

/-! Coordinate structure of a cubic derivative, at arbitrary polar rank.

`a` lies in the radical of `Q_a` and `Q_a(a) = 0`, so the polar rank is
even and at most `2 * ((N - 1) / 2)`. On twelve bits that ceiling is 10:
a rank-12 quadratic is not a cubic derivative.

On any three independent shifts the coefficient of a coordinate pair is a
linear form on `F₂³`, hence the pair occurs in 0 or 4 of the seven
quadratics. The seven edge counts add up to at most `4 * Nat.choose N 2`
(at most 264 when `N = 12`).

A binary function has a ternary gate of degree equal to its number of live
coordinates, so a costly derivative uses more than `gateBudget N`
coordinates. An affine derivative, whose polar form vanishes, is never
costly. These facts do not by themselves exclude a costly Fano plane. -/

variable {N : ℕ} {q : Point N → ZMod 2}

noncomputable section
open scoped Classical

lemma z2_self (u : ZMod 2) : u + u = 0 := by
  revert u; decide

lemma z2_eq_of_add (u v : ZMod 2) (h : u + v = 0) : u = v := by
  revert u v; decide

def zeroGate (q : Point N → ZMod 2) : Point N → ZMod 3 :=
  fun x => if q x = 0 then 1 else 0

/-- Coordinates whose unit vector is not a period. -/
def liveCoords (q : Point N → ZMod 2) : Idx N :=
  univ.filter fun i => Pi.single i (1 : ZMod 2) ∉ periods q

lemma period_of_not_live {i : Fin N} (hi : i ∉ liveCoords q) :
    ∀ x, q (x + Pi.single i 1) = q x := by
  have hper : Pi.single i (1 : ZMod 2) ∈ periods q := by
    contrapose! hi
    simp [liveCoords, hi]
  exact hper

lemma vec_insert {i : Fin N} {s : Idx N} (his : i ∉ s) :
    vec (insert i s) = vec s + Pi.single i 1 := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp [vec, his, mem_insert, Pi.single_eq_same]
  · simp [vec, hj, mem_insert, Pi.single_eq_of_ne hj]

lemma zeroGate_period {i : Fin N} (h : ∀ x, q (x + Pi.single i 1) = q x) :
    ∀ x, zeroGate q (x + Pi.single i 1) = zeroGate q x := by
  intro x
  simp [zeroGate, h x]

lemma mob_of_period {g : Point N → ZMod 3} {i : Fin N}
    (hg : ∀ x, g (x + Pi.single i 1) = g x) {T : Idx N} (hi : i ∈ T) :
    mob (fun s => g (vec s)) T = 0 := by
  rw [show T = insert i (T.erase i) from (insert_erase hi).symm]
  rw [mob_insert _ (notMem_erase i T)]
  unfold mob
  apply sum_eq_zero
  intro s _
  by_cases his : i ∈ s
  · simp [insert_eq_of_mem his]
  · dsimp
    rw [vec_insert his, hg]
    simp

lemma zeroGate_low : zeroGate q ∈ low N (liveCoords q).card := by
  apply low_of_mob
  intro T hT
  have hns : ¬ T ⊆ liveCoords q := fun hs =>
    Nat.not_lt_of_le (card_le_card hs) hT
  obtain ⟨i, hiT, hiL⟩ := not_subset.mp hns
  exact mob_of_period (zeroGate_period (period_of_not_live hiL)) hiT

lemma gateAt_mono_rank {k m : ℕ} (hk : k ≤ m) {f : Point N → ZMod 2}
    (hg : GateAt f k) : GateAt f m := by
  obtain ⟨g, hg, h0, hz⟩ := hg
  have hm : low N k ≤ low N m := by
    apply Submodule.span_mono
    rintro u ⟨U, hU, he⟩
    exact ⟨U, hU.trans hk, he⟩
  exact ⟨g, hm hg, h0, hz⟩

/-- A binary function vanishing at the origin has a ternary gate whose
degree is the number of coordinates that actually move it. -/
theorem gate_of_live_coords (h0 : q 0 = 0) :
    GateAt q (liveCoords q).card := by
  refine ⟨zeroGate q, zeroGate_low, ?_, ?_⟩
  · simpa [zeroGate, h0] using one_ne_zero
  intro x hx
  simpa [zeroGate, hx]

/-- An expensive derivative depends on more coordinates than the gate budget. -/
theorem costly_live_coords (h0 : q 0 = 0) {a : Point N} (hc : Costly q a) :
    gateBudget N < (liveCoords (polarD q a)).card := by
  by_contra hlt
  exact hc.2 (gateAt_mono_rank (Nat.le_of_not_lt hlt)
    (gate_of_live_coords (polarD_origin h0 a)))

/-! Vanishing polar form: the derivative is linear and the parity gate fits. -/

theorem bilinear_vanishing_gate (hq : DegLE 3 q) (h0 : q 0 = 0) (a : Point N)
    (hB : ∀ x y, T3 q a x y = 0) :
    GateAt (polarD q a) (gateBudget N) := by
  have hadd : ∀ x y, polarD q a (x + y) = polarD q a x + polarD q a y := by
    intro x y
    have h := polarD_second h0 a y x
    rw [hB y x] at h
    exact (by decide : ∀ u v w : ZMod 2, u + v + w = 0 → u = v + w) _ _ _ h
  have hlin : ∀ x, polarD q a x =
      ∑ i, x i * polarD q a (Pi.single i 1) := by
    intro x
    have hsum : ∀ s : Idx N,
        polarD q a (∑ i ∈ s, x i • (Pi.single i 1 : Point N)) =
        ∑ i ∈ s, x i * polarD q a (Pi.single i 1) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        rw [sum_empty]
        exact polarD_origin h0 a
      | @insert i s hi ih =>
        rw [sum_insert hi, sum_insert hi, hadd, ih]
        rcases zmod2_cases (x i) with ht | ht
        · rw [ht, zero_smul, zero_mul, polarD_origin h0 a, zero_add]
        · have hsm : (1 : ZMod 2) • (Pi.single i (1 : ZMod 2)) = Pi.single i 1 :=
            one_smul _ _
          have hmu : (1 : ZMod 2) * polarD q a (Pi.single i 1) =
              polarD q a (Pi.single i 1) := one_mul _
          rw [ht, hsm, hmu]
    conv_lhs => rw [pi_eq_sum_single x]
    exact hsum univ
  let T : Idx N := univ.filter fun i => polarD q a (Pi.single i 1) ≠ 0
  obtain ⟨g, hg, hg0, hgz⟩ := parity_gate T
  have hdeg : (T.card + 1) / 2 ≤ gateBudget N := by
    have hcard : T.card ≤ N := by simpa using card_le_univ T
    unfold gateBudget
    omega
  have hm : low N ((T.card + 1) / 2) ≤ low N (gateBudget N) := by
    apply Submodule.span_mono
    rintro f ⟨U, hU, he⟩
    exact ⟨U, hU.trans hdeg, he⟩
  refine ⟨g, hm hg, hg0, fun x hx => ?_⟩
  have hsplit : ∑ i, x i * polarD q a (Pi.single i 1) = ∑ i ∈ T, x i := by
    have hsub : ∑ i ∈ T, x i * polarD q a (Pi.single i 1) =
        ∑ i, x i * polarD q a (Pi.single i 1) := by
      refine sum_subset (subset_univ T) ?_
      intro i _ hi
      have h0i : polarD q a (Pi.single i 1) = 0 := by
        by_contra hne
        exact hi (by simp [T, hne])
      simp [h0i]
    rw [← hsub]
    apply sum_congr rfl
    intro i hi
    have h1 : polarD q a (Pi.single i 1) = 1 :=
      (zmod2_cases _).resolve_left (mem_filter.mp hi).2
    simp [h1]
  have hne : (∑ i ∈ T, x i) ≠ 0 := by
    intro hsum
    apply hx
    rw [hlin x, hsplit, hsum]
  exact hgz x hne

/-! Sum of the seven formal derivatives on a three-dimensional parallelepiped.
Repeated vertices cancel in characteristic two, so the generators need not
be independent. -/

def planeCube (q : Point N → ZMod 2) (a b c x : Point N) : ZMod 2 :=
  q (((x + c) + b) + a) + q ((x + c) + b) + q ((x + c) + a) + q (x + c) +
    q ((x + b) + a) + q (x + b) + q (x + a) + q x

lemma planeCube_third (q : Point N → ZMod 2) (a b c x : Point N) :
    planeCube q a b c x = dd c (dd b (dd a q)) x := by
  simp only [planeCube, dd, show ∀ u v : ZMod 2, u - v = u + v by decide]
  abel

lemma planeCube_shifts (q : Point N → ZMod 2) (a b c x : Point N) :
    planeCube q a b c x =
      q x + q (x + a) + q (x + b) + q (x + (b + a)) + q (x + c) +
        q (x + (c + a)) + q (x + (c + b)) + q (x + (c + b + a)) := by
  have h1 : q (x + (b + a)) = q ((x + b) + a) := congrArg q (by abel)
  have h2 : q (x + (c + a)) = q ((x + c) + a) := congrArg q (by abel)
  have h3 : q (x + (c + b)) = q ((x + c) + b) := congrArg q (by abel)
  have h4 : q (x + (c + b + a)) = q (((x + c) + b) + a) := congrArg q (by abel)
  simp only [planeCube, h1, h2, h3, h4]
  abel

lemma third_const (hq : DegLE 3 q) (a b c x y : Point N) :
    dd c (dd b (dd a q)) x = dd c (dd b (dd a q)) y :=
  hq a b c x y

lemma planeCube_const (hq : DegLE 3 q) (a b c x : Point N) :
    planeCube q a b c x = planeCube q a b c 0 := by
  rw [planeCube_third, planeCube_third, third_const hq]

set_option maxHeartbeats 8000000

/-- The seven normalized derivatives on the parallelepiped sum to zero. -/
private lemma seven_cancel
    (qx xa xb xab xc xac xbc xabc qa qb qab qc qac qbc qabc q0 : ZMod 2)
    (hcube : qx + xa + xb + xab + xc + xac + xbc + xabc =
      q0 + qa + qb + qab + qc + qac + qbc + qabc)
    (h0 : q0 = 0) :
    (xa + qx + qa) + (xb + qx + qb) + (xab + qx + qab) + (xc + qx + qc) +
      (xac + qx + qac) + (xbc + qx + qbc) + (xabc + qx + qabc) = 0 := by
  subst h0
  revert qx xa xb xab xc xac xbc xabc qa qb qab qc qac qbc qabc
  decide

theorem fano_derivative_sum (h0 : q 0 = 0) (hq : DegLE 3 q) (a b c x : Point N) :
    polarD q a x + polarD q b x + polarD q (b + a) x + polarD q c x +
      polarD q (c + a) x + polarD q (c + b) x + polarD q (c + b + a) x = 0 := by
  have hcube := planeCube_const hq a b c x
  have hx := planeCube_shifts q a b c x
  have hzero := planeCube_shifts q a b c 0
  simp only [zero_add] at hzero
  simp only [polarD]
  refine seven_cancel (q x) (q (x + a)) (q (x + b)) (q (x + (b + a)))
    (q (x + c)) (q (x + (c + a))) (q (x + (c + b))) (q (x + (c + b + a)))
    (q a) (q b) (q (b + a)) (q c) (q (c + a)) (q (c + b)) (q (c + b + a)) (q 0) ?_ h0
  rw [← hx, ← hzero, hcube]

/-! Three independent shifts, enumerated by coefficient triples. -/

def Independent3 (a b c : Point N) : Prop :=
  a ≠ 0 ∧ b ≠ 0 ∧ a + b ≠ 0 ∧ c ≠ 0 ∧ a + c ≠ 0 ∧ b + c ≠ 0 ∧ a + b + c ≠ 0

abbrev Trip := ZMod 2 × ZMod 2 × ZMod 2

def spanPt (a b c : Point N) (t : Trip) : Point N :=
  t.1 • a + t.2.1 • b + t.2.2 • c

def fanoShifts (a b c : Point N) : Finset (Point N) :=
  ((univ : Finset Trip).filter fun t => t ≠ 0).image (spanPt a b c)

lemma combo_ne (h : Independent3 a b c) {c0 c1 c2 : ZMod 2}
    (hne : ¬ (c0 = 0 ∧ c1 = 0 ∧ c2 = 0)) :
    c0 • a + c1 • b + c2 • c ≠ 0 := by
  obtain ⟨ha, hb, hab, hc, hac, hbc, habc⟩ := h
  rcases zmod2_cases c0 with h0 | h0 <;>
    rcases zmod2_cases c1 with h1 | h1 <;>
    rcases zmod2_cases c2 with h2 | h2
  · simp [h0, h1, h2] at hne
  · simp [h0, h1, h2, zero_smul, one_smul, hc]
  · simp [h0, h1, h2, zero_smul, one_smul, hb]
  · simp [h0, h1, h2, zero_smul, one_smul, hbc]
  · simp [h0, h1, h2, zero_smul, one_smul, ha]
  · simp [h0, h1, h2, zero_smul, one_smul, hac]
  · simp [h0, h1, h2, zero_smul, one_smul, hab]
  · simp [h0, h1, h2, zero_smul, one_smul, habc]

lemma spanPt_inj (h : Independent3 a b c) : Function.Injective (spanPt a b c) := by
  intro t s he
  have hsum : spanPt a b c t + spanPt a b c s = 0 := by
    rw [he]
    exact bit_cancel _
  have hcoeff :
      (t.1 + s.1) • a + (t.2.1 + s.2.1) • b + (t.2.2 + s.2.2) • c = 0 := by
    simpa [spanPt, add_smul, add_assoc, add_left_comm, add_comm] using hsum
  have hzero : t.1 + s.1 = 0 ∧ t.2.1 + s.2.1 = 0 ∧ t.2.2 + s.2.2 = 0 := by
    by_contra hne
    exact combo_ne h hne hcoeff
  ext
  · exact z2_eq_of_add _ _ hzero.1
  · exact z2_eq_of_add _ _ hzero.2.1
  · exact z2_eq_of_add _ _ hzero.2.2

lemma T3_spanPt (hq : DegLE 3 q) (a b c : Point N) (t : Trip) (u w : Point N) :
    T3 q (spanPt a b c t) u w =
      t.1 * T3 q a u w + t.2.1 * T3 q b u w + t.2.2 * T3 q c u w := by
  rw [spanPt, T3_add1 hq, T3_add1 hq, T3_smul1, T3_smul1, T3_smul1]

lemma linear_count (p0 p1 p2 : ZMod 2) :
    ((univ : Finset Trip).filter fun t =>
      t.1 * p0 + t.2.1 * p1 + t.2.2 * p2 = 1).card =
      if p0 = 0 ∧ p1 = 0 ∧ p2 = 0 then 0 else 4 := by
  revert p0 p1 p2
  decide

/-- A coordinate coefficient, read along the plane, is a linear form on
`F₂³`. The pair therefore occurs in 0 or 4 of the seven quadratics. -/
theorem fano_pair_multiplicity (hq : DegLE 3 q) (h : Independent3 a b c)
    (u w : Point N) :
    ((fanoShifts a b c).filter fun v => T3 q v u w = 1).card =
      if T3 q a u w = 0 ∧ T3 q b u w = 0 ∧ T3 q c u w = 0 then 0 else 4 := by
  let L : Trip → ZMod 2 := fun t =>
    t.1 * T3 q a u w + t.2.1 * T3 q b u w + t.2.2 * T3 q c u w
  have hL (t : Trip) : T3 q (spanPt a b c t) u w = L t := by
    simpa [L] using T3_spanPt hq a b c t u w
  have hzero : L 0 = 0 := by simp [L]
  have hsrc : ((univ.filter fun t : Trip => t ≠ 0).filter fun t => L t = 1) =
      univ.filter fun t : Trip => L t = 1 := by
    ext t
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨_, ht⟩
      exact ht
    · intro ht
      refine ⟨?_, ht⟩
      intro hz
      have hL0 : L t = 0 := by rw [hz]; exact hzero
      exact one_ne_zero (ht.symm.trans hL0)
  have him : ((fanoShifts a b c).filter fun v => T3 q v u w = 1) =
      ((univ.filter fun t : Trip => t ≠ 0).filter fun t => L t = 1).image
        (spanPt a b c) := by
    ext v
    simp only [fanoShifts, mem_filter, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨⟨t, ht0, rfl⟩, hv⟩
      exact ⟨t, ⟨ht0, by rwa [hL] at hv⟩, rfl⟩
    · rintro ⟨t, ⟨ht0, htL⟩, rfl⟩
      exact ⟨⟨t, ht0, rfl⟩, by rwa [hL]⟩
  rw [him, card_image_of_injective _ (spanPt_inj h), hsrc]
  simpa [L] using linear_count (T3 q a u w) (T3 q b u w) (T3 q c u w)

def upperPairs (N : ℕ) : Finset (Fin N × Fin N) :=
  univ.filter fun p => p.1.val < p.2.val

def derivPairs (q : Point N → ZMod 2) (v : Point N) : Finset (Fin N × Fin N) :=
  (upperPairs N).filter fun p =>
    T3 q v (Pi.single p.1 1) (Pi.single p.2 1) = 1

lemma upperPairs_choose : (upperPairs N).card ≤ Nat.choose N 2 := by
  classical
  let φ : Fin N × Fin N → Finset (Fin N) := fun p => {p.1, p.2}
  have hle := card_le_card_of_injOn (s := upperPairs N) (t := univ.powersetCard 2) φ
    (fun p hp => by
      rw [Finset.mem_coe, mem_powersetCard]
      have hlt := (mem_filter.mp hp).2
      have hne : p.1 ≠ p.2 := by
        intro he
        exact (lt_irrefl _ (he ▸ hlt)).elim
      exact ⟨subset_univ _, card_pair hne⟩)
    (fun p hp r hr he => by
      have hp' := (mem_filter.mp hp).2
      have hr' := (mem_filter.mp hr).2
      have h1 : p.1 ∈ φ r := by
        have : p.1 ∈ φ p := by simp [φ]
        rwa [he] at this
      have h2 : p.2 ∈ φ r := by
        have : p.2 ∈ φ p := by simp [φ]
        rwa [he] at this
      simp only [φ, mem_insert, mem_singleton] at h1 h2
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact (lt_irrefl _ ((h1.trans h2.symm) ▸ hp')).elim
      · exact Prod.ext h1 h2
      · have hrev : r.2.val < r.1.val := by simpa [h1, h2] using hp'
        exact (lt_irrefl _ (lt_trans hrev hr')).elim
      · exact (lt_irrefl _ ((h1.trans h2.symm) ▸ hp')).elim)
  simpa [card_powersetCard, card_univ, Fintype.card_fin] using hle

private lemma card_filter_sum {α : Type} [DecidableEq α] (s : Finset α) (p : α → Prop)
    [DecidablePred p] :
    (s.filter p).card = ∑ x ∈ s, if p x then 1 else 0 := by
  rw [card_eq_sum_ones, sum_filter]

theorem fano_edge_sum (hq : DegLE 3 q) (h : Independent3 a b c) :
    ∑ v ∈ fanoShifts a b c, (derivPairs q v).card =
      4 * ((upperPairs N).filter fun p =>
        ¬ (T3 q a (Pi.single p.1 1) (Pi.single p.2 1) = 0 ∧
            T3 q b (Pi.single p.1 1) (Pi.single p.2 1) = 0 ∧
            T3 q c (Pi.single p.1 1) (Pi.single p.2 1) = 0)).card := by
  classical
  let C : Point N → Fin N × Fin N → Prop := fun v p =>
    T3 q v (Pi.single p.1 1) (Pi.single p.2 1) = 1
  have hpairs : ∀ v, derivPairs q v = (upperPairs N).filter fun p => C v p := by
    intro v
    rfl
  have hswap :
      ∑ v ∈ fanoShifts a b c, ((upperPairs N).filter fun p => C v p).card =
      ∑ p ∈ upperPairs N, ((fanoShifts a b c).filter fun v => C v p).card := by
    simp_rw [card_filter_sum]
    exact sum_comm
  have hcard : ∑ v ∈ fanoShifts a b c, (derivPairs q v).card =
      ∑ v ∈ fanoShifts a b c, ((upperPairs N).filter fun p => C v p).card := by
    apply sum_congr rfl
    intro v _
    rw [hpairs]
  rw [hcard, hswap]
  have hrhs : 4 * ((upperPairs N).filter fun p =>
      ¬ (T3 q a (Pi.single p.1 1) (Pi.single p.2 1) = 0 ∧
          T3 q b (Pi.single p.1 1) (Pi.single p.2 1) = 0 ∧
          T3 q c (Pi.single p.1 1) (Pi.single p.2 1) = 0)).card =
      ∑ p ∈ upperPairs N, (if T3 q a (Pi.single p.1 1) (Pi.single p.2 1) = 0 ∧
          T3 q b (Pi.single p.1 1) (Pi.single p.2 1) = 0 ∧
          T3 q c (Pi.single p.1 1) (Pi.single p.2 1) = 0 then 0 else 4) := by
    rw [card_filter_sum, mul_sum]
    refine sum_congr rfl ?_
    intro p _
    by_cases ht : T3 q a (Pi.single p.1 1) (Pi.single p.2 1) = 0 ∧
        T3 q b (Pi.single p.1 1) (Pi.single p.2 1) = 0 ∧
        T3 q c (Pi.single p.1 1) (Pi.single p.2 1) = 0
    · simp [ht]
    · simp [ht]
  rw [hrhs]
  refine sum_congr rfl ?_
  intro p _
  rw [fano_pair_multiplicity hq h (Pi.single p.1 1) (Pi.single p.2 1)]

/-- Four copies of each active pair. The average over the seven derivatives
is at most `(4/7) * C(N, 2)`. -/
theorem fano_edge_sum_le (hq : DegLE 3 q) (h : Independent3 a b c) :
    ∑ v ∈ fanoShifts a b c, (derivPairs q v).card ≤ 4 * Nat.choose N 2 := by
  rw [fano_edge_sum hq h]
  have hle : ((upperPairs N).filter fun p =>
      ¬ (T3 q a (Pi.single p.1 1) (Pi.single p.2 1) = 0 ∧
          T3 q b (Pi.single p.1 1) (Pi.single p.2 1) = 0 ∧
          T3 q c (Pi.single p.1 1) (Pi.single p.2 1) = 0)).card ≤
      (upperPairs N).card := card_filter_le _ _
  exact (Nat.mul_le_mul_left 4 hle).trans (Nat.mul_le_mul_left 4 upperPairs_choose)

/-- At twelve bits the seven derivatives carry at most 264 edges in total. -/
theorem fano_edge_sum_twelve {q12 : Point 12 → ZMod 2} (hq : DegLE 3 q12)
    {a b c : Point 12} (h : Independent3 a b c) :
    ∑ v ∈ fanoShifts a b c, (derivPairs q12 v).card ≤ 264 := by
  have hle := fano_edge_sum_le hq h
  have hnum : 4 * Nat.choose 12 2 = 264 := by decide
  rwa [hnum] at hle

/-! Polar rank. `a` lies in the radical, so the rank is at most `N - 1`.
An alternating form has even rank, and the largest even integer at most
`N - 1` is `2 * ((N - 1) / 2)`. -/

variable {M : Type} [AddCommGroup M] [Module (ZMod 2) M]

lemma mod_dup (v : M) : v + v = 0 := by
  rw [← one_smul (ZMod 2) v, ← one_smul (ZMod 2) v, ← add_smul]
  simp [show (1 + 1 : ZMod 2) = 0 by decide]

def bilinRadical (B : LinearMap.BilinForm (ZMod 2) M) : Submodule (ZMod 2) M where
  carrier := {x | ∀ y, B x y = 0}
  zero_mem' := by intro y; simp
  add_mem' := by
    intro x y hx hy z
    rw [map_add, LinearMap.add_apply]
    simp [hx z, hy z]
  smul_mem' := by
    intro c x hx y
    rw [map_smul, LinearMap.smul_apply]
    rcases zmod2_cases c with hc | hc
    · simp [hc]
    · simpa [hc] using hx y

def bilinRight (B : LinearMap.BilinForm (ZMod 2) M) (S : Submodule (ZMod 2) M) :
    Submodule (ZMod 2) M where
  carrier := {x | ∀ y ∈ S, B x y = 0}
  zero_mem' := by intro y _; simp
  add_mem' := by
    intro x y hx hy z hz
    rw [map_add, LinearMap.add_apply]
    simp [hx z hz, hy z hz]
  smul_mem' := by
    intro c x hx y hy
    rw [map_smul, LinearMap.smul_apply]
    rcases zmod2_cases c with hc | hc
    · simp [hc]
    · simpa [hc] using hx y hy

def bilinRestrict (B : LinearMap.BilinForm (ZMod 2) M) (W : Submodule (ZMod 2) M) :
    LinearMap.BilinForm (ZMod 2) W :=
  LinearMap.mk₂ (ZMod 2) (fun x y => B x.1 y.1)
    (fun x1 x2 y => by
      simpa using congrArg (· y.1) (map_add B x1.1 x2.1))
    (fun c x y => by
      simpa using congrArg (· y.1) (map_smul B c x.1))
    (fun x y1 y2 => by simpa using map_add (B x.1) y1.1 y2.1)
    (fun c x y => by simpa using map_smul (B x.1) c y.1)

lemma even_bounded {r n : ℕ} (he : Even r) (hr : r ≤ n) : r ≤ 2 * (n / 2) := by
  obtain ⟨k, hk⟩ := he
  omega

def shiftBilin (hq : DegLE 3 q) (a : Point N) : LinearMap.BilinForm (ZMod 2) (Point N) :=
  LinearMap.mk₂ (ZMod 2) (fun x y => T3 q a x y)
    (fun x1 x2 y => T3_add2 hq a x1 x2 y)
    (fun c x y => by rw [T3_smul2 c a x y]; rfl)
    (fun x y1 y2 => T3_add3 hq a x y1 y2)
    (fun c x y => by rw [T3_smul3 c a x y]; rfl)

lemma shiftBilin_self (hq : DegLE 3 q) (a x : Point N) : shiftBilin hq a x x = 0 := by
  simp [shiftBilin, T3_cycle q a x x, T3_self12]

lemma shiftBilin_symm (hq : DegLE 3 q) (a x y : Point N) :
    shiftBilin hq a x y = shiftBilin hq a y x := by
  simp [shiftBilin, T3_symm23 q a x y]

lemma shift_in_radical (hq : DegLE 3 q) (a : Point N) :
    a ∈ bilinRadical (shiftBilin hq a) := by
  intro y
  simp [bilinRadical, shiftBilin, T3_self12]

private lemma finrank_span_singleton (a : Point N) (ha : a ≠ 0) :
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {a}) = 1 := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let φ : ZMod 2 →ₗ[ZMod 2] Submodule.span (ZMod 2) {a} :=
    { toFun := fun c => ⟨c • a, Submodule.smul_mem _ c (Submodule.mem_span_singleton_self a)⟩
      map_add' := by
        intro c1 c2
        apply Subtype.ext
        simp [add_smul]
      map_smul' := by
        intro c1 c2
        apply Subtype.ext
        simp [mul_smul] }
  have hinj : Function.Injective φ := by
    intro c1 c2 h
    have he : c1 • a = c2 • a := congrArg Subtype.val h
    have hz : (c1 + c2) • a = 0 := by
      rw [add_smul, he]
      exact bit_cancel _
    rcases zmod2_cases (c1 + c2) with h0 | h1
    · exact z2_eq_of_add _ _ h0
    · rw [h1, one_smul] at hz
      exact (ha hz).elim
  have hsurj : Function.Surjective φ := by
    intro ⟨x, hx⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    exact ⟨c, Subtype.ext rfl⟩
  have hfin := LinearEquiv.finrank_eq (LinearEquiv.ofBijective φ ⟨hinj, hsurj⟩)
  simpa [Module.finrank_self] using hfin.symm

private lemma alt_even_rank {M : Type} [AddCommGroup M] [Module (ZMod 2) M]
    [FiniteDimensional (ZMod 2) M] (B : LinearMap.BilinForm (ZMod 2) M)
    (halt : ∀ x, B x x = 0) (hsym : ∀ x y, B x y = B y x) :
    Even (Module.finrank (ZMod 2) M - Module.finrank (ZMod 2) (bilinRadical B)) := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  generalize hn : Module.finrank (ZMod 2) M = n
  induction n using Nat.strong_induction_on generalizing M with | _ n ih =>
    by_cases hpair : ∃ x y, B x y = 1
    · obtain ⟨x, y, hxy⟩ := hpair
      have hyx : B y x = 1 := by rw [← hsym x y]; exact hxy
      have hind : ∀ p r : ZMod 2, p • x + r • y = 0 → p = 0 ∧ r = 0 := by
        intro p r hz
        have hp : B (p • x + r • y) y = p := by
          rw [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
            map_smul, LinearMap.smul_apply]
          simp [halt y, hxy]
        have hr : B (p • x + r • y) x = r := by
          rw [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
            map_smul, LinearMap.smul_apply]
          simp [halt x, hyx]
        rw [hz] at hp hr
        simp only [map_zero, LinearMap.zero_apply] at hp hr
        exact ⟨hp.symm, hr.symm⟩
      let S : Submodule (ZMod 2) M := Submodule.span (ZMod 2) {x, y}
      have hex : ∀ z ∈ S, ∃ p r : ZMod 2, z = p • x + r • y := by
        intro z hz
        induction hz using Submodule.span_induction with
        | mem z hz =>
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
          rcases hz with rfl | rfl
          · exact ⟨1, 0, by simp⟩
          · exact ⟨0, 1, by simp⟩
        | zero => exact ⟨0, 0, by simp⟩
        | add u v _ _ ihu ihv =>
          obtain ⟨p1, r1, rfl⟩ := ihu
          obtain ⟨p2, r2, rfl⟩ := ihv
          exact ⟨p1 + p2, r1 + r2, by simp [add_smul, add_assoc, add_left_comm, add_comm]⟩
        | smul c u _ ihu =>
          obtain ⟨p, r, rfl⟩ := ihu
          exact ⟨c * p, c * r, by simp [mul_smul, smul_add]⟩
      let ψ : ZMod 2 × ZMod 2 →ₗ[ZMod 2] S :=
        { toFun := fun t => ⟨t.1 • x + t.2 • y, by
            exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
              (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))⟩
          map_add' := by intro t1 t2; ext; simp [add_smul, add_assoc, add_left_comm, add_comm]
          map_smul' := by intro c t; ext; simp [mul_smul, smul_add] }
      have hbij : Function.Bijective ψ := by
        constructor
        · intro t1 t2 h
          have he : t1.1 • x + t1.2 • y = t2.1 • x + t2.2 • y := congrArg Subtype.val h
          have hz : (t1.1 + t2.1) • x + (t1.2 + t2.2) • y = 0 := by
            have hplus : (t1.1 • x + t1.2 • y) + (t2.1 • x + t2.2 • y) = 0 := by
              rw [he]
              exact mod_dup _
            simpa [add_smul, add_assoc, add_left_comm, add_comm] using hplus
          obtain ⟨hp, hr⟩ := hind _ _ hz
          ext
          · exact z2_eq_of_add _ _ hp
          · exact z2_eq_of_add _ _ hr
        · intro ⟨z, hz⟩
          obtain ⟨p, r, hzpr⟩ := hex z hz
          refine ⟨(p, r), Subtype.ext ?_⟩
          exact hzpr.symm
      have hS : Module.finrank (ZMod 2) S = 2 := by
        have hfin := LinearEquiv.finrank_eq (LinearEquiv.ofBijective ψ hbij)
        have hprod : Module.finrank (ZMod 2) (ZMod 2 × ZMod 2) = 2 := by
          simp [Module.finrank_prod, Module.finrank_self]
        exact hfin.symm.trans hprod
      let W : Submodule (ZMod 2) M := bilinRight B S
      have hinf : S ⊓ W = ⊥ := by
        rw [eq_bot_iff]
        intro z hz
        obtain ⟨hzS, hzW⟩ := Submodule.mem_inf.mp hz
        obtain ⟨p, r, rfl⟩ := hex z hzS
        have hx0 : B (p • x + r • y) x = 0 := hzW x (Submodule.subset_span (by simp))
        have hy0 : B (p • x + r • y) y = 0 := hzW y (Submodule.subset_span (by simp))
        have hr0 : r = 0 := by
          have hr' : B (p • x + r • y) x = r := by
            rw [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
              map_smul, LinearMap.smul_apply]
            simp [halt x, hyx]
          exact hr'.symm.trans hx0
        have hp0 : p = 0 := by
          have hp' : B (p • x + r • y) y = p := by
            rw [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
              map_smul, LinearMap.smul_apply]
            simp [halt y, hxy]
          exact hp'.symm.trans hy0
        simp [hp0, hr0]
      have hsup : S ⊔ W = ⊤ := by
        rw [eq_top_iff]
        intro z _
        refine Submodule.mem_sup.mpr ?_
        let p : ZMod 2 := B y z
        let r : ZMod 2 := B x z
        have hcorr : z + p • x + r • y ∈ W := by
          intro s hs
          obtain ⟨p', r', rfl⟩ := hex s hs
          have hx0 : B (z + p • x + r • y) x = 0 := by
            rw [map_add, LinearMap.add_apply, map_add, LinearMap.add_apply,
              map_smul, LinearMap.smul_apply, map_smul, LinearMap.smul_apply]
            simp [halt x, hyx, hsym z x]
            exact z2_self _
          have hy0 : B (z + p • x + r • y) y = 0 := by
            rw [map_add, LinearMap.add_apply, map_add, LinearMap.add_apply,
              map_smul, LinearMap.smul_apply, map_smul, LinearMap.smul_apply]
            simp [halt y, hxy, hsym z y]
            exact z2_self _
          rw [map_add (B (z + p • x + r • y)),
            map_smul (B (z + p • x + r • y)) p' x,
            map_smul (B (z + p • x + r • y)) r' y, hx0, hy0]
          simp
        refine ⟨p • x + r • y, ?_, z + p • x + r • y, hcorr, ?_⟩
        · exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
            (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        · show (p • x + r • y) + (z + p • x + r • y) = z
          abel_nf
          simp [two_nsmul, two_zsmul, mod_dup, zero_add, add_zero]
      have hdim := Submodule.finrank_sup_add_finrank_inf_eq S W
      rw [hsup, hinf] at hdim
      simp only [finrank_top, finrank_bot, hS, hn, add_zero] at hdim
      have hW : Module.finrank (ZMod 2) W = n - 2 := by omega
      have hsub : bilinRadical B =
          (bilinRadical (bilinRestrict B W)).map W.subtype := by
        ext v
        constructor
        · intro hv
          have hvW : v ∈ W := fun s _ => hv s
          exact ⟨⟨v, hvW⟩, fun y => hv y.1, rfl⟩
        · rintro ⟨w, hw, rfl⟩
          intro z
          have hz : z ∈ S ⊔ W := by rw [hsup]; exact Submodule.mem_top
          obtain ⟨s, hs, w', hw', hz⟩ := Submodule.mem_sup.mp hz
          rw [← hz, map_add (B (W.subtype w))]
          have hs0 : B (W.subtype w) s = 0 := w.2 s hs
          have hw0 : B (W.subtype w) w' = 0 := hw ⟨w', hw'⟩
          change (B (W.subtype w)) s + (B (W.subtype w)) w' = 0
          rw [hs0, hw0]
          simp
      have hradEq : Module.finrank (ZMod 2) (bilinRadical B) =
          Module.finrank (ZMod 2) (bilinRadical (bilinRestrict B W)) := by
        rw [hsub, Submodule.finrank_map_subtype_eq]
      have hlt : Module.finrank (ZMod 2) W < n := by
        rw [hW]
        omega
      have hrec := ih (Module.finrank (ZMod 2) W) hlt (M := W)
        (bilinRestrict B W) (fun w => halt w.1) (fun u v => hsym u.1 v.1) rfl
      rcases hrec with ⟨k, hk⟩
      refine ⟨k + 1, ?_⟩
      have hn2 : n = Module.finrank (ZMod 2) W + 2 := by
        rw [hW]
        omega
      rw [hn2, hradEq]
      have hsplit : Module.finrank (ZMod 2) W + 2 -
          Module.finrank (ZMod 2) (bilinRadical (bilinRestrict B W)) =
          (Module.finrank (ZMod 2) W -
            Module.finrank (ZMod 2) (bilinRadical (bilinRestrict B W))) + 2 := by
        have hle : Module.finrank (ZMod 2) (bilinRadical (bilinRestrict B W)) ≤
            Module.finrank (ZMod 2) W := Submodule.finrank_le _
        omega
      rw [hsplit, hk]
      omega
    · have hzero : ∀ x y, B x y = 0 := by
        intro u v
        rcases zmod2_cases (B u v) with h0 | h1
        · exact h0
        · exact (hpair ⟨u, v, h1⟩).elim
      have hrad : bilinRadical B = ⊤ := by
        ext v
        simp [bilinRadical, hzero]
      rw [hrad, finrank_top, hn, Nat.sub_self]
      decide

theorem deriv_polar_rank_even (hq : DegLE 3 q) (a : Point N) :
    Even (Module.finrank (ZMod 2) (Point N) -
      Module.finrank (ZMod 2) (bilinRadical (shiftBilin hq a))) :=
  alt_even_rank (shiftBilin hq a) (shiftBilin_self hq a) (shiftBilin_symm hq a)

theorem deriv_polar_rank_le (hq : DegLE 3 q) {a : Point N} (ha : a ≠ 0) :
    Module.finrank (ZMod 2) (Point N) -
      Module.finrank (ZMod 2) (bilinRadical (shiftBilin hq a)) ≤
      2 * ((N - 1) / 2) := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hspan : Submodule.span (ZMod 2) {a} ≤ bilinRadical (shiftBilin hq a) := by
    rw [Submodule.span_singleton_le_iff_mem]
    exact shift_in_radical hq a
  have hdim : 1 ≤ Module.finrank (ZMod 2) (bilinRadical (shiftBilin hq a)) := by
    rw [← finrank_span_singleton a ha]
    exact Submodule.finrank_mono hspan
  have hN : Module.finrank (ZMod 2) (Point N) = N := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hr : Module.finrank (ZMod 2) (Point N) -
      Module.finrank (ZMod 2) (bilinRadical (shiftBilin hq a)) ≤ N - 1 := by
    rw [hN]
    omega
  exact even_bounded (deriv_polar_rank_even hq a) hr

/-- At twelve bits every cubic derivative has polar rank at most 10. -/
theorem deriv_polar_rank_at_twelve {q12 : Point 12 → ZMod 2} (hq : DegLE 3 q12)
    {a : Point 12} (ha : a ≠ 0) :
    Module.finrank (ZMod 2) (Point 12) -
      Module.finrank (ZMod 2) (bilinRadical (shiftBilin hq a)) ≤ 10 := by
  have h := deriv_polar_rank_le hq ha
  have hnum : 2 * ((12 - 1) / 2) = 10 := by norm_num
  rwa [hnum] at h

end

end Mod6Statements.Design
