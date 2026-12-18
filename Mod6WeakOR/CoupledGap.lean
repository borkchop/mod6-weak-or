import Mod6WeakOR.QLinear

open Finset

namespace Mod6Statements

/-! ## Coupled `(q, F)` versus `1 - F²`

`P = 1 - F²` replaces a degree-`b` partner by a degree-`2b` separator before any
descent. Two facts limit what that move can see.

* The coupled lift `H = 3q + 2F` over `ZMod 6` has degree `max(a, b)` and
  vanishes if and only if `q` and `F` do. The factor-of-two is not in the
  representation; it is in the squaring step.
* On the boolean cube, `x ↦ x + 2a` is the identity, so the three-point sum
  `F(x) + F(x+a) + F(x+2a)` is the ordinary derivative.
* Squaring is nevertheless sharp on a full cube of dimension `2^k` (the
  partner degree equals half the separator degree). It is not sharp for every
  zero set: the degree-2 Tardos–Barrington pair on 5 points has partner degree
  `2` and separator degree at most `2`, so
  `min deg F = 2 > 1 ≥ ⌈o(Z(q))/2⌉`.
-/

/-! ### The coupled mod-6 lift `3q + 2F` -/

/-- The representative in `{0,1}` of an element of `ZMod 2`, viewed in `ZMod 6`. -/
def zmod2Lift (x : ZMod 2) : ZMod 6 := x.val

/-- The representative in `{0,1,2}` of an element of `ZMod 3`, viewed in `ZMod 6`. -/
def zmod3Lift (x : ZMod 3) : ZMod 6 := x.val

lemma zmod2Lift_zero : zmod2Lift 0 = 0 := by decide

lemma zmod3Lift_zero : zmod3Lift 0 = 0 := by decide

lemma castHom_zmod2Lift (x : ZMod 2) :
    ZMod.castHom (by decide : 2 ∣ 6) (ZMod 2) (zmod2Lift x) = x := by
  revert x; decide

lemma castHom_zmod3Lift (x : ZMod 3) :
    ZMod.castHom (by decide : 3 ∣ 6) (ZMod 3) (zmod3Lift x) = x := by
  revert x; decide

lemma three_mul_bit (x : ZMod 6) :
    (3 * x = 0 ∨ 3 * x = 3) ∧ (3 * x = 0 ↔ ZMod.castHom (by decide : 2 ∣ 6) (ZMod 2) x = 0) := by
  revert x; decide

lemma two_mul_res (x : ZMod 6) :
    (2 * x = 0 ∨ 2 * x = 2 ∨ 2 * x = 4) ∧
      (2 * x = 0 ↔ ZMod.castHom (by decide : 3 ∣ 6) (ZMod 3) x = 0) := by
  revert x; decide

lemma three_bit_add_two_res_eq_zero (x y : ZMod 6) :
    3 * x + 2 * y = 0 ↔ 3 * x = 0 ∧ 2 * y = 0 := by
  revert x y; decide

/-- `H = 3q + 2F` as a multilinear polynomial over `ZMod 6`.

The degree is `max(a, b)`. In particular it is not doubled, unlike `1 - F²`. -/
def coupledLift {ι : Type} [DecidableEq ι] {a b : ℕ}
    (q : Poly (ZMod 2) ι a) (F : Poly (ZMod 3) ι b) :
    Poly (ZMod 6) ι (max a b) where
  coeff s := 3 * zmod2Lift (q.coeff s) + 2 * zmod3Lift (F.coeff s)
  coeff_eq_zero := by
    intro s hs
    have hq : q.coeff s = 0 := q.coeff_eq_zero s (by
      rcases hs with h0 | hmax
      · exact Or.inl h0
      · exact Or.inr (lt_of_le_of_lt (Nat.le_max_left a b) hmax))
    have hF : F.coeff s = 0 := F.coeff_eq_zero s (by
      rcases hs with h0 | hmax
      · exact Or.inl h0
      · exact Or.inr (lt_of_le_of_lt (Nat.le_max_right a b) hmax))
    simp [hq, hF, zmod2Lift_zero, zmod3Lift_zero]

theorem coupledLift_eval {ι : Type} [DecidableEq ι] {a b : ℕ}
    (q : Poly (ZMod 2) ι a) (F : Poly (ZMod 3) ι b) (V : Finset ι) :
    eval (coupledLift q F) V =
      3 * ∑ s ∈ V.powerset, zmod2Lift (q.coeff s) +
        2 * ∑ s ∈ V.powerset, zmod3Lift (F.coeff s) := by
  unfold eval coupledLift
  simp only
  rw [sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

/-- `H(V) = 0` in `ZMod 6` if and only if `q(V) = 0` and `F(V) = 0`. -/
theorem coupledLift_eval_eq_zero_iff {ι : Type} [DecidableEq ι] {a b : ℕ}
    (q : Poly (ZMod 2) ι a) (F : Poly (ZMod 3) ι b) (V : Finset ι) :
    eval (coupledLift q F) V = 0 ↔ eval q V = 0 ∧ eval F V = 0 := by
  let φ2 : ZMod 6 →+* ZMod 2 := ZMod.castHom (by decide : 2 ∣ 6) (ZMod 2)
  let φ3 : ZMod 6 →+* ZMod 3 := ZMod.castHom (by decide : 3 ∣ 6) (ZMod 3)
  rw [coupledLift_eval q F V]
  set σ2 : ZMod 6 := ∑ s ∈ V.powerset, zmod2Lift (q.coeff s) with hσ2
  set σ3 : ZMod 6 := ∑ s ∈ V.powerset, zmod3Lift (F.coeff s) with hσ3
  have hφ2 : φ2 σ2 = eval q V := by
    simp only [hσ2, eval, map_sum]
    refine Finset.sum_congr rfl ?_
    intro s _
    exact castHom_zmod2Lift (q.coeff s)
  have hφ3 : φ3 σ3 = eval F V := by
    simp only [hσ3, eval, map_sum]
    refine Finset.sum_congr rfl ?_
    intro s _
    exact castHom_zmod3Lift (F.coeff s)
  have h3 : 3 * σ2 = 0 ↔ eval q V = 0 := by
    have hbit := three_mul_bit σ2
    rw [hbit.2, hφ2]
  have h2 : 2 * σ3 = 0 ↔ eval F V = 0 := by
    have hres := two_mul_res σ3
    rw [hres.2, hφ3]
  rw [three_bit_add_two_res_eq_zero σ2 σ3, h3, h2]

/-- A weak-OR pair is exactly a coupled lift with no nonempty zero.
The representing polynomial over `ZMod 6` has degree `max (deg q) (deg F)`. -/
theorem weakORPair_iff_coupledLift {ι : Type} [DecidableEq ι] {a b : ℕ}
    (q : Poly (ZMod 2) ι a) (F : Poly (ZMod 3) ι b) :
    WeakORPair q F ↔
      ∀ V : Finset ι, V.Nonempty → eval (coupledLift q F) V ≠ 0 := by
  constructor
  · intro h V hV hzero
    exact h V hV ((coupledLift_eval_eq_zero_iff q F V).1 hzero)
  · intro h V hV hboth
    exact h V hV ((coupledLift_eval_eq_zero_iff q F V).2 hboth)

/-! ### The three-point sum on the boolean cube is the derivative -/

/-- On `(ZMod 2)ⁿ`, `x + 2a = x`, so
`F(x) + F(x+a) + F(x+2a) = F(x+a) - F(x)`.
The proposed `F₃` line sum does not define a new operator. -/
theorem booleanCube_tripleSum_eq_derivative {n : ℕ}
    (F : (Fin n → ZMod 2) → ZMod 3) (x a : Fin n → ZMod 2) :
    F x + F (x + a) + F (x + (2 : ZMod 2) • a) = F (x + a) - F x := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  rw [h2, zero_smul, add_zero]
  have hsum : F x + F (x + a) + F x = F (x + a) + (2 : ZMod 3) * F x := by
    ring
  rw [hsum, show (2 : ZMod 3) = -1 by decide]
  ring

/-! ### A strict gap: Tardos–Barrington quadratic on 5 points

Variables `(x₀,x₁,x₂,x₃,x₄)`, with pairs `(x₀,x₄)` and `(x₁,x₃)` and middle
`x₂`. Each pair carries the boolean OR `x + y + xy` over `ZMod 2` and the
`{0,1}`-valued OR `x + y + 2xy` over `ZMod 3`. The resulting `F` equals `2`
on every nonempty zero of `q`, so `1 + F` separates the origin at degree `2`,
while no degree-`≤ 1` partner exists.
-/

def tb5qCoeff (s : Finset (Fin 5)) : ZMod 2 :=
  if s.card = 0 ∨ 2 < s.card then 0
  else if s = {0} ∨ s = {1} ∨ s = {2} ∨ s = {3} ∨ s = {4} ∨ s = {0, 4} ∨ s = {1, 3}
    then 1 else 0

def tb5FCoeff (s : Finset (Fin 5)) : ZMod 3 :=
  if s.card = 0 ∨ 2 < s.card then 0
  else if s = {0} ∨ s = {1} ∨ s = {2} ∨ s = {3} ∨ s = {4} then 1
  else if s = {0, 4} ∨ s = {1, 3} then 2 else 0

/-- `q = (x₀ + x₄ + x₀x₄) + (x₁ + x₃ + x₁x₃) + x₂` over `ZMod 2`. -/
def tb5q : Poly (ZMod 2) (Fin 5) 2 where
  coeff := tb5qCoeff
  coeff_eq_zero := by
    intro s hs
    rw [tb5qCoeff, ite_eq_left hs]

/-- `F = (x₀ + x₄ + 2 x₀x₄) + (x₁ + x₃ + 2 x₁x₃) + x₂` over `ZMod 3`. -/
def tb5F : Poly (ZMod 3) (Fin 5) 2 where
  coeff := tb5FCoeff
  coeff_eq_zero := by
    intro s hs
    rw [tb5FCoeff, ite_eq_left hs]

def tb5bit2 (V : Finset (Fin 5)) (i : Fin 5) : ZMod 2 :=
  if i ∈ V then 1 else 0

def tb5bit3 (V : Finset (Fin 5)) (i : Fin 5) : ZMod 3 :=
  if i ∈ V then 1 else 0

/-- Boolean OR of one pair, as a `ZMod 2` polynomial. -/
def pairOR2 (x y : ZMod 2) : ZMod 2 := x + y + x * y

/-- Boolean OR of one pair, as a `{0,1}`-valued `ZMod 3` polynomial. -/
def pairOR3 (x y : ZMod 3) : ZMod 3 := x + y + 2 * x * y

lemma pairOR2_eq_zero (x y : ZMod 2) :
    pairOR2 x y = 0 ↔ x = 0 ∧ y = 0 := by
  revert x y; decide

lemma pairOR3_bits (x y : ZMod 3) (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1) :
    (pairOR3 x y = 0 ∨ pairOR3 x y = 1) ∧ (pairOR3 x y = 0 ↔ x = 0 ∧ y = 0) := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> decide

lemma tb5bit3_bits (V : Finset (Fin 5)) (i : Fin 5) :
    tb5bit3 V i = 0 ∨ tb5bit3 V i = 1 := by
  unfold tb5bit3
  split_ifs <;> decide

lemma tb5bit2_eq_zero_iff (V : Finset (Fin 5)) (i : Fin 5) :
    tb5bit2 V i = 0 ↔ i ∉ V := by
  unfold tb5bit2
  split_ifs with h <;> simp [h]

lemma tb5bit3_eq_zero_iff (V : Finset (Fin 5)) (i : Fin 5) :
    tb5bit3 V i = 0 ↔ i ∉ V := by
  unfold tb5bit3
  split_ifs with h <;> simp [h]

lemma eval_tb5q (V : Finset (Fin 5)) :
    eval tb5q V =
      pairOR2 (tb5bit2 V 0) (tb5bit2 V 4) +
        pairOR2 (tb5bit2 V 1) (tb5bit2 V 3) +
        tb5bit2 V 2 := by
  revert V
  decide

lemma eval_tb5F (V : Finset (Fin 5)) :
    eval tb5F V =
      pairOR3 (tb5bit3 V 0) (tb5bit3 V 4) +
        pairOR3 (tb5bit3 V 1) (tb5bit3 V 3) +
        tb5bit3 V 2 := by
  revert V
  decide

lemma tb5_parity_link (V : Finset (Fin 5)) :
    pairOR2 (tb5bit2 V 0) (tb5bit2 V 4) = 0 ↔
      pairOR3 (tb5bit3 V 0) (tb5bit3 V 4) = 0 := by
  have hu3 := pairOR3_bits (tb5bit3 V 0) (tb5bit3 V 4)
    (tb5bit3_bits V 0) (tb5bit3_bits V 4)
  rw [pairOR2_eq_zero, hu3.2, tb5bit2_eq_zero_iff, tb5bit2_eq_zero_iff,
    tb5bit3_eq_zero_iff, tb5bit3_eq_zero_iff]

lemma tb5_parity_link' (V : Finset (Fin 5)) :
    pairOR2 (tb5bit2 V 1) (tb5bit2 V 3) = 0 ↔
      pairOR3 (tb5bit3 V 1) (tb5bit3 V 3) = 0 := by
  have hv3 := pairOR3_bits (tb5bit3 V 1) (tb5bit3 V 3)
    (tb5bit3_bits V 1) (tb5bit3_bits V 3)
  rw [pairOR2_eq_zero, hv3.2, tb5bit2_eq_zero_iff, tb5bit2_eq_zero_iff,
    tb5bit3_eq_zero_iff, tb5bit3_eq_zero_iff]

lemma tb5_middle_link (V : Finset (Fin 5)) :
    tb5bit2 V 2 = 0 ↔ tb5bit3 V 2 = 0 := by
  rw [tb5bit2_eq_zero_iff, tb5bit3_eq_zero_iff]

lemma zmod2_eq_one_of_ne_zero {x : ZMod 2} (hx : x ≠ 0) : x = 1 := by
  have h : x = 0 ∨ x = 1 := by revert x; decide
  rcases h with rfl | rfl
  · exact absurd rfl hx
  · rfl

/-- The eight `{0,1}` patterns of `(u, v, e)`. Odd parity contradicts `q = 0`;
the origin is the only pattern with `F = 0`. -/
lemma sum_bits_of_q_zero (u v e : ZMod 3) (u2 v2 e2 : ZMod 2)
    (hu : u = 0 ∨ u = 1) (hv : v = 0 ∨ v = 1) (he : e = 0 ∨ e = 1)
    (hu2 : u2 = 0 ↔ u = 0) (hv2 : v2 = 0 ↔ v = 0) (he2 : e2 = 0 ↔ e = 0)
    (hq : u2 + v2 + e2 = 0) :
    (u = 0 ∧ v = 0 ∧ e = 0) ∨ u + v + e = 2 := by
  have bit (z : ZMod 3) (z2 : ZMod 2) (hz : z = 0 ∨ z = 1) (hlink : z2 = 0 ↔ z = 0) :
      z2 = if z = 0 then 0 else 1 := by
    rcases hz with rfl | rfl
    · simp [hlink.mpr rfl]
    · have hz2 : z2 ≠ 0 := by
        intro hz0
        exact absurd (hlink.mp hz0) (by decide)
      simp [zmod2_eq_one_of_ne_zero hz2]
  have hu2' := bit u u2 hu hu2
  have hv2' := bit v v2 hv hv2
  have he2' := bit e e2 he he2
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> rcases he with rfl | rfl
  · left; exact ⟨rfl, rfl, rfl⟩
  · have hu2v : u2 = 0 := by simpa using hu2'
    have hv2v : v2 = 0 := by simpa using hv2'
    have he2v : e2 = 1 := by simpa using he2'
    have : u2 + v2 + e2 = 1 := by rw [hu2v, hv2v, he2v]; rfl
    exact absurd (this.symm.trans hq) (by decide : (1 : ZMod 2) ≠ 0)
  · have hu2v : u2 = 0 := by simpa using hu2'
    have hv2v : v2 = 1 := by simpa using hv2'
    have he2v : e2 = 0 := by simpa using he2'
    have : u2 + v2 + e2 = 1 := by rw [hu2v, hv2v, he2v]; rfl
    exact absurd (this.symm.trans hq) (by decide : (1 : ZMod 2) ≠ 0)
  · right; rw [show (0 + 1 + 1 : ZMod 3) = 2 by rfl]
  · have hu2v : u2 = 1 := by simpa using hu2'
    have hv2v : v2 = 0 := by simpa using hv2'
    have he2v : e2 = 0 := by simpa using he2'
    have : u2 + v2 + e2 = 1 := by rw [hu2v, hv2v, he2v]; rfl
    exact absurd (this.symm.trans hq) (by decide : (1 : ZMod 2) ≠ 0)
  · right; rw [show (1 + 0 + 1 : ZMod 3) = 2 by rfl]
  · right; rw [show (1 + 1 + 0 : ZMod 3) = 2 by rfl]
  · have hu2v : u2 = 1 := by simpa using hu2'
    have hv2v : v2 = 1 := by simpa using hv2'
    have he2v : e2 = 1 := by simpa using he2'
    have : u2 + v2 + e2 = 1 := by rw [hu2v, hv2v, he2v]; rfl
    exact absurd (this.symm.trans hq) (by decide : (1 : ZMod 2) ≠ 0)

lemma tb5_zero_monochrome (V : Finset (Fin 5)) (hq : eval tb5q V = 0) :
    V = ∅ ∨ eval tb5F V = 2 := by
  set u3 := pairOR3 (tb5bit3 V 0) (tb5bit3 V 4)
  set v3 := pairOR3 (tb5bit3 V 1) (tb5bit3 V 3)
  set e3 := tb5bit3 V 2
  set u2 := pairOR2 (tb5bit2 V 0) (tb5bit2 V 4)
  set v2 := pairOR2 (tb5bit2 V 1) (tb5bit2 V 3)
  set e2 := tb5bit2 V 2
  have hu := pairOR3_bits _ _ (tb5bit3_bits V 0) (tb5bit3_bits V 4)
  have hv := pairOR3_bits _ _ (tb5bit3_bits V 1) (tb5bit3_bits V 3)
  have hq' : u2 + v2 + e2 = 0 := by simpa [eval_tb5q, u2, v2, e2] using hq
  have hsum := sum_bits_of_q_zero u3 v3 e3 u2 v2 e2 hu.1 hv.1 (tb5bit3_bits V 2)
    (by simpa [u2, u3] using tb5_parity_link V)
    (by simpa [v2, v3] using tb5_parity_link' V)
    (by simpa [e2, e3] using tb5_middle_link V) hq'
  rcases hsum with ⟨hu0, hv0, he0⟩ | htwo
  · left
    refine Finset.eq_empty_of_forall_notMem ?_
    intro i
    fin_cases i
    · exact (tb5bit3_eq_zero_iff V 0).1 ((hu.2.mp hu0).1)
    · exact (tb5bit3_eq_zero_iff V 1).1 ((hv.2.mp hv0).1)
    · exact (tb5bit3_eq_zero_iff V 2).1 he0
    · exact (tb5bit3_eq_zero_iff V 3).1 ((hv.2.mp hv0).2)
    · exact (tb5bit3_eq_zero_iff V 4).1 ((hu.2.mp hu0).2)
  · right
    simpa [eval_tb5F, u3, v3, e3] using htwo

/-- `(tb5q, tb5F)` is a weak-OR pair, both of degree at most `2`. -/
theorem tb5_weakORPair : WeakORPair tb5q tb5F := by
  intro V hV hboth
  rcases tb5_zero_monochrome V hboth.1 with hempty | hF
  · exact hV.ne_empty hempty
  · exact absurd (hF.symm.trans hboth.2) (by decide)

/-- On `Z(tb5q)`, `1 + F` is the origin indicator, and it has degree at most `2`. -/
def tb5Sep (s : Finset (Fin 5)) : ZMod 3 :=
  (if s = ∅ then 1 else 0) + tb5FCoeff s

theorem tb5Sep_degree : ∀ s : Finset (Fin 5), 2 < s.card → tb5Sep s = 0 := by
  intro s hs
  have hF : tb5FCoeff s = 0 := tb5F.coeff_eq_zero s (Or.inr hs)
  have hsne : s ≠ ∅ := by
    intro h
    simp [h] at hs
  simp [tb5Sep, hF, hsne]

theorem tb5Sep_on_zero (V : Finset (Fin 5)) (hq : eval tb5q V = 0) :
    (∑ s ∈ V.powerset, tb5Sep s) = if V = ∅ then 1 else 0 := by
  have hFsum : (∑ s ∈ V.powerset, tb5FCoeff s) = eval tb5F V := by
    simp [eval, tb5F]
  have hconst : (∑ s ∈ V.powerset, (if s = ∅ then (1 : ZMod 3) else 0)) = 1 := by
    rw [Finset.sum_ite_eq' V.powerset ∅ (fun _ => (1 : ZMod 3))]
    simp
  simp only [tb5Sep, sum_add_distrib, hFsum, hconst]
  rcases tb5_zero_monochrome V hq with hempty | htwo
  · simp [hempty, eval, tb5F, tb5FCoeff]
  · have hVne : V ≠ ∅ := by
      intro h
      simp [h, eval, tb5F, tb5FCoeff] at htwo
      exact absurd htwo (by decide)
    simp [hVne, htwo]
    decide

lemma eval_deg_one_zmod3 {ι : Type} [DecidableEq ι]
    (L : Poly (ZMod 3) ι 1) (V : Finset ι) :
    eval L V = ∑ i ∈ V, L.coeff {i} := by
  classical
  unfold eval
  have hfilter : V.powerset.filter (fun s => s.card = 1) = V.image (fun i => {i}) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_image]
    constructor
    · rintro ⟨hsV, hcard⟩
      obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hcard
      exact ⟨i, hsV (hi ▸ Finset.mem_singleton_self i), hi.symm⟩
    · rintro ⟨i, hiV, rfl⟩
      exact ⟨Finset.singleton_subset_iff.mpr hiV, Finset.card_singleton i⟩
  rw [← Finset.sum_filter_of_ne (p := fun s => s.card = 1) (f := L.coeff) ?_,
    hfilter, Finset.sum_image]
  · intro a _ b _ hab
    simpa using hab
  · intro s _ hsne
    by_contra hcard
    exact hsne (L.coeff_eq_zero s (by
      by_cases h0 : s.card = 0
      · exact Or.inl h0
      · exact Or.inr (by omega)))

lemma zmod3_tri (x : ZMod 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  revert x; decide

lemma zmod3_ne_zero {x : ZMod 3} (hx : x ≠ 0) : x = 1 ∨ x = 2 := by
  rcases zmod3_tri x with h0 | h1 | h2
  · exact absurd h0 hx
  · exact Or.inl h1
  · exact Or.inr h2

lemma add4_regroup (a b c d : ZMod 3) : a + (b + c + d) = (a + b) + (c + d) := by
  abel

lemma q_probe_both :
    (eval tb5q ({0, 1} : Finset (Fin 5)) = 0) ∧
    (eval tb5q ({0, 3} : Finset (Fin 5)) = 0) ∧
    (eval tb5q ({0, 1, 3} : Finset (Fin 5)) = 0) ∧
    (eval tb5q ({4, 1} : Finset (Fin 5)) = 0) ∧
    (eval tb5q ({4, 3} : Finset (Fin 5)) = 0) ∧
    (eval tb5q ({4, 1, 3} : Finset (Fin 5)) = 0) ∧
    (eval tb5q ({0, 4, 1} : Finset (Fin 5)) = 0) ∧
    (eval tb5q ({0, 4, 3} : Finset (Fin 5)) = 0) ∧
    (eval tb5q ({0, 4, 1, 3} : Finset (Fin 5)) = 0) := by
  decide

lemma q_probe_mid :
    (eval tb5q ({0, 2} : Finset (Fin 5)) = 0) ∧
    (eval tb5q ({4, 2} : Finset (Fin 5)) = 0) ∧
    (eval tb5q ({0, 4, 2} : Finset (Fin 5)) = 0) ∧
    (eval tb5q ({1, 2} : Finset (Fin 5)) = 0) ∧
    (eval tb5q ({3, 2} : Finset (Fin 5)) = 0) ∧
    (eval tb5q ({1, 3, 2} : Finset (Fin 5)) = 0) := by
  decide

lemma sum_pair (c : Fin 5 → ZMod 3) {a b : Fin 5} (h : a ≠ b) :
    (∑ i ∈ ({a, b} : Finset (Fin 5)), c i) = c a + c b := by
  simp [Finset.sum_pair h]

lemma sum_triple (c : Fin 5 → ZMod 3) {a b d : Fin 5}
    (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) :
    (∑ i ∈ ({a, b, d} : Finset (Fin 5)), c i) = c a + (c b + c d) := by
  have h1 : a ∉ ({b, d} : Finset (Fin 5)) := by simp [hab, had]
  simp [Finset.sum_insert h1, Finset.sum_pair hbd]

lemma sum_quad (c : Fin 5 → ZMod 3) :
    (∑ i ∈ ({0, 4, 1, 3} : Finset (Fin 5)), c i) =
      c 0 + (c 4 + (c 1 + c 3)) := by
  have h0 : (0 : Fin 5) ∉ ({4, 1, 3} : Finset (Fin 5)) := by decide
  simp [Finset.sum_insert h0, sum_triple c (by decide : (4 : Fin 5) ≠ 1)
    (by decide : (4 : Fin 5) ≠ 3) (by decide : (1 : Fin 5) ≠ 3)]

lemma pair12 (x y : ZMod 3) (hx : x = 1 ∨ x = 2) (hy : y = 1 ∨ y = 2)
    (hs : x + y ≠ 0) : (x = 1 ∧ y = 1) ∨ (x = 2 ∧ y = 2) := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · left; exact ⟨rfl, rfl⟩
  · exact absurd (by decide : (1 : ZMod 3) + 2 = 0) hs
  · exact absurd (by decide : (2 : ZMod 3) + 1 = 0) hs
  · right; exact ⟨rfl, rfl⟩

/-- Every linear form over `ZMod 3` vanishes on a nonempty zero of `tb5q`. -/
lemma tb5_linear_hits (c : Fin 5 → ZMod 3) :
    ∃ V : Finset (Fin 5), V.Nonempty ∧ eval tb5q V = 0 ∧ (∑ i ∈ V, c i) = 0 := by
  let α := c 0; let β := c 4; let γ := c 1; let δ := c 3; let ε := c 2
  have h1 : (α = 0 ∨ β = 0 ∨ α + β = 0) ∨ (α ≠ 0 ∧ β ≠ 0 ∧ α + β ≠ 0) := by
    by_cases hα : α = 0
    · exact Or.inl (Or.inl hα)
    · by_cases hβ : β = 0
      · exact Or.inl (Or.inr (Or.inl hβ))
      · by_cases hs : α + β = 0
        · exact Or.inl (Or.inr (Or.inr hs))
        · exact Or.inr ⟨hα, hβ, hs⟩
  have h2 : (γ = 0 ∨ δ = 0 ∨ γ + δ = 0) ∨ (γ ≠ 0 ∧ δ ≠ 0 ∧ γ + δ ≠ 0) := by
    by_cases hγ : γ = 0
    · exact Or.inl (Or.inl hγ)
    · by_cases hδ : δ = 0
      · exact Or.inl (Or.inr (Or.inl hδ))
      · by_cases hs : γ + δ = 0
        · exact Or.inl (Or.inr (Or.inr hs))
        · exact Or.inr ⟨hγ, hδ, hs⟩
  -- Image of a pair is `{1,2}` only for coefficients `(1,1)` and `(2,2)`.
  rcases h1 with h1z | h112
  · rcases h2 with h2z | h212
    · rcases h1z with hα | hβ | hs1 <;> rcases h2z with hγ | hδ | hs2
      · exact ⟨({0, 1} : Finset (Fin 5)), by decide, q_probe_both.1,
          by rw [sum_pair c (by decide)]; change α + γ = 0; simp [hα, hγ]⟩
      · exact ⟨({0, 3} : Finset (Fin 5)), by decide, q_probe_both.2.1,
          by rw [sum_pair c (by decide)]; change α + δ = 0; simp [hα, hδ]⟩
      · exact ⟨({0, 1, 3} : Finset (Fin 5)), by decide, q_probe_both.2.2.1, by
          rw [sum_triple c (by decide) (by decide) (by decide)]
          change α + (γ + δ) = 0
          simp [hα, hs2]⟩
      · exact ⟨({4, 1} : Finset (Fin 5)), by decide, q_probe_both.2.2.2.1,
          by rw [sum_pair c (by decide)]; change β + γ = 0; simp [hβ, hγ]⟩
      · exact ⟨({4, 3} : Finset (Fin 5)), by decide, q_probe_both.2.2.2.2.1,
          by rw [sum_pair c (by decide)]; change β + δ = 0; simp [hβ, hδ]⟩
      · exact ⟨({4, 1, 3} : Finset (Fin 5)), by decide, q_probe_both.2.2.2.2.2.1, by
          rw [sum_triple c (by decide) (by decide) (by decide)]
          change β + (γ + δ) = 0
          simp [hβ, hs2]⟩
      · exact ⟨({0, 4, 1} : Finset (Fin 5)), by decide, q_probe_both.2.2.2.2.2.2.1, by
          rw [sum_triple c (by decide) (by decide) (by decide)]
          change α + (β + γ) = 0
          rw [show α + (β + γ) = (α + β) + γ by abel, hs1, hγ]
          simp⟩
      · exact ⟨({0, 4, 3} : Finset (Fin 5)), by decide, q_probe_both.2.2.2.2.2.2.2.1, by
          rw [sum_triple c (by decide) (by decide) (by decide)]
          change α + (β + δ) = 0
          rw [show α + (β + δ) = (α + β) + δ by abel, hs1, hδ]
          simp⟩
      · exact ⟨({0, 4, 1, 3} : Finset (Fin 5)), by decide, q_probe_both.2.2.2.2.2.2.2.2, by
          rw [sum_quad c]
          change α + (β + (γ + δ)) = 0
          rw [hs2, add_zero, hs1]⟩
    · rcases h212 with ⟨hγ0, hδ0, hsγδ⟩
      have hpair2 := pair12 γ δ (zmod3_ne_zero hγ0) (zmod3_ne_zero hδ0) hsγδ
      rcases h1z with hα | hβ | hs1 <;> rcases hpair2 with ⟨hγ1, hδ1⟩ | ⟨hγ2, hδ2⟩
      · by_cases hε : ε = 0
        · exact ⟨({0, 2} : Finset (Fin 5)), by decide, q_probe_mid.1, by
            rw [sum_pair c (by decide)]; change α + ε = 0; simp [hα, hε]⟩
        · rcases zmod3_ne_zero hε with hε1 | hε2
          · exact ⟨({1, 3, 2} : Finset (Fin 5)), by decide, q_probe_mid.2.2.2.2.2, by
              rw [sum_triple c (by decide) (by decide) (by decide)]
              change γ + (δ + ε) = 0; rw [hγ1, hδ1, hε1]; decide⟩
          · exact ⟨({1, 2} : Finset (Fin 5)), by decide, q_probe_mid.2.2.2.1, by
              rw [sum_pair c (by decide)]; change γ + ε = 0; rw [hγ1, hε2]; decide⟩
      · by_cases hε : ε = 0
        · exact ⟨({0, 2} : Finset (Fin 5)), by decide, q_probe_mid.1, by
            rw [sum_pair c (by decide)]; change α + ε = 0; simp [hα, hε]⟩
        · rcases zmod3_ne_zero hε with hε1 | hε2
          · exact ⟨({1, 2} : Finset (Fin 5)), by decide, q_probe_mid.2.2.2.1, by
              rw [sum_pair c (by decide)]; change γ + ε = 0; rw [hγ2, hε1]; decide⟩
          · exact ⟨({1, 3, 2} : Finset (Fin 5)), by decide, q_probe_mid.2.2.2.2.2, by
              rw [sum_triple c (by decide) (by decide) (by decide)]
              change γ + (δ + ε) = 0; rw [hγ2, hδ2, hε2]; decide⟩
      · by_cases hε : ε = 0
        · exact ⟨({4, 2} : Finset (Fin 5)), by decide, q_probe_mid.2.1, by
            rw [sum_pair c (by decide)]; change β + ε = 0; simp [hβ, hε]⟩
        · rcases zmod3_ne_zero hε with hε1 | hε2
          · exact ⟨({1, 3, 2} : Finset (Fin 5)), by decide, q_probe_mid.2.2.2.2.2, by
              rw [sum_triple c (by decide) (by decide) (by decide)]
              change γ + (δ + ε) = 0; rw [hγ1, hδ1, hε1]; decide⟩
          · exact ⟨({1, 2} : Finset (Fin 5)), by decide, q_probe_mid.2.2.2.1, by
              rw [sum_pair c (by decide)]; change γ + ε = 0; rw [hγ1, hε2]; decide⟩
      · by_cases hε : ε = 0
        · exact ⟨({4, 2} : Finset (Fin 5)), by decide, q_probe_mid.2.1, by
            rw [sum_pair c (by decide)]; change β + ε = 0; simp [hβ, hε]⟩
        · rcases zmod3_ne_zero hε with hε1 | hε2
          · exact ⟨({1, 2} : Finset (Fin 5)), by decide, q_probe_mid.2.2.2.1, by
              rw [sum_pair c (by decide)]; change γ + ε = 0; rw [hγ2, hε1]; decide⟩
          · exact ⟨({1, 3, 2} : Finset (Fin 5)), by decide, q_probe_mid.2.2.2.2.2, by
              rw [sum_triple c (by decide) (by decide) (by decide)]
              change γ + (δ + ε) = 0; rw [hγ2, hδ2, hε2]; decide⟩
      · by_cases hε : ε = 0
        · exact ⟨({0, 4, 2} : Finset (Fin 5)), by decide, q_probe_mid.2.2.1, by
            rw [sum_triple c (by decide) (by decide) (by decide)]
            change α + (β + ε) = 0
            rw [show α + (β + ε) = (α + β) + ε by abel, hs1, hε]
            simp⟩
        · rcases zmod3_ne_zero hε with hε1 | hε2
          · exact ⟨({1, 3, 2} : Finset (Fin 5)), by decide, q_probe_mid.2.2.2.2.2, by
              rw [sum_triple c (by decide) (by decide) (by decide)]
              change γ + (δ + ε) = 0; rw [hγ1, hδ1, hε1]; decide⟩
          · exact ⟨({1, 2} : Finset (Fin 5)), by decide, q_probe_mid.2.2.2.1, by
              rw [sum_pair c (by decide)]; change γ + ε = 0; rw [hγ1, hε2]; decide⟩
      · by_cases hε : ε = 0
        · exact ⟨({0, 4, 2} : Finset (Fin 5)), by decide, q_probe_mid.2.2.1, by
            rw [sum_triple c (by decide) (by decide) (by decide)]
            change α + (β + ε) = 0
            rw [show α + (β + ε) = (α + β) + ε by abel, hs1, hε]
            simp⟩
        · rcases zmod3_ne_zero hε with hε1 | hε2
          · exact ⟨({1, 2} : Finset (Fin 5)), by decide, q_probe_mid.2.2.2.1, by
              rw [sum_pair c (by decide)]; change γ + ε = 0; rw [hγ2, hε1]; decide⟩
          · exact ⟨({1, 3, 2} : Finset (Fin 5)), by decide, q_probe_mid.2.2.2.2.2, by
              rw [sum_triple c (by decide) (by decide) (by decide)]
              change γ + (δ + ε) = 0; rw [hγ2, hδ2, hε2]; decide⟩
  · rcases h2 with h2z | h212
    · rcases h112 with ⟨hα0, hβ0, hsαβ⟩
      have hpair1 := pair12 α β (zmod3_ne_zero hα0) (zmod3_ne_zero hβ0) hsαβ
      rcases h2z with hγ | hδ | hs2 <;> rcases hpair1 with ⟨hα1, hβ1⟩ | ⟨hα2, hβ2⟩
      · by_cases hε : ε = 0
        · exact ⟨({1, 2} : Finset (Fin 5)), by decide, q_probe_mid.2.2.2.1, by
            rw [sum_pair c (by decide)]; change γ + ε = 0; simp [hγ, hε]⟩
        · rcases zmod3_ne_zero hε with hε1 | hε2
          · exact ⟨({0, 4, 2} : Finset (Fin 5)), by decide, q_probe_mid.2.2.1, by
              rw [sum_triple c (by decide) (by decide) (by decide)]
              change α + (β + ε) = 0; rw [hα1, hβ1, hε1]; decide⟩
          · exact ⟨({0, 2} : Finset (Fin 5)), by decide, q_probe_mid.1, by
              rw [sum_pair c (by decide)]; change α + ε = 0; rw [hα1, hε2]; decide⟩
      · by_cases hε : ε = 0
        · exact ⟨({1, 2} : Finset (Fin 5)), by decide, q_probe_mid.2.2.2.1, by
            rw [sum_pair c (by decide)]; change γ + ε = 0; simp [hγ, hε]⟩
        · rcases zmod3_ne_zero hε with hε1 | hε2
          · exact ⟨({0, 2} : Finset (Fin 5)), by decide, q_probe_mid.1, by
              rw [sum_pair c (by decide)]; change α + ε = 0; rw [hα2, hε1]; decide⟩
          · exact ⟨({0, 4, 2} : Finset (Fin 5)), by decide, q_probe_mid.2.2.1, by
              rw [sum_triple c (by decide) (by decide) (by decide)]
              change α + (β + ε) = 0; rw [hα2, hβ2, hε2]; decide⟩
      · by_cases hε : ε = 0
        · exact ⟨({3, 2} : Finset (Fin 5)), by decide, q_probe_mid.2.2.2.2.1, by
            rw [sum_pair c (by decide)]; change δ + ε = 0; simp [hδ, hε]⟩
        · rcases zmod3_ne_zero hε with hε1 | hε2
          · exact ⟨({0, 4, 2} : Finset (Fin 5)), by decide, q_probe_mid.2.2.1, by
              rw [sum_triple c (by decide) (by decide) (by decide)]
              change α + (β + ε) = 0; rw [hα1, hβ1, hε1]; decide⟩
          · exact ⟨({0, 2} : Finset (Fin 5)), by decide, q_probe_mid.1, by
              rw [sum_pair c (by decide)]; change α + ε = 0; rw [hα1, hε2]; decide⟩
      · by_cases hε : ε = 0
        · exact ⟨({3, 2} : Finset (Fin 5)), by decide, q_probe_mid.2.2.2.2.1, by
            rw [sum_pair c (by decide)]; change δ + ε = 0; simp [hδ, hε]⟩
        · rcases zmod3_ne_zero hε with hε1 | hε2
          · exact ⟨({0, 2} : Finset (Fin 5)), by decide, q_probe_mid.1, by
              rw [sum_pair c (by decide)]; change α + ε = 0; rw [hα2, hε1]; decide⟩
          · exact ⟨({0, 4, 2} : Finset (Fin 5)), by decide, q_probe_mid.2.2.1, by
              rw [sum_triple c (by decide) (by decide) (by decide)]
              change α + (β + ε) = 0; rw [hα2, hβ2, hε2]; decide⟩
      · by_cases hε : ε = 0
        · exact ⟨({1, 3, 2} : Finset (Fin 5)), by decide, q_probe_mid.2.2.2.2.2, by
            rw [sum_triple c (by decide) (by decide) (by decide)]
            change γ + (δ + ε) = 0
            rw [show γ + (δ + ε) = (γ + δ) + ε by abel, hs2, hε]
            simp⟩
        · rcases zmod3_ne_zero hε with hε1 | hε2
          · exact ⟨({0, 4, 2} : Finset (Fin 5)), by decide, q_probe_mid.2.2.1, by
              rw [sum_triple c (by decide) (by decide) (by decide)]
              change α + (β + ε) = 0; rw [hα1, hβ1, hε1]; decide⟩
          · exact ⟨({0, 2} : Finset (Fin 5)), by decide, q_probe_mid.1, by
              rw [sum_pair c (by decide)]; change α + ε = 0; rw [hα1, hε2]; decide⟩
      · by_cases hε : ε = 0
        · exact ⟨({1, 3, 2} : Finset (Fin 5)), by decide, q_probe_mid.2.2.2.2.2, by
            rw [sum_triple c (by decide) (by decide) (by decide)]
            change γ + (δ + ε) = 0
            rw [show γ + (δ + ε) = (γ + δ) + ε by abel, hs2, hε]
            simp⟩
        · rcases zmod3_ne_zero hε with hε1 | hε2
          · exact ⟨({0, 2} : Finset (Fin 5)), by decide, q_probe_mid.1, by
              rw [sum_pair c (by decide)]; change α + ε = 0; rw [hα2, hε1]; decide⟩
          · exact ⟨({0, 4, 2} : Finset (Fin 5)), by decide, q_probe_mid.2.2.1, by
              rw [sum_triple c (by decide) (by decide) (by decide)]
              change α + (β + ε) = 0; rw [hα2, hβ2, hε2]; decide⟩
    · rcases h112 with ⟨_hα0, _hβ0, hsαβ⟩
      rcases h212 with ⟨_hγ0, _hδ0, hsγδ⟩
      rcases pair12 α β (zmod3_ne_zero _hα0) (zmod3_ne_zero _hβ0) hsαβ with
        ⟨hα1, hβ1⟩ | ⟨hα2, hβ2⟩ <;>
        rcases pair12 γ δ (zmod3_ne_zero _hγ0) (zmod3_ne_zero _hδ0) hsγδ with
        ⟨hγ1, hδ1⟩ | ⟨hγ2, hδ2⟩
      · exact ⟨({0, 1, 3} : Finset (Fin 5)), by decide, q_probe_both.2.2.1, by
          rw [sum_triple c (by decide) (by decide) (by decide)]
          change α + (γ + δ) = 0; rw [hα1, hγ1, hδ1]; decide⟩
      · exact ⟨({0, 1} : Finset (Fin 5)), by decide, q_probe_both.1, by
          rw [sum_pair c (by decide)]; change α + γ = 0; rw [hα1, hγ2]; decide⟩
      · exact ⟨({0, 1} : Finset (Fin 5)), by decide, q_probe_both.1, by
          rw [sum_pair c (by decide)]; change α + γ = 0; rw [hα2, hγ1]; decide⟩
      · exact ⟨({0, 4, 1} : Finset (Fin 5)), by decide, q_probe_both.2.2.2.2.2.2.1, by
          rw [sum_triple c (by decide) (by decide) (by decide)]
          change α + (β + γ) = 0; rw [hα2, hβ2, hγ2]; decide⟩


/-- No degree-`≤ 1` polynomial over `ZMod 3` is a weak-OR partner of `tb5q`. -/
theorem tb5_no_degree_one_partner (L : Poly (ZMod 3) (Fin 5) 1) :
    ¬ WeakORPair tb5q L := by
  intro hpair
  obtain ⟨V, hV, hq, hL⟩ := tb5_linear_hits (fun i => L.coeff {i})
  have heval : eval L V = ∑ i ∈ V, L.coeff {i} := eval_deg_one_zmod3 L V
  exact hpair V hV ⟨hq, heval.trans hL⟩

/-- **Square gap on five points.** `tb5q` has a degree-`2` weak-OR partner and
no degree-`≤ 1` partner, while `Z(tb5q)` has an origin separator of degree
`≤ 2`. Therefore
`min deg F = 2 > 1 ≥ ⌈o_{F₃}(Z(tb5q)) / 2⌉`.
Replacing `F` by `1 - F²` before the descent cannot see this gap: that
separator has degree `≤ 4`, and `⌈4 / 2⌉ = 2` matches the true partner degree. -/
theorem tb5_square_gap :
    (∃ F : Poly (ZMod 3) (Fin 5) 2, WeakORPair tb5q F) ∧
      (∀ L : Poly (ZMod 3) (Fin 5) 1, ¬ WeakORPair tb5q L) ∧
      (∃ c : Finset (Fin 5) → ZMod 3,
        (∀ s, 2 < s.card → c s = 0) ∧
        ∀ V, eval tb5q V = 0 →
          (∑ s ∈ V.powerset, c s) = if V = ∅ then 1 else 0) ∧
      (2 : ℕ) > (2 + 1) / 2 := by
  refine ⟨⟨tb5F, tb5_weakORPair⟩, tb5_no_degree_one_partner, ?_, by decide⟩
  exact ⟨tb5Sep, tb5Sep_degree, tb5Sep_on_zero⟩

end Mod6Statements
