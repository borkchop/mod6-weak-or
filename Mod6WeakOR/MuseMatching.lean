import Mod6WeakOR.CutWeakOR

/-!
# Modified BBR tests and matching vectors over Z/6Z

For A = 2^a and B = 3^b, the short test has degrees (A-1,B) on
A(2B+1)-1 bits. The long test has degrees (A-1,2B-1) on 3AB-1 bits.
Both use the ternary digit of the weight scaled by the inverse of A.
The only project prerequisite is the library of column-weight polynomials.
-/

open Finset
namespace Mod6Statements.MuseMatching
open CutWeakOR CoupledEquiv

/-- The weight must be strictly below A times this window. -/
def window (full : Bool) (B : ℕ) := if full then 3 * B else 2 * B + 1

def degree₃ (full : Bool) (B : ℕ) := if full then B - 1 + B else B

/-- E signals a nonzero low part, h is the next ternary digit. -/
def joinDigits (full : Bool) (E h : ZMod 3) : ZMod 3 :=
  if full then E + (1 - E) * h else E + h

theorem joinDigits_ne {B t : ℕ} (full : Bool) (hB : 0 < B)
    (ht : 0 < t) (hw : t < window full B) :
    joinDigits full (if t % B = 0 then 0 else 1) (t / B : ℕ) ≠ 0 := by
  have h3 : t / B < 3 := (Nat.div_lt_iff_lt_mul hB).mpr (by
    cases full <;> simp [window] at hw <;> omega)
  by_cases hz : t % B = 0
  · have h1 : 1 ≤ t / B := (Nat.le_div_iff_mul_le hB).mpr (by
      rw [one_mul]
      exact Nat.le_of_dvd ht (Nat.dvd_of_mod_eq_zero hz))
    rw [ite_eq_left hz]
    cases full <;> interval_cases t / B <;> decide
  · rw [ite_eq_right hz]
    cases full with
    | true => simp [joinDigits]
    | false =>
      have h2 : t / B < 2 := by
        apply (Nat.div_lt_iff_lt_mul hB).mpr
        simp [window] at hw
        have : t ≠ 2 * B := by rintro rfl; simp at hz
        omega
      interval_cases t / B <;> decide

/-- Repeating each singleton u times computes u times the weight.
The bit in each column still has degree one. -/
def copies (N u : ℕ) (c : Fin u × Fin N) : Finset (Fin N) := {c.2}

lemma copies_weight {N : ℕ} (u : ℕ) (V : Finset (Fin N)) :
    colWeight (copies N u) V = u * V.card := by
  have e : univ.filter (fun c => Odd (copies N u c ∩ V).card) =
      (univ : Finset (Fin u)) ×ˢ V := by
    ext c
    rw [Finset.mem_filter]
    by_cases h : c.2 ∈ V
    · simp [copies, h]
    · simp [copies, singleton_inter_of_notMem h, h]
  simp [colWeight, e]

lemma scale_exists (a b : ℕ) :
    ∃ u : ℕ, u * 2 ^ a ≡ 1 [MOD 3 ^ b * 3] := by
  have cop : Nat.Coprime (2 ^ a) (3 ^ b * 3) := by
    rw [← pow_succ]
    exact Nat.Coprime.pow _ _ (by decide : Nat.Coprime 2 3)
  let _ : NeZero (3 ^ b * 3 : ℕ) := ⟨by positivity⟩
  refine ⟨((↑(2 ^ a : ℕ) : ZMod (3 ^ b * 3))⁻¹).val, ?_⟩
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, ZMod.natCast_zmod_val, Nat.cast_one]
  exact ZMod.inv_mul_of_unit _ ((ZMod.isUnit_iff_coprime _ _).mpr cop)

variable {N : ℕ}

def ternary (full : Bool) (b u : ℕ) (V : Finset (Fin N)) : ZMod 3 :=
  joinDigits full (FFun (copies N u) b V)
    ((colWeight (copies N u) V).choose (3 ^ b) : ZMod 3)

lemma ternary_degree (full : Bool) (b u : ℕ) :
    HasDeg (ZMod 3) N (degree₃ full (3 ^ b)) (ternary full b u) := by
  have low := hasDeg_FFun (copies N u) 1 b (by simp [copies])
  rw [one_mul] at low
  have high := hasDeg_choose (R := ZMod 3) (copies N u) 1 (3 ^ b)
    (fun c => hasDeg_bit _ (by simp [copies]))
  rw [mul_one] at high
  cases full
  · exact HasDeg.add (low.mono (Nat.sub_le _ _)) high
  · exact HasDeg.add (low.mono (Nat.le_add_right _ _))
      ((HasDeg.sub (HasDeg.const' 1) low).mul high)

theorem ternary_ne (full : Bool) {a b u : ℕ}
    (hu : u * 2 ^ a ≡ 1 [MOD 3 ^ b * 3]) {V : Finset (Fin N)}
    (hv : V.Nonempty) (hsize : V.card < 2 ^ a * window full (3 ^ b))
    (hd : 2 ^ a ∣ V.card) : ternary full b u V ≠ 0 := by
  obtain ⟨t, ht⟩ := hd
  rw [ht] at hsize
  have small := Nat.lt_of_mul_lt_mul_left hsize
  have pos : 0 < t := by
    apply Nat.pos_of_ne_zero
    rintro rfl
    simp [hv.ne_empty] at ht
  have bound : t < 3 ^ b * 3 := by
    have : 0 < 3 ^ b := by positivity
    cases full <;> simp [window] at small <;> omega
  have modt : u * V.card % (3 ^ b * 3) = t := by
    rw [ht, ← mul_assoc, show u * 2 ^ a * t % (3 ^ b * 3) = 1 * t % (3 ^ b * 3)
      from hu.mul_right t, one_mul, Nat.mod_eq_of_lt bound]
  have lo := congrArg (· % 3 ^ b) modt
  have hi := congrArg (· / 3 ^ b) modt
  rw [Nat.mod_mul_right_mod] at lo
  rw [Nat.mod_mul_right_div_self] at hi
  unfold ternary
  simp only [FFun_eq, choose_digit_zmod, copies_weight, Nat.dvd_iff_mod_eq_zero, lo, hi]
  exact joinDigits_ne full (by positivity) pos small

/-- Both tests as bounded-degree multilinear polynomials with no constant term. -/
theorem weakOR (full : Bool) (a b : ℕ)
    (size : N < 2 ^ a * window full (3 ^ b)) :
    ∃ (P : Poly (ZMod 2) (Fin N) (2 ^ a - 1))
      (Q : Poly (ZMod 3) (Fin N) (degree₃ full (3 ^ b))), WeakORPair P Q := by
  obtain ⟨u, hu⟩ := scale_exists a b
  obtain ⟨P, hP⟩ := (hasDeg_qFun (copies N 1) a).toPoly (by simp [qFun_eq, copies_weight])
  obtain ⟨Q, hQ⟩ := (ternary_degree (N := N) full b u).toPoly (by
    simp [ternary, FFun_eq, copies_weight, choose_digit_zmod, joinDigits])
  refine ⟨P, Q, ?_⟩
  intro V hv h
  rw [hP, hQ, qFun_eq_zero_iff, copies_weight, one_mul] at h
  exact ternary_ne full hu hv (lt_of_le_of_lt (card_finset_fin_le V) size) h.1 h.2

/-! ## From the weak OR to an explicit factorization over Z/6Z -/

abbrev Word (N q : ℕ) := Fin N → Fin q

/-- One coordinate per allowed support and assignment of symbols to it. -/
abbrev Feature (N q d : ℕ) :=
  Σ s : {s : Finset (Fin N) // s.card ≤ d}, (↥s.val → Fin q)

variable {q d e : ℕ}

def mismatches (x y : Word N q) := univ.filter (fun i => x i ≠ y i)

lemma mismatches_empty (x y : Word N q) : mismatches x y = ∅ ↔ x = y := by
  simp [mismatches, Finset.filter_eq_empty_iff, funext_iff]

def left (c : Finset (Fin N) → ZMod 6) (x : Word N q) (z : Feature N q d) : ZMod 6 :=
  if z.2 = fun i => x i.val then c z.1.val else 0

def right (y : Word N q) (z : Feature N q d) : ZMod 6 :=
  if ∀ i, z.2 i ≠ y i.val then 1 else 0

lemma dot_eq (c : Finset (Fin N) → ZMod 6)
    (hc : ∀ s, d < s.card → c s = 0) (x y : Word N q) :
    ∑ z : Feature N q d, left c x z * right y z =
    ∑ s ∈ (mismatches x y).powerset, c s := by
  let f (s : Finset (Fin N)) := if s ⊆ mismatches x y then c s else 0
  rw [Fintype.sum_sigma]
  calc
    _ = ∑ s : {s : Finset (Fin N) // s.card ≤ d}, f s.val := by
      apply sum_congr rfl
      intro s _
      have h : (∀ i : ↥s.val, x i.val ≠ y i.val) ↔ s.val ⊆ mismatches x y := by
        simp [Finset.subset_iff, mismatches]
      simp only [left, right, ite_mul, zero_mul, Fintype.sum_ite_eq', h, f]
      split <;> simp
    _ = ∑ s ∈ univ.filter (fun s : Finset (Fin N) => s.card ≤ d), f s :=
      (sum_subtype _ (by simp) f).symm
    _ = ∑ s : Finset (Fin N), f s := by
      apply sum_subset (subset_univ _)
      intro s _ hs
      simp at hs
      simp [f, hc s hs]
    _ = _ := by
      unfold f
      rw [← sum_filter]
      congr 1
      ext s
      simp

/-- Exact feature count, including the unused constant coordinate. -/
theorem feature_card (N q d : ℕ) :
    Fintype.card (Feature N q d) =
      ∑ j ∈ range (N+1), N.choose j * (if j ≤ d then q^j else 0) := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
  rw [← sum_subtype (univ.filter (fun s : Finset (Fin N) => s.card ≤ d))
      (by simp) (fun s => q^s.card), sum_filter]
  simpa [smul_eq_mul] using
    (sum_powerset_apply_card (x := (univ : Finset (Fin N)))
      (fun j => if j ≤ d then q^j else 0))

def crt : ZMod 6 ≃+* ZMod 2 × ZMod 3 :=
  ZMod.chineseRemainder (by decide : Nat.Coprime 2 3)

theorem lift {P : Poly (ZMod 2) (Fin N) d} {Q : Poly (ZMod 3) (Fin N) e}
    (h : WeakORPair P Q) (q : ℕ) :
    ∃ U V : Word N q → Feature N q (max d e) → ZMod 6,
      ∀ x y, (∑ z, U x z * V y z) = 0 ↔ x = y := by
  let c (s : Finset (Fin N)) := crt.symm (P.coeff s, Q.coeff s)
  have hc : ∀ s, max d e < s.card → c s = 0 := by
    intro s hs
    simp [c, P.coeff_eq_zero s (.inr (by omega)), Q.coeff_eq_zero s (.inr (by omega))]
  refine ⟨left c, right, fun x y => ?_⟩
  rw [dot_eq c hc, ← mismatches_empty, ← crt.map_eq_zero_iff]
  simp only [map_sum, c, RingEquiv.apply_symm_apply]
  rw [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum]
  constructor
  · intro hz
    by_contra hn
    exact h _ (ne_empty_iff_nonempty.mp hn) hz
  · intro he
    rw [he]
    simp [P.coeff_eq_zero ∅ (.inl rfl), Q.coeff_eq_zero ∅ (.inl rfl)]

/-- For every alphabet, the modified BBR tests give q^N matching pairs
in the coordinate space counted by feature_card. -/
theorem matching (full : Bool) (a b q : ℕ)
    (size : N < 2 ^ a * window full (3 ^ b)) :
    ∃ U V : Word N q → Feature N q (max (2 ^ a - 1) (degree₃ full (3 ^ b))) → ZMod 6,
      ∀ x y, (∑ z, U x z * V y z) = 0 ↔ x = y := by
  obtain ⟨_, _, h⟩ := weakOR full a b size
  exact lift h q

/-! ## The continuous normalization and the two discrete power grids -/

/-- With β = max x z, the leading coefficient after choosing the alphabet
is v min(x,z) (1-β). The two variants use v = 2 and v = 3/2. -/
def score (v x z : ℝ) := v * min x z * (1 - max x z)

private lemma score_ge {v x z : ℝ} (h : 3/10 ≤ v * x * (1-z))
    (k : 3/10 ≤ v * z * (1-x)) : 3/10 ≤ score v x z := by
  rcases le_total x z with h'|h'
  · simpa [score, min_eq_left h', max_eq_right h'] using h
  · simpa [score, min_eq_right h', max_eq_left h'] using k

private lemma dyadic {T y r : ℝ} (ht : 0 < T) (hy : 0 < y)
    (hr : y ≤ (y-r)*T) :
    ∃ a : ℕ, (2:ℝ)^a / T * y ≤ y-r ∧ y-r < 2 * ((2:ℝ)^a / T) * y := by
  obtain ⟨a, ha, ha'⟩ := exists_nat_pow_near
    (show 1 ≤ (y-r)*T/y by rw [le_div_iff₀ hy, one_mul]; exact hr)
    (by norm_num : (1:ℝ) < 2)
  rw [le_div_iff₀ hy] at ha
  rw [div_lt_iff₀ hy, pow_succ] at ha'
  refine ⟨a, ?_, ?_⟩
  · rw [div_mul_eq_mul_div, div_le_iff₀ ht]
    exact ha
  · rw [← mul_div_assoc, div_mul_eq_mul_div, lt_div_iff₀ ht]
    linarith

/-- The exact 3/10 rounding step for every real scale T ≥ 10.
No assumption on the relative phases of powers of two and three. -/
theorem uniform_grid (T : ℝ) (hT : 10 ≤ T) :
    ∃ a b : ℕ, 3/10 ≤ score 2 (2^a/T) (3^b/T) ∨
      3/10 ≤ score (3/2) (2^a/T) (2*(3^b/T)) := by
  have ht : 0 < T := by linarith
  obtain ⟨b, hb, hb'⟩ := exists_nat_pow_near
    (show 1 ≤ 3*T/5 by linarith) (by norm_num : (1:ℝ) < 3)
  rw [pow_succ] at hb'
  let y := (3:ℝ)^b/T
  have yl : 1/5 < y := (lt_div_iff₀ ht).mpr (by linarith)
  have yh : y ≤ 3/5 := (div_le_iff₀ ht).mpr (by linarith)
  have yp : 0 < y := by linarith
  by_cases h : 1/4 ≤ y
  · obtain ⟨a, lo, hi⟩ := dyadic (r := 3/20) ht yp (by nlinarith)
    refine ⟨a,b, Or.inl (score_ge ?_ ?_)⟩
    · change 3/10 ≤ 2 * _ * (1-y)
      apply le_of_mul_le_mul_right _ yp
      nlinarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr yh),
        mul_le_mul_of_nonneg_right hi.le (show 0 ≤ 1-y by linarith)]
    · change 3/10 ≤ 2 * y * _
      linarith
  · obtain ⟨a, lo, hi⟩ := dyadic (r := 1/20) ht yp (by nlinarith)
    have gap := mul_nonneg (sub_nonneg.mpr yl.le) (sub_nonneg.mpr (not_le.mp h).le)
    by_cases k : (2:ℝ)^a/T * y ≤ y - 1/10
    · refine ⟨a,b,Or.inr (score_ge ?_ ?_)⟩
      · change 3/10 ≤ 3/2 * _ * (1-2*y)
        apply le_of_mul_le_mul_right _ yp
        nlinarith only [gap, yl,
          mul_le_mul_of_nonneg_right hi.le (show 0 ≤ 1-2*y by linarith)]
      · change 3/10 ≤ 3/2 * (2*y) * _
        linarith
    · refine ⟨a,b+1,Or.inl ?_⟩
      rw [pow_succ', mul_div_assoc]
      change 3/10 ≤ score 2 _ (3*y)
      apply score_ge
      · apply le_of_mul_le_mul_right _ yp
        nlinarith only [gap, yl,
          mul_le_mul_of_nonneg_right (not_le.mp k).le (show 0 ≤ 1-3*y by linarith)]
      · linarith

open Filter Real
open scoped Topology

/-- Transfer the balanced logarithmic size and dimension estimates to the
normalized coefficient. The estimates themselves are explicit hypotheses. -/
theorem half_of_growth (d m M : ℕ → ℝ) (hd : Tendsto d atTop atTop)
    (hm : Tendsto (fun i => log (m i) / (d i * log (d i))) atTop (𝓝 2))
    (hM : Tendsto (fun i => log (M i) / ((d i)^2 * log (d i))) atTop (𝓝 2)) :
    Tendsto (fun i => log (M i) * log (log (m i)) / log (m i)^2)
      atTop (𝓝 (1/2)) := by
  have ld := tendsto_log_atTop.comp hd
  have small : Tendsto (fun i => log (log (d i)) / log (d i)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp ld
  have err := (hm.log (by norm_num)).div_atTop ld
  have pos := hm.eventually (lt_mem_nhds (by norm_num : (0:ℝ) < 2))
  have ratio : Tendsto (fun i => log (log (m i)) / log (d i)) atTop (𝓝 1) := by
    have ht := (tendsto_const_nhds (x := (1:ℝ))).add (small.add err)
    rw [show (1:ℝ)+(0+0) = 1 by norm_num] at ht
    apply ht.congr'
    filter_upwards [hd.eventually (eventually_gt_atTop 1), pos] with i hi hp
    have hd' : 0 < d i := by linarith
    have hl := log_pos hi
    change 0 < log (m i) / (d i * log (d i)) at hp
    have hm' := (div_pos_iff_of_pos_right (mul_pos hd' hl)).mp hp
    change 1 + (log (log (d i)) / log (d i) +
      log (log (m i) / (d i * log (d i))) / log (d i)) = _
    rw [Real.log_div hm'.ne' (mul_pos hd' hl).ne', Real.log_mul hd'.ne' hl.ne']
    field_simp
    ring
  have ht := (hM.mul ratio).div (hm.pow 2) (by norm_num)
  rw [show (2:ℝ)*1/2^2 = 1/2 by norm_num] at ht
  apply ht.congr'
  filter_upwards [hd.eventually (eventually_gt_atTop 1), pos] with i hi hp
  have hd' : 0 < d i := by linarith
  have hl := log_pos hi
  change 0 < log (m i) / (d i * log (d i)) at hp
  have hm' := (div_pos_iff_of_pos_right (mul_pos hd' hl)).mp hp
  dsimp
  field_simp

end Mod6Statements.MuseMatching
