import Mathlib

/-!
# Lifting maps for symmetric mod-6 weak-OR pairs

A *symmetric pair* is `g2 : ℕ → ZMod 2`, `g3 : ℕ → ZMod 3`, read as functions of the
Hamming weight `s`.  It *covers* `W` if `g2 0 = 0`, `g3 0 = 0` and for every
`1 ≤ s ≤ W` one of `g2 s`, `g3 s` is nonzero.  On the Johnson slice `J(n,w)` with
`w ≤ W` such a pair gives a `Z/6` matching-vector family of size `binom n w`
whose dimension is at most `binom n ≤ max(d2,d3)` (`d_p` the binomial degree of `g_p`).

`HasBinDeg p f d` says `f s = ∑_{k ≤ d} c_k * binom s k` in `ZMod p`.

Main results:
* `hasBinDeg_comp_mul`: precomposition with `s ↦ α * s` keeps the binomial degree.
* `hasBinDeg_periodic`: binomial degree `< p ^ k` implies period `p ^ k` (`p` prime).
* `lift2_hasBinDeg`, `lift3_hasBinDeg`: the lifted functions have degree `2d+1`, `3d+2`.
* `lift2_covers`, `lift3_covers`: the lifts double / triple `W + 1`, and the first common
  zero moves from `W + 1` to `2 (W + 1)` / `3 (W + 1)`.
* `seed9_*`: the degree-9 mod-3 seed covering `[1,18]` with common zero `19`.
* `liftFamily`: for all `i j` there is a pair of degrees `≤ 2^i - 1`, `≤ 10 * 3^j - 1`
  whose first common zero is exactly `19 * 2^i * 3^j`
  (`λ = (W+1)/((d2+1)(d3+1)) = 19/10`).
-/

open Finset Function fwdDiff

namespace Mod6Statements.QuotientMVLift

/-- binomial-basis expansion of degree `≤ d` -/
def HasBinDeg (p : ℕ) (f : ℕ → ZMod p) (d : ℕ) : Prop :=
  ∃ c : ℕ → ZMod p, ∀ s, f s = ∑ k ∈ range (d + 1), c k * (s.choose k : ZMod p)

/-- a symmetric pair covers `[1, W]` -/
def Covers (g2 : ℕ → ZMod 2) (g3 : ℕ → ZMod 3) (W : ℕ) : Prop :=
  g2 0 = 0 ∧ g3 0 = 0 ∧ ∀ s, 1 ≤ s → s ≤ W → g2 s ≠ 0 ∨ g3 s ≠ 0

/-! ### Forward differences and binomial degree -/

section fwd

variable {R : Type*} [CommRing R]

lemma iter_fwdDiff_zero_of_le {f : ℕ → R} {d : ℕ} (hf : (fwdDiff 1)^[d + 1] f = 0) {k : ℕ}
    (hk : d + 1 ≤ k) : (fwdDiff 1)^[k] f = 0 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [add_comm, iterate_add_apply, hf]
  clear hk
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [iterate_succ_apply', ih]
    funext x
    simp [fwdDiff]

/-- Gregory–Newton, truncated at degree `d`. -/
lemma newton_trunc {f : ℕ → R} {d : ℕ} (hf : (fwdDiff 1)^[d + 1] f = 0) (y n : ℕ) :
    f (y + n) = ∑ k ∈ range (d + 1), (n.choose k : R) * (fwdDiff 1)^[k] f y := by
  have h := shift_eq_sum_fwdDiff_iter (1 : ℕ) f n y
  simp only [smul_eq_mul, mul_one] at h
  rw [h]
  have hA : ∑ k ∈ range (n + 1), n.choose k • (fwdDiff 1)^[k] f y
      = ∑ k ∈ range (n + d + 2), (n.choose k : R) * (fwdDiff 1)^[k] f y := by
    rw [← sum_subset (range_subset_range.2 (by omega : n + 1 ≤ n + d + 2))]
    · exact sum_congr rfl fun k _ => by rw [nsmul_eq_mul]
    · intro k hk hk'
      simp only [mem_range, not_lt] at hk hk'
      rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]
  rw [hA, ← sum_subset (range_subset_range.2 (by omega : d + 1 ≤ n + d + 2))]
  intro k _ hk'
  simp only [mem_range, not_lt] at hk'
  rw [iter_fwdDiff_zero_of_le hf hk', Pi.zero_apply, mul_zero]

lemma hasBinDeg_iff_fwdDiff {p : ℕ} (f : ℕ → ZMod p) (d : ℕ) :
    HasBinDeg p f d ↔ (fwdDiff 1)^[d + 1] f = 0 := by
  constructor
  · rintro ⟨c, hc⟩
    have : f = ∑ k ∈ range (d + 1), (fun s : ℕ => c k * (s.choose k : ZMod p)) := by
      funext s; rw [hc s, Finset.sum_apply]
    rw [this, fwdDiff_iter_finsetSum]
    refine sum_eq_zero fun k hk => ?_
    have hk' : k < d + 1 := mem_range.1 hk
    have hsm : (fun s : ℕ => c k * (s.choose k : ZMod p)) = c k • (fun s : ℕ => (s.choose k : ZMod p)) := by
      funext s; simp [smul_eq_mul]
    rw [hsm, fwdDiff_iter_const_smul]
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_lt hk'
    rw [show d + 1 = (j + 1) + k by omega, iterate_add_apply]
    have h0 := fwdDiff_iter_choose (R := ZMod p) 0 k
    simp only [add_zero, Nat.choose_zero_right, Nat.cast_one] at h0
    rw [h0, iterate_succ_apply]
    have : (fwdDiff 1) (fun _ : ℕ => (1 : ZMod p)) = 0 := by funext x; simp [fwdDiff]
    rw [this]
    have hz : ∀ m, (fwdDiff 1)^[m] (0 : ℕ → ZMod p) = 0 := by
      intro m; induction m with
      | zero => rfl
      | succ m ih => rw [iterate_succ_apply', ih]; funext x; simp [fwdDiff]
    rw [hz, smul_zero]
  · intro hf
    refine ⟨fun k => (fwdDiff 1)^[k] f 0, fun s => ?_⟩
    have := newton_trunc hf 0 s
    rw [zero_add] at this
    rw [this]
    exact sum_congr rfl fun k _ => mul_comm _ _

end fwd

/-! ### Precomposition with multiplication keeps the degree -/

/-- `∑_j (-1)^(n-j) binom n j * binom (α j) k = 0` for `k < n`. -/
lemma alt_sum_choose_mul_eq_zero (α k n : ℕ) (hk : k < n) :
    ∑ j ∈ range (n + 1), ((-1 : ℤ) ^ (n - j) * n.choose j) * ((α * j).choose k : ℤ) = 0 := by
  set Q : Polynomial ℚ := (descPochhammer ℚ k).comp (Polynomial.C (α : ℚ) * Polynomial.X)
  have hdeg : Q.natDegree < n := by
    have h1 := Polynomial.natDegree_comp_le (p := descPochhammer ℚ k)
      (q := Polynomial.C (α : ℚ) * Polynomial.X)
    have h2 : (Polynomial.C (α : ℚ) * Polynomial.X).natDegree ≤ 1 := by
      exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    rw [descPochhammer_natDegree] at h1
    calc Q.natDegree ≤ k * (Polynomial.C (α : ℚ) * Polynomial.X).natDegree := h1
      _ ≤ k * 1 := Nat.mul_le_mul_left _ h2
      _ < n := by omega
  have hz := congrFun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hdeg) 0
  rw [fwdDiff_iter_eq_sum_shift] at hz
  simp only [zero_add, Pi.zero_apply] at hz
  have hev : ∀ j : ℕ, Q.eval ((j : ℕ) • (1 : ℚ)) = ((α * j).descFactorial k : ℚ) := by
    intro j
    simp only [Q, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, nsmul_eq_mul, mul_one]
    rw [← descPochhammer_eval_eq_descFactorial ℚ (α * j) k]
    push_cast; ring_nf
  simp_rw [hev] at hz
  have hq : (∑ j ∈ range (n + 1), ((-1 : ℤ) ^ (n - j) * n.choose j) *
      ((α * j).descFactorial k : ℤ) : ℤ) = 0 := by
    have : ((∑ j ∈ range (n + 1), ((-1 : ℤ) ^ (n - j) * n.choose j) *
        ((α * j).descFactorial k : ℤ) : ℤ) : ℚ) = 0 := by
      rw [← hz]; push_cast
      exact sum_congr rfl fun j _ => by rw [zsmul_eq_mul]; push_cast; ring
    exact_mod_cast this
  have hfac : ∀ j, ((α * j).descFactorial k : ℤ) = (k.factorial : ℤ) * ((α * j).choose k : ℤ) := by
    intro j; rw [Nat.descFactorial_eq_factorial_mul_choose]; push_cast; ring
  simp_rw [hfac] at hq
  have hk0 : (k.factorial : ℤ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
  have : (k.factorial : ℤ) * ∑ j ∈ range (n + 1), ((-1 : ℤ) ^ (n - j) * n.choose j) *
      ((α * j).choose k : ℤ) = 0 := by
    rw [mul_sum, ← hq]; exact sum_congr rfl fun j _ => by ring
  exact (mul_eq_zero.1 this).resolve_left hk0

theorem hasBinDeg_comp_mul {p : ℕ} {f : ℕ → ZMod p} {d : ℕ} (hf : HasBinDeg p f d) (α : ℕ) :
    HasBinDeg p (fun s => f (α * s)) d := by
  rw [hasBinDeg_iff_fwdDiff] at hf ⊢
  funext y
  rw [fwdDiff_iter_eq_sum_shift]
  simp only [smul_eq_mul, mul_one, Pi.zero_apply]
  have hexp : ∀ j, f (α * (y + j)) =
      ∑ k ∈ range (d + 1), ((α * j).choose k : ZMod p) * (fwdDiff 1)^[k] f (α * y) := by
    intro j; rw [mul_add]; exact newton_trunc hf (α * y) (α * j)
  simp_rw [hexp, smul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun k hk => ?_
  have hk' : k < d + 1 := mem_range.1 hk
  have key := alt_sum_choose_mul_eq_zero α k (d + 1) hk'
  have : ∑ j ∈ range (d + 1 + 1), ((-1 : ℤ) ^ (d + 1 - j) * ((d + 1).choose j : ℤ)) •
      (((α * j).choose k : ZMod p) * (fwdDiff 1)^[k] f (α * y))
      = ((∑ j ∈ range (d + 1 + 1), ((-1 : ℤ) ^ (d + 1 - j) * ((d + 1).choose j : ℤ)) *
          ((α * j).choose k : ℤ) : ℤ) : ZMod p) * (fwdDiff 1)^[k] f (α * y) := by
    push_cast
    rw [sum_mul]
    exact sum_congr rfl fun j _ => by rw [zsmul_eq_mul]; push_cast; ring
  rw [this, key, Int.cast_zero, zero_mul]

/-! ### Periodicity: binomial degree `< p ^ k` gives period `p ^ k` -/

lemma choose_add_prime_pow {p : ℕ} [hp : Fact p.Prime] (k s m : ℕ) (hm : m < p ^ k) :
    ((s + p ^ k).choose m : ZMod p) = (s.choose m : ZMod p) := by
  rw [Nat.add_choose_eq]
  push_cast
  rw [Finset.sum_eq_single (m, 0)]
  · simp
  · rintro ⟨i, j⟩ hij hne
    have hij' : i + j = m := by simpa using hij
    have hj : j ≠ 0 := by
      intro h; apply hne; rw [h, add_zero] at hij'; rw [hij', h]
    have hdvd : p ∣ (p ^ k).choose j := hp.out.dvd_choose_pow hj (by omega)
    rw [(ZMod.natCast_eq_zero_iff _ _).2 hdvd, mul_zero]
  · intro h; simp at h

theorem hasBinDeg_periodic {p : ℕ} [Fact p.Prime] {f : ℕ → ZMod p} {d k : ℕ}
    (hf : HasBinDeg p f d) (hd : d < p ^ k) (s : ℕ) : f (s + p ^ k) = f s := by
  obtain ⟨c, hc⟩ := hf
  rw [hc, hc]
  exact sum_congr rfl fun m hm => by
    rw [choose_add_prime_pow k s m (by have := mem_range.1 hm; omega)]

lemma periodic_iter {R : Type*} {g : ℕ → R} {P : ℕ} (hg : ∀ s, g (s + P) = g s) (s n : ℕ) :
    g (s + n * P) = g s := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.succ_mul, ← add_assoc, hg, ih]

/-! ### Degrees of the lifted functions (Lucas) -/

/-- `s * binom s m = (m+1) binom s (m+1) + m binom s m` -/
lemma mul_choose_eq (s m : ℕ) : s * s.choose m = (m + 1) * s.choose (m + 1) + m * s.choose m := by
  rcases le_or_gt m s with h | h
  · have := Nat.choose_succ_right_eq s m
    have hs : s = (s - m) + m := by omega
    calc s * s.choose m = ((s - m) + m) * s.choose m := by rw [← hs]
      _ = s.choose m * (s - m) + m * s.choose m := by ring
      _ = _ := by rw [← this]; ring
  · rw [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (by omega)]; simp

lemma choose_div_prime {p : ℕ} [Fact p.Prime] (s k : ℕ) :
    ((s / p).choose k : ZMod p) = (s.choose (p * k) : ZMod p) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := s) (k := p * k) (p := p)
  rw [Nat.mul_mod_right, Nat.choose_zero_right, one_mul, Nat.mul_div_cancel_left _ hp] at h
  exact ((ZMod.natCast_eq_natCast_iff _ _ _).2 h).symm

lemma sum_range_mul_two {M : Type*} [AddCommMonoid M] (F : ℕ → M) (n : ℕ) :
    ∑ m ∈ range (2 * n), F m = ∑ k ∈ range n, (F (2 * k) + F (2 * k + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ, add_assoc]

lemma sum_range_mul_three {M : Type*} [AddCommMonoid M] (F : ℕ → M) (n : ℕ) :
    ∑ m ∈ range (3 * n), F m = ∑ k ∈ range n, (F (3 * k) + F (3 * k + 1) + F (3 * k + 2)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 3 * (n + 1) = 3 * n + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ,
      sum_range_succ, ih, sum_range_succ]
    simp only [add_assoc]

/-- the mod-2 lift: `s ↦ s₀ + (1 + s₀) g (s / 2)` -/
def lift2fn (g : ℕ → ZMod 2) (s : ℕ) : ZMod 2 := (s : ZMod 2) + (1 + (s : ZMod 2)) * g (s / 2)

/-- the mod-3 lift: `s ↦ t₀ + (1 - t₀²) g (s / 3)` -/
def lift3fn (g : ℕ → ZMod 3) (s : ℕ) : ZMod 3 := (s : ZMod 3) + (1 - (s : ZMod 3) ^ 2) * g (s / 3)

lemma two_mul_choose (s k : ℕ) :
    (s : ZMod 2) * (s.choose (2 * k) : ZMod 2) = (s.choose (2 * k + 1) : ZMod 2) := by
  have h := congrArg (fun x : ℕ => (x : ZMod 2)) (mul_choose_eq s (2 * k))
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] at h
  have h2 : (2 : ZMod 2) = 0 := rfl
  rw [h, h2]; ring

lemma three_mul_choose (s k : ℕ) :
    (s : ZMod 3) * (s.choose (3 * k) : ZMod 3) = (s.choose (3 * k + 1) : ZMod 3) := by
  have h := congrArg (fun x : ℕ => (x : ZMod 3)) (mul_choose_eq s (3 * k))
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] at h
  have h3 : (3 : ZMod 3) = 0 := rfl
  rw [h, h3]; ring

lemma three_mul_choose' (s k : ℕ) :
    (s : ZMod 3) * (s.choose (3 * k + 1) : ZMod 3)
      = 2 * (s.choose (3 * k + 2) : ZMod 3) + (s.choose (3 * k + 1) : ZMod 3) := by
  have h := congrArg (fun x : ℕ => (x : ZMod 3)) (mul_choose_eq s (3 * k + 1))
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] at h
  have h3 : (3 : ZMod 3) = 0 := rfl
  rw [h, show 3 * k + 1 + 1 = 3 * k + 2 by ring, h3]; ring

theorem lift2_hasBinDeg {g : ℕ → ZMod 2} {d : ℕ} (hg : HasBinDeg 2 g d) :
    HasBinDeg 2 (lift2fn g) (2 * d + 1) := by
  obtain ⟨c, hc⟩ := hg
  refine ⟨fun m => (if m = 1 then 1 else 0) + c (m / 2), fun s => ?_⟩
  simp only [add_mul, sum_add_distrib, ite_mul, one_mul, zero_mul]
  simp only [sum_ite_eq', mem_range, (by omega : 1 < 2 * d + 1 + 1), ite_true,
    Nat.choose_one_right]
  rw [show 2 * d + 1 + 1 = 2 * (d + 1) by ring, sum_range_mul_two]
  simp only [lift2fn, hc, choose_div_prime (p := 2), mul_sum]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  have h1 : (2 * k) / 2 = k := by omega
  have h2 : (2 * k + 1) / 2 = k := by omega
  rw [h1, h2, ← two_mul_choose]
  ring

theorem lift3_hasBinDeg {g : ℕ → ZMod 3} {d : ℕ} (hg : HasBinDeg 3 g d) :
    HasBinDeg 3 (lift3fn g) (3 * d + 2) := by
  obtain ⟨c, hc⟩ := hg
  refine ⟨fun m => (if m = 1 then 1 else 0) +
      (if m % 3 = 1 then 2 else 1) * c (m / 3), fun s => ?_⟩
  simp only [add_mul, sum_add_distrib, ite_mul, one_mul, zero_mul]
  simp only [sum_ite_eq', mem_range, (by omega : 1 < 3 * d + 2 + 1), ite_true,
    Nat.choose_one_right]
  rw [show 3 * d + 2 + 1 = 3 * (d + 1) by ring, sum_range_mul_three]
  simp only [lift3fn, hc, choose_div_prime (p := 3), mul_sum]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  have e0 : (3 * k) / 3 = k := by omega
  have e1 : (3 * k + 1) / 3 = k := by omega
  have e2 : (3 * k + 2) / 3 = k := by omega
  have m0 : (3 * k) % 3 = 0 := by omega
  have m1 : (3 * k + 1) % 3 = 1 := by omega
  have m2 : (3 * k + 2) % 3 = 2 := by omega
  rw [e0, e1, e2, m0, m1, m2]
  simp only [show (0 : ℕ) = 1 ↔ False by simp, show (2 : ℕ) = 1 ↔ False by simp, ite_false,
    ite_true]
  have hA := three_mul_choose s k
  have hB := three_mul_choose' s k
  have hsq : (s : ZMod 3) ^ 2 * (s.choose (3 * k) : ZMod 3)
      = 2 * (s.choose (3 * k + 2) : ZMod 3) + (s.choose (3 * k + 1) : ZMod 3) := by
    rw [pow_two, mul_assoc, hA, hB]
  have h3 : (3 : ZMod 3) = 0 := rfl
  linear_combination (-(c k)) * hsq +
    (-(c k) * ((s.choose (3 * k + 2) : ZMod 3) + (s.choose (3 * k + 1) : ZMod 3))) * h3

/-! ### The covering lifts -/

theorem lift2_covers {g2 : ℕ → ZMod 2} {g3 : ℕ → ZMod 3} {W P α q : ℕ}
    (hc : Covers g2 g3 W) (hper : ∀ s, g3 (s + P) = g3 s) (hα : 2 * α = q * P + 1) :
    Covers (lift2fn g2) (fun s => g3 (α * s)) (2 * W + 1) := by
  obtain ⟨h20, h30, hcov⟩ := hc
  have hhalf : ∀ t, g3 (α * (2 * t)) = g3 t := by
    intro t
    rw [show α * (2 * t) = t + (q * t) * P by rw [← mul_assoc, mul_comm α 2, hα]; ring]
    exact periodic_iter hper t (q * t)
  refine ⟨by simp [lift2fn, h20], by simpa using h30, fun s hs1 hs2 => ?_⟩
  obtain ⟨t, rfl | rfl⟩ : ∃ t, s = 2 * t ∨ s = 2 * t + 1 := ⟨s / 2, by omega⟩
  · have hz : ((2 * t : ℕ) : ZMod 2) = 0 := by push_cast; rw [show (2 : ZMod 2) = 0 from rfl]; ring
    have := hcov t (by omega) (by omega)
    simp only [lift2fn, hz, zero_add, add_zero, one_mul, hhalf, show 2 * t / 2 = t by omega]
    exact this
  · left
    have hz : ((2 * t + 1 : ℕ) : ZMod 2) = 1 := by
      push_cast; rw [show (2 : ZMod 2) = 0 from rfl]; ring
    simp only [lift2fn, hz]
    rw [show (1 : ZMod 2) + 1 = 0 from rfl]
    simp

theorem lift2_zero {g2 : ℕ → ZMod 2} {g3 : ℕ → ZMod 3} {P α q z : ℕ}
    (hper : ∀ s, g3 (s + P) = g3 s) (hα : 2 * α = q * P + 1) (h2 : g2 z = 0) (h3 : g3 z = 0) :
    lift2fn g2 (2 * z) = 0 ∧ g3 (α * (2 * z)) = 0 := by
  constructor
  · have hz : ((2 * z : ℕ) : ZMod 2) = 0 := by push_cast; rw [show (2 : ZMod 2) = 0 from rfl]; ring
    simp [lift2fn, hz, h2, show 2 * z / 2 = z by omega]
  · rw [show α * (2 * z) = z + (q * z) * P by rw [← mul_assoc, mul_comm α 2, hα]; ring,
      periodic_iter hper, h3]

theorem lift3_covers {g2 : ℕ → ZMod 2} {g3 : ℕ → ZMod 3} {W P β q : ℕ}
    (hc : Covers g2 g3 W) (hper : ∀ s, g2 (s + P) = g2 s) (hβ : 3 * β = q * P + 1) :
    Covers (fun s => g2 (β * s)) (lift3fn g3) (3 * W + 2) := by
  obtain ⟨h20, h30, hcov⟩ := hc
  have hthird : ∀ t, g2 (β * (3 * t)) = g2 t := by
    intro t
    rw [show β * (3 * t) = t + (q * t) * P by rw [← mul_assoc, mul_comm β 3, hβ]; ring]
    exact periodic_iter hper t (q * t)
  refine ⟨by simpa using h20, by simp [lift3fn, h30], fun s hs1 hs2 => ?_⟩
  obtain ⟨t, r, hr, rfl⟩ : ∃ t r, r < 3 ∧ s = 3 * t + r := ⟨s / 3, s % 3, Nat.mod_lt _ (by norm_num), by omega⟩
  rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl
  · have hz : ((3 * t : ℕ) : ZMod 3) = 0 := by push_cast; rw [show (3 : ZMod 3) = 0 from rfl]; ring
    have := hcov t (by omega) (by omega)
    simp only [add_zero, lift3fn, hz, zero_add, hthird, show 3 * t / 3 = t by omega]
    simpa using this
  · right
    have hx : ((3 * t + 1 : ℕ) : ZMod 3) = 1 := by
      push_cast; rw [show (3 : ZMod 3) = 0 from rfl]; ring
    have h0 : (1 : ZMod 3) - 1 ^ 2 = 0 := by decide
    rw [lift3fn, hx, h0, zero_mul, add_zero]; decide
  · right
    have hx : ((3 * t + 2 : ℕ) : ZMod 3) = 2 := by
      push_cast; rw [show (3 : ZMod 3) = 0 from rfl]; ring
    have h0 : (1 : ZMod 3) - 2 ^ 2 = 0 := by decide
    rw [lift3fn, hx, h0, zero_mul, add_zero]; decide

theorem lift3_zero {g2 : ℕ → ZMod 2} {g3 : ℕ → ZMod 3} {P β q z : ℕ}
    (hper : ∀ s, g2 (s + P) = g2 s) (hβ : 3 * β = q * P + 1) (h2 : g2 z = 0) (h3 : g3 z = 0) :
    g2 (β * (3 * z)) = 0 ∧ lift3fn g3 (3 * z) = 0 := by
  constructor
  · rw [show β * (3 * z) = z + (q * z) * P by rw [← mul_assoc, mul_comm β 3, hβ]; ring,
      periodic_iter hper, h2]
  · have hz : ((3 * z : ℕ) : ZMod 3) = 0 := by push_cast; rw [show (3 : ZMod 3) = 0 from rfl]; ring
    simp [lift3fn, hz, h3, show 3 * z / 3 = z by omega]

/-! ### The degree-9 mod-3 seed and the infinite lifted family -/

/-- coefficients `c_1..c_9 = 1,2,1,2,1,2,1,2,1` -/
def seedCoeff (k : ℕ) : ZMod 3 := if k = 0 then 0 else if k % 2 = 1 then 1 else 2

/-- the pure mod-3 seed of binomial degree 9: nonzero on `[1,18]`, zero at `0` and `19` -/
def seed3 (s : ℕ) : ZMod 3 := ∑ k ∈ range 10, seedCoeff k * (s.choose k : ZMod 3)

theorem seed3_hasBinDeg : HasBinDeg 3 seed3 9 := ⟨seedCoeff, fun _ => rfl⟩

theorem seed3_values : seed3 0 = 0 ∧ (∀ s < 19, 1 ≤ s → seed3 s ≠ 0) ∧ seed3 19 = 0 := by
  decide

theorem seed_covers : Covers (fun _ => 0) seed3 18 :=
  ⟨rfl, seed3_values.1, fun s h1 h2 => Or.inr (seed3_values.2.1 s (by omega) h1)⟩

lemma hasBinDeg_zero (p d : ℕ) : HasBinDeg p (fun _ => 0) d := ⟨fun _ => 0, fun _ => by simp⟩

lemma exists_three_inv (i : ℕ) : ∃ β q : ℕ, 3 * β = q * 2 ^ i + 1 := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · exact ⟨1, 2, by norm_num⟩
  · have hco : Nat.Coprime 3 (2 ^ i) := Nat.Coprime.pow_right i (by norm_num)
    have h1 : 1 < 2 ^ i := Nat.one_lt_two_pow (by omega)
    obtain ⟨m, -, hm⟩ := Nat.exists_mul_mod_eq_one_of_coprime hco h1
    refine ⟨m, 3 * m / 2 ^ i, ?_⟩
    have := Nat.div_add_mod (3 * m) (2 ^ i)
    rw [hm] at this
    linarith [mul_comm (2 ^ i) (3 * m / 2 ^ i)]

/-- stage 1: `i` mod-2 lifts of the seed -/
theorem liftFamily2 (i : ℕ) : ∃ g2 : ℕ → ZMod 2, ∃ g3 : ℕ → ZMod 3,
    HasBinDeg 2 g2 (2 ^ i - 1) ∧ HasBinDeg 3 g3 9 ∧ Covers g2 g3 (19 * 2 ^ i - 1) ∧
    g2 (19 * 2 ^ i) = 0 ∧ g3 (19 * 2 ^ i) = 0 := by
  induction i with
  | zero =>
    refine ⟨fun _ => 0, seed3, hasBinDeg_zero 2 _, seed3_hasBinDeg, ?_, rfl, ?_⟩
    · simpa using seed_covers
    · simpa using seed3_values.2.2
  | succ i ih =>
    obtain ⟨g2, g3, hd2, hd3, hc, hz2, hz3⟩ := ih
    have hper : ∀ s, g3 (s + 3 ^ 3) = g3 s := hasBinDeg_periodic hd3 (by norm_num)
    have hα : 2 * 14 = 1 * 3 ^ 3 + 1 := by norm_num
    have hpos : 1 ≤ 2 ^ i := Nat.one_le_two_pow
    refine ⟨lift2fn g2, fun s => g3 (14 * s), ?_, hasBinDeg_comp_mul hd3 14, ?_, ?_⟩
    · have := lift2_hasBinDeg hd2
      rwa [show 2 * (2 ^ i - 1) + 1 = 2 ^ (i + 1) - 1 by rw [pow_succ]; omega] at this
    · have := lift2_covers hc hper hα
      rwa [show 2 * (19 * 2 ^ i - 1) + 1 = 19 * 2 ^ (i + 1) - 1 by rw [pow_succ]; omega] at this
    · have := lift2_zero hper hα hz2 hz3
      rwa [show 2 * (19 * 2 ^ i) = 19 * 2 ^ (i + 1) by rw [pow_succ]; ring] at this

/-- **The lifted family.**  For all `i j` there is a symmetric pair with binomial degrees
`d2 ≤ 2^i - 1`, `d3 ≤ 10 * 3^j - 1` covering `[1, W]`, `W = 19 * 2^i * 3^j - 1`, whose first
common zero is exactly `W + 1`.  Hence `(W+1) / ((d2+1)(d3+1)) ≥ 19/10` along the family. -/
theorem liftFamily (i j : ℕ) : ∃ g2 : ℕ → ZMod 2, ∃ g3 : ℕ → ZMod 3,
    HasBinDeg 2 g2 (2 ^ i - 1) ∧ HasBinDeg 3 g3 (10 * 3 ^ j - 1) ∧
    Covers g2 g3 (19 * 2 ^ i * 3 ^ j - 1) ∧
    g2 (19 * 2 ^ i * 3 ^ j) = 0 ∧ g3 (19 * 2 ^ i * 3 ^ j) = 0 := by
  induction j with
  | zero => simpa using liftFamily2 i
  | succ j ih =>
    obtain ⟨g2, g3, hd2, hd3, hc, hz2, hz3⟩ := ih
    have hpos : 1 ≤ 2 ^ i := Nat.one_le_two_pow
    have hpos3 : 1 ≤ 3 ^ j := Nat.one_le_pow _ _ (by norm_num)
    have hper : ∀ s, g2 (s + 2 ^ i) = g2 s := hasBinDeg_periodic hd2 (by omega)
    obtain ⟨β, q, hβ⟩ := exists_three_inv i
    refine ⟨fun s => g2 (β * s), lift3fn g3, hasBinDeg_comp_mul hd2 β, ?_, ?_, ?_⟩
    · have := lift3_hasBinDeg hd3
      rwa [show 3 * (10 * 3 ^ j - 1) + 2 = 10 * 3 ^ (j + 1) - 1 by rw [pow_succ]; omega] at this
    · have := lift3_covers hc hper hβ
      have hp : 1 ≤ 19 * 2 ^ i * 3 ^ j :=
        Nat.one_le_iff_ne_zero.2 (by positivity)
      have he : 19 * 2 ^ i * 3 ^ (j + 1) = 3 * (19 * 2 ^ i * 3 ^ j) := by ring
      rwa [show 3 * (19 * 2 ^ i * 3 ^ j - 1) + 2 = 19 * 2 ^ i * 3 ^ (j + 1) - 1 by
        rw [he]; omega] at this
    · have := lift3_zero hper hβ hz2 hz3
      rwa [show 3 * (19 * 2 ^ i * 3 ^ j) = 19 * 2 ^ i * 3 ^ (j + 1) by rw [pow_succ]; ring] at this

/-- The instance `a = 4`, `d3 = 9`: degrees `(15, 9)`, sharp `W = 303`. -/
theorem instance_W303 : ∃ g2 : ℕ → ZMod 2, ∃ g3 : ℕ → ZMod 3,
    HasBinDeg 2 g2 15 ∧ HasBinDeg 3 g3 9 ∧ Covers g2 g3 303 ∧ g2 304 = 0 ∧ g3 304 = 0 := by
  simpa using liftFamily 4 0

/-! ### From a covering pair to a `Z/6` matching-vector family on the slice -/

section MV

variable {n : ℕ}

lemma trunc_sum_eq {R : Type*} [CommRing R] (c : ℕ → R) (s D : ℕ) :
    ∑ m ∈ range (s + 1), (s.choose m) • (if m ≤ D then c m else 0)
      = ∑ k ∈ range (D + 1), c k * (s.choose k : R) := by
  have h1 : ∑ m ∈ range (s + 1), (s.choose m) • (if m ≤ D then c m else 0)
      = ∑ m ∈ range (s + D + 2), (if m ≤ D then c m * (s.choose m : R) else 0) := by
    rw [← sum_subset (range_subset_range.2 (by omega : s + 1 ≤ s + D + 2))]
    · refine sum_congr rfl fun m _ => ?_
      split_ifs <;> simp [nsmul_eq_mul, mul_comm]
    · intro m _ hm
      simp only [mem_range, not_lt] at hm
      rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
  have h2 : ∑ k ∈ range (D + 1), c k * (s.choose k : R)
      = ∑ m ∈ range (s + D + 2), (if m ≤ D then c m * (s.choose m : R) else 0) := by
    rw [← sum_subset (range_subset_range.2 (by omega : D + 1 ≤ s + D + 2))]
    · exact sum_congr rfl fun m hm => by simp [show m ≤ D by have := mem_range.1 hm; omega]
    · intro m _ hm
      simp only [mem_range, not_lt] at hm
      simp [show ¬ m ≤ D by omega]
  rw [h1, h2]

/-- CRT combination of the two coefficient sequences -/
def crtCoeff (c2 : ℕ → ZMod 2) (c3 : ℕ → ZMod 3) (k : ℕ) : ZMod 6 :=
  3 * ((c2 k).val : ZMod 6) + 4 * ((c3 k).val : ZMod 6)

/-- `u_x(T) = a_{|T|} [T ⊆ x]` on the coordinates `|T| ≤ D` -/
def mvU (D : ℕ) (a : ℕ → ZMod 6) (x T : Finset (Fin n)) : ZMod 6 :=
  if T ⊆ x ∧ T.card ≤ D then a T.card else 0

/-- `v_y(T) = [T ∩ y = ∅]` on the coordinates `|T| ≤ D` -/
def mvV (D : ℕ) (y T : Finset (Fin n)) : ZMod 6 :=
  if Disjoint T y ∧ T.card ≤ D then 1 else 0

lemma mv_inner (D : ℕ) (a : ℕ → ZMod 6) (x y : Finset (Fin n)) :
    ∑ T, mvU D a x T * mvV D y T
      = ∑ m ∈ range ((x \ y).card + 1), ((x \ y).card.choose m) • (if m ≤ D then a m else 0) := by
  rw [← Finset.sum_powerset_apply_card]
  have : ∀ T : Finset (Fin n), mvU D a x T * mvV D y T
      = if T ∈ (x \ y).powerset then (if T.card ≤ D then a T.card else 0) else 0 := by
    intro T
    simp only [mvU, mvV, mem_powerset, subset_sdiff]
    by_cases h1 : T ⊆ x <;> by_cases h2 : Disjoint T y <;> by_cases h3 : T.card ≤ D <;> simp [*]
  simp_rw [this]
  rw [Finset.sum_ite_mem, univ_inter]

lemma zmod6_eq_zero_iff (z : ZMod 6) :
    z = 0 ↔ (ZMod.castHom (show 2 ∣ 6 by norm_num) (ZMod 2) z = 0 ∧
      ZMod.castHom (show 3 ∣ 6 by norm_num) (ZMod 3) z = 0) := by
  revert z; decide

lemma cast2_crt (c2 : ℕ → ZMod 2) (c3 : ℕ → ZMod 3) (k : ℕ) :
    ZMod.castHom (show 2 ∣ 6 by norm_num) (ZMod 2) (crtCoeff c2 c3 k) = c2 k := by
  simp only [crtCoeff, map_add, map_mul, map_natCast, map_ofNat, ZMod.natCast_zmod_val]
  have h3 : (3 : ZMod 2) = 1 := rfl
  have h4 : (4 : ZMod 2) = 0 := rfl
  rw [h3, h4]; ring

lemma cast3_crt (c2 : ℕ → ZMod 2) (c3 : ℕ → ZMod 3) (k : ℕ) :
    ZMod.castHom (show 3 ∣ 6 by norm_num) (ZMod 3) (crtCoeff c2 c3 k) = c3 k := by
  simp only [crtCoeff, map_add, map_mul, map_natCast, map_ofNat, ZMod.natCast_zmod_val]
  have h3 : (3 : ZMod 3) = 0 := rfl
  have h4 : (4 : ZMod 3) = 1 := rfl
  rw [h3, h4]; ring

/-- **Matching vectors from a covering pair.**  If `g2`, `g3` have binomial degree `≤ D` and
cover `W ≥ w`, then on the slice `{x : |x| = w}` the vectors `u_x = mvU D a x`, `v_y = mvV D y`
(`a` the CRT coefficients) are supported on the `∑_{k ≤ D} binom n k` coordinates `|T| ≤ D`
and satisfy `⟨u_x, v_y⟩ = 0 (mod 6) ↔ x = y`. -/
theorem mv_of_covers {g2 : ℕ → ZMod 2} {g3 : ℕ → ZMod 3} {D W w : ℕ}
    (h2 : HasBinDeg 2 g2 D) (h3 : HasBinDeg 3 g3 D) (hc : Covers g2 g3 W) (hw : w ≤ W) :
    ∃ a : ℕ → ZMod 6,
      (∀ x y T : Finset (Fin n), D < T.card → mvU D a x T = 0 ∧ mvV D y T = 0) ∧
      ∀ x y : Finset (Fin n), x.card = w → y.card = w →
        ((∑ T, mvU D a x T * mvV D y T) = 0 ↔ x = y) := by
  obtain ⟨c2, hc2⟩ := h2
  obtain ⟨c3, hc3⟩ := h3
  obtain ⟨h20, h30, hcov⟩ := hc
  refine ⟨crtCoeff c2 c3, fun x y T hT => ?_, fun x y hx hy => ?_⟩
  · simp [mvU, mvV, show ¬ T.card ≤ D by omega]
  set s := (x \ y).card with hs
  have hval2 : ZMod.castHom (show 2 ∣ 6 by norm_num) (ZMod 2) (∑ T, mvU D (crtCoeff c2 c3) x T * mvV D y T)
      = g2 s := by
    rw [mv_inner, map_sum, hc2, ← trunc_sum_eq]
    refine sum_congr rfl fun m _ => ?_
    rw [map_nsmul]
    congr 1
    split_ifs
    · exact cast2_crt c2 c3 m
    · exact map_zero _
  have hval3 : ZMod.castHom (show 3 ∣ 6 by norm_num) (ZMod 3) (∑ T, mvU D (crtCoeff c2 c3) x T * mvV D y T)
      = g3 s := by
    rw [mv_inner, map_sum, hc3, ← trunc_sum_eq]
    refine sum_congr rfl fun m _ => ?_
    rw [map_nsmul]
    congr 1
    split_ifs
    · exact cast3_crt c2 c3 m
    · exact map_zero _
  rw [zmod6_eq_zero_iff, hval2, hval3]
  constructor
  · intro ⟨hz2, hz3⟩
    by_contra hne
    have hs1 : 1 ≤ s := by
      rw [hs, Nat.one_le_iff_ne_zero, Ne, card_eq_zero, sdiff_eq_empty_iff_subset]
      intro hsub
      exact hne (eq_of_subset_of_card_le hsub (by omega))
    have hsw : s ≤ W := by
      have : s ≤ x.card := card_le_card sdiff_subset
      omega
    rcases hcov s hs1 hsw with h | h
    · exact h hz2
    · exact h hz3
  · rintro rfl
    simp only [hs, sdiff_self, bot_eq_empty, card_empty]
    exact ⟨h20, h30⟩

/-- the coordinate count -/
theorem mv_dimension (D : ℕ) :
    (univ.filter (fun T : Finset (Fin n) => T.card ≤ D)).card = ∑ k ∈ range (D + 1), n.choose k := by
  rw [card_eq_sum_ones, sum_filter]
  rw [← Finset.powerset_univ, Finset.sum_powerset_apply_card (fun m => if m ≤ D then 1 else 0)]
  simp only [card_univ, Fintype.card_fin, smul_eq_mul, mul_ite, mul_one, mul_zero]
  have := trunc_sum_eq (R := ℤ) (fun _ => 1) n D
  simp only [nsmul_eq_mul, one_mul, mul_ite, mul_one, mul_zero] at this
  exact_mod_cast this

/-- **Corollary (the λ = 19/10 family as matching vectors).**  For all `i j` and every `n`,
the slice `J(n, 19·2^i·3^j - 1)` carries a `Z/6` matching-vector family supported on the
`|T| ≤ max(2^i - 1, 10·3^j - 1)` coordinates. -/
theorem mv_liftFamily (i j : ℕ) : ∃ a : ℕ → ZMod 6,
    let D := max (2 ^ i - 1) (10 * 3 ^ j - 1)
    (∀ x y T : Finset (Fin n), D < T.card → mvU D a x T = 0 ∧ mvV D y T = 0) ∧
    ∀ x y : Finset (Fin n), x.card = 19 * 2 ^ i * 3 ^ j - 1 → y.card = 19 * 2 ^ i * 3 ^ j - 1 →
      ((∑ T, mvU D a x T * mvV D y T) = 0 ↔ x = y) := by
  obtain ⟨g2, g3, hd2, hd3, hc, -, -⟩ := liftFamily i j
  have mono : ∀ {p : ℕ} {f : ℕ → ZMod p} {d e : ℕ}, HasBinDeg p f d → d ≤ e → HasBinDeg p f e := by
    intro p f d e ⟨c, hc⟩ hde
    refine ⟨fun k => if k ≤ d then c k else 0, fun s => ?_⟩
    rw [hc, ← sum_subset (range_subset_range.2 (by omega : d + 1 ≤ e + 1))]
    · exact sum_congr rfl fun k hk => by simp [show k ≤ d by have := mem_range.1 hk; omega]
    · intro k _ hk
      simp only [mem_range, not_lt] at hk
      simp [show ¬ k ≤ d by omega]
  exact mv_of_covers (mono hd2 (le_max_left _ _)) (mono hd3 (le_max_right _ _)) hc le_rfl

end MV

end Mod6Statements.QuotientMVLift
