import Mod6WeakOR.Basic

open Finset

namespace Mod6Statements

/-! ## Wave 3. The symmetric regime `r = d`

Waves 1–2 bound weak-OR pairs when `deg q ≤ 3`. The diagonal regime, both
degrees equal to a growing `d`, is the gap between Tardos–Barrington
(`N ≤ O(d · 2^d)`, hence `d = Ω(log N)`) and Barrington–Beigel–Rudich
(`d = O(√N)`).

This file tests the two attacks that do not go through those low-degree
theorems. Neither produces `ω(log N)`, and the explicit non-symmetric
example does not grow into an `o(√N)` family. The obstructions are theorems.

* **Coordinate restriction.** `e₄` keeps a degree-4 monomial on every
  coordinate subcube of width at least 4 (`elemSym4_coordinate_degree_stays`).
  A first-moment deletion of expected width 2 has expected surviving
  monomials `< 1` (`elemSym4_first_moment_at_two`); expected width 3 already
  has expectation `≥ 1` for every `N ≥ 7` (`elemSym4_first_moment_at_three`).

* **Cohen–Tal budget on the scale `N = d · 2^d`.** Any `k` with
  `k + ctSum d k ≤ N` satisfies `k ≤ d + 1` (`ct_budget_dim_le`), and
  `2^{d+1} ≤ ∑_{j ≤ 2} C(N, j)` (`ct_scale_degree_one_survives`). The counting
  engine therefore does not force separator degree above 1. The Ax–Katz
  exponent on the same scale is `2^d - 1`, strictly larger
  (`axKatz_exponent_exceeds_subspace_budget`). Cardinality is not a subspace:
  `density_not_difference_closed`.

* **Block reduction to a quadratic, then `quadratic_weakORPair_card_le_linear`.**
  `t` blocks cost at least `C(t, d)`. The quadratic theorem needs
  `t ≥ 20d + 10`, and `d · 2^d < blockBudget d (20d + 10)`
  (`blockBudget_quadratic_threshold`), with the binomial at least `19^d`.

* **Explicit example.** The disjoint-pair polynomial of degree 2 is a weak-OR
  pair for at most five pairs. At `N = 10`, `max(deg q, o_{F3}) ≤ 2 < √10`.
  Six or more pairs have a nonempty common zero.
-/

/-! ### A. `e₄` and coordinate restrictions -/

/-- Coefficient of the elementary symmetric polynomial `e₄` over `ZMod 2`. -/
def elemSym4Coeff {N : ℕ} (s : Finset (Fin N)) : ZMod 2 :=
  if s.card = 4 then 1 else 0

/-- `e₄`: the sum of all square-free monomials of degree 4. -/
def elemSym4 (N : ℕ) : Poly (ZMod 2) (Fin N) 4 where
  coeff := elemSym4Coeff
  coeff_eq_zero := by
    intro s hs
    rcases hs with h0 | hgt
    · have : s.card ≠ 4 := by simp [h0]
      simp [elemSym4Coeff, this]
    · have : s.card ≠ 4 := by omega
      simp [elemSym4Coeff, this]

/-- Coefficient of `T` after fixing `fixedOne` to `1`. Variables outside
`T ∪ fixedOne` are fixed to `0`, so only monomials inside that union survive. -/
def restrictCoeff {N a : ℕ} (q : Poly (ZMod 2) (Fin N) a)
    (fixedOne T : Finset (Fin N)) : ZMod 2 :=
  ∑ U ∈ fixedOne.powerset, q.coeff (T ∪ U)

lemma elemSym4Coeff_eq_ite {N : ℕ} (s : Finset (Fin N)) :
    (elemSym4 N).coeff s = if s.card = 4 then 1 else 0 := rfl

theorem elemSym4_restrictCoeff_four {N : ℕ}
    (Free One T : Finset (Fin N))
    (hdisj : Disjoint Free One) (hT : T ⊆ Free) (hcard : T.card = 4) :
    restrictCoeff (elemSym4 N) One T = 1 := by
  have hTOne : Disjoint T One := Disjoint.mono_left hT hdisj
  have honly : ∀ U ∈ One.powerset,
      (elemSym4 N).coeff (T ∪ U) = if U = ∅ then 1 else 0 := by
    intro U hU
    rw [mem_powerset] at hU
    have hdisjU : Disjoint T U := Disjoint.mono_right hU hTOne
    have hcardU : (T ∪ U).card = T.card + U.card := card_union_of_disjoint hdisjU
    by_cases hU0 : U = ∅
    ·       simp [elemSym4Coeff_eq_ite, hU0, hcard]
    · have hpos : 0 < U.card := card_pos.mpr ((Finset.ne_empty_iff_nonempty).mp hU0)
      have hne : (T ∪ U).card ≠ 4 := by rw [hcardU, hcard]; omega
      simp [elemSym4Coeff_eq_ite, hne, hU0]
  unfold restrictCoeff
  rw [sum_congr rfl honly]
  have hempty : (∅ : Finset (Fin N)) ∈ One.powerset := empty_mem_powerset One
  rw [sum_eq_single (∅ : Finset (Fin N))]
  · simp
  · intro U _ hne
    simp [hne]
  · intro hnot
    exact absurd hempty hnot

/-- **Coordinate-restriction barrier.** Width at least 4 keeps `deg e₄ = 4`. -/
theorem elemSym4_coordinate_degree_stays {N : ℕ}
    (Free One : Finset (Fin N)) (hdisj : Disjoint Free One) (hfree : 4 ≤ Free.card) :
    ∃ T, T ⊆ Free ∧ T.card = 4 ∧ restrictCoeff (elemSym4 N) One T = 1 := by
  obtain ⟨T, hT, hcard⟩ := Finset.exists_subset_card_eq hfree
  exact ⟨T, hT, hcard, elemSym4_restrictCoeff_four Free One T hdisj hT hcard⟩

/-! ### B. First-moment width -/

lemma choose_mul_factorial_eq_desc {n k : ℕ} (hk : k ≤ n) :
    n.choose k * Nat.factorial k = n.descFactorial k := by
  rw [Nat.descFactorial_eq_div hk]
  have hmul := Nat.choose_mul_factorial_mul_factorial hk
  rw [← hmul]
  exact (Nat.mul_div_cancel (n.choose k * Nat.factorial k)
    (Nat.factorial_pos (n - k))).symm

lemma choose_four (n : ℕ) (hn : 4 ≤ n) :
    n.choose 4 * 24 = n * (n - 1) * (n - 2) * (n - 3) := by
  have h := choose_mul_factorial_eq_desc (n := n) (k := 4) (by omega)
  have h4 : Nat.factorial 4 = 24 := by rfl
  rw [h4] at h
  have hd : n.descFactorial 4 = (n - 3) * ((n - 2) * ((n - 1) * n)) := by
    simp [Nat.descFactorial_succ]
  rw [hd] at h
  calc n.choose 4 * 24
      = (n - 3) * ((n - 2) * ((n - 1) * n)) := h
    _ = n * (n - 1) * (n - 2) * (n - 3) := by ac_rfl

lemma le_two_pow (n : ℕ) : n ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc n + 1
        ≤ 2 ^ n + 1 := by omega
      _ ≤ 2 ^ n + 2 ^ n := by
          have : (1 : ℕ) ≤ 2 ^ n := Nat.one_le_pow n 2 (by omega)
          omega
      _ = 2 ^ (n + 1) := by rw [pow_succ, Nat.mul_comm, two_mul]

/-- Expected surviving degree-4 monomials of `e₄` at keep-probability `2/N`
are strictly fewer than one. -/
theorem elemSym4_first_moment_at_two {N : ℕ} (hN : 4 ≤ N) :
    N.choose 4 * 2 ^ 4 < N ^ 4 := by
  have hP := choose_four N hN
  have hstrict : (N - 1) * (N - 2) * (N - 3) < N ^ 3 := by
    have h23 : (N - 2) * (N - 3) ≤ N * N := Nat.mul_le_mul (by omega) (by omega)
    have h2 : (N - 1) * ((N - 2) * (N - 3)) ≤ (N - 1) * (N * N) :=
      Nat.mul_le_mul_left _ h23
    have h3 : (N - 1) * (N * N) < N * (N * N) :=
      Nat.mul_lt_mul_of_pos_right (by omega : N - 1 < N) (by positivity)
    calc (N - 1) * (N - 2) * (N - 3)
        = (N - 1) * ((N - 2) * (N - 3)) := by ac_rfl
      _ ≤ (N - 1) * (N * N) := h2
      _ < N * (N * N) := h3
      _ = N ^ 3 := by ring
  have hprod : 2 * (N * (N - 1) * (N - 2) * (N - 3)) < 3 * N ^ 4 := by
    have hmul : (2 * N) * ((N - 1) * (N - 2) * (N - 3)) < (2 * N) * N ^ 3 :=
      Nat.mul_lt_mul_of_pos_left hstrict (by omega)
    calc 2 * (N * (N - 1) * (N - 2) * (N - 3))
        = (2 * N) * ((N - 1) * (N - 2) * (N - 3)) := by ac_rfl
      _ < (2 * N) * N ^ 3 := hmul
      _ = 2 * N ^ 4 := by ring
      _ < 3 * N ^ 4 := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
  have h48 : N.choose 4 * 48 = 2 * (N * (N - 1) * (N - 2) * (N - 3)) := by
    calc N.choose 4 * 48
        = N.choose 4 * 24 * 2 := by ring
      _ = 2 * (N * (N - 1) * (N - 2) * (N - 3)) := by rw [hP]; ac_rfl
  have h3 : 3 * (N.choose 4 * 16) < 3 * N ^ 4 := by
    calc 3 * (N.choose 4 * 16)
        = N.choose 4 * 48 := by ring
      _ = 2 * (N * (N - 1) * (N - 2) * (N - 3)) := h48
      _ < 3 * N ^ 4 := hprod
  have h16 : N.choose 4 * 16 < N ^ 4 := (Nat.mul_lt_mul_left (by omega : 0 < 3)).mp h3
  simpa [show (2 : ℕ) ^ 4 = 16 from by norm_num] using h16

/-- At expected width 3 the same expectation is already at least 1. -/
theorem elemSym4_first_moment_at_three {N : ℕ} (hN : 7 ≤ N) :
    N ^ 4 ≤ N.choose 4 * 3 ^ 4 := by
  have hP := choose_four N (by omega : 4 ≤ N)
  have hcubic : 8 * N ^ 3 ≤ 27 * ((N - 1) * (N - 2) * (N - 3)) := by
    by_cases h9 : 9 ≤ N
    · have hsq : (N - 3) ^ 2 ≤ (N - 1) * (N - 2) := by
        calc (N - 3) ^ 2
            = (N - 3) * (N - 3) := by ring
          _ ≤ (N - 1) * (N - 3) := Nat.mul_le_mul_right _ (by omega)
          _ ≤ (N - 1) * (N - 2) := Nat.mul_le_mul_left _ (by omega)
      have hcube : (N - 3) ^ 3 ≤ (N - 1) * (N - 2) * (N - 3) := by
        calc (N - 3) ^ 3
            = (N - 3) ^ 2 * (N - 3) := by ring
          _ ≤ ((N - 1) * (N - 2)) * (N - 3) := Nat.mul_le_mul_right _ hsq
          _ = (N - 1) * (N - 2) * (N - 3) := by ac_rfl
      have hlin : 2 * N ≤ 3 * (N - 3) := by omega
      have hpow := Nat.pow_le_pow_left hlin 3
      have h8 : 8 * N ^ 3 ≤ 27 * (N - 3) ^ 3 := by
        simpa [Nat.mul_pow] using hpow
      exact le_trans h8 (Nat.mul_le_mul_left _ hcube)
    · interval_cases N <;> norm_num
  have h8 : 8 * N ^ 4 ≤ 648 * N.choose 4 := by
    have hmul := Nat.mul_le_mul_right N hcubic
    calc 8 * N ^ 4
        = 8 * N ^ 3 * N := by ring
      _ ≤ 27 * ((N - 1) * (N - 2) * (N - 3)) * N := hmul
      _ = 27 * (N * (N - 1) * (N - 2) * (N - 3)) := by ac_rfl
      _ = 27 * (N.choose 4 * 24) := by rw [hP]
      _ = 648 * N.choose 4 := by ring
  have hcancel : N ^ 4 ≤ 81 * N.choose 4 :=
    Nat.le_of_mul_le_mul_left (by
      calc 8 * N ^ 4
          ≤ 648 * N.choose 4 := h8
        _ = 8 * (81 * N.choose 4) := by ring) (by omega)
  simpa [show (3 : ℕ) ^ 4 = 81 from by norm_num, Nat.mul_comm] using hcancel

/-! ### C. Cohen–Tal budget versus the counting engine -/

/-- Cohen–Tal extension cost at dimension `k` for a degree-`d` polynomial:
`∑_{j < d} (d - j) C(k, j)`. -/
def ctSum (d k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range d, (d - j) * k.choose j

lemma sum_shift_Icc (d : ℕ) (f : ℕ → ℕ) :
    ∑ j ∈ Finset.range d, f (j + 1) = ∑ i ∈ Finset.Icc 1 d, f i := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [sum_range_succ, ih]
    have hI : Finset.Icc 1 (d + 1) = insert (d + 1) (Finset.Icc 1 d) := by
      ext i
      simp only [mem_Icc, mem_insert]
      omega
    have hnot : d + 1 ∉ Finset.Icc 1 d := by
      simp only [mem_Icc, not_and, not_le]
      omega
    rw [hI, sum_insert hnot, add_comm]

lemma ctSum_mono_k {d k₁ k₂ : ℕ} (h : k₁ ≤ k₂) : ctSum d k₁ ≤ ctSum d k₂ := by
  unfold ctSum
  refine Finset.sum_le_sum fun j _ => ?_
  exact Nat.mul_le_mul_left _ (Nat.choose_le_choose j h)

lemma sum_choose_drop_top (d : ℕ) :
    ∑ j ∈ Finset.range (d + 1), (d + 2).choose j = 2 ^ (d + 2) - (d + 3) := by
  have hsum : ∑ j ∈ Finset.range ((d + 2) + 1), (d + 2).choose j = 2 ^ (d + 2) :=
    Nat.sum_range_choose (d + 2)
  have hsplit : Finset.range (d + 3) =
      Finset.range (d + 1) ∪ {d + 1, d + 2} := by
    ext j
    simp only [mem_range, mem_union, mem_insert, mem_singleton]
    omega
  have hdisj : Disjoint (Finset.range (d + 1)) ({d + 1, d + 2} : Finset ℕ) := by
    rw [disjoint_left]
    intro j hj hmem
    simp only [mem_range] at hj
    simp only [mem_insert, mem_singleton] at hmem
    omega
  have hpair : ∑ j ∈ ({d + 1, d + 2} : Finset ℕ), (d + 2).choose j = d + 3 := by
    have hne : d + 1 ≠ d + 2 := by omega
    rw [sum_pair hne, Nat.choose_succ_self_right (d + 1), Nat.choose_self]
  have hadd : (∑ j ∈ Finset.range (d + 1), (d + 2).choose j) + (d + 3) =
      2 ^ (d + 2) := by
    have hrewrite : ∑ j ∈ Finset.range (d + 3), (d + 2).choose j =
        (∑ j ∈ Finset.range (d + 1), (d + 2).choose j) + (d + 3) := by
      rw [hsplit, sum_union hdisj, hpair]
    rw [← hrewrite]
    simpa using hsum
  rw [← Nat.add_sub_cancel (∑ j ∈ Finset.range (d + 1), (d + 2).choose j) (d + 3), hadd]

lemma ctSum_rec (d : ℕ) :
    ctSum (d + 1) (d + 3) =
      2 * ctSum d (d + 2) + ∑ j ∈ Finset.range (d + 1), (d + 2).choose j := by
  unfold ctSum
  have hnot : 0 ∉ (Finset.range d).image (fun j => j + 1) := by
    intro h
    simp only [mem_image, mem_range] at h
    obtain ⟨j, _, hj⟩ := h
    omega
  have hsplit : Finset.range (d + 1) =
      insert 0 ((Finset.range d).image (fun j => j + 1)) := by
    ext j
    simp only [mem_range, mem_insert, mem_image]
    constructor
    · intro hj
      cases j with
      | zero => exact Or.inl rfl
      | succ j => exact Or.inr ⟨j, by omega, rfl⟩
    · intro h
      rcases h with rfl | ⟨j, hj, rfl⟩ <;> omega
  have hinj : ∀ a ∈ Finset.range d, ∀ b ∈ Finset.range d, a + 1 = b + 1 → a = b := by
    intro a _ b _ h
    omega
  rw [hsplit, sum_insert hnot, sum_image hinj]
  simp only [Nat.sub_zero, Nat.choose_zero_right, mul_one]
  have hsub : ∀ j ∈ Finset.range d, d + 1 - (j + 1) = d - j := by
    intro j hj
    simp only [mem_range] at hj
    omega
  have hch : ∀ j, (d + 3).choose (j + 1) =
      (d + 2).choose j + (d + 2).choose (j + 1) :=
    fun j => Nat.choose_succ_succ (d + 2) j
  have hsummand : ∑ j ∈ Finset.range d,
      (d + 1 - (j + 1)) * (d + 3).choose (j + 1) =
      ∑ j ∈ Finset.range d,
        (d - j) * ((d + 2).choose j + (d + 2).choose (j + 1)) := by
    refine sum_congr rfl fun j hj => ?_
    rw [hsub j hj, hch j]
  rw [hsummand]
  have hdist : ∑ j ∈ Finset.range d,
      (d - j) * ((d + 2).choose j + (d + 2).choose (j + 1)) =
      ∑ j ∈ Finset.range d, (d - j) * (d + 2).choose j +
        ∑ j ∈ Finset.range d, (d - j) * (d + 2).choose (j + 1) := by
    have hsplit : ∑ j ∈ Finset.range d,
        (d - j) * ((d + 2).choose j + (d + 2).choose (j + 1)) =
        ∑ j ∈ Finset.range d,
          ((d - j) * (d + 2).choose j + (d - j) * (d + 2).choose (j + 1)) := by
      refine sum_congr rfl fun j _ => ?_
      ring
    rw [hsplit, sum_add_distrib]
  rw [hdist]
  have hS2 : ∑ j ∈ Finset.range d, (d - j) * (d + 2).choose (j + 1) =
      ∑ i ∈ Finset.Icc 1 d, (d + 1 - i) * (d + 2).choose i := by
    have hcoef : ∑ j ∈ Finset.range d, (d - j) * (d + 2).choose (j + 1) =
        ∑ j ∈ Finset.range d, (fun i => (d + 1 - i) * (d + 2).choose i) (j + 1) := by
      refine sum_congr rfl fun j hj => ?_
      have hjlt : j < d := by simpa [mem_range] using hj
      have : d - j = d + 1 - (j + 1) := by omega
      rw [this]
    rw [hcoef]
    exact sum_shift_Icc d (fun i => (d + 1 - i) * (d + 2).choose i)
  have key : (d + 1) + ∑ i ∈ Finset.Icc 1 d, (d + 1 - i) * (d + 2).choose i =
      (∑ j ∈ Finset.range d, (d - j) * (d + 2).choose j) +
        ∑ j ∈ Finset.range (d + 1), (d + 2).choose j := by
    by_cases hd0 : d = 0
    · subst hd0
      simp [Nat.choose_zero_right]
    · have hnotd : d ∉ Finset.range d := by simp
      have hrange : Finset.range (d + 1) = insert d (Finset.range d) := by
        ext j
        simp only [mem_range, mem_insert]
        omega
      have hB : ∑ j ∈ Finset.range (d + 1), (d + 2).choose j =
          ∑ j ∈ Finset.range d, (d + 2).choose j + (d + 2).choose d := by
        rw [hrange, sum_insert hnotd, add_comm]
      have hmerge : (∑ j ∈ Finset.range d, (d - j) * (d + 2).choose j) +
          ∑ j ∈ Finset.range d, (d + 2).choose j =
          ∑ j ∈ Finset.range d, (d + 1 - j) * (d + 2).choose j := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun j hj => ?_
        have : (d - j) + 1 = d + 1 - j := by simp only [mem_range] at hj; omega
        rw [← this]
        ring
      have hsplit0 : Finset.range d = insert 0 (Finset.Icc 1 (d - 1)) := by
        ext j
        simp only [mem_range, mem_insert, mem_Icc]
        omega
      have hnot0 : 0 ∉ Finset.Icc 1 (d - 1) := by
        simp only [mem_Icc, not_and, not_le]
        omega
      have hzero : ∑ j ∈ Finset.range d, (d + 1 - j) * (d + 2).choose j =
          (d + 1) + ∑ i ∈ Finset.Icc 1 (d - 1), (d + 1 - i) * (d + 2).choose i := by
        rw [hsplit0, sum_insert hnot0]
        simp [Nat.choose_zero_right]
      have hI : Finset.Icc 1 d = insert d (Finset.Icc 1 (d - 1)) := by
        ext i
        simp only [mem_Icc, mem_insert]
        omega
      have hnotI : d ∉ Finset.Icc 1 (d - 1) := by
        simp only [mem_Icc, not_and, not_le]
        omega
      have htail : ∑ i ∈ Finset.Icc 1 (d - 1), (d + 1 - i) * (d + 2).choose i +
          (d + 2).choose d =
          ∑ i ∈ Finset.Icc 1 d, (d + 1 - i) * (d + 2).choose i := by
        rw [hI, sum_insert hnotI]
        simp
        ac_rfl
      calc (d + 1) + ∑ i ∈ Finset.Icc 1 d, (d + 1 - i) * (d + 2).choose i
          = (d + 1) + (∑ i ∈ Finset.Icc 1 (d - 1), (d + 1 - i) * (d + 2).choose i +
              (d + 2).choose d) := by rw [← htail]
        _ = (∑ j ∈ Finset.range d, (d + 1 - j) * (d + 2).choose j) +
              (d + 2).choose d := by rw [hzero]; ac_rfl
        _ = (∑ j ∈ Finset.range d, (d - j) * (d + 2).choose j) +
              ∑ j ∈ Finset.range d, (d + 2).choose j + (d + 2).choose d := by
            rw [← hmerge]
        _ = (∑ j ∈ Finset.range d, (d - j) * (d + 2).choose j) +
              ∑ j ∈ Finset.range (d + 1), (d + 2).choose j := by
            rw [hB]
            ac_rfl
  rw [← hsplit]
  calc (d + 1) + (∑ j ∈ Finset.range d, (d - j) * (d + 2).choose j +
        ∑ j ∈ Finset.range d, (d - j) * (d + 2).choose (j + 1))
      = (∑ j ∈ Finset.range d, (d - j) * (d + 2).choose j) +
          ((d + 1) + ∑ i ∈ Finset.Icc 1 d, (d + 1 - i) * (d + 2).choose i) := by
          rw [hS2]
          ac_rfl
    _ = (∑ j ∈ Finset.range d, (d - j) * (d + 2).choose j) +
          ((∑ j ∈ Finset.range d, (d - j) * (d + 2).choose j) +
            ∑ j ∈ Finset.range (d + 1), (d + 2).choose j) := by rw [key]
    _ = 2 * ∑ j ∈ Finset.range d, (d - j) * (d + 2).choose j +
          ∑ j ∈ Finset.range (d + 1), (d + 2).choose j := by ring

lemma add_five_le_two_pow (n : ℕ) : n + 5 ≤ 2 ^ (n + 4) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    calc n + 1 + 5
        = n + 5 + 1 := by omega
      _ ≤ 2 ^ (n + 4) + 1 := Nat.add_le_add_right ih 1
      _ ≤ 2 ^ (n + 4) + 2 ^ (n + 4) := by
          have : (1 : ℕ) ≤ 2 ^ (n + 4) := Nat.one_le_pow (n + 4) 2 (by omega)
          omega
      _ = 2 ^ (n + 4) * 2 := by ring
      _ = 2 ^ (n + 5) := by rw [← pow_succ]

/-- Closed form `ctSum (n+2) (n+4) = n · 2^{n+3} + n + 6`. -/
theorem ctSum_closed (n : ℕ) :
    ctSum (n + 2) (n + 4) = n * 2 ^ (n + 3) + n + 6 := by
  induction n with
  | zero =>
    unfold ctSum
    rw [sum_range_succ, sum_range_succ, sum_range_zero]
    simp [Nat.choose_zero_right, Nat.choose_one_right]
  | succ n ih =>
    rw [ctSum_rec (n + 2), ih, sum_choose_drop_top (n + 2)]
    have hle : n + 5 ≤ 2 ^ (n + 4) := add_five_le_two_pow n
    have hpow : (2 : ℕ) * 2 ^ (n + 3) = 2 ^ (n + 4) := by
      rw [Nat.mul_comm, ← Nat.pow_succ]
    have hmul : 2 * (n * 2 ^ (n + 3)) = n * 2 ^ (n + 4) := by
      calc 2 * (n * 2 ^ (n + 3))
          = (2 * 2 ^ (n + 3)) * n := by ac_rfl
        _ = 2 ^ (n + 4) * n := by rw [hpow]
        _ = n * 2 ^ (n + 4) := by ac_rfl
    have hA : 2 * (n * 2 ^ (n + 3) + n + 6) = n * 2 ^ (n + 4) + 2 * n + 12 := by
      calc 2 * (n * 2 ^ (n + 3) + n + 6)
          = 2 * (n * 2 ^ (n + 3)) + 2 * n + 12 := by ring
        _ = n * 2 ^ (n + 4) + 2 * n + 12 := by rw [hmul]
    rw [hA]
    have hassoc : n * 2 ^ (n + 4) + 2 * n + 12 + (2 ^ (n + 4) - (n + 5)) =
        n * 2 ^ (n + 4) + 2 * n + 12 + 2 ^ (n + 4) - (n + 5) := by
      simpa [Nat.add_assoc] using
        (Nat.add_sub_assoc hle (n * 2 ^ (n + 4) + 2 * n + 12)).symm
    rw [hassoc]
    have hrest : 2 * n + 12 - (n + 5) = n + 7 := by omega
    have hmain : n * 2 ^ (n + 4) + 2 * n + 12 + 2 ^ (n + 4) - (n + 5) =
        (n + 1) * 2 ^ (n + 4) + (n + 7) := by
      have hsub : n + 5 ≤ n * 2 ^ (n + 4) + 2 * n + 12 + 2 ^ (n + 4) := by
        exact le_trans hle (Nat.le_add_left _ _)
      have hlin : n * 2 ^ (n + 4) + 2 ^ (n + 4) = (n + 1) * 2 ^ (n + 4) := by ring
      calc n * 2 ^ (n + 4) + 2 * n + 12 + 2 ^ (n + 4) - (n + 5)
          = (n * 2 ^ (n + 4) + 2 ^ (n + 4)) + (2 * n + 12) - (n + 5) := by ac_rfl
        _ = (n + 1) * 2 ^ (n + 4) + (2 * n + 12) - (n + 5) := by rw [hlin]
        _ = (n + 1) * 2 ^ (n + 4) + (2 * n + 12 - (n + 5)) := by
            rw [Nat.add_sub_assoc (by omega)]
        _ = (n + 1) * 2 ^ (n + 4) + (n + 7) := by rw [hrest]
        _ = (n + 1) * 2 ^ (n + 4) + (n + 1) + 6 := by
            have : n + 7 = (n + 1) + 6 := by omega
            rw [this]
            ac_rfl
    exact hmain

/-- At dimension `k = d + 2` the Cohen–Tal budget already exceeds `d · 2^d`. -/
theorem ct_boundary_gt (d : ℕ) (hd : 3 ≤ d) :
    d * 2 ^ d < d + 2 + ctSum d (d + 2) := by
  by_cases hd3 : d = 3
  · subst hd3
    have h := ctSum_closed 1
    rw [h]
    norm_num
  · have hge : 4 ≤ d := by omega
    set n := d - 2 with hnset
    have hn : 2 ≤ n := by omega
    have hd' : d = n + 2 := by omega
    rw [hd']
    have h := ctSum_closed n
    rw [h]
    have hpow : (2 : ℕ) * 2 ^ (n + 2) = 2 ^ (n + 3) := by
      rw [Nat.mul_comm, ← Nat.pow_succ]
    have hmain : (n + 2) * 2 ^ (n + 2) ≤ n * 2 ^ (n + 3) := by
      have hlin : n + 2 ≤ 2 * n := by omega
      calc (n + 2) * 2 ^ (n + 2)
          ≤ (2 * n) * 2 ^ (n + 2) := Nat.mul_le_mul_right _ hlin
        _ = n * (2 * 2 ^ (n + 2)) := by ac_rfl
        _ = n * 2 ^ (n + 3) := by rw [hpow]
    have htot : n * 2 ^ (n + 3) + (2 * n + 10) =
        n + 2 + 2 + (n * 2 ^ (n + 3) + n + 6) := by ring
    have hlt : (n + 2) * 2 ^ (n + 2) < n * 2 ^ (n + 3) + (2 * n + 10) := by
      exact Nat.lt_of_le_of_lt hmain (Nat.lt_add_of_pos_right (by omega))
    rw [← htot]
    exact hlt

/-- **Cohen–Tal budget on the Tardos–Barrington scale.** If
`k + ctSum d k ≤ d · 2^d` and `d ≥ 3`, then `k ≤ d + 1`. -/
theorem ct_budget_dim_le (d k : ℕ) (hd : 3 ≤ d)
    (hbudget : k + ctSum d k ≤ d * 2 ^ d) : k ≤ d + 1 := by
  by_contra hk
  have hk' : d + 2 ≤ k := by omega
  have hgt := ct_boundary_gt d hd
  have : d * 2 ^ d < k + ctSum d k := by
    calc d * 2 ^ d
        < d + 2 + ctSum d (d + 2) := hgt
      _ ≤ k + ctSum d k := add_le_add hk' (ctSum_mono_k hk')
  omega

/-- A zero subspace of dimension `d + 1` still sits inside the degree-`≤ 2`
monomial span of the ambient cube, so separator degree 1 is not ruled out. -/
theorem ct_scale_degree_one_survives (d : ℕ) (hd : 3 ≤ d) :
    2 ^ (d + 1) ≤ ∑ j ∈ Finset.range 3, (d * 2 ^ d).choose j := by
  have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ, Nat.mul_comm]
  have hle : 2 * 2 ^ d ≤ d * 2 ^ d := Nat.mul_le_mul_right _ (by omega)
  have hterm : d * 2 ^ d = (d * 2 ^ d).choose 1 := (Nat.choose_one_right _).symm
  have hmem : (1 : ℕ) ∈ Finset.range 3 := by decide
  have hsum : (d * 2 ^ d).choose 1 ≤
      ∑ j ∈ Finset.range 3, (d * 2 ^ d).choose j :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
  calc 2 ^ (d + 1)
      = 2 * 2 ^ d := hpow
    _ ≤ d * 2 ^ d := hle
    _ = (d * 2 ^ d).choose 1 := hterm
    _ ≤ ∑ j ∈ Finset.range 3, (d * 2 ^ d).choose j := hsum

/-- The same dimension also satisfies the entropy step at separator degree 1:
`k ≤ 2 · 1 · (log₂ N + 2)`. -/
theorem ct_scale_entropy_allows_one (d k : ℕ) (hd : 3 ≤ d)
    (hbudget : k + ctSum d k ≤ d * 2 ^ d) :
    k ≤ 2 * (Nat.log 2 (d * 2 ^ d) + 2) := by
  have hk := ct_budget_dim_le d k hd hbudget
  have hlog : d ≤ Nat.log 2 (d * 2 ^ d) := by
    refine Nat.le_log_of_pow_le (by omega : 1 < 2) ?_
    calc 2 ^ d
        = 1 * 2 ^ d := by ring
      _ ≤ d * 2 ^ d := Nat.mul_le_mul_right _ (by omega)
  have h1 : k ≤ d + 1 := hk
  have h2 : d + 1 ≤ 2 * d := by omega
  have h3 : 2 * d ≤ 2 * (Nat.log 2 (d * 2 ^ d) + 2) := by
    have : d ≤ Nat.log 2 (d * 2 ^ d) + 2 := by omega
    omega
  omega

/-- Ax–Katz exponent `⌈N / d⌉ - 1`, the p-adic divisibility in the
zero count. It is a cardinality, not a subspace dimension. -/
def axKatzExp (N d : ℕ) : ℕ := (N + d - 1) / d - 1

theorem axKatzExp_tb_scale (d : ℕ) (hd : 1 ≤ d) :
    axKatzExp (d * 2 ^ d) d = 2 ^ d - 1 := by
  unfold axKatzExp
  have hdiv : (d * 2 ^ d + d - 1) / d = 2 ^ d := by
    have hrewrite : d * 2 ^ d + d - 1 = d * 2 ^ d + (d - 1) := by omega
    rw [hrewrite, Nat.mul_add_div (by omega : 0 < d)]
    simp [Nat.div_eq_of_lt (show d - 1 < d by omega)]
  rw [hdiv]

/-- The Ax–Katz exponent on `N = d · 2^d` is `2^d - 1`, while the
Cohen–Tal budget only reaches dimension `d + 1`. -/
theorem axKatz_exponent_exceeds_subspace_budget (d : ℕ) (hd : 3 ≤ d) :
    d + 1 < axKatzExp (d * 2 ^ d) d := by
  rw [axKatzExp_tb_scale d (by omega)]
  have hpow : d + 2 < 2 ^ d := by
    have hrec : ∀ n, 3 ≤ n → n + 2 < 2 ^ n := by
      intro n hn
      induction n with
      | zero => omega
      | succ n ih =>
        by_cases hsmall : n < 3
        · interval_cases n <;> omega
        · have ih' := ih (by omega)
          calc n + 1 + 2
              = (n + 2) + 1 := by omega
            _ ≤ 2 ^ n := Nat.succ_le_of_lt ih'
            _ < 2 ^ n + 2 ^ n := Nat.lt_add_of_pos_right (by positivity)
            _ = 2 ^ (n + 1) := by rw [← two_mul, Nat.mul_comm, pow_succ]
    exact hrec d hd
  omega

/-! ### D. Block budget versus the quadratic theorem -/

/-- Variables spent to add block `u` while killing induced monomials of
degree at least 3: one fresh variable plus `∑_{2 ≤ j < d} (d - j) C(u, j)`
Chevalley–Warning conditions. -/
def blockStepCost (d u : ℕ) : ℕ :=
  1 + ∑ j ∈ Finset.range d, if 2 ≤ j then (d - j) * u.choose j else 0

/-- Total variable budget for the first `t` blocks. -/
def blockBudget (d t : ℕ) : ℕ :=
  ∑ u ∈ Finset.range t, blockStepCost d u

lemma sum_choose_hockey (r n : ℕ) :
    ∑ u ∈ Finset.range n, u.choose r = n.choose (r + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, add_comm]
    simpa using (Nat.choose_succ_succ n r).symm

lemma blockStepCost_ge_choose (d u : ℕ) (hd : 3 ≤ d) :
    u.choose (d - 1) ≤ blockStepCost d u := by
  have hmem : d - 1 ∈ Finset.range d := by
    simp only [mem_range]
    omega
  have hge : 2 ≤ d - 1 := by omega
  have hterm : (∑ j ∈ Finset.range d, if 2 ≤ j then (d - j) * u.choose j else 0) ≥
      u.choose (d - 1) := by
    refine le_trans ?_ (Finset.single_le_sum (s := Finset.range d)
      (f := fun j => if 2 ≤ j then (d - j) * u.choose j else 0)
      (fun _ _ => Nat.zero_le _) hmem)
    simp [hge]
    have : d - (d - 1) = 1 := by omega
    simp [this]
  exact le_trans hterm (Nat.le_add_left _ _)

lemma blockBudget_ge_choose (d t : ℕ) (hd : 3 ≤ d) :
    t.choose d ≤ blockBudget d t := by
  have hsum : ∑ u ∈ Finset.range t, u.choose (d - 1) = t.choose d := by
    have h := sum_choose_hockey (d - 1) t
    simpa [show d - 1 + 1 = d by omega] using h
  calc t.choose d
      = ∑ u ∈ Finset.range t, u.choose (d - 1) := hsum.symm
    _ ≤ ∑ u ∈ Finset.range t, blockStepCost d u := by
        refine Finset.sum_le_sum fun u _ => blockStepCost_ge_choose d u hd
    _ = blockBudget d t := rfl

lemma factorial_le_pow (d : ℕ) : Nat.factorial d ≤ d ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    calc Nat.factorial (d + 1)
        = (d + 1) * Nat.factorial d := Nat.factorial_succ _
      _ ≤ (d + 1) * d ^ d := Nat.mul_le_mul_left _ ih
      _ ≤ (d + 1) * (d + 1) ^ d :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ d) _)
      _ = (d + 1) ^ (d + 1) := by rw [Nat.pow_succ, Nat.mul_comm]

lemma descFactorial_ge_pow (n k : ℕ) (hk : k ≤ n) :
    (n - k + 1) ^ k ≤ n.descFactorial k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk' : k ≤ n := le_trans (Nat.le_succ _) hk
    rw [Nat.descFactorial_succ]
    have hih : (n - k) ^ k ≤ n.descFactorial k := by
      calc (n - k) ^ k
          ≤ (n - k + 1) ^ k := Nat.pow_le_pow_left (by omega) _
        _ ≤ n.descFactorial k := ih hk'
    calc (n - (k + 1) + 1) ^ (k + 1)
        = (n - k) ^ (k + 1) := by
            congr 1
            omega
      _ = (n - k) ^ k * (n - k) := by rw [Nat.pow_succ]
      _ = (n - k) * (n - k) ^ k := by ac_rfl
      _ ≤ (n - k) * n.descFactorial k := Nat.mul_le_mul_left _ hih
      _ = n.descFactorial (k + 1) := by rw [Nat.descFactorial_succ]

lemma nineteen_pow_le_choose (d : ℕ) (hd : 1 ≤ d) :
    19 ^ d ≤ (20 * d + 10).choose d := by
  let n := 20 * d + 10
  have hkn : d ≤ n := by omega
  have hdesc := choose_mul_factorial_eq_desc hkn
  have hlow : (n - d + 1) ^ d ≤ n.descFactorial d := descFactorial_ge_pow n d hkn
  have hbase : 19 * d ≤ n - d + 1 := by omega
  have hpow : (19 * d) ^ d ≤ (n - d + 1) ^ d := Nat.pow_le_pow_left hbase _
  have hsplit : (19 * d) ^ d = 19 ^ d * d ^ d := by rw [Nat.mul_pow]
  have hfact : Nat.factorial d ≤ d ^ d := factorial_le_pow d
  have hineq : 19 ^ d * d ^ d ≤ n.choose d * d ^ d := by
    calc 19 ^ d * d ^ d
        = (19 * d) ^ d := hsplit.symm
      _ ≤ (n - d + 1) ^ d := hpow
      _ ≤ n.descFactorial d := hlow
      _ = n.choose d * Nat.factorial d := hdesc.symm
      _ ≤ n.choose d * d ^ d := Nat.mul_le_mul_left _ hfact
  have hdpos : 0 < d ^ d := by positivity
  exact Nat.le_of_mul_le_mul_right hineq hdpos

lemma sixteen_pow_gt (d : ℕ) (hd : 1 ≤ d) : d * 2 ^ d < 16 ^ d := by
  have hlt : d < 2 ^ (3 * d) := by
    have hle : d ≤ 2 ^ d := le_two_pow d
    have hpow : 2 ^ d < 2 ^ (3 * d) :=
      Nat.pow_lt_pow_right (by omega : 1 < 2) (by omega)
    exact lt_of_le_of_lt hle hpow
  calc d * 2 ^ d
      < 2 ^ (3 * d) * 2 ^ d := Nat.mul_lt_mul_of_pos_right hlt (by positivity)
    _ = 2 ^ (3 * d + d) := by rw [← Nat.pow_add]
    _ = 2 ^ (4 * d) := by congr 1; ring
    _ = (2 ^ 4) ^ d := by rw [Nat.pow_mul]
    _ = 16 ^ d := by norm_num

/-- **Block-reduction stall.** Building `20d + 10` blocks — one past the
quadratic theorem `N ≤ 20d + 9` — costs more than `d · 2^d` variables.
On the Tardos–Barrington scale the quadratic engine is never reached. -/
theorem blockBudget_quadratic_threshold (d : ℕ) (hd : 3 ≤ d) :
    d * 2 ^ d < blockBudget d (20 * d + 10) := by
  have h16 := sixteen_pow_gt d (by omega)
  have h19 : 16 ^ d ≤ 19 ^ d := Nat.pow_le_pow_left (by omega) d
  have hch := nineteen_pow_le_choose d (by omega)
  have hbud := blockBudget_ge_choose d (20 * d + 10) hd
  exact lt_of_lt_of_le h16 (le_trans h19 (le_trans hch hbud))

/-! ### E. Density is not a subspace -/

/-- `q = x₀ x₁` on four variables. -/
def wedgeQ : Poly (ZMod 2) (Fin 4) 2 where
  coeff s := if s = {0, 1} then 1 else 0
  coeff_eq_zero := by
    intro s hs
    split_ifs with h
    · rcases hs with h0 | hgt
      · have : s.card = 2 := by simp [h]
        omega
      · have : s.card = 2 := by simp [h]
        omega
    · rfl

lemma wedge_eval_of_not_subset {V : Finset (Fin 4)}
    (h : ¬ ({0, 1} : Finset (Fin 4)) ⊆ V) : eval wedgeQ V = 0 := by
  unfold eval
  refine sum_eq_zero fun s hs => ?_
  have hsV : s ⊆ V := mem_powerset.mp hs
  have hne : s ≠ {0, 1} := fun heq => h (heq ▸ hsV)
  simp [wedgeQ, hne]

/-- Eight zeros (every subset of `{0,2,3}`), but `{0}` and `{1}` are zeros
whose union is not. A large zero set need not be difference-closed, so it
need not be an input to the counting engine. -/
theorem density_not_difference_closed :
    eval wedgeQ {0} = 0 ∧ eval wedgeQ {1} = 0 ∧ eval wedgeQ {0, 1} = 1 ∧
      (∀ V ∈ ({0, 2, 3} : Finset (Fin 4)).powerset, eval wedgeQ V = 0) ∧
      ({0, 2, 3} : Finset (Fin 4)).powerset.card = 2 ^ 3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact wedge_eval_of_not_subset (by
      intro h
      have h1 : (1 : Fin 4) ∈ ({0} : Finset (Fin 4)) := h (by simp)
      simp at h1)
  · exact wedge_eval_of_not_subset (by
      intro h
      have h0 : (0 : Fin 4) ∈ ({1} : Finset (Fin 4)) := h (by simp)
      simp at h0)
  · unfold eval
    rw [sum_eq_single ({0, 1} : Finset (Fin 4))]
    · simp [wedgeQ]
    · intro s _ hne
      simp [wedgeQ, hne]
    · intro hnot
      exact absurd (mem_powerset_self _) hnot
  · intro V hV
    apply wedge_eval_of_not_subset
    intro hsub
    have h1 : (1 : Fin 4) ∈ ({0, 2, 3} : Finset (Fin 4)) :=
      (mem_powerset.mp hV) (hsub (by simp))
    simp at h1
  · simp [card_powerset]

/-! ### F. Disjoint-pair polynomial -/

def pairLeft (p : ℕ) (i : Fin p) : Fin (2 * p) :=
  ⟨2 * i.val, by have := i.isLt; omega⟩

def pairRight (p : ℕ) (i : Fin p) : Fin (2 * p) :=
  ⟨2 * i.val + 1, by have := i.isLt; omega⟩

def pairSet (p : ℕ) (i : Fin p) : Finset (Fin (2 * p)) :=
  {pairLeft p i, pairRight p i}

lemma pairLeft_ne_right (p : ℕ) (i : Fin p) : pairLeft p i ≠ pairRight p i := by
  intro h
  apply congrArg Fin.val at h
  simp [pairLeft, pairRight] at h

lemma pairSet_card (p : ℕ) (i : Fin p) : (pairSet p i).card = 2 := by
  rw [pairSet, card_insert_of_notMem, card_singleton]
  simpa [mem_singleton] using pairLeft_ne_right p i

def isMatchingPair (p : ℕ) (s : Finset (Fin (2 * p))) : Bool :=
  decide (∃ i : Fin p, s = pairSet p i)

lemma isMatchingPair_iff (p : ℕ) (s : Finset (Fin (2 * p))) :
    isMatchingPair p s = true ↔ ∃ i : Fin p, s = pairSet p i := by
  classical
  unfold isMatchingPair
  simp [decide_eq_true_eq]

def matchingQCoeff (p : ℕ) (s : Finset (Fin (2 * p))) : ZMod 2 :=
  if s.card = 1 then 1 else if isMatchingPair p s then 1 else 0

def matchingFCoeff (p : ℕ) (s : Finset (Fin (2 * p))) : ZMod 3 :=
  if s.card = 1 then 1 else if isMatchingPair p s then 2 else 0

def matchingQ (p : ℕ) : Poly (ZMod 2) (Fin (2 * p)) 2 where
  coeff := matchingQCoeff p
  coeff_eq_zero := by
    intro s hs
    have hne1 : s.card ≠ 1 := by rcases hs with h0 | hgt <;> omega
    have hpair : isMatchingPair p s = false := by
      cases hbool : isMatchingPair p s with
      | false => rfl
      | true =>
        rw [isMatchingPair_iff] at hbool
        obtain ⟨i, hi⟩ := hbool
        have : s.card = 2 := by simp [hi, pairSet_card]
        rcases hs with h0 | hgt <;> omega
    simp [matchingQCoeff, hne1, hpair]

def matchingF (p : ℕ) : Poly (ZMod 3) (Fin (2 * p)) 2 where
  coeff := matchingFCoeff p
  coeff_eq_zero := by
    intro s hs
    have hne1 : s.card ≠ 1 := by rcases hs with h0 | hgt <;> omega
    have hpair : isMatchingPair p s = false := by
      cases hbool : isMatchingPair p s with
      | false => rfl
      | true =>
        rw [isMatchingPair_iff] at hbool
        obtain ⟨i, hi⟩ := hbool
        have : s.card = 2 := by simp [hi, pairSet_card]
        rcases hs with h0 | hgt <;> omega
    simp [matchingFCoeff, hne1, hpair]

def sliceCard (p : ℕ) (V : Finset (Fin (2 * p))) (i : Fin p) : ℕ :=
  (V ∩ pairSet p i).card

def fullCount (p : ℕ) (V : Finset (Fin (2 * p))) : ℕ :=
  (Finset.univ.filter fun i => sliceCard p V i = 2).card

def partCount (p : ℕ) (V : Finset (Fin (2 * p))) : ℕ :=
  (Finset.univ.filter fun i => sliceCard p V i = 1).card

lemma sliceCard_le_two (p : ℕ) (V : Finset (Fin (2 * p))) (i : Fin p) :
    sliceCard p V i ≤ 2 := by
  unfold sliceCard
  exact le_trans (card_le_card inter_subset_right) (by simp [pairSet_card])

lemma pairSet_disjoint {p : ℕ} {i j : Fin p} (hij : i ≠ j) :
    Disjoint (pairSet p i) (pairSet p j) := by
  rw [Finset.disjoint_left]
  intro x hx hy
  simp only [pairSet, mem_insert, mem_singleton] at hx hy
  rcases hx with hx | hx <;> rcases hy with hy | hy <;>
    apply congrArg Fin.val at hx <;> apply congrArg Fin.val at hy <;>
    simp only [pairLeft, pairRight] at hx hy <;> omega

lemma pairSet_cover (p : ℕ) :
    (Finset.univ : Finset (Fin p)).biUnion (pairSet p) = Finset.univ := by
  ext x
  refine ⟨fun _ => mem_univ x, fun _ => ?_⟩
  have hi : x.val / 2 < p := Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using x.isLt)
  refine mem_biUnion.mpr ⟨⟨x.val / 2, hi⟩, mem_univ _, ?_⟩
  simp only [pairSet, mem_insert, mem_singleton]
  have hmod : x.val % 2 = 0 ∨ x.val % 2 = 1 := Nat.mod_two_eq_zero_or_one x.val
  rcases hmod with h | h
  · left
    apply Fin.ext
    simp [pairLeft]
    have := Nat.div_add_mod x.val 2
    omega
  · right
    apply Fin.ext
    simp [pairRight]
    have := Nat.div_add_mod x.val 2
    omega

lemma card_eq_sum_slices (p : ℕ) (V : Finset (Fin (2 * p))) :
    V.card = ∑ i ∈ Finset.univ, sliceCard p V i := by
  have hU : V = Finset.univ.biUnion (fun i => V ∩ pairSet p i) := by
    ext x
    simp only [mem_biUnion, mem_inter, mem_univ, true_and]
    constructor
    · intro hx
      have hxU : x ∈ (Finset.univ.biUnion (pairSet p)) := by
        rw [pairSet_cover]
        exact mem_univ x
      simp only [mem_biUnion, mem_univ, true_and] at hxU
      obtain ⟨i, hi⟩ := hxU
      exact ⟨i, hx, hi⟩
    · intro ⟨i, hx, _⟩
      exact hx
  have hdisj : ∀ i ∈ Finset.univ, ∀ j ∈ Finset.univ, i ≠ j →
      Disjoint (V ∩ pairSet p i) (V ∩ pairSet p j) := by
    intro i _ j _ hij
    exact (pairSet_disjoint hij).mono inter_subset_right inter_subset_right
  have hcard := card_biUnion hdisj
  rw [← hU] at hcard
  simpa [sliceCard] using hcard

lemma weight_parts (p : ℕ) (V : Finset (Fin (2 * p))) :
    V.card = 2 * fullCount p V + partCount p V := by
  rw [card_eq_sum_slices]
  have hrepr : ∀ i, sliceCard p V i =
      2 * (if sliceCard p V i = 2 then 1 else 0) +
        (if sliceCard p V i = 1 then 1 else 0) := by
    intro i
    have hle := sliceCard_le_two p V i
    interval_cases h : sliceCard p V i <;> simp
  have hsum := congrArg (fun f => ∑ i ∈ Finset.univ, f i) (funext hrepr)
  simp only at hsum
  rw [hsum, sum_add_distrib]
  have hfull : ∑ i ∈ Finset.univ, 2 * (if sliceCard p V i = 2 then 1 else 0) =
      2 * fullCount p V := by
    rw [← Finset.mul_sum]
    unfold fullCount
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  have hpart : ∑ i ∈ Finset.univ, (if sliceCard p V i = 1 then 1 else 0) =
      partCount p V := by
    unfold partCount
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  rw [hfull, hpart]

lemma parts_le (p : ℕ) (V : Finset (Fin (2 * p))) :
    fullCount p V + partCount p V ≤ p := by
  have hdisj : Disjoint
      (Finset.univ.filter fun i : Fin p => sliceCard p V i = 2)
      (Finset.univ.filter fun i : Fin p => sliceCard p V i = 1) := by
    rw [disjoint_left]
    intro i hi hj
    simp at hi hj
    omega
  have hsub : (Finset.univ.filter fun i : Fin p => sliceCard p V i = 2) ∪
      (Finset.univ.filter fun i : Fin p => sliceCard p V i = 1) ⊆ Finset.univ :=
    subset_univ _
  have hcard := card_union_of_disjoint hdisj
  unfold fullCount partCount
  have := card_le_card hsub
  rw [hcard] at this
  simpa [card_univ, Fintype.card_fin] using this

lemma subset_iff_slice (p : ℕ) (V : Finset (Fin (2 * p))) (i : Fin p) :
    pairSet p i ⊆ V ↔ sliceCard p V i = 2 := by
  constructor
  · intro h
    have hinter : V ∩ pairSet p i = pairSet p i := inter_eq_right.mpr h
    simp [sliceCard, hinter, pairSet_card]
  · intro h
    have hsub : V ∩ pairSet p i ⊆ pairSet p i := inter_subset_right
    have heq : V ∩ pairSet p i = pairSet p i := by
      apply eq_of_subset_of_card_le hsub
      change (pairSet p i).card ≤ sliceCard p V i
      rw [pairSet_card, h]
    intro x hx
    have hx' : x ∈ V ∩ pairSet p i := by simpa [heq] using hx
    exact (mem_inter.mp hx').1

lemma singleton_injective {α : Type} [DecidableEq α] :
    Function.Injective (fun x : α => ({x} : Finset α)) := by
  intro a b h
  have : a ∈ (fun y => ({y} : Finset α)) b := by
    rw [← h]
    exact mem_singleton_self a
  exact mem_singleton.mp this

lemma pairSet_injective (p : ℕ) : Function.Injective (pairSet p) := by
  intro i j h
  have hL : pairLeft p i ∈ pairSet p j := by
    have : pairLeft p i ∈ pairSet p i := by simp [pairSet]
    rwa [h] at this
  simp only [pairSet, mem_insert, mem_singleton] at hL
  rcases hL with hL | hL
  · exact Fin.ext (by simpa [pairLeft] using congrArg Fin.val hL)
  · have hval : (pairLeft p i).val = (pairRight p j).val := congrArg Fin.val hL
    simp only [pairLeft, pairRight] at hval
    omega

lemma eval_matching_sum (p : ℕ) (V : Finset (Fin (2 * p)))
    {R : Type} [Semiring R] (pairVal : R)
    (f : Finset (Fin (2 * p)) → R)
    (hf1 : ∀ x ∈ V, f {x} = 1)
    (hfp : ∀ i, sliceCard p V i = 2 → f (pairSet p i) = pairVal)
    (hf0 : ∀ s ∈ V.powerset, s.card ≠ 1 → (∀ i, s ≠ pairSet p i) → f s = 0) :
    ∑ s ∈ V.powerset, f s =
      V.card • (1 : R) + (fullCount p V) • pairVal := by
  classical
  let singles : Finset (Finset (Fin (2 * p))) := V.image fun x => ({x} : Finset _)
  let pairs : Finset (Finset (Fin (2 * p))) :=
    (Finset.univ.filter fun i => sliceCard p V i = 2).image (pairSet p)
  have hsing_sub : singles ⊆ V.powerset := by
    intro s hs
    simp only [singles, mem_image] at hs
    obtain ⟨x, hx, rfl⟩ := hs
    simp [hx]
  have hpair_sub : pairs ⊆ V.powerset := by
    intro s hs
    simp only [pairs, mem_image, mem_filter, mem_univ, true_and] at hs
    obtain ⟨i, hi, rfl⟩ := hs
    exact mem_powerset.mpr ((subset_iff_slice p V i).mpr hi)
  have hdisj : Disjoint singles pairs := by
    rw [disjoint_left]
    intro s hs hp
    simp only [singles, pairs, mem_image, mem_filter, mem_univ, true_and] at hs hp
    obtain ⟨x, -, rfl⟩ := hs
    obtain ⟨i, -, hi⟩ := hp
    have := congrArg Finset.card hi
    simp [pairSet_card] at this
  have hcov : ∀ s ∈ V.powerset, s ∉ singles ∪ pairs → f s = 0 := by
    intro s hs hnot
    rw [mem_union, not_or] at hnot
    have hcard : s.card ≠ 1 := by
      intro hc
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hc
      have hxV : x ∈ V := by
        have hsV := mem_powerset.mp hs
        rw [hx] at hsV
        exact hsV (mem_singleton_self x)
      apply hnot.1
      rw [hx]
      exact mem_image.mpr ⟨x, hxV, rfl⟩
    have hnotpair : ∀ i, s ≠ pairSet p i := by
      intro i heq
      apply hnot.2
      have hslice : sliceCard p V i = 2 :=
        (subset_iff_slice p V i).1 (by rw [← heq]; exact mem_powerset.mp hs)
      exact mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hslice⟩, heq.symm⟩
    exact hf0 s hs hcard hnotpair
  have hsubU : singles ∪ pairs ⊆ V.powerset := union_subset hsing_sub hpair_sub
  have hzero : ∑ s ∈ V.powerset \ (singles ∪ pairs), f s = 0 := by
    refine sum_eq_zero fun s hs => ?_
    exact hcov s (mem_sdiff.mp hs).1 (mem_sdiff.mp hs).2
  have hsplit : ∑ s ∈ V.powerset \ (singles ∪ pairs), f s + ∑ s ∈ singles ∪ pairs, f s =
      ∑ s ∈ V.powerset, f s := Finset.sum_sdiff (f := f) hsubU
  rw [← hsplit, hzero, zero_add, sum_union hdisj]
  have hsing : ∑ s ∈ singles, f s = V.card • (1 : R) := by
    have hbij := Finset.sum_bij (s := V) (t := singles)
      (fun x _ => ({x} : Finset (Fin (2 * p))))
      (fun x hx => by
        simp only [singles, mem_image]
        exact ⟨x, hx, rfl⟩)
      (fun x _ y _ h => singleton_injective h)
      (fun s hs => by
        simp only [singles, mem_image] at hs
        obtain ⟨x, hx, rfl⟩ := hs
        exact ⟨x, hx, rfl⟩)
      (fun x hx => (hf1 x hx).symm)
    rw [← hbij]
    simp [Finset.sum_const]
  have hpairs : ∑ s ∈ pairs, f s = (fullCount p V) • pairVal := by
    let dom := Finset.univ.filter fun i : Fin p => sliceCard p V i = 2
    have hdom : pairs = dom.image (pairSet p) := rfl
    have hbij := Finset.sum_bij (s := dom) (t := pairs)
      (fun i _ => pairSet p i)
      (fun i hi => by
        rw [hdom]
        exact mem_image.mpr ⟨i, hi, rfl⟩)
      (fun i _ j _ h => pairSet_injective p h)
      (fun s hs => by
        rw [hdom] at hs
        simp only [mem_image] at hs
        obtain ⟨i, hi, rfl⟩ := hs
        exact ⟨i, hi, rfl⟩)
      (fun i hi => by
        simp only [dom, mem_filter, mem_univ, true_and] at hi
        exact (hfp i hi).symm)
    rw [← hbij]
    simp [dom, fullCount, sum_const]
  rw [hsing, hpairs]

lemma eval_matchingQ (p : ℕ) (V : Finset (Fin (2 * p))) :
    eval (matchingQ p) V = (V.card : ZMod 2) + (fullCount p V : ZMod 2) := by
  have h := eval_matching_sum (R := ZMod 2) p V (1 : ZMod 2) (matchingQ p).coeff
    (fun x hx => by simp [matchingQ, matchingQCoeff])
    (fun i hi => by
      have hcard : (pairSet p i).card ≠ 1 := by simp [pairSet_card]
      have hpair : isMatchingPair p (pairSet p i) = true := by
        rw [isMatchingPair_iff]
        exact ⟨i, rfl⟩
      simp [matchingQ, matchingQCoeff, hcard, hpair])
    (fun s hs hcard hnot => by
      have hpair : isMatchingPair p s = false := by
        rw [← Bool.not_eq_true]
        rw [isMatchingPair_iff]
        simpa using hnot
      simp [matchingQ, matchingQCoeff, hcard, hpair])
  unfold eval
  simpa [nsmul_one] using h

lemma eval_matchingF (p : ℕ) (V : Finset (Fin (2 * p))) :
    eval (matchingF p) V =
      (V.card : ZMod 3) + (2 : ZMod 3) * (fullCount p V : ZMod 3) := by
  have h := eval_matching_sum (R := ZMod 3) p V (2 : ZMod 3) (matchingF p).coeff
    (fun x hx => by simp [matchingF, matchingFCoeff])
    (fun i hi => by
      have hcard : (pairSet p i).card ≠ 1 := by simp [pairSet_card]
      have hpair : isMatchingPair p (pairSet p i) = true := by
        rw [isMatchingPair_iff]
        exact ⟨i, rfl⟩
      simp [matchingF, matchingFCoeff, hcard, hpair])
    (fun s hs hcard hnot => by
      have hpair : isMatchingPair p s = false := by
        rw [← Bool.not_eq_true]
        rw [isMatchingPair_iff]
        simpa using hnot
      simp [matchingF, matchingFCoeff, hcard, hpair])
  unfold eval
  have h' := h
  rw [nsmul_one, nsmul_eq_mul] at h'
  simpa [Nat.cast_id, mul_comm] using h'

/-- At most five disjoint pairs: `b + c ≤ 5` cannot be a positive multiple of 6,
so `q` and `F` have no nonempty common zero. -/
theorem matching_weakOR_of_le_five {p : ℕ} (hp : p ≤ 5) :
    WeakORPair (matchingQ p) (matchingF p) := by
  intro V hV hzero
  have hq := eval_matchingQ p V
  have hf := eval_matchingF p V
  rw [hq] at hzero
  rw [hf] at hzero
  have hw := weight_parts p V
  have hle := parts_le p V
  set b := partCount p V
  set c := fullCount p V
  have hq0 : (V.card : ZMod 2) + (c : ZMod 2) = 0 := hzero.1
  have hf0 : (V.card : ZMod 3) + (2 : ZMod 3) * (c : ZMod 3) = 0 := hzero.2
  have hw' : V.card = 2 * c + b := hw
  have hq2 : 2 ∣ b + c := by
    have hcast : ((2 * c + b : ℕ) : ZMod 2) = (b : ZMod 2) := by
      rw [Nat.cast_add, Nat.cast_mul]
      simp [show (2 : ZMod 2) = 0 by decide]
    rw [hw'] at hq0
    rw [hcast] at hq0
    have : ((b + c : ℕ) : ZMod 2) = 0 := by
      rw [Nat.cast_add]
      exact hq0
    exact (ZMod.natCast_eq_zero_iff (b + c) 2).1 this
  have hf3 : 3 ∣ b + c := by
    have hcast : ((2 * c + b : ℕ) : ZMod 3) + (2 : ZMod 3) * (c : ZMod 3) =
        ((b + c : ℕ) : ZMod 3) := by
      have h22 : (2 : ZMod 3) + (2 : ZMod 3) = 1 := by decide
      calc ((2 * c + b : ℕ) : ZMod 3) + (2 : ZMod 3) * (c : ZMod 3)
          = (2 : ZMod 3) * (c : ZMod 3) + (b : ZMod 3) + (2 : ZMod 3) * (c : ZMod 3) := by
              simp [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
        _ = (b : ZMod 3) + ((2 : ZMod 3) * (c : ZMod 3) + (2 : ZMod 3) * (c : ZMod 3)) := by
              ac_rfl
        _ = (b : ZMod 3) + ((2 : ZMod 3) + (2 : ZMod 3)) * (c : ZMod 3) := by ring
        _ = (b : ZMod 3) + (c : ZMod 3) := by rw [h22]; ring
        _ = ((b + c : ℕ) : ZMod 3) := by rw [← Nat.cast_add]
    rw [hw'] at hf0
    rw [hcast] at hf0
    exact (ZMod.natCast_eq_zero_iff (b + c) 3).1 hf0
  have h6 : 6 ∣ b + c :=
    (by decide : Nat.Coprime 2 3).mul_dvd_of_dvd_of_dvd hq2 hf3
  have hbc : b + c = 0 := by
    by_cases h0 : b + c = 0
    · exact h0
    · have hpos : 0 < b + c := Nat.pos_of_ne_zero h0
      have hge : 6 ≤ b + c := Nat.le_of_dvd hpos h6
      have hupper : b + c ≤ p := by
        simpa [add_comm] using hle
      omega
  have hb : b = 0 := by omega
  have hc : c = 0 := by omega
  have hcard : V.card = 0 := by simp [hw, hb, hc]
  exact hV.ne_empty (card_eq_zero.mp hcard)

def matchingCounter (p : ℕ) (hp : 6 ≤ p) : Finset (Fin (2 * p)) :=
  (Finset.univ : Finset (Fin 6)).image fun i =>
    ⟨2 * (i.val : ℕ), by omega⟩

lemma matchingCounter_card (p : ℕ) (hp : 6 ≤ p) :
    (matchingCounter p hp).card = 6 := by
  rw [matchingCounter, card_image_of_injective]
  · simp
  · intro a b h
    apply Fin.ext
    have := congrArg Fin.val h
    simp at this
    omega

lemma matchingCounter_no_full (p : ℕ) (hp : 6 ≤ p) (i : Fin p) :
    sliceCard p (matchingCounter p hp) i ≠ 2 := by
  intro h
  have hsub : pairSet p i ⊆ matchingCounter p hp := (subset_iff_slice p _ i).mpr h
  have hright : pairRight p i ∈ matchingCounter p hp := hsub (by simp [pairSet])
  simp only [matchingCounter, mem_image, mem_univ, true_and] at hright
  obtain ⟨j, hj⟩ := hright
  apply congrArg Fin.val at hj
  simp [pairRight] at hj
  omega

/-- Six or more pairs: six singleton endpoints are a nonempty common zero.
The pattern does not give an infinite family. -/
theorem matching_fails_of_ge_six {p : ℕ} (hp : 6 ≤ p) :
    ¬ WeakORPair (matchingQ p) (matchingF p) := by
  intro hpair
  have hV : (matchingCounter p hp).Nonempty := by
    rw [← card_pos, matchingCounter_card p hp]
    omega
  have hc : fullCount p (matchingCounter p hp) = 0 := by
    unfold fullCount
    rw [card_eq_zero]
    ext i
    simp only [mem_filter, mem_univ, notMem_empty, true_and, iff_false]
    exact matchingCounter_no_full p hp i
  have hq := eval_matchingQ p (matchingCounter p hp)
  have hf := eval_matchingF p (matchingCounter p hp)
  have hcard := matchingCounter_card p hp
  have hq0 : eval (matchingQ p) (matchingCounter p hp) = 0 := by
    rw [hq, hc, hcard]
    decide
  have hf0 : eval (matchingF p) (matchingCounter p hp) = 0 := by
    rw [hf, hc, hcard]
    decide
  exact hpair (matchingCounter p hp) hV ⟨hq0, hf0⟩

theorem matching_has_quadratic_term (p : ℕ) (hp : 1 ≤ p) :
    (matchingQ p).coeff (pairSet p ⟨0, hp⟩) = 1 := by
  have hcard : (pairSet p ⟨0, hp⟩).card ≠ 1 := by simp [pairSet_card]
  have hpair : isMatchingPair p (pairSet p ⟨0, hp⟩) = true := by
    rw [isMatchingPair_iff]
    exact ⟨⟨0, hp⟩, rfl⟩
  simp [matchingQ, matchingQCoeff, hcard, hpair]

theorem matching_not_symmetric (p : ℕ) (hp : 2 ≤ p) :
    ¬ SwapInvariant (matchingQ p) Finset.univ := by
  intro hsym
  let a : Fin (2 * p) := ⟨1, by omega⟩
  let b : Fin (2 * p) := ⟨2, by omega⟩
  let s := pairSet p ⟨0, by omega⟩
  have hswap := hsym a (mem_univ _) b (mem_univ _) s
  have hleft : (matchingQ p).coeff s = 1 := by
    simpa [s] using matching_has_quadratic_term p (by omega)
  let img := s.image (Equiv.swap a b)
  have h0 : (⟨0, by omega⟩ : Fin (2 * p)) ∈ img := by
    refine mem_image.mpr ⟨pairLeft p ⟨0, by omega⟩, ?_, ?_⟩
    · simp [s, pairSet, pairLeft]
    · simp [pairLeft, Equiv.swap_apply_def, a, b]
  have h2 : (⟨2, by omega⟩ : Fin (2 * p)) ∈ img := by
    refine mem_image.mpr ⟨pairRight p ⟨0, by omega⟩, ?_, ?_⟩
    · simp [s, pairSet, pairRight]
    · simp [pairRight, a, b]
  have hnot : isMatchingPair p img = false := by
    cases hbool : isMatchingPair p img with
    | false => rfl
    | true =>
      rw [isMatchingPair_iff] at hbool
      obtain ⟨i, hi⟩ := hbool
      have h0p : (⟨0, by omega⟩ : Fin (2 * p)) ∈ pairSet p i := by simpa [hi] using h0
      have h2p : (⟨2, by omega⟩ : Fin (2 * p)) ∈ pairSet p i := by simpa [hi] using h2
      simp only [pairSet, mem_insert, mem_singleton] at h0p h2p
      rcases h0p with h0p | h0p <;> rcases h2p with h2p | h2p <;>
        apply congrArg Fin.val at h0p <;> apply congrArg Fin.val at h2p <;>
        simp [pairLeft, pairRight] at h0p h2p ; omega
  have hcard : img.card ≠ 1 := by
    intro h1
    have hne : (⟨0, by omega⟩ : Fin (2 * p)) ≠ ⟨2, by omega⟩ := by
      intro h
      apply congrArg Fin.val at h
      simp at h
    have : ({⟨0, by omega⟩, ⟨2, by omega⟩} : Finset (Fin (2 * p))) ⊆ img := by
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact h0
      · exact h2
    have htwo : ({⟨0, by omega⟩, ⟨2, by omega⟩} : Finset (Fin (2 * p))).card = 2 := by
      simp [hne, card_insert_of_notMem, card_singleton]
    have := card_le_card this
    rw [htwo, h1] at this
    omega
  have hright : (matchingQ p).coeff img = 0 := by
    simp [matchingQ, matchingQCoeff, hcard, hnot]
  rw [hleft, hright] at hswap
  exact zero_ne_one hswap

theorem sqrt_ten : Nat.sqrt 10 = 3 := by
  symm
  exact Nat.eq_sqrt.mpr ⟨by norm_num, by norm_num⟩

/-- **Small-N strict improvement on `√N`.** Five disjoint pairs, `N = 10`,
both degrees `2`, and `2 < √10`. Not symmetric, and the quadratic monomial
shows it is not a block-XOR. -/
theorem matching10_degree_lt_sqrt :
    WeakORPair (matchingQ 5) (matchingF 5) ∧
      2 < Nat.sqrt (2 * 5) ∧ ¬ SwapInvariant (matchingQ 5) Finset.univ := by
  refine ⟨matching_weakOR_of_le_five (by omega), ?_, matching_not_symmetric 5 (by omega)⟩
  rw [sqrt_ten]
  omega

end Mod6Statements
