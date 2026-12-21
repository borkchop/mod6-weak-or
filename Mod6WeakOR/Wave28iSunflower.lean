import Mod6WeakOR.Wave3Symmetric
import Mod6WeakOR.Deg3SymKill
import Mod6WeakOR.H3CosetCollapse

/-!
# Wave 28I. Robust sunflowers do not collapse `F₂` monomial supports

The ALWZ / Rao lemma finds a robust sunflower in a `d`-uniform family once
the family is larger than about `(C log d)^d`. The degree-`d` monomials of
the elementary symmetric polynomial `e_d` form the complete `d`-uniform
hypergraph, which is spread in that sense. A random restriction therefore
hits some monomial with high probability, so the *OR* of those monomials
collapses.

A polynomial over `F₂` is the *XOR* of its monomials. Hitting one monomial
does not make the XOR constant, and every coordinate restriction that
leaves at least `d` free variables keeps a degree-`d` term of `e_d`.

Tardos–Barrington lose a factor `2^j` because Lemma 3 multiplies one
strong representation for each of the `2^j` assignments to the previously
chosen blocks. That product is not an Erdős–Rado `d!` sunflower bound, and
replacing `d!` by `(C log d)^d` does not change the recurrence. The scale
`(C log d)^d` is also a weaker cap on `N(d)` than `2^{O(d)}`, so it cannot
improve `Ω(log N)` to `ω(log N)`.

The three extremal witnesses used as sanity checks are already theorems:
parity on five points, the matching pair on ten points, and the symmetric
BBR pair on twenty-seven points.
-/

open Finset

namespace Mod6Statements

/-! ## Elementary symmetric polynomials of arbitrary degree -/

/-- Coefficient of `e_d` over `ZMod 2`. The hypothesis `1 ≤ d` keeps the
empty monomial at coefficient `0`. -/
def elemSymDCoeff {N : ℕ} (d : ℕ) (s : Finset (Fin N)) : ZMod 2 :=
  if s.card = d then 1 else 0

/-- `e_d`: the sum of all square-free monomials of degree `d`. -/
def elemSymD (N d : ℕ) (_hd : 1 ≤ d) : Poly (ZMod 2) (Fin N) d where
  coeff := elemSymDCoeff d
  coeff_eq_zero := by
    intro s hs
    have hne : s.card ≠ d := by
      rcases hs with h0 | hgt
      · have : s.card = 0 := h0
        omega
      · omega
    simp [elemSymDCoeff, hne]

lemma elemSymDCoeff_eq_ite {N d : ℕ} (s : Finset (Fin N)) :
    elemSymDCoeff (N := N) d s = if s.card = d then 1 else 0 :=
  rfl

/-- After fixing `fixedOne` to `1` and every other non-free variable to `0`,
the coefficient of a `d`-set `T` of free variables is `1`. -/
theorem elemSymD_restrictCoeff {N d : ℕ} (hd : 1 ≤ d)
    (Free One T : Finset (Fin N)) (hdisj : Disjoint Free One)
    (hT : T ⊆ Free) (hcard : T.card = d) :
    restrictCoeff (elemSymD N d hd) One T = 1 := by
  have hTOne : Disjoint T One := Disjoint.mono_left hT hdisj
  have honly : ∀ U ∈ One.powerset,
      (elemSymD N d hd).coeff (T ∪ U) = if U = ∅ then 1 else 0 := by
    intro U hU
    rw [mem_powerset] at hU
    have hdisjU : Disjoint T U := Disjoint.mono_right hU hTOne
    have hcardU : (T ∪ U).card = T.card + U.card := card_union_of_disjoint hdisjU
    by_cases hU0 : U = ∅
    · simp [elemSymD, elemSymDCoeff, hU0, hcard]
    · have hpos : 0 < U.card := card_pos.mpr ((Finset.ne_empty_iff_nonempty).mp hU0)
      have hne : (T ∪ U).card ≠ d := by rw [hcardU, hcard]; omega
      simp [elemSymD, elemSymDCoeff, hne, hU0]
  unfold restrictCoeff
  rw [sum_congr rfl honly]
  have hempty : (∅ : Finset (Fin N)) ∈ One.powerset := empty_mem_powerset One
  rw [sum_eq_single (∅ : Finset (Fin N))]
  · simp
  · intro U _ hne
    simp [hne]
  · intro hnot
    exact absurd hempty hnot

/-- **Coordinate-restriction barrier.** Width at least `d` keeps `deg e_d = d`.
A robust-sunflower restriction that merely leaves `ω(d)` live variables
therefore does not collapse the spread family of degree-`d` monomials. -/
theorem elemSymD_coordinate_degree_stays {N d : ℕ} (hd : 1 ≤ d)
    (Free One : Finset (Fin N)) (hdisj : Disjoint Free One) (hfree : d ≤ Free.card) :
    ∃ T, T ⊆ Free ∧ T.card = d ∧ restrictCoeff (elemSymD N d hd) One T = 1 := by
  obtain ⟨T, hT, hcard⟩ := Finset.exists_subset_card_eq hfree
  exact ⟨T, hT, hcard, elemSymD_restrictCoeff hd Free One T hdisj hT hcard⟩

/-- The BBR cubic `e₁+e₂+e₃` likewise keeps a degree-`3` monomial on every
coordinate subcube of width at least `3`. -/
theorem e1e2e3_restrictCoeff_three {N : ℕ}
    (Free One T : Finset (Fin N)) (hdisj : Disjoint Free One)
    (hT : T ⊆ Free) (hcard : T.card = 3) :
    restrictCoeff (e1e2e3 N) One T = 1 := by
  have hTOne : Disjoint T One := Disjoint.mono_left hT hdisj
  have honly : ∀ U ∈ One.powerset,
      (e1e2e3 N).coeff (T ∪ U) = if U = ∅ then 1 else 0 := by
    intro U hU
    rw [mem_powerset] at hU
    have hdisjU : Disjoint T U := Disjoint.mono_right hU hTOne
    have hcardU : (T ∪ U).card = T.card + U.card := card_union_of_disjoint hdisjU
    have hcoeff :
        (e1e2e3 N).coeff (T ∪ U) =
          if 1 ≤ (T ∪ U).card ∧ (T ∪ U).card ≤ 3 then (1 : ZMod 2) else 0 :=
      rfl
    by_cases hU0 : U = ∅
    · have hcardTU : (T ∪ U).card = 3 := by simp [hU0, hcard]
      have hcond : 1 ≤ (T ∪ U).card ∧ (T ∪ U).card ≤ 3 := by omega
      rw [hcoeff, ite_eq_left hcond, ite_eq_left hU0]
    · have hpos : 0 < U.card := card_pos.mpr ((Finset.ne_empty_iff_nonempty).mp hU0)
      have hgt : 3 < (T ∪ U).card := by rw [hcardU, hcard]; omega
      have hcond : ¬ (1 ≤ (T ∪ U).card ∧ (T ∪ U).card ≤ 3) := by omega
      rw [hcoeff, ite_eq_right hcond, ite_eq_right hU0]
  unfold restrictCoeff
  rw [sum_congr rfl honly]
  have hempty : (∅ : Finset (Fin N)) ∈ One.powerset := empty_mem_powerset One
  rw [sum_eq_single (∅ : Finset (Fin N))]
  · simp
  · intro U _ hne
    simp [hne]
  · intro hnot
    exact absurd hempty hnot

theorem e1e2e3_coordinate_degree_stays {N : ℕ}
    (Free One : Finset (Fin N)) (hdisj : Disjoint Free One) (hfree : 3 ≤ Free.card) :
    ∃ T, T ⊆ Free ∧ T.card = 3 ∧ restrictCoeff (e1e2e3 N) One T = 1 := by
  obtain ⟨T, hT, hcard⟩ := Finset.exists_subset_card_eq hfree
  exact ⟨T, hT, hcard, e1e2e3_restrictCoeff_three Free One T hdisj hT hcard⟩

/-! ## The complete `d`-uniform family is spread -/

lemma descFactorial_ratio_le {N d t : ℕ} (hd : d ≤ N) (ht : t ≤ d) :
    d.descFactorial t * N ^ t ≤ d ^ t * N.descFactorial t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have ht' : t ≤ d := Nat.le_of_succ_le ht
    have hdt : t < d := Nat.lt_of_succ_le ht
    have hNt : t < N := Nat.lt_of_lt_of_le hdt hd
    have ih' := ih ht'
    have hcross : (d - t) * N ≤ d * (N - t) := by
      have h1 : (d - t) * N = d * N - t * N := Nat.sub_mul d t N
      have h2 : d * (N - t) = d * N - d * t := Nat.mul_sub_left_distrib d N t
      rw [h1, h2]
      have hmul : d * t ≤ t * N := by
        rw [mul_comm t N]
        exact Nat.mul_le_mul_right t hd
      exact Nat.sub_le_sub_left hmul _
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ, pow_succ]
    calc
      ((d - t) * d.descFactorial t) * (N ^ t * N)
          = ((d - t) * N) * (d.descFactorial t * N ^ t) := by ring
      _ ≤ ((d - t) * N) * (d ^ t * N.descFactorial t) :=
          Nat.mul_le_mul_left _ ih'
      _ ≤ (d * (N - t)) * (d ^ t * N.descFactorial t) :=
          Nat.mul_le_mul_right _ hcross
      _ = (d ^ t * d) * ((N - t) * N.descFactorial t) := by ring

lemma choose_mul_descFactorial_link {N d t : ℕ} (ht : t ≤ d) :
    N.choose d * d.descFactorial t =
      N.descFactorial t * (N - t).choose (d - t) := by
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose]
  have hmul := Nat.choose_mul (n := N) (k := d) (s := t) ht
  calc
    N.choose d * (Nat.factorial t * d.choose t)
        = Nat.factorial t * (N.choose d * d.choose t) := by ring
    _ = Nat.factorial t * (N.choose t * (N - t).choose (d - t)) := by rw [hmul]
    _ = Nat.factorial t * N.choose t * (N - t).choose (d - t) := by ring

/-- Link form of spreadness for the complete `d`-uniform family:
`|link(T)| · N^{|T|} ≤ |F| · d^{|T|}`. -/
theorem completeUniform_link_spread {N d t : ℕ} (hd : d ≤ N) (ht : t ≤ d) :
    (N - t).choose (d - t) * N ^ t ≤ N.choose d * d ^ t := by
  have hlink := choose_mul_descFactorial_link (N := N) (d := d) ht
  have hratio := descFactorial_ratio_le hd ht
  have hpos : 0 < d.descFactorial t := Nat.descFactorial_pos.mpr ht
  have hmul :
      (N - t).choose (d - t) * N ^ t * d.descFactorial t ≤
        N.choose d * d ^ t * d.descFactorial t := by
    calc
      (N - t).choose (d - t) * N ^ t * d.descFactorial t
          = (N - t).choose (d - t) * (d.descFactorial t * N ^ t) := by ring
      _ ≤ (N - t).choose (d - t) * (d ^ t * N.descFactorial t) :=
          Nat.mul_le_mul_left _ hratio
      _ = d ^ t * ((N - t).choose (d - t) * N.descFactorial t) := by ring
      _ = d ^ t * (N.choose d * d.descFactorial t) := by
          rw [mul_comm ((N - t).choose (d - t)) (N.descFactorial t), hlink]
      _ = N.choose d * d ^ t * d.descFactorial t := by ring
  exact Nat.le_of_mul_le_mul_right hmul hpos

/-- Size form of spreadness: `C(N,d) · d^d ≥ (N-d+1)^d`. Together with
`completeUniform_link_spread`, the monomial family of `e_d` meets the
integer spread hypothesis used by the sunflower lemma. -/
theorem completeUniform_card_ge {N d : ℕ} (hd : d ≤ N) :
    (N - d + 1) ^ d ≤ N.choose d * d ^ d := by
  have hdesc := descFactorial_ge_pow N d hd
  have hfact : Nat.factorial d ≤ d ^ d := Nat.factorial_le_pow d
  have hid : N.choose d * Nat.factorial d = N.descFactorial d := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
  calc
    (N - d + 1) ^ d ≤ N.descFactorial d := hdesc
    _ = N.choose d * Nat.factorial d := hid.symm
    _ ≤ N.choose d * d ^ d := Nat.mul_le_mul_left _ hfact

/-! ## OR collapse is not XOR collapse -/

/-- XOR of the two disjoint pair monomials `x₀x₁` and `x₂x₃`. -/
def pairXor : Poly (ZMod 2) (Fin 4) 2 where
  coeff s := if s = {0, 1} ∨ s = {2, 3} then 1 else 0
  coeff_eq_zero := by
    intro s hs
    have hne : ¬ (s = {0, 1} ∨ s = {2, 3}) := by
      intro h
      rcases h with h | h <;> subst h <;> simp at hs
    simp [hne]

lemma pairXor_eval_empty : eval pairXor ∅ = 0 := by
  unfold eval pairXor
  decide

lemma pairXor_eval_first : eval pairXor {0, 1} = 1 := by
  unfold eval pairXor
  decide

/-- The XOR sunflower is nonconstant, even though the OR of the same two
monomials is constantly `1` after the first petal is set to `1`. -/
theorem pairXor_nonconstant : eval pairXor ∅ ≠ eval pairXor {0, 1} := by
  rw [pairXor_eval_empty, pairXor_eval_first]
  decide

/-- Boolean OR of the same two pair monomials. -/
def pairOr (x : Fin 4 → Bool) : Bool :=
  (x 0 && x 1) || (x 2 && x 3)

/-- Setting the first petal to `1` makes the OR constantly true. -/
theorem pairOr_collapses_on_first_petal (b2 b3 : Bool) :
    pairOr (fun i => if i = 0 ∨ i = 1 then true else if i = 2 then b2 else b3) = true := by
  cases b2 <;> cases b3 <;> rfl

/-- The restricted XOR is the second petal, hence still nonconstant. -/
theorem pairXor_restricted_nonconstant :
    eval pairXor ({0, 1} : Finset (Fin 4)) ≠
      eval pairXor ({0, 1, 2, 3} : Finset (Fin 4)) := by
  have h1 : eval pairXor ({0, 1} : Finset (Fin 4)) = 1 := pairXor_eval_first
  have h2 : eval pairXor ({0, 1, 2, 3} : Finset (Fin 4)) = 0 := by
    unfold eval pairXor
    decide
  rw [h1, h2]
  decide

/-! ## Extremal witnesses -/

/-- Parity on five points: `(e₁, e₁)` is a weak-OR pair of degree `1`. -/
theorem wave28i_parity_N5 : WeakORPair bbr5q bbr5F :=
  bbr5_weakORPair

/-- The matching pair of PR #90 / Wave 3 on ten points. -/
theorem wave28i_matching_N10 : WeakORPair (matchingQ 5) (matchingF 5) :=
  matching_weakOR_of_le_five (by omega)

/-- The symmetric BBR pair on twenty-seven points. -/
theorem wave28i_bbr_N27 : WeakORPair symQ27 symF27 :=
  deg3_sym_witness_27

/-- The three witnesses force every universal upper bound on `N(d)` to allow
`N = 5` at degree `1`, `N = 10` at degree `2`, and `N = 27` at degree `3`. -/
theorem wave28i_witnesses_survive :
    WeakORPair bbr5q bbr5F ∧
      WeakORPair (matchingQ 5) (matchingF 5) ∧
      WeakORPair symQ27 symF27 :=
  ⟨wave28i_parity_N5, wave28i_matching_N10, wave28i_bbr_N27⟩

end Mod6Statements
