import Mod6WeakOR.CoupledEquiv
import Mod6WeakOR.CubeLemmas

/-!
# Graph cuts mod `2^k·3^r` give weak-OR pairs of bounded degree

A *column code* on `Fin N` is a family of columns `T c ⊆ Fin N` indexed by a
finite type `κ`; its weight at `V` is the number of columns meeting `V` in an
odd number of points.  A weighted graph cut
`C(S) = ∑_{i ∈ S} a_i + ∑_{i ∈ S, j ∉ S} w_{ij}` (with `w` symmetric) is the
weight of the column code with `a_i` copies of `{i}` and `w_{ij}` copies of
`{i, j}` for every `i < j`.

Main results.

* `colCode_polys`: for any column code whose columns have at most `w`
  points, there are a polynomial `q` over `ZMod 2` of degree `≤ 2^k - 1` and a
  polynomial `F` over `ZMod 3` of degree `≤ w·(3^r - 1)`, both with zero
  constant term, with `q(V) = 0 ↔ 2^k ∣ weight(V)` and
  `F(V) = 0 ↔ 3^r ∣ weight(V)`.  Over `ZMod 2` each column bit is linear
  whatever its size, which is why `w` does not enter the degree of `q`.
* `colCode_weakORPair`: if no nonempty `V` has weight `≡ 0 (mod 2^k·3^r)`,
  then `(q, F)` is a weak-OR pair.
* `cut_weakORPair`: the graph-cut case (`w = 2`). This gives
  `deg_{F_2} q ≤ 2^k - 1` and `deg_{F_3} F ≤ 2·(3^r - 1)`.
* `cut_card_le_of_r_zero` and `cut_card_le_of_k_zero`: the one-prime caps
  `N ≤ 2^k - 1` (when `r = 0`) and `N ≤ 2·(3^r - 1)` (when `k = 0`).
* `cut_witness_six`: an explicit `M = 6`, `N = 7` cut. The kernel checks
  all 127 nonempty sets, and the result is a weak-OR pair of degrees
  `(1, 4)` on 7 points.
-/

open Finset

namespace Mod6Statements
namespace CutWeakOR

open CoupledEquiv

/-! ## Functions of bounded degree -/

section HasDeg

variable {R : Type} [CommRing R] {N : ℕ}

/-- `f` is computed by a multilinear polynomial of degree `≤ d` over `R`
(constant term allowed). -/
def HasDeg (R : Type) [CommRing R] (N d : ℕ) (f : Finset (Fin N) → R) : Prop :=
  ∃ P : CPoly R N d, ∀ V, P.eval V = f V

namespace HasDeg

lemma mono {d d' : ℕ} {f : Finset (Fin N) → R} (h : d ≤ d')
    (hf : HasDeg R N d f) : HasDeg R N d' f := by
  obtain ⟨P, hP⟩ := hf
  exact ⟨⟨P.coeff, fun s hs => P.deg_le s (lt_of_le_of_lt h hs)⟩, fun V => hP V⟩

lemma const (c : R) : HasDeg R N 0 (fun _ => c) :=
  ⟨CPoly.const c, fun V => CPoly.eval_const c V⟩

lemma const' {d : ℕ} (c : R) : HasDeg R N d (fun _ => c) :=
  mono (Nat.zero_le d) (const c)

lemma add {d : ℕ} {f g : Finset (Fin N) → R} (hf : HasDeg R N d f)
    (hg : HasDeg R N d g) : HasDeg R N d (fun V => f V + g V) := by
  obtain ⟨P, hP⟩ := hf
  obtain ⟨Q, hQ⟩ := hg
  refine ⟨CPoly.add P Q, fun V => ?_⟩
  show (CPoly.add P Q).eval V = f V + g V
  rw [← hP V, ← hQ V]
  simp only [CPoly.eval, CPoly.add, Finset.sum_add_distrib]

lemma mul {d1 d2 : ℕ} {f g : Finset (Fin N) → R} (hf : HasDeg R N d1 f)
    (hg : HasDeg R N d2 g) : HasDeg R N (d1 + d2) (fun V => f V * g V) := by
  obtain ⟨P, hP⟩ := hf
  obtain ⟨Q, hQ⟩ := hg
  exact ⟨CPoly.mul P Q, fun V => by rw [CPoly.eval_mul, hP, hQ]⟩

lemma sub {d : ℕ} {f g : Finset (Fin N) → R} (hf : HasDeg R N d f)
    (hg : HasDeg R N d g) : HasDeg R N d (fun V => f V - g V) := by
  have h := add hf (mono (le_of_eq (Nat.zero_add d)) (mul (const (-1 : R)) hg))
  have hfun : (fun V => f V + -1 * g V) = (fun V => f V - g V) := by
    funext V
    ring
  rw [hfun] at h
  exact h

lemma sum {ι : Type} [DecidableEq ι] {d : ℕ} (s : Finset ι)
    (f : ι → Finset (Fin N) → R) (hf : ∀ i ∈ s, HasDeg R N d (f i)) :
    HasDeg R N d (fun V => ∑ i ∈ s, f i V) := by
  induction s using Finset.induction_on with
  | empty => simpa using (const' (N := N) (d := d) (0 : R))
  | insert a s ha ih =>
    have h1 := hf a (mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (mem_insert_of_mem hi))
    have hfun : (fun V => ∑ i ∈ insert a s, f i V)
        = (fun V => f a V + ∑ i ∈ s, f i V) := by
      funext V
      rw [sum_insert ha]
    rw [hfun]
    exact add h1 h2

lemma prod {ι : Type} [DecidableEq ι] (s : Finset ι)
    (f : ι → Finset (Fin N) → R) (D : ι → ℕ)
    (hf : ∀ i ∈ s, HasDeg R N (D i) (f i)) :
    HasDeg R N (∑ i ∈ s, D i) (fun V => ∏ i ∈ s, f i V) := by
  induction s using Finset.induction_on with
  | empty => simpa using (const (N := N) (1 : R))
  | insert a s ha ih =>
    have h1 := hf a (mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (mem_insert_of_mem hi))
    have hfun : (fun V => ∏ i ∈ insert a s, f i V)
        = (fun V => f a V * ∏ i ∈ s, f i V) := by
      funext V
      rw [prod_insert ha]
    rw [hfun, sum_insert ha]
    exact mul h1 h2

/-- A function of degree `≤ d` vanishing at `∅` is a `Poly` (zero constant
term) of degree `≤ d`. -/
lemma toPoly {d : ℕ} {f : Finset (Fin N) → R} (hf : HasDeg R N d f)
    (h0 : f ∅ = 0) : ∃ p : Poly R (Fin N) d, ∀ V, eval p V = f V := by
  obtain ⟨P, hP⟩ := hf
  have hc : P.coeff ∅ = 0 := by rw [← CPoly.eval_empty, hP, h0]
  exact ⟨CPoly.toPoly P hc, fun V => by rw [CPoly.eval_toPoly, hP]⟩

end HasDeg

/-! ## The odd-intersection bit of a column -/

/-- Möbius coefficients of the indicator of an odd intersection:
`[|A| odd] = ∑_{∅ ≠ s ⊆ A} (-2)^{|s|-1}`. -/
def oddCoeff (R : Type) [CommRing R] (s : Finset (Fin N)) : R :=
  if s = ∅ then 0 else (-2 : R) ^ (s.card - 1)

lemma sum_oddCoeff (A : Finset (Fin N)) :
    ∑ s ∈ A.powerset, oddCoeff R s = if Odd A.card then 1 else 0 := by
  induction A using Finset.induction_on with
  | empty => simp [oddCoeff]
  | insert a A ha ih =>
    rw [Finset.sum_powerset_insert ha, ih]
    have h2 : ∑ t ∈ A.powerset, oddCoeff R (insert a t) = (-1 : R) ^ A.card := by
      have hterm : ∀ t ∈ A.powerset, oddCoeff R (insert a t) = (-2 : R) ^ t.card := by
        intro t ht
        have hat : a ∉ t := fun h => ha (mem_powerset.mp ht h)
        simp [oddCoeff, card_insert_of_notMem hat]
      rw [sum_congr rfl hterm]
      have h := Finset.sum_pow_mul_eq_add_pow (-2 : R) 1 A
      simp only [one_pow, mul_one] at h
      rw [h]
      norm_num
    rw [h2, card_insert_of_notMem ha]
    rcases Nat.even_or_odd A.card with he | ho
    · have hno : ¬ Odd A.card := Nat.not_odd_iff_even.mpr he
      simp [hno, he.add_one, he.neg_one_pow]
    · have hno : ¬ Odd (A.card + 1) := Nat.not_odd_iff_even.mpr ho.add_one
      simp [ho, hno, ho.neg_one_pow]

/-- The odd-intersection bit of a column `T`, as a polynomial of degree
`≤ |T|` over any commutative ring. -/
def bitPoly (R : Type) [CommRing R] (T : Finset (Fin N)) : CPoly R N T.card where
  coeff s := if s ⊆ T then oddCoeff R s else 0
  deg_le := by
    intro s hs
    have hnot : ¬ s ⊆ T := fun h => absurd (card_le_card h) (not_le.mpr hs)
    simp [hnot]

lemma eval_bitPoly (T V : Finset (Fin N)) :
    (bitPoly R T).eval V = if Odd (T ∩ V).card then 1 else 0 := by
  unfold CPoly.eval bitPoly
  simp only
  rw [← Finset.sum_filter]
  have hset : V.powerset.filter (· ⊆ T) = (T ∩ V).powerset := by
    ext s
    simp [and_comm]
  rw [hset, sum_oddCoeff]

lemma hasDeg_bit (T : Finset (Fin N)) {w : ℕ} (hw : T.card ≤ w) :
    HasDeg R N w (fun V => if Odd (T ∩ V).card then 1 else 0) :=
  HasDeg.mono hw ⟨bitPoly R T, fun V => eval_bitPoly T V⟩

/-- Over `ZMod 2` the odd-intersection bit is linear, whatever the size of
the column. -/
lemma hasDeg_bit_two (T : Finset (Fin N)) :
    HasDeg (ZMod 2) N 1 (fun V => if Odd (T ∩ V).card then 1 else 0) := by
  refine ⟨⟨(bitPoly (ZMod 2) T).coeff, ?_⟩, fun V => eval_bitPoly T V⟩
  intro s hs
  show (if s ⊆ T then oddCoeff (ZMod 2) s else 0) = 0
  have hne : s ≠ ∅ := by
    rintro rfl
    simp at hs
  have h2 : (-2 : ZMod 2) = 0 := by decide
  by_cases h : s ⊆ T
  · rw [if_pos h, oddCoeff, if_neg hne, h2]
    exact zero_pow (by omega)
  · rw [if_neg h]

end HasDeg

/-! ## Column codes -/

section ColCode

variable {N : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]

/-- Odd-intersection bit of column `c` at `V`. -/
def colBit (R : Type) [CommRing R] (T : κ → Finset (Fin N)) (c : κ)
    (V : Finset (Fin N)) : R :=
  if Odd (T c ∩ V).card then 1 else 0

/-- Weight of a column code: the number of columns meeting `V` oddly. -/
def colWeight (T : κ → Finset (Fin N)) (V : Finset (Fin N)) : ℕ :=
  (univ.filter (fun c => Odd (T c ∩ V).card)).card

lemma colWeight_empty (T : κ → Finset (Fin N)) : colWeight T ∅ = 0 := by
  simp [colWeight]

lemma choose_colWeight {R : Type} [CommRing R] (T : κ → Finset (Fin N)) (n : ℕ)
    (V : Finset (Fin N)) :
    ((colWeight T V).choose n : R)
      = ∑ A ∈ powersetCard n (univ : Finset κ), ∏ c ∈ A, colBit R T c V := by
  set Ones := univ.filter (fun c => Odd (T c ∩ V).card) with hOnes
  have hprod : ∀ A : Finset κ, ∏ c ∈ A, colBit R T c V = if A ⊆ Ones then 1 else 0 := by
    intro A
    unfold colBit
    rw [Finset.prod_boole]
    by_cases h : A ⊆ Ones
    · rw [if_pos h, if_pos (fun c hc => (mem_filter.mp (h hc)).2)]
    · rw [if_neg h, if_neg (fun h' => h (fun c hc => mem_filter.mpr ⟨mem_univ c, h' c hc⟩))]
  rw [sum_congr rfl (fun A _ => hprod A), Finset.sum_boole]
  have hset : (powersetCard n (univ : Finset κ)).filter (fun A => A ⊆ Ones)
      = powersetCard n Ones := by
    ext A
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and]
    tauto
  rw [hset, Finset.card_powersetCard, colWeight]

lemma hasDeg_choose {R : Type} [CommRing R] (T : κ → Finset (Fin N)) (w n : ℕ)
    (hbit : ∀ c, HasDeg R N w (colBit R T c)) :
    HasDeg R N (n * w) (fun V => ((colWeight T V).choose n : R)) := by
  have h : HasDeg R N (n * w)
      (fun V => ∑ A ∈ powersetCard n (univ : Finset κ), ∏ c ∈ A, colBit R T c V) := by
    apply HasDeg.sum
    intro A hA
    have hcard : A.card = n := (mem_powersetCard.mp hA).2
    have hp := HasDeg.prod A (fun c => colBit R T c) (fun _ => w) (fun c _ => hbit c)
    refine HasDeg.mono (le_of_eq ?_) hp
    rw [sum_const, smul_eq_mul, hcard]
  have hfun : (fun V => ((colWeight T V).choose n : R))
      = (fun V => ∑ A ∈ powersetCard n (univ : Finset κ), ∏ c ∈ A, colBit R T c V) :=
    funext (fun V => choose_colWeight T n V)
  rw [hfun]
  exact h

lemma geom_two (k : ℕ) : ∑ j ∈ range k, 2 ^ j = 2 ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ, ih, deg_succ_two]

lemma geom_three_mul (w r : ℕ) :
    ∑ j ∈ range r, (3 ^ j * w + 3 ^ j * w) = w * (3 ^ r - 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_range_succ, ih, ← deg_succ_three r]
    ring

/-! ### The `2`-adic side -/

/-- `q = 1 - ∏_{j<k} (1 - C(weight, 2^j))` over `ZMod 2`. -/
def qFun (T : κ → Finset (Fin N)) (k : ℕ) (V : Finset (Fin N)) : ZMod 2 :=
  1 - ∏ j ∈ range k, (1 - ((colWeight T V).choose (2 ^ j) : ZMod 2))

lemma hasDeg_qFun (T : κ → Finset (Fin N)) (k : ℕ) :
    HasDeg (ZMod 2) N (2 ^ k - 1) (qFun T k) := by
  have hprod := HasDeg.prod (range k)
    (fun j V => 1 - ((colWeight T V).choose (2 ^ j) : ZMod 2)) (fun j => 2 ^ j)
    (fun j _ => by
      have h := hasDeg_choose (R := ZMod 2) T 1 (2 ^ j) (fun c => hasDeg_bit_two (T c))
      exact HasDeg.sub (HasDeg.const' 1) (HasDeg.mono (le_of_eq (mul_one _)) h))
  rw [geom_two] at hprod
  exact HasDeg.sub (HasDeg.const' 1) hprod

lemma digitFactor2 (w j : ℕ) :
    (1 - (w.choose (2 ^ j) : ZMod 2)) = if (w / 2 ^ j) % 2 = 0 then 1 else 0 := by
  rw [choose_digit_zmod]
  have hlt : (w / 2 ^ j) % 2 < 2 := Nat.mod_lt _ (by decide)
  interval_cases h : (w / 2 ^ j) % 2 <;> decide

lemma qFun_eq (T : κ → Finset (Fin N)) (k : ℕ) (V : Finset (Fin N)) :
    qFun T k V = if 2 ^ k ∣ colWeight T V then 0 else 1 := by
  unfold qFun
  simp_rw [digitFactor2]
  rw [Finset.prod_boole]
  have hdig : (∀ j ∈ range k, (colWeight T V / 2 ^ j) % 2 = 0) ↔ 2 ^ k ∣ colWeight T V := by
    rw [dvd_two_pow_iff_digits]
    simp [mem_range]
  by_cases h : 2 ^ k ∣ colWeight T V
  · rw [if_pos (hdig.mpr h), if_pos h, sub_self]
  · rw [if_neg (fun h' => h (hdig.mp h')), if_neg h, sub_zero]

lemma qFun_eq_zero_iff (T : κ → Finset (Fin N)) (k : ℕ) (V : Finset (Fin N)) :
    qFun T k V = 0 ↔ 2 ^ k ∣ colWeight T V := by
  unfold qFun
  simp_rw [digitFactor2]
  rw [Finset.prod_boole]
  have hdig : (∀ j ∈ range k, (colWeight T V / 2 ^ j) % 2 = 0) ↔ 2 ^ k ∣ colWeight T V := by
    rw [dvd_two_pow_iff_digits]
    simp [mem_range]
  by_cases h : 2 ^ k ∣ colWeight T V
  · rw [if_pos (hdig.mpr h)]
    simp [h]
  · rw [if_neg (fun h' => h (hdig.mp h'))]
    simp [h]

/-! ### The `3`-adic side -/

/-- `F = 1 - ∏_{j<r} (1 - C(weight, 3^j)^2)` over `ZMod 3`. -/
def FFun (T : κ → Finset (Fin N)) (r : ℕ) (V : Finset (Fin N)) : ZMod 3 :=
  1 - ∏ j ∈ range r, (1 - ((colWeight T V).choose (3 ^ j) : ZMod 3)
    * ((colWeight T V).choose (3 ^ j) : ZMod 3))

lemma hasDeg_FFun (T : κ → Finset (Fin N)) (w r : ℕ) (hw : ∀ c, (T c).card ≤ w) :
    HasDeg (ZMod 3) N (w * (3 ^ r - 1)) (FFun T r) := by
  have hprod := HasDeg.prod (range r)
    (fun j V => 1 - ((colWeight T V).choose (3 ^ j) : ZMod 3)
      * ((colWeight T V).choose (3 ^ j) : ZMod 3)) (fun j => 3 ^ j * w + 3 ^ j * w)
    (fun j _ => by
      have h := hasDeg_choose (R := ZMod 3) T w (3 ^ j) (fun c => hasDeg_bit (T c) (hw c))
      exact HasDeg.sub (HasDeg.const' 1) (HasDeg.mul h h))
  rw [geom_three_mul] at hprod
  exact HasDeg.sub (HasDeg.const' 1) hprod

lemma digitFactor3 (w j : ℕ) :
    (1 - (w.choose (3 ^ j) : ZMod 3) * (w.choose (3 ^ j) : ZMod 3))
      = if (w / 3 ^ j) % 3 = 0 then 1 else 0 := by
  rw [choose_digit_zmod]
  have hlt : (w / 3 ^ j) % 3 < 3 := Nat.mod_lt _ (by decide)
  interval_cases h : (w / 3 ^ j) % 3 <;> decide

lemma FFun_eq (T : κ → Finset (Fin N)) (r : ℕ) (V : Finset (Fin N)) :
    FFun T r V = if 3 ^ r ∣ colWeight T V then 0 else 1 := by
  unfold FFun
  simp_rw [digitFactor3]
  rw [Finset.prod_boole]
  have hdig : (∀ j ∈ range r, (colWeight T V / 3 ^ j) % 3 = 0) ↔ 3 ^ r ∣ colWeight T V := by
    rw [dvd_three_pow_iff_digits]
    simp [mem_range]
  by_cases h : 3 ^ r ∣ colWeight T V
  · rw [if_pos (hdig.mpr h), if_pos h, sub_self]
  · rw [if_neg (fun h' => h (hdig.mp h')), if_neg h, sub_zero]

lemma FFun_eq_zero_iff (T : κ → Finset (Fin N)) (r : ℕ) (V : Finset (Fin N)) :
    FFun T r V = 0 ↔ 3 ^ r ∣ colWeight T V := by
  unfold FFun
  simp_rw [digitFactor3]
  rw [Finset.prod_boole]
  have hdig : (∀ j ∈ range r, (colWeight T V / 3 ^ j) % 3 = 0) ↔ 3 ^ r ∣ colWeight T V := by
    rw [dvd_three_pow_iff_digits]
    simp [mem_range]
  by_cases h : 3 ^ r ∣ colWeight T V
  · rw [if_pos (hdig.mpr h)]
    simp [h]
  · rw [if_neg (fun h' => h (hdig.mp h'))]
    simp [h]


/-! ### One-prime caps -/

/-- A function of degree `≤ d` equal to the indicator of `∅` forces `N ≤ d`. -/
lemma card_le_of_hasDeg_delta {R : Type} [CommRing R] [Nontrivial R] {d : ℕ}
    {f : Finset (Fin N) → R} (hf : HasDeg R N d f)
    (hδ : ∀ V, f V = if V = ∅ then 1 else 0) : N ≤ d := by
  obtain ⟨P, hP⟩ := hf
  have h := card_le_of_indicator_gen N (univ : Finset (Fin N)) d P.coeff
    (by simp) P.deg_le (fun V _ => by rw [← hδ V, ← hP V]; rfl)
  simpa using h

/-- **`2`-power cap.** A column code with no nonempty weight divisible by
`2^k` has at most `2^k - 1` points. -/
theorem colCode_card_le_two_pow (T : κ → Finset (Fin N)) (k : ℕ)
    (hcode : ∀ V : Finset (Fin N), V.Nonempty → ¬ 2 ^ k ∣ colWeight T V) :
    N ≤ 2 ^ k - 1 := by
  refine card_le_of_hasDeg_delta (HasDeg.sub (HasDeg.const' 1) (hasDeg_qFun T k)) ?_
  intro V
  rw [qFun_eq]
  by_cases hV : V = ∅
  · subst hV
    simp [colWeight_empty]
  · have hne : V.Nonempty := nonempty_iff_ne_empty.mpr hV
    simp [hV, hcode V hne]

/-- **`3`-power cap.** A column code with columns of at most `w` points and
no nonempty weight divisible by `3^r` has at most `w·(3^r - 1)` points. -/
theorem colCode_card_le_three_pow (T : κ → Finset (Fin N)) (w r : ℕ)
    (hw : ∀ c, (T c).card ≤ w)
    (hcode : ∀ V : Finset (Fin N), V.Nonempty → ¬ 3 ^ r ∣ colWeight T V) :
    N ≤ w * (3 ^ r - 1) := by
  refine card_le_of_hasDeg_delta (HasDeg.sub (HasDeg.const' 1) (hasDeg_FFun T w r hw)) ?_
  intro V
  rw [FFun_eq]
  by_cases hV : V = ∅
  · subst hV
    simp [colWeight_empty]
  · have hne : V.Nonempty := nonempty_iff_ne_empty.mpr hV
    simp [hV, hcode V hne]

/-! ### The `k = 1` cap via a mixed even cube -/

lemma natCast_zmod2_odd (n : ℕ) : (n : ZMod 2) = if Odd n then 1 else 0 := by
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hno : ¬ Odd (m + m) := Nat.not_odd_iff_even.mpr ⟨m, rfl⟩
    rw [if_neg hno, Nat.cast_add, ← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]
  · have ho : Odd (2 * m + 1) := ⟨m, rfl⟩
    rw [if_pos ho, Nat.cast_add, Nat.cast_mul, show ((2 : ℕ) : ZMod 2) = 0 by decide,
      zero_mul, zero_add, Nat.cast_one]

/-- The weight mod `2` is additive over points. -/
lemma colWeight_zmod2 (T : κ → Finset (Fin N)) (V : Finset (Fin N)) :
    (colWeight T V : ZMod 2) = ∑ i ∈ V, (colWeight T {i} : ZMod 2) := by
  have h1 := hasDeg_choose (R := ZMod 2) T 1 1 (fun c => hasDeg_bit_two (T c))
  simp only [Nat.choose_one_right] at h1
  obtain ⟨p, hp⟩ := h1.toPoly (by rw [colWeight_empty, Nat.cast_zero])
  have hlin : IsLinear p := by
    intro s hs
    rcases Nat.lt_or_gt_of_ne hs with h | h
    · exact p.coeff_eq_zero s (Or.inl (by omega))
    · exact p.coeff_eq_zero s (Or.inr (by simpa using h))
  rw [← hp V, eval_linear hlin V]
  apply sum_congr rfl
  intro i _
  rw [← hp {i}, eval_linear hlin {i}, sum_singleton]

/-- **Mixed even-cube lemma.** Free points `A` and paired points `B`
(disjoint). If `c` has degree `≤ D` and represents the indicator of `∅` on
every `V ⊆ A ∪ B` meeting `B` in an even number of points, then
`|A| + ⌊|B| / 2⌋ ≤ D`. -/
lemma card_add_half_le_of_mixed_indicator {ι : Type} [DecidableEq ι] :
    ∀ (n : ℕ) (A B : Finset ι) (D : ℕ) (c : Finset ι → ZMod 3),
      B.card = n → Disjoint A B → (∀ s : Finset ι, D < s.card → c s = 0) →
      (∀ V : Finset ι, V ⊆ A ∪ B → Even (V ∩ B).card →
        (∑ s ∈ V.powerset, c s) = if V = ∅ then 1 else 0) →
      A.card + B.card / 2 ≤ D := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
      intro A B D c hcard hdisj hcdeg hceval
      by_cases hsmall : B.card ≤ 1
      · have hA := card_le_of_indicator A.card A D c rfl hcdeg (by
          intro V hVA
          apply hceval V (Finset.Subset.trans hVA Finset.subset_union_left)
          have hVB : V ∩ B = ∅ := by
            apply Finset.eq_empty_of_forall_notMem
            intro x hx
            rw [Finset.mem_inter] at hx
            exact Finset.disjoint_left.mp hdisj (hVA hx.1) hx.2
          rw [hVB]
          simp)
        have : B.card / 2 = 0 := by omega
        omega
      · push_neg at hsmall
        obtain ⟨i, hiB, j, hjB, hij⟩ := Finset.one_lt_card.mp hsmall
        have hiA : i ∉ A := fun h => Finset.disjoint_left.mp hdisj h hiB
        have hjA : j ∉ A := fun h => Finset.disjoint_left.mp hdisj h hjB
        set B' := (B.erase i).erase j with hB'
        have hcard' : B'.card = B.card - 2 := by
          rw [hB', Finset.card_erase_of_mem (by
                rw [Finset.mem_erase]
                exact ⟨fun h => hij h.symm, hjB⟩),
            Finset.card_erase_of_mem hiB]
          omega
        have hB'B : B' ⊆ B :=
          Finset.Subset.trans (Finset.erase_subset j _) (Finset.erase_subset i B)
        have hdisj' : Disjoint A B' := Finset.disjoint_of_subset_right hB'B hdisj
        set c' : Finset ι → ZMod 3 := fun s =>
          if i ∈ s ∨ j ∈ s then 0
          else -(c (insert i s) + c (insert j s)
            + c (insert i (insert j s))) with hc'
        have hc'deg : ∀ s : Finset ι, D - 1 < s.card → c' s = 0 := by
          intro s hs
          by_cases hmem : i ∈ s ∨ j ∈ s
          · simp [hc', hmem]
          · have hmem' := hmem
            push_neg at hmem
            obtain ⟨his, hjs⟩ := hmem
            simp only [hc', hmem', if_false]
            have h1 : c (insert i s) = 0 := hcdeg _ (by
              rw [Finset.card_insert_of_notMem his]; omega)
            have h2 : c (insert j s) = 0 := hcdeg _ (by
              rw [Finset.card_insert_of_notMem hjs]; omega)
            have h3 : c (insert i (insert j s)) = 0 := hcdeg _ (by
              rw [Finset.card_insert_of_notMem (by
                    simp only [Finset.mem_insert, not_or]
                    exact ⟨hij, his⟩),
                Finset.card_insert_of_notMem hjs]
              omega)
            rw [h1, h2, h3]
            simp
        have hc'eval : ∀ V : Finset ι, V ⊆ A ∪ B' → Even (V ∩ B').card →
            (∑ s ∈ V.powerset, c' s) = if V = ∅ then 1 else 0 := by
          intro V hVAB' hEven
          have hiV : i ∉ V := fun h => by
            rcases Finset.mem_union.mp (hVAB' h) with h' | h'
            · exact hiA h'
            · rw [hB', Finset.mem_erase, Finset.mem_erase] at h'
              exact h'.2.1 rfl
          have hjV : j ∉ V := fun h => by
            rcases Finset.mem_union.mp (hVAB' h) with h' | h'
            · exact hjA h'
            · rw [hB', Finset.mem_erase] at h'
              exact h'.1 rfl
          have hVAB : V ⊆ A ∪ B :=
            Finset.Subset.trans hVAB' (Finset.union_subset_union (le_refl A) hB'B)
          have hVB : V ∩ B = V ∩ B' := by
            ext x
            simp only [Finset.mem_inter, hB', Finset.mem_erase]
            constructor
            · rintro ⟨hxV, hxB⟩
              exact ⟨hxV, fun h => hjV (h ▸ hxV), fun h => hiV (h ▸ hxV), hxB⟩
            · rintro ⟨hxV, _, _, hxB⟩
              exact ⟨hxV, hxB⟩
          have hEvenB : Even (V ∩ B).card := by rw [hVB]; exact hEven
          have hsum : ∑ s ∈ V.powerset, c' s
              = -(∑ s ∈ V.powerset, c (insert i s)
                  + ∑ s ∈ V.powerset, c (insert j s)
                  + ∑ s ∈ V.powerset, c (insert i (insert j s))) := by
            rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
              ← Finset.sum_neg_distrib]
            apply Finset.sum_congr rfl
            intro s hs
            rw [Finset.mem_powerset] at hs
            have his : i ∉ s := fun h => hiV (hs h)
            have hjs : j ∉ s := fun h => hjV (hs h)
            simp [hc', his, hjs]
          have hiins : i ∉ insert j V := by
            simp only [Finset.mem_insert, not_or]
            exact ⟨hij, hiV⟩
          have hsplit := sum_powerset_insert c hiins
          have hsplitj := sum_powerset_insert c hjV
          have hspliti := sum_powerset_insert (fun s => c (insert i s)) hjV
          have hinsAB : insert i (insert j V) ⊆ A ∪ B :=
            Finset.insert_subset (Finset.mem_union_right A hiB)
              (Finset.insert_subset (Finset.mem_union_right A hjB) hVAB)
          have hinsEven : Even (insert i (insert j V) ∩ B).card := by
            rw [Finset.insert_inter_of_mem hiB, Finset.insert_inter_of_mem hjB,
              Finset.card_insert_of_notMem (by
                simp only [Finset.mem_insert, Finset.mem_inter, not_or]
                exact ⟨hij, fun h => hiV h.1⟩),
              Finset.card_insert_of_notMem (by
                simp only [Finset.mem_inter, not_and]
                exact fun h => absurd h hjV)]
            obtain ⟨k, hk⟩ := hEvenB
            exact ⟨k + 1, by omega⟩
          have hne : insert i (insert j V) ≠ ∅ :=
            Finset.nonempty_iff_ne_empty.mp
              ⟨i, Finset.mem_insert_self i _⟩
          rw [hceval (insert i (insert j V)) hinsAB hinsEven, if_neg hne]
            at hsplit
          rw [hceval V hVAB hEvenB] at hsplitj
          rw [hsum]
          have htot : (if V = ∅ then (1 : ZMod 3) else 0)
              + (∑ s ∈ V.powerset, c (insert i s)
                + ∑ s ∈ V.powerset, c (insert j s)
                + ∑ s ∈ V.powerset, c (insert i (insert j s))) = 0 := by
            calc (if V = ∅ then (1 : ZMod 3) else 0)
                  + (∑ s ∈ V.powerset, c (insert i s)
                    + ∑ s ∈ V.powerset, c (insert j s)
                    + ∑ s ∈ V.powerset, c (insert i (insert j s)))
                = ∑ s ∈ (insert j V).powerset, c s
                  + ∑ s ∈ (insert j V).powerset, c (insert i s) := by
                  rw [hsplitj]
                  rw [hspliti]
                  abel
              _ = 0 := hsplit.symm
          exact neg_eq_of_add_eq_zero_left htot
        have hD : 1 ≤ D := by
          by_contra hD
          push_neg at hD
          interval_cases D
          have h0 := hc'eval ∅ (Finset.empty_subset _) (by simp)
          simp only [Finset.powerset_empty, Finset.sum_singleton, if_true]
            at h0
          have h1 : c {i} = 0 := hcdeg {i} (by simp)
          have h2 : c {j} = 0 := hcdeg {j} (by simp)
          have h3 : c (insert i {j}) = 0 := hcdeg _ (by
            rw [Finset.card_insert_of_notMem (by
              simp only [Finset.mem_singleton]
              exact hij)]
            simp)
          simp [hc', h1, h2, h3] at h0
        have ih' := ih (B.card - 2) (by omega) A B' (D - 1) c'
          hcard' hdisj' hc'deg hc'eval
        omega

/-- **`k = 1` cap.** A column code with columns of at most `w` points and no
nonempty weight divisible by `2·3^r` has at most `2w·(3^r - 1) + 1` points. -/
theorem colCode_card_le_k_one (T : κ → Finset (Fin N)) (w r : ℕ)
    (hw : ∀ c, (T c).card ≤ w)
    (hcode : ∀ V : Finset (Fin N), V.Nonempty → ¬ (2 * 3 ^ r) ∣ colWeight T V) :
    N ≤ 2 * (w * (3 ^ r - 1)) + 1 := by
  set A := univ.filter (fun i : Fin N => ¬ Odd (colWeight T {i})) with hA
  set B := univ.filter (fun i : Fin N => Odd (colWeight T {i})) with hB
  have hdisj : Disjoint A B := by
    rw [hA, hB]
    exact Finset.disjoint_filter.mpr (fun _ _ h h' => h h')
  have hAB : A.card + B.card = N := by
    have h := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin N)))
      (fun i => Odd (colWeight T {i}))
    rw [card_univ, Fintype.card_fin] at h
    rw [hA, hB]
    omega
  obtain ⟨P, hP⟩ := hasDeg_FFun T w r hw
  have hmix := card_add_half_le_of_mixed_indicator B.card A B (w * (3 ^ r - 1))
    (CPoly.oneMinus P).coeff rfl hdisj (CPoly.oneMinus P).deg_le (by
      intro V _ hEven
      show (CPoly.oneMinus P).eval V = _
      rw [CPoly.eval_oneMinus, hP V, FFun_eq]
      by_cases hV : V = ∅
      · subst hV
        simp [colWeight_empty]
      · have hne : V.Nonempty := nonempty_iff_ne_empty.mpr hV
        have h2 : 2 ∣ colWeight T V := by
          rw [← ZMod.natCast_eq_zero_iff, colWeight_zmod2]
          have hpt : ∀ i ∈ V, (colWeight T {i} : ZMod 2) = if i ∈ B then 1 else 0 := by
            intro i _
            rw [natCast_zmod2_odd]
            by_cases hi : Odd (colWeight T {i}) <;> simp [hB, hi]
          rw [sum_congr rfl hpt, Finset.sum_boole, Finset.filter_mem_eq_inter,
            ZMod.natCast_eq_zero_iff]
          exact even_iff_two_dvd.mp hEven
        have h3 : ¬ 3 ^ r ∣ colWeight T V := fun h3 => hcode V hne
          (Nat.Coprime.mul_dvd_of_dvd_of_dvd (Nat.Coprime.pow_right r (by norm_num)) h2 h3)
        simp [hV, h3])
  omega

/-! ### The column-code theorem -/

/-- **Column-code degree theorem.** For a column code with columns of at most
`w` points there are `q` over `ZMod 2` of degree `≤ 2^k - 1` and `F` over
`ZMod 3` of degree `≤ w·(3^r - 1)`, both with zero constant term, whose zero
sets are exactly `2^k ∣ weight` and `3^r ∣ weight`. -/
theorem colCode_polys (T : κ → Finset (Fin N)) (w k r : ℕ)
    (hw : ∀ c, (T c).card ≤ w) :
    ∃ q : Poly (ZMod 2) (Fin N) (2 ^ k - 1),
    ∃ F : Poly (ZMod 3) (Fin N) (w * (3 ^ r - 1)),
      (∀ V, eval q V = 0 ↔ 2 ^ k ∣ colWeight T V) ∧
      (∀ V, eval F V = 0 ↔ 3 ^ r ∣ colWeight T V) := by
  obtain ⟨q, hq⟩ := (hasDeg_qFun T k).toPoly
    ((qFun_eq_zero_iff T k ∅).mpr (by rw [colWeight_empty]; exact dvd_zero _))
  obtain ⟨F, hF⟩ := (hasDeg_FFun T w r hw).toPoly
    ((FFun_eq_zero_iff T r ∅).mpr (by rw [colWeight_empty]; exact dvd_zero _))
  refine ⟨q, F, fun V => ?_, fun V => ?_⟩
  · rw [hq V, qFun_eq_zero_iff]
  · rw [hF V, FFun_eq_zero_iff]

/-- **Column-code weak-OR theorem.** If no nonempty set has weight divisible
by `2^k·3^r`, then the pair of `colCode_polys` is a weak-OR pair. -/
theorem colCode_weakORPair (T : κ → Finset (Fin N)) (w k r : ℕ)
    (hw : ∀ c, (T c).card ≤ w)
    (hcode : ∀ V : Finset (Fin N), V.Nonempty → ¬ (2 ^ k * 3 ^ r) ∣ colWeight T V) :
    ∃ q : Poly (ZMod 2) (Fin N) (2 ^ k - 1),
    ∃ F : Poly (ZMod 3) (Fin N) (w * (3 ^ r - 1)),
      (∀ V, eval q V = 0 ↔ 2 ^ k ∣ colWeight T V) ∧
      (∀ V, eval F V = 0 ↔ 3 ^ r ∣ colWeight T V) ∧ WeakORPair q F := by
  obtain ⟨q, F, hq, hF⟩ := colCode_polys T w k r hw
  refine ⟨q, F, hq, hF, fun V hV h => hcode V hV ?_⟩
  exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (Nat.Coprime.pow k r (by norm_num))
    ((hq V).mp h.1) ((hF V).mp h.2)

end ColCode

/-! ## Weighted graph cuts -/

section Cut

variable {N : ℕ}

/-- The weighted cut `C(S) = ∑_{i ∈ S} a_i + ∑_{i ∈ S} ∑_{j ∉ S} w_{ij}`. -/
def cutVal (a : Fin N → ℕ) (wt : Fin N → Fin N → ℕ) (S : Finset (Fin N)) : ℕ :=
  ∑ i ∈ S, a i + ∑ i ∈ S, ∑ j ∈ Sᶜ, wt i j

/-- Columns of the cut code: `a_i` copies of `{i}` and, for `i < j`,
`w_{ij}` copies of `{i, j}`. -/
abbrev CutCol (a : Fin N → ℕ) (wt : Fin N → Fin N → ℕ) : Type :=
  (Σ i : Fin N, Fin (a i)) ⊕
    (Σ p : Fin N × Fin N, Fin (if p.1 < p.2 then wt p.1 p.2 else 0))

def cutCols (a : Fin N → ℕ) (wt : Fin N → Fin N → ℕ) :
    CutCol a wt → Finset (Fin N)
  | Sum.inl x => {x.1}
  | Sum.inr x => {x.1.1, x.1.2}

lemma cutCols_card_le (a : Fin N → ℕ) (wt : Fin N → Fin N → ℕ) (c : CutCol a wt) :
    (cutCols a wt c).card ≤ 2 := by
  rcases c with x | x
  · simp [cutCols]
  · exact le_trans (card_insert_le _ _) (by simp)

lemma odd_singleton_inter (i : Fin N) (S : Finset (Fin N)) :
    Odd ({i} ∩ S).card ↔ i ∈ S := by
  by_cases h : i ∈ S
  · simp [h]
  · simp [singleton_inter_of_notMem h, h]

lemma pair_inter_card {i j : Fin N} (hij : i ≠ j) (S : Finset (Fin N)) :
    ({i, j} ∩ S).card = (if i ∈ S then 1 else 0) + (if j ∈ S then 1 else 0) := by
  rw [← Finset.filter_mem_eq_inter, Finset.card_filter, Finset.sum_pair hij]

lemma pair_bit {i j : Fin N} (hij : i ≠ j) (S : Finset (Fin N)) :
    (if Odd ({i, j} ∩ S).card then 1 else 0)
      = (if i ∈ S ∧ j ∉ S then 1 else 0) + (if j ∈ S ∧ i ∉ S then 1 else 0) := by
  rw [pair_inter_card hij]
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [hi, hj]

/-- Reindexing: summing each crossing edge once over `i < j` gives the cut. -/
lemma cut_reindex (wt : Fin N → Fin N → ℕ) (hsym : ∀ i j, wt i j = wt j i)
    (S : Finset (Fin N)) :
    ∑ i, ∑ j, (if i < j then wt i j else 0) * (if Odd ({i, j} ∩ S).card then 1 else 0)
      = ∑ i ∈ S, ∑ j ∈ Sᶜ, wt i j := by
  set g : Fin N → Fin N → ℕ := fun i j => if i ∈ S ∧ j ∉ S then wt i j else 0 with hg
  have hpt : ∀ i j, (if i < j then wt i j else 0) * (if Odd ({i, j} ∩ S).card then 1 else 0)
      = (if i < j then g i j else 0) + (if i < j then g j i else 0) := by
    intro i j
    by_cases hlt : i < j
    · have hne : i ≠ j := ne_of_lt hlt
      rw [pair_bit hne, if_pos hlt, if_pos hlt, if_pos hlt]
      simp only [hg]
      rw [hsym j i]
      by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [hi, hj]
    · simp [hlt]
  have hdiag : ∀ i j, (if i < j then g i j else 0) + (if j < i then g i j else 0) = g i j := by
    intro i j
    rcases lt_trichotomy i j with h | h | h
    · simp [h, not_lt.mpr (le_of_lt h)]
    · subst h
      simp [hg]
    · simp [h, not_lt.mpr (le_of_lt h)]
  have hrow : ∀ i, ∑ j, g i j = if i ∈ S then ∑ j ∈ Sᶜ, wt i j else 0 := by
    intro i
    by_cases hi : i ∈ S
    · rw [if_pos hi, ← univ_inter Sᶜ, ← Finset.sum_ite_mem]
      apply sum_congr rfl
      intro j _
      simp [hg, hi]
    · rw [if_neg hi]
      apply sum_eq_zero
      intro j _
      simp [hg, hi]
  calc ∑ i, ∑ j, (if i < j then wt i j else 0) * (if Odd ({i, j} ∩ S).card then 1 else 0)
      = ∑ i, ∑ j, (if i < j then g i j else 0) + ∑ i, ∑ j, (if i < j then g j i else 0) := by
        simp only [hpt, Finset.sum_add_distrib]
    _ = ∑ i, ∑ j, (if i < j then g i j else 0) + ∑ i, ∑ j, (if j < i then g i j else 0) := by
        rw [Finset.sum_comm (f := fun i j => if i < j then g j i else 0)]
    _ = ∑ i, ∑ j, g i j := by
        rw [← Finset.sum_add_distrib]
        apply sum_congr rfl
        intro i _
        rw [← Finset.sum_add_distrib]
        apply sum_congr rfl
        intro j _
        exact hdiag i j
    _ = ∑ i ∈ S, ∑ j ∈ Sᶜ, wt i j := by
        simp only [hrow]
        rw [Finset.sum_ite_mem, univ_inter]

/-- The cut is the weight of the cut code (for symmetric `w`). -/
lemma colWeight_cutCols (a : Fin N → ℕ) (wt : Fin N → Fin N → ℕ)
    (hsym : ∀ i j, wt i j = wt j i) (S : Finset (Fin N)) :
    colWeight (cutCols a wt) S = cutVal a wt S := by
  unfold colWeight cutVal
  rw [Finset.card_filter, Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_sigma]
  congr 1
  · simp only [cutCols, odd_singleton_inter, sum_const, card_univ, Fintype.card_fin,
      smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_mem, univ_inter]
  · rw [← cut_reindex wt hsym S, Fintype.sum_prod_type]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    have hc : ∀ y : Fin (if (i, j).1 < (i, j).2 then wt (i, j).1 (i, j).2 else 0),
        (if Odd (cutCols a wt (Sum.inr ⟨(i, j), y⟩) ∩ S).card then 1 else 0)
          = (if Odd ({i, j} ∩ S).card then 1 else 0) := fun y => rfl
    rw [sum_congr rfl (fun y _ => hc y), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]

/-- **Graph-cut weak-OR theorem (`w = 2`).** If the weighted cut
`C(S) = ∑_{i ∈ S} a_i + ∑_{i ∈ S, j ∉ S} w_{ij}` (with `w` symmetric) is never
`≡ 0 (mod 2^k·3^r)` on a nonempty `S`, then there is a weak-OR pair with
`deg_{F_2} q ≤ 2^k - 1` and `deg_{F_3} F ≤ 2·(3^r - 1)`, where `q` vanishes
exactly when `2^k ∣ C(S)` and `F` exactly when `3^r ∣ C(S)`. -/
theorem cut_weakORPair (a : Fin N → ℕ) (wt : Fin N → Fin N → ℕ)
    (hsym : ∀ i j, wt i j = wt j i) (k r : ℕ)
    (hcut : ∀ S : Finset (Fin N), S.Nonempty → ¬ (2 ^ k * 3 ^ r) ∣ cutVal a wt S) :
    ∃ q : Poly (ZMod 2) (Fin N) (2 ^ k - 1),
    ∃ F : Poly (ZMod 3) (Fin N) (2 * (3 ^ r - 1)),
      (∀ S, eval q S = 0 ↔ 2 ^ k ∣ cutVal a wt S) ∧
      (∀ S, eval F S = 0 ↔ 3 ^ r ∣ cutVal a wt S) ∧ WeakORPair q F := by
  have hcw := colWeight_cutCols a wt hsym
  obtain ⟨q, F, hq, hF, hpair⟩ := colCode_weakORPair (cutCols a wt) 2 k r
    (cutCols_card_le a wt) (fun S hS => by rw [hcw]; exact hcut S hS)
  exact ⟨q, F, fun S => by rw [hq S, hcw], fun S => by rw [hF S, hcw], hpair⟩

/-- Cut cap for `M = 2^k`: `N ≤ 2^k - 1`. -/
theorem cut_card_le_of_r_zero (a : Fin N → ℕ) (wt : Fin N → Fin N → ℕ)
    (hsym : ∀ i j, wt i j = wt j i) (k : ℕ)
    (hcut : ∀ S : Finset (Fin N), S.Nonempty → ¬ 2 ^ k ∣ cutVal a wt S) :
    N ≤ 2 ^ k - 1 :=
  colCode_card_le_two_pow (cutCols a wt) k
    (fun S hS => by rw [colWeight_cutCols a wt hsym]; exact hcut S hS)

/-- Cut cap for `M = 3^r`: `N ≤ 2·(3^r - 1)`. -/
theorem cut_card_le_of_k_zero (a : Fin N → ℕ) (wt : Fin N → Fin N → ℕ)
    (hsym : ∀ i j, wt i j = wt j i) (r : ℕ)
    (hcut : ∀ S : Finset (Fin N), S.Nonempty → ¬ 3 ^ r ∣ cutVal a wt S) :
    N ≤ 2 * (3 ^ r - 1) :=
  colCode_card_le_three_pow (cutCols a wt) 2 r (cutCols_card_le a wt)
    (fun S hS => by rw [colWeight_cutCols a wt hsym]; exact hcut S hS)

/-- Cut cap for `M = 2·3^r`: `N ≤ 4·(3^r - 1) + 1 = 2M - 3`. For `M = 6`
this is `N ≤ 9`. -/
theorem cut_card_le_k_one (a : Fin N → ℕ) (wt : Fin N → Fin N → ℕ)
    (hsym : ∀ i j, wt i j = wt j i) (r : ℕ)
    (hcut : ∀ S : Finset (Fin N), S.Nonempty → ¬ (2 * 3 ^ r) ∣ cutVal a wt S) :
    N ≤ 4 * (3 ^ r - 1) + 1 := by
  have h := colCode_card_le_k_one (cutCols a wt) 2 r (cutCols_card_le a wt)
    (fun S hS => by rw [colWeight_cutCols a wt hsym]; exact hcut S hS)
  omega

/-! ### An explicit `M = 6`, `N = 7` cut -/

/-- Vertex weights of the 2-block witness: block `{0, 1}` has `a = 0`, block
`{2, …, 6}` has `a = 1`. -/
def witA : Fin 7 → ℕ := fun i => if i.val < 2 then 0 else 1

/-- Edge weights: `1` inside `{0, 1}`, `2` inside `{2, …, 6}`, `2` across. -/
def witW : Fin 7 → Fin 7 → ℕ := fun i j =>
  if i = j then 0 else if i.val < 2 ∧ j.val < 2 then 1 else 2

lemma witW_symm : ∀ i j, witW i j = witW j i := by decide

lemma witness_six : ∀ S : Finset (Fin 7), S.Nonempty →
    ¬ (2 ^ 1 * 3 ^ 1) ∣ cutVal witA witW S := by
  decide +kernel

/-- The `M = 6`, `N = 7` cut gives a weak-OR pair on `7` points with
`deg_{F_2} q ≤ 1` and `deg_{F_3} F ≤ 4`. -/
theorem cut_witness_six :
    ∃ q : Poly (ZMod 2) (Fin 7) 1, ∃ F : Poly (ZMod 3) (Fin 7) 4, WeakORPair q F := by
  obtain ⟨q, F, -, -, hpair⟩ := cut_weakORPair witA witW witW_symm 1 1 witness_six
  exact ⟨q, F, hpair⟩

/-! ### `M = 3`: the cap `N ≤ 4 = M + 1` is attained -/

/-- The `M = 3` witness: `a ≡ 2`, edges `{0,1}` and `{2,3}` of weight `2`. -/
def witA3 : Fin 4 → ℕ := fun _ => 2

def witW3 : Fin 4 → Fin 4 → ℕ := fun i j =>
  if (i.val / 2 = j.val / 2) ∧ i ≠ j then 2 else 0

lemma witW3_symm : ∀ i j, witW3 i j = witW3 j i := by decide

lemma witness_three : ∀ S : Finset (Fin 4), S.Nonempty → ¬ 3 ^ 1 ∣ cutVal witA3 witW3 S := by
  decide +kernel

/-- **Exact value at `M = 3`.** Some cut on `4` points avoids `0 (mod 3)` on
every nonempty set, and no cut on more than `4` points does. -/
theorem cut_exact_three :
    (∀ S : Finset (Fin 4), S.Nonempty → ¬ 3 ∣ cutVal witA3 witW3 S) ∧
    (∀ (N : ℕ) (a : Fin N → ℕ) (wt : Fin N → Fin N → ℕ), (∀ i j, wt i j = wt j i) →
      (∀ S : Finset (Fin N), S.Nonempty → ¬ 3 ∣ cutVal a wt S) → N ≤ 4) := by
  refine ⟨fun S hS => by simpa using witness_three S hS, ?_⟩
  intro N a wt hsym hcut
  have h := cut_card_le_of_k_zero a wt hsym 1 (fun S hS => by simpa using hcut S hS)
  simpa using h

/-! ### Block-structured cuts -/

/-- **Block cap.** If the vertices fall into `ρ` blocks with `a` constant on
each block and `w_{ij}` depending only on the blocks of `i ≠ j`, then a
nonzero cut mod `M` has `N ≤ ρ·(M - 1)`: `M` vertices of one block form a
set whose cut is `≡ 0 (mod M)`. -/
theorem cut_card_le_blocks {ρ M : ℕ} (hM : 0 < M) (τ : Fin N → Fin ρ)
    (α : Fin ρ → ℕ) (β : Fin ρ → Fin ρ → ℕ) (a : Fin N → ℕ)
    (wt : Fin N → Fin N → ℕ) (ha : ∀ i, a i = α (τ i))
    (hw : ∀ i j, i ≠ j → wt i j = β (τ i) (τ j))
    (hcut : ∀ S : Finset (Fin N), S.Nonempty → ¬ M ∣ cutVal a wt S) :
    N ≤ ρ * (M - 1) := by
  by_contra hN
  push_neg at hN
  obtain ⟨c, -, hc⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := (univ : Finset (Fin N))) (t := (univ : Finset (Fin ρ))) (f := τ) (n := M - 1)
    (fun _ _ => mem_univ _) (by simpa using hN)
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq
    (s := univ.filter (fun x => τ x = c)) (n := M) (by omega)
  have hSc : ∀ i ∈ S, τ i = c := fun i hi => (mem_filter.mp (hSsub hi)).2
  have hne : S.Nonempty := by
    rw [← Finset.card_pos, hScard]
    exact hM
  apply hcut S hne
  have h1 : ∑ i ∈ S, a i = M * α c := by
    rw [sum_congr rfl (fun i hi => by rw [ha i, hSc i hi]), sum_const, hScard, smul_eq_mul]
  have h2 : ∑ i ∈ S, ∑ j ∈ Sᶜ, wt i j = M * ∑ j ∈ Sᶜ, β c (τ j) := by
    have hrow : ∀ i ∈ S, ∑ j ∈ Sᶜ, wt i j = ∑ j ∈ Sᶜ, β c (τ j) := by
      intro i hi
      apply sum_congr rfl
      intro j hj
      have hij : i ≠ j := fun h => (mem_compl.mp hj) (h ▸ hi)
      rw [hw i j hij, hSc i hi]
    rw [sum_congr rfl hrow, sum_const, hScard, smul_eq_mul]
  unfold cutVal
  rw [h1, h2, ← mul_add]
  exact Dvd.intro _ rfl

end Cut

end CutWeakOR
end Mod6Statements
