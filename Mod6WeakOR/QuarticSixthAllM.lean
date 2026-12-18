import Mod6WeakOR.QuarticFifth
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Fintype.Pi

open Finset

namespace Mod6Statements

/-! ## `e₁ + e₄` has origin degree at least `⌊M / 5⌋` for every `M`

`QuarticEighth` gives `⌊M / 8⌋` by a product of block characters on disjoint
`8`-bit blocks. `QuarticFifth` improves this to `⌊M / 5⌋` for `M ≤ 609`.
The argument below removes the upper bound on `M`.

`F₉ˣ` has order `8`, so the indicator of the zero weights
`w % 8 ∈ {0, 2, 5, 7}` is an `F₉`-linear combination of characters
`ω^{k w}`. Division by `8` is legal in characteristic `3` because
`8 ≡ 2`. On each block of `5` coordinates the symmetric masses
`1, 1, 0, 0, -1, -1` (by Hamming weight) kill every nontrivial character
that appears in that expansion. A product over `⌊M / 5⌋` blocks therefore
pairs to `1` with any origin separator and to `0` with every polynomial of
degree less than `⌊M / 5⌋`.

The weak-OR consequence `M ≤ 10b + 4` is the one-polynomial form of the
second conjunct of `CoupledEquiv.coupled_equiv_bound`: an origin separator
coming from `1 - F²` has degree at most `2b`.
-/

namespace E14Fifth

instance (n : ℕ) : Decidable (weightOk n) := by
  unfold weightOk
  infer_instance

/-- The field with nine elements, as `F₃[i]` with `i² = -1`. -/
@[ext]
structure F9 where
  re : ZMod 3
  im : ZMod 3
  deriving DecidableEq

namespace F9

def add' (x y : F9) : F9 := ⟨x.re + y.re, x.im + y.im⟩

def neg' (x : F9) : F9 := ⟨-x.re, -x.im⟩

def mul' (x y : F9) : F9 :=
  ⟨x.re * y.re + (2 : ZMod 3) * x.im * y.im, x.re * y.im + x.im * y.re⟩

lemma add_assoc' (x y z : F9) : add' (add' x y) z = add' x (add' y z) := by
  ext <;> simp [add'] <;> ring

lemma zero_add' (x : F9) : add' ⟨0, 0⟩ x = x := by
  ext <;> simp [add']

lemma add_zero' (x : F9) : add' x ⟨0, 0⟩ = x := by
  ext <;> simp [add']

lemma add_comm' (x y : F9) : add' x y = add' y x := by
  ext <;> simp [add'] <;> ring

lemma mul_assoc' (x y z : F9) : mul' (mul' x y) z = mul' x (mul' y z) := by
  ext <;> simp [mul'] <;> ring

lemma one_mul' (x : F9) : mul' ⟨1, 0⟩ x = x := by
  ext <;> simp [mul']

lemma mul_one' (x : F9) : mul' x ⟨1, 0⟩ = x := by
  ext <;> simp [mul']

lemma zero_mul' (x : F9) : mul' ⟨0, 0⟩ x = ⟨0, 0⟩ := by
  ext <;> simp [mul']

lemma mul_zero' (x : F9) : mul' x ⟨0, 0⟩ = ⟨0, 0⟩ := by
  ext <;> simp [mul']

lemma left_distrib' (x y z : F9) : mul' x (add' y z) = add' (mul' x y) (mul' x z) := by
  ext <;> simp [mul', add'] <;> ring

lemma right_distrib' (x y z : F9) : mul' (add' x y) z = add' (mul' x z) (mul' y z) := by
  ext <;> simp [mul', add'] <;> ring

lemma mul_comm' (x y : F9) : mul' x y = mul' y x := by
  ext <;> simp [mul'] <;> ring

lemma neg_add_cancel' (x : F9) : add' (neg' x) x = ⟨0, 0⟩ := by
  ext <;> simp [add', neg']

instance : Zero F9 := ⟨⟨0, 0⟩⟩

instance : One F9 := ⟨⟨1, 0⟩⟩

instance : Add F9 := ⟨add'⟩

instance : Neg F9 := ⟨neg'⟩

instance : Mul F9 := ⟨mul'⟩

instance : CommRing F9 where
  zero := 0
  one := 1
  add := (· + ·)
  neg := Neg.neg
  mul := (· * ·)
  nsmul := nsmulRec
  zsmul := zsmulRec
  nsmul_zero := by intros; rfl
  nsmul_succ := by intros; rfl
  zsmul_zero' := by intros; rfl
  zsmul_succ' := by intros; rfl
  zsmul_neg' := by intros; rfl
  add_assoc := add_assoc'
  zero_add := zero_add'
  add_zero := add_zero'
  add_comm := add_comm'
  mul_assoc := mul_assoc'
  one_mul := one_mul'
  mul_one := mul_one'
  zero_mul := zero_mul'
  mul_zero := mul_zero'
  left_distrib := left_distrib'
  right_distrib := right_distrib'
  mul_comm := mul_comm'
  neg_add_cancel := neg_add_cancel'

@[simp] lemma re_zero : (0 : F9).re = 0 := rfl

@[simp] lemma im_zero : (0 : F9).im = 0 := rfl

@[simp] lemma re_one : (1 : F9).re = 1 := rfl

@[simp] lemma im_one : (1 : F9).im = 0 := rfl

@[simp] lemma re_add (x y : F9) : (x + y).re = x.re + y.re := rfl

@[simp] lemma im_add (x y : F9) : (x + y).im = x.im + y.im := rfl

@[simp] lemma re_neg (x : F9) : (-x).re = -x.re := rfl

@[simp] lemma im_neg (x : F9) : (-x).im = -x.im := rfl

@[simp] lemma re_mul (x y : F9) : (x * y).re = x.re * y.re + 2 * x.im * y.im := rfl

@[simp] lemma im_mul (x y : F9) : (x * y).im = x.re * y.im + x.im * y.re := rfl

/-- Primitive eighth root of unity: `(1 + i)⁴ = -1`. -/
def ω : F9 := ⟨1, 1⟩

lemma omega_pow_two : ω ^ 2 = ⟨0, 2⟩ := by decide

lemma omega_pow_three : ω ^ 3 = ⟨1, 2⟩ := by decide

lemma omega_pow_four : ω ^ 4 = -1 := by decide

lemma omega_pow_five : ω ^ 5 = ⟨2, 2⟩ := by decide

lemma omega_pow_six : ω ^ 6 = ⟨0, 1⟩ := by decide

lemma omega_pow_seven : ω ^ 7 = ⟨2, 1⟩ := by decide

lemma omega_pow_eight : ω ^ 8 = 1 := by decide

lemma omega_pow_mod (n : ℕ) : ω ^ n = ω ^ (n % 8) := by
  conv_lhs => rw [← Nat.div_add_mod n 8]
  rw [pow_add, pow_mul, omega_pow_eight, one_pow, one_mul]

lemma neg_one_eq_two : (-1 : F9) = 2 := by decide

lemma omega_pow_mul_mod (k m : ℕ) : ω ^ (k * m) = (ω ^ (m % 8)) ^ k := by
  have hmod : (k * m) % 8 = ((m % 8) * k) % 8 := by
    calc
      (k * m) % 8 = ((k % 8) * (m % 8)) % 8 := Nat.mul_mod _ _ _
      _ = ((m % 8) * (k % 8)) % 8 := by rw [Nat.mul_comm]
      _ = (((m % 8) % 8) * (k % 8)) % 8 := by rw [Nat.mod_mod]
      _ = ((m % 8) * k) % 8 := by rw [← Nat.mul_mod]
  calc
    ω ^ (k * m) = ω ^ ((k * m) % 8) := omega_pow_mod _
    _ = ω ^ (((m % 8) * k) % 8) := by rw [hmod]
    _ = ω ^ ((m % 8) * k) := (omega_pow_mod _).symm
    _ = (ω ^ (m % 8)) ^ k := by rw [pow_mul]

/-- `2 ∑_{s ∈ S} ω^{-k s}`, with `S = {0, 2, 5, 7}` written through `ω⁸ = 1`. -/
def fourierCoeff (k : ℕ) : F9 :=
  (2 : F9) * (1 + ω ^ (6 * k) + ω ^ (3 * k) + ω ^ k)

lemma fourierCoeff_zero : fourierCoeff 0 = 2 := by
  unfold fourierCoeff
  simp [pow_zero]
  decide

lemma fourierCoeff_one : fourierCoeff 1 = ⟨0, 2⟩ := by
  unfold fourierCoeff
  rw [omega_pow_six, omega_pow_three]
  decide

lemma fourierCoeff_two : fourierCoeff 2 = 0 := by
  unfold fourierCoeff
  rw [show (6 * 2 : ℕ) = 8 + 4 by decide, pow_add, omega_pow_eight, one_mul, omega_pow_four,
    show (3 * 2 : ℕ) = 4 + 2 by decide, pow_add, omega_pow_four, neg_one_mul]
  decide

lemma fourierCoeff_three : fourierCoeff 3 = ⟨0, 1⟩ := by
  unfold fourierCoeff
  rw [show (6 * 3 : ℕ) = 8 * 2 + 2 by decide, pow_add, pow_mul, omega_pow_eight, one_pow, one_mul,
    show (3 * 3 : ℕ) = 8 + 1 by decide, pow_add, omega_pow_eight, one_mul, omega_pow_three]
  decide

lemma fourierCoeff_four : fourierCoeff 4 = 0 := by
  unfold fourierCoeff
  rw [show (6 * 4 : ℕ) = 8 * 3 by decide, pow_mul, omega_pow_eight, one_pow,
    show (3 * 4 : ℕ) = 8 + 4 by decide, pow_add, omega_pow_eight, one_mul, omega_pow_four]
  decide

lemma fourierCoeff_five : fourierCoeff 5 = ⟨1, 2⟩ := by
  unfold fourierCoeff
  rw [show (6 * 5 : ℕ) = 8 * 3 + 6 by decide, pow_add, pow_mul, omega_pow_eight, one_pow, one_mul,
    omega_pow_six, show (3 * 5 : ℕ) = 8 + 7 by decide, pow_add, omega_pow_eight, one_mul,
    omega_pow_seven, omega_pow_five]
  decide

lemma fourierCoeff_six : fourierCoeff 6 = 0 := by
  unfold fourierCoeff
  rw [show (6 * 6 : ℕ) = 8 * 4 + 4 by decide, pow_add, pow_mul, omega_pow_eight, one_pow, one_mul,
    omega_pow_four, show (3 * 6 : ℕ) = 8 * 2 + 2 by decide, pow_add, pow_mul, omega_pow_eight,
    one_pow, one_mul, show (6 : ℕ) = 4 + 2 by decide, pow_add, omega_pow_four, neg_one_mul]
  decide

lemma fourierCoeff_seven : fourierCoeff 7 = ⟨1, 1⟩ := by
  unfold fourierCoeff
  rw [show (6 * 7 : ℕ) = 8 * 5 + 2 by decide, pow_add, pow_mul, omega_pow_eight, one_pow, one_mul,
    omega_pow_two, show (3 * 7 : ℕ) = 8 * 2 + 5 by decide, pow_add, pow_mul, omega_pow_eight,
    one_pow, one_mul, omega_pow_five, omega_pow_seven]
  decide

lemma sum_range_eight (f : ℕ → F9) :
    ∑ k ∈ range 8, f k = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 := by
  simp [sum_range_succ, add_assoc]

/-- Inclusion of `ZMod 3` as the real subfield. -/
def f9Of : ZMod 3 →+* F9 where
  toFun a := ⟨a, 0⟩
  map_one' := rfl
  map_mul' := by
    intro x y
    ext <;> simp [re_mul, im_mul]
  map_zero' := rfl
  map_add' _ _ := by ext <;> rfl

@[simp] lemma f9Of_zero : f9Of 0 = 0 := rfl

@[simp] lemma f9Of_one : f9Of 1 = 1 := rfl

lemma f9Of_eq_zero {a : ZMod 3} : f9Of a = 0 ↔ a = 0 := by
  constructor
  · intro h
    have := congrArg F9.re h
    simpa [f9Of] using this
  · rintro rfl
    rfl

lemma f9Of_ite {p : Prop} [Decidable p] (a : ZMod 3) :
    f9Of (if p then a else 0) = if p then f9Of a else 0 := by
  by_cases hp : p <;> simp [hp]

lemma fourier_indicator (n : ℕ) :
    (∑ k ∈ range 8, fourierCoeff k * ω ^ (k * n)) =
      f9Of (if weightOk n then (1 : ZMod 3) else 0) := by
  rw [sum_range_eight]
  simp_rw [omega_pow_mul_mod]
  have hr : n % 8 < 8 := Nat.mod_lt _ (by decide)
  interval_cases h : n % 8 <;>
    simp only [h, fourierCoeff_zero, fourierCoeff_one, fourierCoeff_two, fourierCoeff_three,
      fourierCoeff_four, fourierCoeff_five, fourierCoeff_six, fourierCoeff_seven, pow_zero,
      one_pow, omega_pow_two, omega_pow_three, omega_pow_four, omega_pow_five, omega_pow_six,
      omega_pow_seven, weightOk, zero_mul, add_zero, mul_one] <;>
    decide

end F9

open F9

/-- Mass of a set of Hamming weight `w` inside a block of size `5`. -/
def mass5 (w : ℕ) : ZMod 3 :=
  if w = 0 ∨ w = 1 then 1 else if w = 4 ∨ w = 5 then -1 else 0

@[simp] lemma mass5_zero : mass5 0 = 1 := by decide

@[simp] lemma mass5_one : mass5 1 = 1 := by decide

@[simp] lemma mass5_two : mass5 2 = 0 := by decide

@[simp] lemma mass5_three : mass5 3 = 0 := by decide

@[simp] lemma mass5_four : mass5 4 = -1 := by decide

@[simp] lemma mass5_five : mass5 5 = -1 := by decide

def emptyMoment (k : ℕ) : F9 :=
  ∑ A ∈ (univ : Finset (Fin 5)).powerset, f9Of (mass5 A.card) * ω ^ (k * A.card)

lemma pow_sum_nat {ι : Type*} [DecidableEq ι] (a : F9) (s : Finset ι) (f : ι → ℕ) :
    a ^ (∑ i ∈ s, f i) = ∏ i ∈ s, a ^ f i := by
  induction s using Finset.induction with
  | empty => simp
  | @insert x s hx ih =>
    rw [sum_insert hx, prod_insert hx, pow_add, ih]

lemma emptyMoment_choose (k : ℕ) :
    emptyMoment k =
      ∑ w ∈ range 6, (Nat.choose 5 w : F9) * f9Of (mass5 w) * ω ^ (k * w) := by
  unfold emptyMoment
  have hsplit := powerset_card_biUnion (univ : Finset (Fin 5))
  have hc : (univ : Finset (Fin 5)).card + 1 = 6 := by simp
  rw [hsplit]
  have hdisj : Set.PairwiseDisjoint (↑(range ((univ : Finset (Fin 5)).card + 1)))
      (fun i => (univ : Finset (Fin 5)).powersetCard i) := by
    intro a _ b _ hab
    exact disjoint_powersetCard_of_ne hab _ _
  rw [sum_biUnion hdisj, hc]
  refine sum_congr rfl ?_
  intro w _
  have hconst : ∀ A ∈ (univ : Finset (Fin 5)).powersetCard w,
      f9Of (mass5 A.card) * ω ^ (k * A.card) = f9Of (mass5 w) * ω ^ (k * w) := by
    intro A hA
    have hcard := (mem_powersetCard.mp hA).2
    simp [hcard]
  rw [sum_congr rfl hconst, sum_const, card_powersetCard, card_univ, nsmul_eq_mul,
    Fintype.card_fin]
  ac_rfl

lemma sum_range_six (f : ℕ → F9) :
    ∑ w ∈ range 6, f w = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := by
  simp [sum_range_succ, add_assoc]

lemma emptyMoment_closed (k : ℕ) :
    emptyMoment k = (1 + (-1 : F9) ^ k) * (1 + 2 * ω ^ k) := by
  rw [emptyMoment_choose, sum_range_six]
  have hc0 : Nat.choose 5 0 = 1 := by decide
  have hc1 : Nat.choose 5 1 = 5 := by decide
  have hc4 : Nat.choose 5 4 = 5 := by decide
  have hc5 : Nat.choose 5 5 = 1 := by decide
  have hfive : (5 : F9) = 2 := by decide
  rw [hc0, hc1, hc4, hc5, mass5_zero, mass5_one, mass5_two, mass5_three, mass5_four, mass5_five,
    map_neg f9Of, f9Of_one]
  simp only [Nat.cast_one, one_mul, mul_one, mul_zero, zero_mul, add_zero, pow_zero, f9Of_zero]
  have h4 : ω ^ (k * 4) = (-1 : F9) ^ k := by
    rw [Nat.mul_comm, pow_mul, omega_pow_four]
  have h5 : ω ^ (k * 5) = (-1 : F9) ^ k * ω ^ k := by
    have hsum : k * 5 = k * 4 + k := by ring
    rw [hsum, pow_add, h4]
  rw [h4, h5]
  set z : F9 := (-1) ^ k
  have hcast : ((5 : ℕ) : F9) = 2 := hfive
  simp only [hcast, neg_one_eq_two]
  ring_nf
  simp only [show (4 : F9) = 1 by decide, mul_one]

lemma coeff_mul_empty (k : ℕ) (hk : k < 8) : F9.fourierCoeff k * emptyMoment k = 0 := by
  rw [emptyMoment_closed]
  interval_cases k
  · simp [F9.fourierCoeff_zero]
    decide
  · simp [Odd.neg_one_pow (by decide : Odd 1)]
  · simp [F9.fourierCoeff_two]
  · simp [Odd.neg_one_pow (by decide : Odd 3)]
  · simp [F9.fourierCoeff_four]
  · simp [Odd.neg_one_pow (by decide : Odd 5)]
  · simp [F9.fourierCoeff_six]
  · simp [Odd.neg_one_pow (by decide : Odd 7)]

/-! ### Disjoint 5-bit blocks -/

def blockIndex5 {M : ℕ} (j : Fin (M / 5)) (t : Fin 5) : Fin M :=
  ⟨j.val * 5 + t.val, by
    have hj := j.isLt
    have ht := t.isLt
    have hbound : 5 * (M / 5) ≤ M := Nat.mul_div_le M 5
    omega⟩

def blockEmb5 {M : ℕ} (j : Fin (M / 5)) : Fin 5 ↪ Fin M where
  toFun := blockIndex5 j
  inj' := by
    intro a b h
    ext
    have := congrArg Fin.val h
    simp [blockIndex5] at this
    omega

lemma blockEmb5_apply {M : ℕ} (j : Fin (M / 5)) (t : Fin 5) :
    blockEmb5 j t = blockIndex5 j t := rfl

def blockCoords5 {M : ℕ} (j : Fin (M / 5)) : Finset (Fin M) :=
  Finset.univ.image (blockIndex5 j)

lemma mem_blockCoords5 {M : ℕ} (j : Fin (M / 5)) (i : Fin M) :
    i ∈ blockCoords5 j ↔ j.val * 5 ≤ i.val ∧ i.val < j.val * 5 + 5 := by
  constructor
  · intro hi
    obtain ⟨t, _, rfl⟩ := mem_image.mp hi
    simp only [blockIndex5]
    omega
  · intro ⟨hlo, hhi⟩
    refine mem_image.mpr ⟨⟨i.val - j.val * 5, by omega⟩, mem_univ _, ?_⟩
    apply Fin.ext
    simp [blockIndex5]
    omega

lemma blockCoords5_disjoint {M : ℕ} {j j' : Fin (M / 5)} (h : j ≠ j') :
    Disjoint (blockCoords5 j) (blockCoords5 j') := by
  rw [Finset.disjoint_left]
  intro i hi hi'
  have hij := (mem_blockCoords5 j i).mp hi
  have hij' := (mem_blockCoords5 j' i).mp hi'
  have h5 : 0 < 5 := by decide
  have hdiv : i.val / 5 = j.val := by
    have hle : j.val ≤ i.val / 5 := (Nat.le_div_iff_mul_le h5).mpr hij.1
    have hlt : i.val / 5 < j.val + 1 := by
      rw [Nat.div_lt_iff_lt_mul h5]
      have : j.val * 5 + 5 = (j.val + 1) * 5 := by ring
      omega
    omega
  have hdiv' : i.val / 5 = j'.val := by
    have hle : j'.val ≤ i.val / 5 := (Nat.le_div_iff_mul_le h5).mpr hij'.1
    have hlt : i.val / 5 < j'.val + 1 := by
      rw [Nat.div_lt_iff_lt_mul h5]
      omega
    omega
  exact h (Fin.ext (hdiv.symm.trans hdiv'))

def active5 {M : ℕ} : Finset (Fin M) :=
  Finset.univ.biUnion (blockCoords5 (M := M))

lemma map_subset_coords {M : ℕ} (j : Fin (M / 5)) (A : Finset (Fin 5)) :
    A.map (blockEmb5 j) ⊆ blockCoords5 j := by
  intro i hi
  obtain ⟨t, _, rfl⟩ := mem_map.mp hi
  exact mem_image.mpr ⟨t, mem_univ _, rfl⟩

lemma configImage_subset_active {M : ℕ} (j : Fin (M / 5)) (A : Finset (Fin 5)) :
    A.map (blockEmb5 j) ⊆ active5 := by
  intro i hi
  exact mem_biUnion.mpr ⟨j, mem_univ _, map_subset_coords j A hi⟩

def configSet5 {M : ℕ} (C : Fin (M / 5) → Finset (Fin 5)) : Finset (Fin M) :=
  Finset.univ.biUnion (fun j => (C j).map (blockEmb5 j))

lemma configSet5_subset_active {M : ℕ} (C : Fin (M / 5) → Finset (Fin 5)) :
    configSet5 C ⊆ active5 := by
  intro i hi
  obtain ⟨j, _, hi⟩ := mem_biUnion.mp hi
  exact configImage_subset_active j (C j) hi

lemma configSet5_card {M : ℕ} (C : Fin (M / 5) → Finset (Fin 5)) :
    (configSet5 C).card = ∑ j, (C j).card := by
  have hpw : Set.PairwiseDisjoint (↑(univ : Finset (Fin (M / 5))))
      (fun j => (C j).map (blockEmb5 j)) := by
    intro a _ b _ hab
    change Disjoint ((C a).map (blockEmb5 a)) ((C b).map (blockEmb5 b))
    rw [disjoint_left]
    intro i hi hi'
    exact disjoint_left.mp (blockCoords5_disjoint hab)
      (map_subset_coords a (C a) hi) (map_subset_coords b (C b) hi')
  rw [configSet5, card_biUnion hpw]
  simp [card_map]

def pull5 {M : ℕ} (j : Fin (M / 5)) (T : Finset (Fin M)) : Finset (Fin 5) :=
  Finset.univ.filter (fun t => blockIndex5 j t ∈ T)

@[simp] lemma mem_pull5 {M : ℕ} {j : Fin (M / 5)} {T : Finset (Fin M)} {t : Fin 5} :
    t ∈ pull5 j T ↔ blockIndex5 j t ∈ T := by
  simp [pull5]

lemma blockIndex_injective {M : ℕ} {j j' : Fin (M / 5)} {t t' : Fin 5}
    (h : blockIndex5 j t = blockIndex5 j' t') : j = j' ∧ t = t' := by
  have hv : j.val * 5 + t.val = j'.val * 5 + t'.val := by
    simpa [blockIndex5] using congrArg Fin.val h
  have ht := t.isLt
  have ht' := t'.isLt
  have hj : j.val = j'.val := by omega
  have htEq : t.val = t'.val := by omega
  exact ⟨Fin.ext hj, Fin.ext htEq⟩

lemma mem_active5_iff {M : ℕ} {i : Fin M} :
    i ∈ active5 (M := M) ↔ ∃ j : Fin (M / 5), ∃ t : Fin 5, i = blockIndex5 j t := by
    simp [active5, blockCoords5, mem_biUnion, mem_image, eq_comm]

lemma subset_configSet5_iff {M : ℕ} (T : Finset (Fin M))
    (C : Fin (M / 5) → Finset (Fin 5)) :
    T ⊆ configSet5 C ↔ T ⊆ active5 ∧ ∀ j, pull5 j T ⊆ C j := by
  constructor
  · intro hT
    refine ⟨hT.trans (configSet5_subset_active C), ?_⟩
    intro j t ht
    have hi : blockIndex5 j t ∈ configSet5 C := hT (mem_pull5.mp ht)
    obtain ⟨j', _, hi'⟩ := mem_biUnion.mp hi
    obtain ⟨t', ht', htEq⟩ := mem_map.mp hi'
    rw [blockEmb5_apply] at htEq
    obtain ⟨rfl, rfl⟩ := blockIndex_injective htEq
    exact ht'
  · intro ⟨hact, hpull⟩ i hi
    obtain ⟨j, t, rfl⟩ := mem_active5_iff.mp (hact hi)
    have ht : t ∈ pull5 j T := mem_pull5.mpr hi
    exact mem_biUnion.mpr ⟨j, mem_univ _, mem_map.mpr ⟨t, hpull j ht, rfl⟩⟩

def totalCard5 {M : ℕ} (C : Fin (M / 5) → Finset (Fin 5)) : ℕ :=
  ∑ j, (C j).card

lemma eq_empty_of_totalCard_zero {M : ℕ} {C : Fin (M / 5) → Finset (Fin 5)}
    (h : totalCard5 C = 0) : C = fun _ => ∅ := by
  funext j
  have hle : (C j).card ≤ totalCard5 C := by
    simpa [totalCard5] using
      Finset.single_le_sum (f := fun i => (C i).card) (fun _ _ => Nat.zero_le _) (mem_univ j)
  have h0 : (C j).card = 0 := by omega
  exact card_eq_zero.mp h0

lemma card_eq_sum_pull {M : ℕ} {T : Finset (Fin M)} (hT : T ⊆ active5) :
    T.card = ∑ j, (pull5 j T).card := by
  have hEq : configSet5 (fun j => pull5 j T) = T := by
    ext i
    constructor
    · intro hi
      obtain ⟨j, _, hi⟩ := mem_biUnion.mp hi
      obtain ⟨t, ht, rfl⟩ := mem_map.mp hi
      exact mem_pull5.mp ht
    · intro hi
      obtain ⟨j, t, rfl⟩ := mem_active5_iff.mp (hT hi)
      exact mem_biUnion.mpr ⟨j, mem_univ _, mem_map.mpr ⟨t, mem_pull5.mpr hi, rfl⟩⟩
  have hcard := configSet5_card (fun j => pull5 j T)
  rwa [hEq] at hcard

lemma exists_empty_pull {M : ℕ} {T : Finset (Fin M)}
    (hT : T ⊆ active5) (hcard : T.card < M / 5) : ∃ j, pull5 j T = ∅ := by
  by_contra h
  push Not at h
  have hpos : ∀ j, 1 ≤ (pull5 j T).card := by
    intro j
    exact Nat.succ_le_of_lt (card_pos.mpr (h j))
  have hsum : ∑ j, (1 : ℕ) ≤ ∑ j, (pull5 j T).card :=
    sum_le_sum fun j _ => hpos j
  have hleft : ∑ j : Fin (M / 5), (1 : ℕ) = M / 5 := by
    simp [sum_const, card_univ]
  rw [hleft] at hsum
  rw [card_eq_sum_pull hT] at hcard
  omega

def configMass5 {M : ℕ} (C : Fin (M / 5) → Finset (Fin 5)) : ZMod 3 :=
  (if weightOk (totalCard5 C) then 1 else 0) * ∏ j, mass5 (C j).card

lemma configMass5_empty {M : ℕ} :
    configMass5 (fun _ : Fin (M / 5) => (∅ : Finset (Fin 5))) = 1 := by
  simp [configMass5, totalCard5, weightOk, mass5_zero]

lemma configSet5_empty {M : ℕ} :
    configSet5 (fun _ : Fin (M / 5) => (∅ : Finset (Fin 5))) = ∅ := by
    ext i
    simp [configSet5]

def blockFactor (k : ℕ) (U : Finset (Fin 5)) : F9 :=
  ∑ A ∈ (univ : Finset (Fin 5)).powerset.filter (fun A => U ⊆ A),
    f9Of (mass5 A.card) * ω ^ (k * A.card)

lemma blockFactor_empty (k : ℕ) : blockFactor k ∅ = emptyMoment k := by
  have hfilt :
      ((univ : Finset (Fin 5)).powerset.filter (fun A => (∅ : Finset (Fin 5)) ⊆ A)) =
        (univ : Finset (Fin 5)).powerset := by
    ext A
    simp
  unfold blockFactor emptyMoment
  rw [hfilt]

lemma pow_totalCard {M : ℕ} (k : ℕ) (C : Fin (M / 5) → Finset (Fin 5)) :
    ω ^ (k * totalCard5 C) = ∏ j, ω ^ (k * (C j).card) := by
  have hmul : k * totalCard5 C = ∑ j, k * (C j).card := by
    rw [totalCard5, Finset.mul_sum]
  rw [hmul]
  simpa using pow_sum_nat ω (univ : Finset (Fin (M / 5))) (fun j => k * (C j).card)

lemma prod_mass_pow {M : ℕ} (k : ℕ) (C : Fin (M / 5) → Finset (Fin 5)) :
    ω ^ (k * totalCard5 C) * ∏ j, f9Of (mass5 (C j).card) =
      ∏ j, f9Of (mass5 (C j).card) * ω ^ (k * (C j).card) := by
  rw [pow_totalCard, ← prod_mul_distrib]
  refine prod_congr rfl ?_
  intro j _
  rw [mul_comm]

lemma f9Of_configMass {M : ℕ} (C : Fin (M / 5) → Finset (Fin 5)) :
    f9Of (configMass5 C) =
      ∑ k ∈ range 8, fourierCoeff k *
        ∏ j, f9Of (mass5 (C j).card) * ω ^ (k * (C j).card) := by
  unfold configMass5
  rw [map_mul, map_prod, ← fourier_indicator, sum_mul]
  refine sum_congr rfl ?_
  intro k _
  rw [mul_assoc, prod_mass_pow]

section ClassicalSums

open Classical

lemma sum_prod_restrict {m : ℕ} (U : Fin m → Finset (Fin 5))
    (g : Fin m → Finset (Fin 5) → F9) :
    (∑ C : Fin m → Finset (Fin 5),
        if (∀ j, U j ⊆ C j) then (∏ j, g j (C j)) else 0) =
      ∏ j, ∑ A ∈ (univ : Finset (Fin 5)).powerset.filter (fun A => U j ⊆ A),
        g j A := by
  let t : Fin m → Finset (Finset (Fin 5)) :=
    fun j => (univ : Finset (Fin 5)).powerset.filter (fun A => U j ⊆ A)
  have hfilter :
      (univ : Finset (Fin m → Finset (Fin 5))).filter (fun C => ∀ j, U j ⊆ C j) =
        Fintype.piFinset t := by
    ext C
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, mem_powerset, t]
    constructor
    · intro h j
      exact ⟨subset_univ _, h j⟩
    · intro h j
      exact (h j).2
  rw [← sum_filter, hfilter]
  exact (prod_univ_sum t g).symm

lemma moment_coe {M : ℕ} (T : Finset (Fin M)) (hT : T ⊆ active5) :
    f9Of (∑ C : Fin (M / 5) → Finset (Fin 5),
        if T ⊆ configSet5 C then configMass5 C else 0) =
      ∑ k ∈ range 8, fourierCoeff k *
        ∏ j, blockFactor k (pull5 j T) := by
  have hiff : ∀ C : Fin (M / 5) → Finset (Fin 5),
      T ⊆ configSet5 C ↔ ∀ j, pull5 j T ⊆ C j := by
    intro C
    exact (subset_configSet5_iff T C).trans (and_iff_right hT)
  rw [map_sum]
  simp_rw [f9Of_ite, hiff, f9Of_configMass]
  have hswap : ∀ C : Fin (M / 5) → Finset (Fin 5),
      (if ∀ j, pull5 j T ⊆ C j then
          ∑ k ∈ range 8, fourierCoeff k *
            ∏ j, f9Of (mass5 (C j).card) * ω ^ (k * (C j).card)
        else 0) =
        ∑ k ∈ range 8,
          if ∀ j, pull5 j T ⊆ C j then
            fourierCoeff k * ∏ j, f9Of (mass5 (C j).card) * ω ^ (k * (C j).card)
          else 0 := by
    intro C
    by_cases hp : ∀ j, pull5 j T ⊆ C j <;> simp [hp]
  simp_rw [hswap]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro k _
  have hfactor : ∀ C : Fin (M / 5) → Finset (Fin 5),
      (if ∀ j, pull5 j T ⊆ C j then
          fourierCoeff k * ∏ j, f9Of (mass5 (C j).card) * ω ^ (k * (C j).card)
        else 0) =
        fourierCoeff k * if ∀ j, pull5 j T ⊆ C j then
          ∏ j, f9Of (mass5 (C j).card) * ω ^ (k * (C j).card) else 0 := by
    intro C
    by_cases hp : ∀ j, pull5 j T ⊆ C j <;> simp [hp]
  simp_rw [hfactor, ← mul_sum]
  congr 1
  simpa [blockFactor] using
    sum_prod_restrict (fun j => pull5 j T)
      (fun j A => f9Of (mass5 A.card) * ω ^ (k * A.card))

lemma moment_zero_of_miss {M : ℕ} (T : Finset (Fin M))
    (hT : T ⊆ active5) (j0 : Fin (M / 5)) (hmiss : pull5 j0 T = ∅) :
    (∑ C : Fin (M / 5) → Finset (Fin 5),
      if T ⊆ configSet5 C then configMass5 C else 0) = 0 := by
  apply f9Of_eq_zero.mp
  rw [moment_coe T hT]
  apply sum_eq_zero
  intro k hk
  have hk8 : k < 8 := mem_range.mp hk
  rw [← mul_prod_erase univ (fun j => blockFactor k (pull5 j T)) (mem_univ j0), ← mul_assoc,
    hmiss, blockFactor_empty, coeff_mul_empty k hk8, zero_mul]

lemma moment_eq_zero {M : ℕ} (T : Finset (Fin M)) (hcard : T.card < M / 5) :
    (∑ C : Fin (M / 5) → Finset (Fin 5),
      if T ⊆ configSet5 C then configMass5 C else 0) = 0 := by
  by_cases hT : T ⊆ active5
  · obtain ⟨j0, hmiss⟩ := exists_empty_pull hT hcard
    exact moment_zero_of_miss T hT j0 hmiss
  · apply sum_eq_zero
    intro C _
    have hnot : ¬ T ⊆ configSet5 C := fun hsub => hT (hsub.trans (configSet5_subset_active C))
    simp [hnot]

lemma separator_pairing {M k : ℕ} (P : BoolPoly M k) (hsep : OriginSep P (symE14 M)) :
    ∑ C : Fin (M / 5) → Finset (Fin 5),
      configMass5 C * bpEval P (indicator (configSet5 C)) = 1 := by
  let C0 : Fin (M / 5) → Finset (Fin 5) := fun _ => ∅
  have hempty : C0 ∈ (univ : Finset (Fin (M / 5) → Finset (Fin 5))) := mem_univ _
  refine Eq.trans (sum_eq_single C0 ?_ ?_) ?_
  · intro C _ hC
    by_cases hzero : totalCard5 C = 0
    · exact (hC (eq_empty_of_totalCard_zero hzero)).elim
    · by_cases hok : weightOk (totalCard5 C)
      · have hne : (configSet5 C).Nonempty := by
          rw [← card_pos, configSet5_card]
          exact Nat.pos_of_ne_zero hzero
        have hx := indicator_ne_zero_of_nonempty hne
        have hq : eval (symE14 M) (bSupp (indicator (configSet5 C))) = 0 := by
          rw [bSupp_indicator]
          apply symE14_eval_zero_of_weightOk
          rw [configSet5_card]
          exact hok
        simp [hsep.2 _ hx hq]
      · simp [configMass5, hok]
  · intro hnot
    exact (hnot hempty).elim
  · rw [configMass5_empty, configSet5_empty, indicator_empty, one_mul]
    exact hsep.1

lemma separator_degree {M k : ℕ} (P : BoolPoly M k) (hsep : OriginSep P (symE14 M)) :
    M / 5 ≤ k := by
  by_contra hlt
  have hk : k < M / 5 := Nat.lt_of_not_ge hlt
  have hpair := separator_pairing P hsep
  have hkill : ∑ C : Fin (M / 5) → Finset (Fin 5),
      configMass5 C * bpEval P (indicator (configSet5 C)) = 0 := by
    simp_rw [bpEval_indicator]
    have hL : ∑ C : Fin (M / 5) → Finset (Fin 5),
        configMass5 C * ∑ S ∈ (configSet5 C).powerset, P.coeff S =
          ∑ C, ∑ S ∈ (univ : Finset (Fin M)).powerset,
            if S ⊆ configSet5 C then configMass5 C * P.coeff S else 0 := by
      refine sum_congr rfl ?_
      intro C _
      rw [mul_sum]
      symm
      rw [← sum_filter]
      have hfilt : ((univ : Finset (Fin M)).powerset.filter (fun S => S ⊆ configSet5 C)) =
          (configSet5 C).powerset := by
        ext S
        simp [mem_powerset]
      rw [hfilt]
    rw [hL, sum_comm]
    apply sum_eq_zero
    intro S _
    by_cases hdeg : k < S.card
    · apply sum_eq_zero
      intro C _
      by_cases hsub : S ⊆ configSet5 C
      · simp [hsub, P.deg_le S hdeg]
      · simp [hsub]
    · have hcard : S.card < M / 5 := by omega
      have hmom := moment_eq_zero S hcard
      have hpull : ∑ C : Fin (M / 5) → Finset (Fin 5),
          (if S ⊆ configSet5 C then configMass5 C * P.coeff S else 0) =
            P.coeff S * ∑ C, if S ⊆ configSet5 C then configMass5 C else 0 := by
        rw [mul_sum]
        refine sum_congr rfl ?_
        intro C _
        by_cases hsub : S ⊆ configSet5 C <;> simp [hsub, mul_comm]
      rw [hpull, hmom, mul_zero]
  exact one_ne_zero (hpair.symm.trans hkill)

end ClassicalSums

end E14Fifth

open E14Fifth

/-- An origin separator of `e₁ + e₄` has degree at least `⌊M / 5⌋` for every `M`. -/
theorem e1e4_origin_ge_fifth_all {M k : ℕ}
    (h : Embedding.OriginLE (Embedding.zeros (symE14 M)) k) : M / 5 ≤ k := by
  obtain ⟨P, hsep⟩ := originSep_of_originLE (symE14 M) h
  exact E14Fifth.separator_degree P hsep

/-- For every `M`, `e₁ + e₄` has origin degree at least `⌊M / 5⌋`. -/
theorem e1e4_originDegree_ge_fifth_all (M : ℕ) :
    M / 5 ≤ CoupledEquiv.originDegree (symE14 M) := by
  obtain ⟨P, hsep⟩ := CoupledEquiv.originDegree_spec (symE14 M)
  exact e1e4_origin_ge_fifth_all (originLE_of_originSep (symE14 M) P hsep)

/-- A weak-OR pair for `e₁ + e₄` satisfies `M ≤ 10b + 4` for every `M`.
The factor `2` on the separator degree is the content of
`CoupledEquiv.coupled_equiv_bound`. -/
theorem e1e4_weakOR_fifth_all {M b : ℕ} (F : Poly (ZMod 3) (Fin M) b)
    (hpair : WeakORPair (symE14 M) F) : M ≤ 10 * b + 4 := by
  have hdeg : CoupledEquiv.originDegree (symE14 M) ≤ 2 * b :=
    CoupledEquiv.originDegree_le_two_mul (symE14 M) F hpair
  have hdiv : M / 5 ≤ 2 * b := le_trans (e1e4_originDegree_ge_fifth_all M) hdeg
  have hM := fraction_ground_le (t := 5) (by decide) hdiv
  have hsub : 5 - 1 = 4 := by decide
  rw [hsub] at hM
  have hcoeff : 5 * (2 * b) + 4 = 10 * b + 4 := by ring
  rwa [hcoeff] at hM

end Mod6Statements

