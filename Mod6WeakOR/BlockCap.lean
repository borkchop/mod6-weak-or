import Mod6WeakOR.CoupledEquiv
import Mod6WeakOR.Sections6to9

/-!
# Interchangeable-block caps for mod-6 weak-OR pairs

A binary polynomial `q` of degree `< A = 2^k` that depends only on the
Hamming weights of `h` interchangeable blocks is periodic of period `A` in
each block count. Grouping `A` bits of one block into a single Boolean
variable therefore leaves `q` independent of those group variables. The top
coefficient of a ternary origin separator on the group cube is then an
origin separator on the leftover bits, of degree `D - L`.

Main results.

* `no_affine_originSep_two_mul`: on `2A` bits, a binary polynomial of degree
  `< A` has no affine ternary origin separator. The obstruction is a pair of
  character sums over `F₄`.
* `block_card_le`: the general `h`-block cap
  `N ≤ A * D + h * (A - 1)` for an origin separator of degree `D`.
* `block_card_le_sharp`: for `h ≤ 3`, `N ≤ A * (D + 1) - 1`.
* `block_card_le_actual`: the actual-degree corollary
  `N ≤ 2 * d * (d + 1) - 1`.
* Weak-OR corollaries replace the separator degree `D` by `2 * b`, because
  the repository `WeakORPair` has ternary partner `F` with `F(∅) = 0` and
  `F ≠ 0` on nonempty zeros of `q`, and `1 - F²` is then an origin separator
  of degree `≤ 2b`.

The `F₄` argument uses a strict separator (`g(∅) = 1` and `g = 0` on the
other zeros). It does not apply directly to a weak-OR partner `b` with
`b(∅) = 0` and `b ∈ {1, 2}` on the other zeros: `ω^{b(∅)} - 1 = 0`.
-/

open Finset

namespace Mod6Statements
namespace BlockCap

open CoupledEquiv

/-! ## Lucas periodicity of binomial coefficients modulo 2 -/

lemma choose_add_two_pow_modEq (k : ℕ) :
    ∀ t j : ℕ, j < 2 ^ k → Nat.choose (t + 2 ^ k) j ≡ Nat.choose t j [MOD 2] := by
  induction k with
  | zero =>
    intro t j hj
    have : j = 0 := by omega
    subst this
    simp [Nat.ModEq]
  | succ k ih =>
    intro t j hj
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hmodL := Choose.choose_modEq_choose_mod_mul_choose_div_nat
      (n := t + 2 ^ (k + 1)) (k := j) (p := 2)
    have hmodR := Choose.choose_modEq_choose_mod_mul_choose_div_nat
      (n := t) (k := j) (p := 2)
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, mul_comm]
    have hmod2 : (t + 2 ^ (k + 1)) % 2 = t % 2 := by
      rw [hpow, Nat.add_mul_mod_self_left]
    have hdiv2 : (t + 2 ^ (k + 1)) / 2 = t / 2 + 2 ^ k := by
      rw [hpow, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
    have hj2 : j / 2 < 2 ^ k := by
      have : j < 2 * 2 ^ k := by rwa [hpow] at hj
      exact Nat.div_lt_of_lt_mul this
    have ih' := ih (t / 2) (j / 2) hj2
    rw [hmod2, hdiv2] at hmodL
    exact hmodL.trans ((ih'.mul_left _).trans hmodR.symm)

lemma choose_add_two_pow_zmod (k t j : ℕ) (hj : j < 2 ^ k) :
    (Nat.choose (t + 2 ^ k) j : ZMod 2) = (Nat.choose t j : ZMod 2) := by
  have h := choose_add_two_pow_modEq k t j hj
  rw [← ZMod.natCast_mod (Nat.choose (t + 2 ^ k) j) 2,
    ← ZMod.natCast_mod (Nat.choose t j) 2]
  exact congrArg (fun n : ℕ => (n : ZMod 2)) h

/-! ## The field `F₄` -/

/-- The field with four elements, written `a + b ω` with `ω² + ω + 1 = 0`. -/
@[ext] structure F4 where
  re : ZMod 2
  im : ZMod 2
deriving DecidableEq, Fintype

namespace F4

instance : Zero F4 := ⟨⟨0, 0⟩⟩
instance : One F4 := ⟨⟨1, 0⟩⟩
instance : Add F4 := ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩
instance : Neg F4 := ⟨fun x => ⟨-x.re, -x.im⟩⟩
instance : Sub F4 := ⟨fun x y => ⟨x.re - y.re, x.im - y.im⟩⟩
instance : Mul F4 := ⟨fun x y =>
  ⟨x.re * y.re + x.im * y.im, x.re * y.im + x.im * y.re + x.im * y.im⟩⟩

instance : AddCommGroup F4 where
  add_assoc := by decide
  zero_add := by decide
  add_zero := by decide
  add_comm := by decide
  neg_add_cancel := by decide
  sub_eq_add_neg := by decide
  nsmul := nsmulRec
  zsmul := zsmulRec
  nsmul_zero := by intro x; rfl
  nsmul_succ := by intro n x; rfl
  zsmul_zero' := by intro x; rfl
  zsmul_succ' := by intro n x; rfl
  zsmul_neg' := by intro n x; rfl

instance : CommRing F4 where
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  mul_comm := by decide
  left_distrib := by decide
  right_distrib := by decide
  zero_mul := by decide
  mul_zero := by decide
  natCast n := ⟨n, 0⟩
  natCast_zero := rfl
  natCast_succ n := by
    apply F4.ext
    · change ((n + 1 : ℕ) : ZMod 2) = (n : ZMod 2) + 1
      rw [Nat.cast_succ]
    · change (0 : ZMod 2) = 0 + 0
      simp
  intCast n := ⟨n, 0⟩
  intCast_ofNat n := rfl
  intCast_negSucc n := by
    apply F4.ext
    · change ((Int.negSucc n : ℤ) : ZMod 2) = -((n + 1 : ℕ) : ZMod 2)
      simp [Int.cast_negSucc]
    · change (0 : ZMod 2) = -0
      simp

lemma two_eq_zero : (2 : F4) = 0 := by
  apply F4.ext <;> decide

/-- A primitive cube root of unity. -/
def omega : F4 := ⟨0, 1⟩

lemma omega_cubed : omega ^ 3 = 1 := by decide
lemma omega_ne_one : omega ≠ 1 := by decide
lemma omega_ne_zero : omega ≠ 0 := by decide

/-- `ω^e` for `e : ZMod 3`. -/
def omegaPow (e : ZMod 3) : F4 :=
  if e = 0 then 1 else if e = 1 then omega else omega * omega

lemma omegaPow_zero : omegaPow 0 = 1 := by decide
lemma omegaPow_one : omegaPow 1 = omega := by decide
lemma omegaPow_add (a b : ZMod 3) : omegaPow (a + b) = omegaPow a * omegaPow b := by
  revert a b; decide
lemma omegaPow_neg_mul (a : ZMod 3) : omegaPow (-a) * omegaPow a = 1 := by
  revert a; decide
lemma omegaPow_ne_zero (a : ZMod 3) : omegaPow a ≠ 0 := by
  revert a; decide

/-- Embed `ZMod 2` as the prime field of `F₄`. -/
def ofF2 (x : ZMod 2) : F4 := ⟨x, 0⟩

lemma ofF2_zero : ofF2 0 = 0 := rfl
lemma ofF2_one : ofF2 1 = 1 := rfl
lemma ofF2_add (x y : ZMod 2) : ofF2 (x + y) = ofF2 x + ofF2 y := by
  revert x y; decide

lemma ofF2_sum {ι : Type} (s : Finset ι) (f : ι → ZMod 2) :
    ofF2 (∑ i ∈ s, f i) = ∑ i ∈ s, ofF2 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ofF2_zero]
  | insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi, ofF2_add, ih]

end F4

/-! ## Block partitions and block invariance -/

/-- Pairwise disjoint blocks covering `Fin N`. Empty blocks are allowed. -/
def IsBlockPartition {N h : ℕ} (B : Fin h → Finset (Fin N)) : Prop :=
  (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧ ∀ x : Fin N, ∃ i, x ∈ B i

/-- Evaluation of `q` depends only on the block Hamming weights. -/
def BlockInvariant {N h a : ℕ} (q : Poly (ZMod 2) (Fin N) a)
    (B : Fin h → Finset (Fin N)) : Prop :=
  ∀ V W : Finset (Fin N),
    (∀ i, (V ∩ B i).card = (W ∩ B i).card) → eval q V = eval q W

lemma block_cover {N h : ℕ} {B : Fin h → Finset (Fin N)}
    (hB : IsBlockPartition B) (V : Finset (Fin N)) :
    V = univ.biUnion (fun i : Fin h => V ∩ B i) := by
  ext x
  constructor
  · intro hx
    obtain ⟨i, hi⟩ := hB.2 x
    exact mem_biUnion.mpr ⟨i, mem_univ _, mem_inter.mpr ⟨hx, hi⟩⟩
  · intro hx
    obtain ⟨i, -, hxi⟩ := mem_biUnion.mp hx
    exact (mem_inter.mp hxi).1

lemma recover_block_piece {N h : ℕ} {B : Fin h → Finset (Fin N)}
    (hB : IsBlockPartition B) {g : Fin h → Finset (Fin N)}
    (hg : ∀ i, g i ⊆ B i) (i : Fin h) :
    (univ.biUnion g) ∩ B i = g i := by
  ext x
  constructor
  · intro hx
    obtain ⟨hxU, hxB⟩ := mem_inter.mp hx
    obtain ⟨i', -, hxi'⟩ := mem_biUnion.mp hxU
    have : i' = i := by
      by_contra hne
      exact disjoint_left.mp (hB.1 i' i hne) (hg i' hxi') hxB
    simpa [this] using hxi'
  · intro hx
    exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨i, mem_univ _, hx⟩, hg i hx⟩

/-! ## Coefficients from evaluations, over `ZMod 2` -/

lemma coeff_eq_sum_eval {N a : ℕ} (q : Poly (ZMod 2) (Fin N) a)
    (s : Finset (Fin N)) :
    q.coeff s = ∑ t ∈ s.powerset, eval q t := by
  classical
  have hswap :
      ∑ t ∈ s.powerset, eval q t
        = ∑ u ∈ s.powerset, q.coeff u * ∑ t ∈ s.powerset, (if u ⊆ t then 1 else 0) := by
    have heval : ∀ t ∈ s.powerset,
        eval q t = ∑ u ∈ s.powerset, (if u ⊆ t then q.coeff u else 0) := by
      intro t ht
      have ht' : t ⊆ s := mem_powerset.mp ht
      unfold eval
      rw [← sum_subset (powerset_mono.mpr ht')]
      · apply sum_congr rfl
        intro u hu
        have : u ⊆ t := mem_powerset.mp hu
        simp [this]
      · intro u hu hus
        have : ¬ u ⊆ t := fun h => hus (mem_powerset.mpr h)
        simp [this]
    rw [sum_congr rfl heval, sum_comm]
    apply sum_congr rfl
    intro u hu
    rw [mul_sum]
    apply sum_congr rfl
    intro t ht
    split_ifs <;> simp
  rw [hswap]
  have hcount : ∀ u ∈ s.powerset,
      (∑ t ∈ s.powerset, (if u ⊆ t then (1 : ZMod 2) else 0))
        = if u = s then 1 else 0 := by
    intro u hu
    have hus : u ⊆ s := mem_powerset.mp hu
    let rest := s \ u
    have hbij :
        (s.powerset.filter (fun t => u ⊆ t)).card = 2 ^ rest.card := by
      have himg : s.powerset.filter (fun t => u ⊆ t)
          = rest.powerset.image (fun r => u ∪ r) := by
        ext t
        constructor
        · intro ht
          obtain ⟨hts, hut⟩ := mem_filter.mp ht
          refine mem_image.mpr ⟨t \ u, ?_, ?_⟩
          · exact mem_powerset.mpr
              (sdiff_subset_sdiff (mem_powerset.mp hts) (Subset.refl u))
          · exact union_sdiff_of_subset hut
        · intro ht
          obtain ⟨r, hr, rfl⟩ := mem_image.mp ht
          refine mem_filter.mpr ⟨mem_powerset.mpr ?_, subset_union_left⟩
          exact union_subset hus (Subset.trans (mem_powerset.mp hr) sdiff_subset)
      rw [himg, card_image_of_injOn, card_powerset]
      intro r hr r' hr' heq
      have hru : Disjoint r u :=
        disjoint_of_subset_left (mem_powerset.mp hr) sdiff_disjoint
      have hr'u : Disjoint r' u :=
        disjoint_of_subset_left (mem_powerset.mp hr') sdiff_disjoint
      have h := congrArg (fun z => z \ u) heq
      have hr_eq : (u ∪ r) \ u = r := by
        rw [union_comm, union_sdiff_cancel_right hru]
      have hr'_eq : (u ∪ r') \ u = r' := by
        rw [union_comm, union_sdiff_cancel_right hr'u]
      simpa [hr_eq, hr'_eq] using h
    have hsum :
        ∑ t ∈ s.powerset, (if u ⊆ t then (1 : ZMod 2) else 0)
          = ((s.powerset.filter (fun t => u ⊆ t)).card : ZMod 2) := by
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    rw [hsum, hbij]
    by_cases hus' : u = s
    · subst hus'
      simp [rest]
    · have hrest : rest.card ≠ 0 := by
        intro h0
        have hempty : rest = ∅ := card_eq_zero.mp h0
        have : s ⊆ u := sdiff_eq_empty_iff_subset.mp hempty
        exact hus' (Subset.antisymm hus this)
      have heven : ((2 ^ rest.card : ℕ) : ZMod 2) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_pow_self 2 hrest)
      simp [hus', heven]
  have hmul : ∀ u ∈ s.powerset,
      q.coeff u * (∑ t ∈ s.powerset, (if u ⊆ t then (1 : ZMod 2) else 0))
        = if u = s then q.coeff u else 0 := by
    intro u hu
    rw [hcount u hu]
    split_ifs <;> simp
  rw [sum_congr rfl hmul, sum_ite_eq']
  simp

lemma card_filter_blockWeights {N h : ℕ} {B : Fin h → Finset (Fin N)}
    (hB : IsBlockPartition B) (u : Finset (Fin N)) (j : Fin h → ℕ) :
    (u.powerset.filter (fun t => ∀ i, (t ∩ B i).card = j i)).card
      = ∏ i : Fin h, Nat.choose (u ∩ B i).card (j i) := by
  classical
  let Φ : Finset (Fin N) → (Fin h → Finset (Fin N)) := fun t i => t ∩ B i
  have hset :
      u.powerset.filter (fun t => ∀ i, (t ∩ B i).card = j i)
        = (Fintype.piFinset (fun i : Fin h => powersetCard (j i) (u ∩ B i))).image
            (fun f => univ.biUnion f) := by
    ext t
    constructor
    · intro ht
      obtain ⟨htu, hcard⟩ := mem_filter.mp ht
      have htu' : t ⊆ u := mem_powerset.mp htu
      refine mem_image.mpr ⟨Φ t, ?_, ?_⟩
      · refine Fintype.mem_piFinset.mpr ?_
        intro i
        refine mem_powersetCard.mpr ⟨inter_subset_inter htu' (Subset.refl _), hcard i⟩
      · ext x
        constructor
        · intro hx
          obtain ⟨i, -, hxi⟩ := mem_biUnion.mp hx
          exact (mem_inter.mp hxi).1
        · intro hx
          obtain ⟨i, hi⟩ := hB.2 x
          exact mem_biUnion.mpr ⟨i, mem_univ _, mem_inter.mpr ⟨hx, hi⟩⟩
    · intro ht
      obtain ⟨f, hf, rfl⟩ := mem_image.mp ht
      have hf' := Fintype.mem_piFinset.mp hf
      have hsub : ∀ i, f i ⊆ B i := fun i =>
        Subset.trans (mem_powersetCard.mp (hf' i)).1 inter_subset_right
      refine mem_filter.mpr ⟨mem_powerset.mpr ?_, ?_⟩
      · intro x hx
        obtain ⟨i, -, hxi⟩ := mem_biUnion.mp hx
        exact (mem_inter.mp ((mem_powersetCard.mp (hf' i)).1 hxi)).1
      · intro i
        rw [recover_block_piece hB hsub i, (mem_powersetCard.mp (hf' i)).2]
  rw [hset, card_image_of_injOn, Fintype.card_piFinset]
  · apply prod_congr rfl
    intro i _
    exact card_powersetCard _ _
  · intro f hf f' hf' heq
    funext i
    have hfP := Fintype.mem_piFinset.mp (mem_coe.mp hf)
    have hfP' := Fintype.mem_piFinset.mp (mem_coe.mp hf')
    have hsub : ∀ i, f i ⊆ B i := fun i =>
      Subset.trans (mem_powersetCard.mp (hfP i)).1 inter_subset_right
    have hsub' : ∀ i, f' i ⊆ B i := fun i =>
      Subset.trans (mem_powersetCard.mp (hfP' i)).1 inter_subset_right
    have := congrArg (fun z => z ∩ B i) heq
    simpa [recover_block_piece hB hsub i, recover_block_piece hB hsub' i] using this

lemma coeff_eq_of_blockWeights {N h a : ℕ}
    (q : Poly (ZMod 2) (Fin N) a) {B : Fin h → Finset (Fin N)}
    (hB : IsBlockPartition B) (hinv : BlockInvariant q B)
    {s s' : Finset (Fin N)}
    (hs : ∀ i, (s ∩ B i).card = (s' ∩ B i).card) :
    q.coeff s = q.coeff s' := by
  classical
  rw [coeff_eq_sum_eval q s, coeff_eq_sum_eval q s']
  let wt : Finset (Fin N) → (Fin h → ℕ) := fun t i => (t ∩ B i).card
  let J : Finset (Fin h → ℕ) := Fintype.piFinset (fun _ : Fin h => range (N + 1))
  have hmemJ : ∀ t : Finset (Fin N), wt t ∈ J := by
    intro t
    refine Fintype.mem_piFinset.mpr ?_
    intro i
    have : (t ∩ B i).card ≤ N :=
      (card_le_card inter_subset_left).trans (by simpa using card_le_univ t)
    exact mem_range.mpr (Nat.lt_succ_of_le this)
  have hgroup : ∀ u : Finset (Fin N),
      ∑ t ∈ u.powerset, eval q t
        = ∑ j ∈ J, ((u.powerset.filter (fun t => wt t = j)).card : ZMod 2)
            * (if hj : ∃ t, wt t = j then eval q (Classical.choose hj) else 0) := by
    intro u
    rw [← sum_fiberwise_of_maps_to (fun t _ => hmemJ t) (fun t => eval q t)]
    apply sum_congr rfl
    intro j _
    by_cases hex : ∃ t, wt t = j
    · have hval : ∀ t, wt t = j → eval q t = eval q (Classical.choose hex) := by
        intro t ht
        apply hinv
        intro i
        exact (congrFun ht i).trans (congrFun (Classical.choose_spec hex) i).symm
      rw [dite_eq_left hex]
      have hsum :
          ∑ t ∈ u.powerset.filter (fun t => wt t = j), eval q t
            = ∑ _t ∈ u.powerset.filter (fun t => wt t = j),
                eval q (Classical.choose hex) :=
        sum_congr rfl (fun t ht => hval t (mem_filter.mp ht).2)
      rw [hsum, sum_const, nsmul_eq_mul]
    · rw [dite_eq_right hex]
      apply sum_eq_zero
      intro t ht
      exact (hex ⟨t, (mem_filter.mp ht).2⟩).elim
  have hcount : ∀ j : Fin h → ℕ,
      (s.powerset.filter (fun t => wt t = j)).card
        = (s'.powerset.filter (fun t => wt t = j)).card := by
    intro j
    have hwt : ∀ (u : Finset (Fin N)),
        u.powerset.filter (fun t => wt t = j)
          = u.powerset.filter (fun t => ∀ i, (t ∩ B i).card = j i) := by
      intro u
      apply filter_congr
      intro t _
      constructor
      · intro h i; exact congrFun h i
      · intro h; funext i; exact h i
    rw [hwt s, hwt s', card_filter_blockWeights hB, card_filter_blockWeights hB]
    apply prod_congr rfl
    intro i _
    rw [hs i]
  rw [hgroup s, hgroup s']
  apply sum_congr rfl
  intro j _
  rw [hcount j]

/-! ## Periodicity -/

/-- A block-weight tuple, used as a summation index. -/
def weightBox (N h : ℕ) : Finset (Fin h → ℕ) :=
  Fintype.piFinset (fun _ : Fin h => range (N + 1))

lemma mem_weightBox {N h : ℕ} (t : Finset (Fin N)) (B : Fin h → Finset (Fin N)) :
    (fun i => (t ∩ B i).card) ∈ weightBox N h := by
  refine Fintype.mem_piFinset.mpr ?_
  intro i
  have : (t ∩ B i).card ≤ N :=
    (card_le_card inter_subset_left).trans (by simpa using card_le_univ t)
  exact mem_range.mpr (Nat.lt_succ_of_le this)

/-- Common coefficient of monomials with a given block-weight tuple. -/
noncomputable def blockCoeff {N h a : ℕ} (q : Poly (ZMod 2) (Fin N) a)
    (B : Fin h → Finset (Fin N)) (j : Fin h → ℕ) : ZMod 2 :=
  if hj : ∃ s : Finset (Fin N), ∀ i, (s ∩ B i).card = j i then
    q.coeff (Classical.choose hj)
  else 0

lemma blockCoeff_eq {N h a : ℕ} (q : Poly (ZMod 2) (Fin N) a)
    {B : Fin h → Finset (Fin N)} (hB : IsBlockPartition B) (hinv : BlockInvariant q B)
    {s : Finset (Fin N)} {j : Fin h → ℕ} (hs : ∀ i, (s ∩ B i).card = j i) :
    blockCoeff q B j = q.coeff s := by
  have hex : ∃ s : Finset (Fin N), ∀ i, (s ∩ B i).card = j i := ⟨s, hs⟩
  simp only [blockCoeff, dite_eq_left hex]
  exact coeff_eq_of_blockWeights q hB hinv (fun i =>
    (Classical.choose_spec hex i).trans (hs i).symm)

lemma blockCoeff_eq_zero_of_sum_gt {N h a : ℕ} (q : Poly (ZMod 2) (Fin N) a)
    {B : Fin h → Finset (Fin N)} (hB : IsBlockPartition B)
    {j : Fin h → ℕ} (hj : a < ∑ i : Fin h, j i) :
    blockCoeff q B j = 0 := by
  unfold blockCoeff
  split_ifs with hex
  · apply q.coeff_eq_zero
    right
    have hcard : (Classical.choose hex).card = ∑ i : Fin h, j i := by
      have hcover : Classical.choose hex =
          univ.biUnion (fun i => Classical.choose hex ∩ B i) :=
        block_cover hB _
      rw [hcover, card_biUnion]
      · exact sum_congr rfl (fun i _ => Classical.choose_spec hex i)
      · intro i _ i' _ hne
        exact Disjoint.mono inter_subset_right inter_subset_right (hB.1 i i' hne)
    rwa [hcard]
  · rfl

lemma eval_eq_sum_blockCoeff {N h a : ℕ}
    (q : Poly (ZMod 2) (Fin N) a) {B : Fin h → Finset (Fin N)}
    (hB : IsBlockPartition B) (hinv : BlockInvariant q B)
    (V : Finset (Fin N)) :
    eval q V =
      ∑ j ∈ weightBox N h,
        blockCoeff q B j *
          ∏ i : Fin h, (Nat.choose (V ∩ B i).card (j i) : ZMod 2) := by
  classical
  let wt : Finset (Fin N) → (Fin h → ℕ) := fun t i => (t ∩ B i).card
  unfold eval
  rw [← sum_fiberwise_of_maps_to (s := V.powerset) (t := weightBox N h)
      (g := wt) (fun t _ => mem_weightBox t B)]
  apply sum_congr rfl
  intro j hj
  have hfiber :
      V.powerset.filter (fun t => wt t = j)
        = V.powerset.filter (fun t => ∀ i, (t ∩ B i).card = j i) := by
    apply filter_congr
    intro t _
    constructor
    · intro h i; exact congrFun h i
    · intro h; funext i; exact h i
  rw [hfiber]
  by_cases hle : ∀ i, j i ≤ (V ∩ B i).card
  · -- a representative exists inside V
    have hrep : ∃ s ⊆ V, ∀ i, (s ∩ B i).card = j i := by
      have hpiece : ∀ i, ∃ s ⊆ V ∩ B i, s.card = j i := fun i =>
        exists_subset_card_eq (hle i)
      choose piece hpiece_sub hpiece_card using hpiece
      refine ⟨univ.biUnion piece, ?_, ?_⟩
      · intro x hx
        obtain ⟨i, -, hxi⟩ := mem_biUnion.mp hx
        exact (mem_inter.mp (hpiece_sub i hxi)).1
      · intro i
        have hsub : ∀ i, piece i ⊆ B i := fun i =>
          Subset.trans (hpiece_sub i) inter_subset_right
        rw [recover_block_piece hB hsub i, hpiece_card i]
    obtain ⟨s, hsV, hsj⟩ := hrep
    have hcoeff : ∀ t ∈ V.powerset.filter (fun t => ∀ i, (t ∩ B i).card = j i),
        q.coeff t = blockCoeff q B j := by
      intro t ht
      have htj : ∀ i, (t ∩ B i).card = j i := (mem_filter.mp ht).2
      rw [blockCoeff_eq q hB hinv htj]
    rw [sum_congr rfl hcoeff, sum_const, nsmul_eq_mul,
      card_filter_blockWeights hB, Nat.cast_prod]
    ring
  · -- some coordinate exceeds the available weight: both sides vanish
    push Not at hle
    obtain ⟨i, hi⟩ := hle
    have hempty : V.powerset.filter (fun t => ∀ i, (t ∩ B i).card = j i) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro t ht
      have htV : t ⊆ V := mem_powerset.mp (mem_filter.mp ht).1
      have hcard := (mem_filter.mp ht).2 i
      have : (t ∩ B i).card ≤ (V ∩ B i).card :=
        card_le_card (inter_subset_inter htV (Subset.refl _))
      omega
    rw [hempty, sum_empty]
    have hchoose : Nat.choose (V ∩ B i).card (j i) = 0 :=
      Nat.choose_eq_zero_of_lt hi
    have hprod : (∏ i : Fin h, (Nat.choose (V ∩ B i).card (j i) : ZMod 2)) = 0 := by
      apply prod_eq_zero (mem_univ i)
      simp [hchoose]
    rw [hprod, mul_zero]

/-- Increasing one block weight by `A = 2^k` does not change `q`. -/
lemma eval_period_block {N h a k : ℕ}
    (q : Poly (ZMod 2) (Fin N) a) {B : Fin h → Finset (Fin N)}
    (hB : IsBlockPartition B) (hinv : BlockInvariant q B)
    (ha : a < 2 ^ k) {V W : Finset (Fin N)} {i : Fin h}
    (hother : ∀ i', i' ≠ i → (V ∩ B i').card = (W ∩ B i').card)
    (hstep : (W ∩ B i).card = (V ∩ B i).card + 2 ^ k) :
    eval q V = eval q W := by
  classical
  rw [eval_eq_sum_blockCoeff q hB hinv V, eval_eq_sum_blockCoeff q hB hinv W]
  apply sum_congr rfl
  intro j hj
  by_cases hja : 2 ^ k ≤ j i
  · have hsum : a < ∑ i' : Fin h, j i' := by
      have : j i ≤ ∑ i' : Fin h, j i' :=
        single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
      omega
    rw [blockCoeff_eq_zero_of_sum_gt q hB hsum]
    simp
  · have hlt : j i < 2 ^ k := Nat.lt_of_not_ge hja
    congr 1
    apply prod_congr rfl
    intro i' _
    by_cases hi' : i' = i
    · subst hi'
      rw [hstep, choose_add_two_pow_zmod k _ _ hlt]
    · rw [hother i' hi']

lemma eval_empty {N a : ℕ} (q : Poly (ZMod 2) (Fin N) a) : eval q ∅ = 0 := by
  unfold eval
  simp [q.coeff_eq_zero ∅ (Or.inl (by simp))]

lemma sum_block_card {N h : ℕ} {B : Fin h → Finset (Fin N)}
    (hB : IsBlockPartition B) : ∑ i : Fin h, (B i).card = N := by
  have hcover : (univ : Finset (Fin N)) = univ.biUnion B := by
    ext x
    constructor
    · intro _
      obtain ⟨i, hi⟩ := hB.2 x
      exact mem_biUnion.mpr ⟨i, mem_univ _, hi⟩
    · intro _; exact mem_univ _
  have hdisj : ∀ i ∈ (univ : Finset (Fin h)), ∀ j ∈ univ, i ≠ j → Disjoint (B i) (B j) :=
    fun i _ j _ hij => hB.1 i j hij
  have := congrArg Finset.card hcover
  rw [card_univ, Fintype.card_fin, card_biUnion hdisj] at this
  exact this.symm

lemma choose_add_mul_two_pow_zmod (k : ℕ) :
    ∀ m t j : ℕ, j < 2 ^ k →
      (Nat.choose (t + 2 ^ k * m) j : ZMod 2) = (Nat.choose t j : ZMod 2) := by
  intro m
  induction m with
  | zero =>
    intro t j _
    simp
  | succ m ih =>
    intro t j hj
    have hstep : t + 2 ^ k * (m + 1) = (t + 2 ^ k * m) + 2 ^ k := by
      ring
    rw [hstep, choose_add_two_pow_zmod k _ _ hj, ih t j hj]

/-- Block counts that differ by multiples of `A = 2^k` give the same value of `q`. -/
lemma eval_eq_of_block_counts_mod {N h a k : ℕ}
    (q : Poly (ZMod 2) (Fin N) a) {B : Fin h → Finset (Fin N)}
    (hB : IsBlockPartition B) (hinv : BlockInvariant q B)
    (ha : a < 2 ^ k) {V W : Finset (Fin N)}
    (hmod : ∀ i, (V ∩ B i).card % 2 ^ k = (W ∩ B i).card % 2 ^ k) :
    eval q V = eval q W := by
  classical
  rw [eval_eq_sum_blockCoeff q hB hinv V, eval_eq_sum_blockCoeff q hB hinv W]
  apply sum_congr rfl
  intro j hj
  by_cases hbig : ∃ i, 2 ^ k ≤ j i
  · obtain ⟨i, hi⟩ := hbig
    have hsum : a < ∑ i' : Fin h, j i' := by
      have : j i ≤ ∑ i' : Fin h, j i' :=
        single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
      omega
    rw [blockCoeff_eq_zero_of_sum_gt q hB hsum]
    simp
  · push Not at hbig
    congr 1
    apply prod_congr rfl
    intro i _
    have hji : j i < 2 ^ k := hbig i
    -- Write each count as residue plus a multiple of `A`.
    set tV := (V ∩ B i).card
    set tW := (W ∩ B i).card
    have hV : tV = tV % 2 ^ k + 2 ^ k * (tV / 2 ^ k) :=
      (Nat.mod_add_div tV (2 ^ k)).symm
    have hW : tW = tW % 2 ^ k + 2 ^ k * (tW / 2 ^ k) :=
      (Nat.mod_add_div tW (2 ^ k)).symm
    have hres : tV % 2 ^ k = tW % 2 ^ k := hmod i
    calc (Nat.choose tV (j i) : ZMod 2)
        = (Nat.choose (tV % 2 ^ k + 2 ^ k * (tV / 2 ^ k)) (j i) : ZMod 2) := by
          rw [← hV]
      _ = (Nat.choose (tV % 2 ^ k) (j i) : ZMod 2) :=
          choose_add_mul_two_pow_zmod k _ _ _ hji
      _ = (Nat.choose (tW % 2 ^ k) (j i) : ZMod 2) := by rw [hres]
      _ = (Nat.choose (tW % 2 ^ k + 2 ^ k * (tW / 2 ^ k)) (j i) : ZMod 2) :=
          (choose_add_mul_two_pow_zmod k _ _ _ hji).symm
      _ = (Nat.choose tW (j i) : ZMod 2) := by rw [← hW]

/-- Adding any multiple of `A = 2^k` to the block counts does not change `q`. -/
lemma eval_period_multi {N h a k : ℕ}
    (q : Poly (ZMod 2) (Fin N) a) {B : Fin h → Finset (Fin N)}
    (hB : IsBlockPartition B) (hinv : BlockInvariant q B)
    (ha : a < 2 ^ k) {V W : Finset (Fin N)}
    (hmul : ∀ i, ∃ m : ℕ, (W ∩ B i).card = (V ∩ B i).card + 2 ^ k * m) :
    eval q V = eval q W := by
  apply eval_eq_of_block_counts_mod q hB hinv ha
  intro i
  obtain ⟨m, hm⟩ := hmul i
  rw [hm, Nat.add_mul_mod_self_left]

/-! ## Swap-invariant blocks are block-invariant -/

lemma blockInvariant_of_swap {N h a : ℕ} (q : Poly (ZMod 2) (Fin N) a)
    {B : Fin h → Finset (Fin N)} (hB : IsBlockPartition B)
    (hswap : ∀ i, SwapInvariant q (B i)) : BlockInvariant q B := by
  classical
  intro V W hwt
  -- Reduce to the case where `V` and `W` differ inside a single block,
  -- by replacing one block at a time. First, a one-block replacement lemma.
  have hstep : ∀ (i : Fin h) (V W : Finset (Fin N)),
      (∀ i', i' ≠ i → V ∩ B i' = W ∩ B i') →
      (V ∩ B i).card = (W ∩ B i).card →
      eval q V = eval q W := by
    intro i V W hother hcard
    -- Induct on the symmetric difference inside the block.
    induction hd : ((V ∩ B i) \ (W ∩ B i)).card using Nat.strong_induction_on
        generalizing V with
    | ind n ih =>
      by_cases hsame : V ∩ B i = W ∩ B i
      · have hVW : V = W := by
          ext x
          obtain ⟨i', hi'⟩ := hB.2 x
          constructor
          · intro hx
            have : x ∈ V ∩ B i' := mem_inter.mpr ⟨hx, hi'⟩
            by_cases heq : i' = i
            · subst heq; exact (mem_inter.mp (hsame ▸ this)).1
            · exact (mem_inter.mp ((hother i' heq) ▸ this)).1
          · intro hx
            have : x ∈ W ∩ B i' := mem_inter.mpr ⟨hx, hi'⟩
            by_cases heq : i' = i
            · subst heq; exact (mem_inter.mp (hsame.symm ▸ this)).1
            · exact (mem_inter.mp ((hother i' heq).symm ▸ this)).1
        rw [hVW]
      · -- pick x in V\W and y in W\V inside the block, and swap them
        have hdiff : ((V ∩ B i) \ (W ∩ B i)).Nonempty := by
          rw [← ne_empty_iff_nonempty]
          intro hempty
          have hsub : V ∩ B i ⊆ W ∩ B i := sdiff_eq_empty_iff_subset.mp hempty
          have : V ∩ B i = W ∩ B i :=
            eq_of_subset_of_card_le hsub (by rw [hcard])
          exact hsame this
        obtain ⟨x, hx⟩ := hdiff
        have hxV : x ∈ V := (mem_inter.mp (mem_sdiff.mp hx).1).1
        have hxB : x ∈ B i := (mem_inter.mp (mem_sdiff.mp hx).1).2
        have hxW : x ∉ W ∩ B i := (mem_sdiff.mp hx).2
        have hWdiff : ((W ∩ B i) \ (V ∩ B i)).Nonempty := by
          rw [← ne_empty_iff_nonempty]
          intro hempty
          have hsub : W ∩ B i ⊆ V ∩ B i := sdiff_eq_empty_iff_subset.mp hempty
          have : W ∩ B i = V ∩ B i :=
            eq_of_subset_of_card_le hsub (by rw [hcard])
          exact hsame this.symm
        obtain ⟨y, hy⟩ := hWdiff
        have hyW : y ∈ W := (mem_inter.mp (mem_sdiff.mp hy).1).1
        have hyB : y ∈ B i := (mem_inter.mp (mem_sdiff.mp hy).1).2
        have hyV : y ∉ V ∩ B i := (mem_sdiff.mp hy).2
        have hyV' : y ∉ V := fun hyV0 => hyV (mem_inter.mpr ⟨hyV0, hyB⟩)
        have hxW' : x ∉ W := fun hxW0 => hxW (mem_inter.mpr ⟨hxW0, hxB⟩)
        let V' := V.image (Equiv.swap x y)
        have hV' : V' = insert y (V.erase x) :=
          image_swap_eq_insert_erase hxV hyV'
        have heval : eval q V' = eval q V :=
          eval_image_swap q (hswap i) hxB hyB V
        -- `V'` agrees with `W` outside the block, and the difference shrinks.
        have hother' : ∀ i', i' ≠ i → V' ∩ B i' = W ∩ B i' := by
          intro i' hi'
          have hVB : V ∩ B i' = W ∩ B i' := hother i' hi'
          ext z
          constructor
          · intro hz
            have hzV' : z ∈ V' := (mem_inter.mp hz).1
            have hzB : z ∈ B i' := (mem_inter.mp hz).2
            have hzV : z ∈ V := by
              rw [hV'] at hzV'
              rcases mem_insert.mp hzV' with rfl | hzV
              · -- y ∈ B i and y ∈ B i', impossible
                exact (disjoint_left.mp (hB.1 i i' (Ne.symm hi')) hyB hzB).elim
              · exact (mem_erase.mp hzV).2
            exact hVB ▸ mem_inter.mpr ⟨hzV, hzB⟩
          · intro hz
            have hzW : z ∈ W := (mem_inter.mp hz).1
            have hzB : z ∈ B i' := (mem_inter.mp hz).2
            have hzV : z ∈ V := (mem_inter.mp (hVB.symm ▸ hz)).1
            have hzx : z ≠ x := by
              intro hzx; subst hzx
              exact disjoint_left.mp (hB.1 i i' (Ne.symm hi')) hxB hzB
            have : z ∈ V' := by
              rw [hV']
              exact mem_insert_of_mem (mem_erase.mpr ⟨hzx, hzV⟩)
            exact mem_inter.mpr ⟨this, hzB⟩
        have hcard' : (V' ∩ B i).card = (W ∩ B i).card := by
          -- swapping x for y preserves the block count of V
          have : (V' ∩ B i).card = (V ∩ B i).card := by
            have hxV' : x ∉ V' := by
              rw [hV']
              intro hx'
              rcases mem_insert.mp hx' with hxy | hxerase
              · exact hxW (hxy ▸ mem_inter.mpr ⟨hyW, hyB⟩)
              · exact (mem_erase.mp hxerase).1 rfl
            -- card argument via insert/erase
            have hsub : V' ∩ B i = insert y ((V ∩ B i).erase x) := by
              ext z
              constructor
              · intro hz
                have hzV' : z ∈ V' := (mem_inter.mp hz).1
                have hzB : z ∈ B i := (mem_inter.mp hz).2
                rw [hV'] at hzV'
                rcases mem_insert.mp hzV' with rfl | hzV
                · exact mem_insert_self _ _
                · have hzx : z ≠ x := (mem_erase.mp hzV).1
                  have hzV0 : z ∈ V := (mem_erase.mp hzV).2
                  exact mem_insert_of_mem (mem_erase.mpr ⟨hzx, mem_inter.mpr ⟨hzV0, hzB⟩⟩)
              · intro hz
                rcases mem_insert.mp hz with rfl | hz
                · exact mem_inter.mpr ⟨by rw [hV']; exact mem_insert_self _ _, hyB⟩
                · have hzx : z ≠ x := (mem_erase.mp hz).1
                  have hzVB : z ∈ V ∩ B i := (mem_erase.mp hz).2
                  have hzV : z ∈ V := (mem_inter.mp hzVB).1
                  have hzB : z ∈ B i := (mem_inter.mp hzVB).2
                  have hzy : z ≠ y := by
                    intro hzy; subst hzy; exact hyV hzVB
                  have : z ∈ V' := by
                    rw [hV']
                    exact mem_insert_of_mem (mem_erase.mpr ⟨hzx, hzV⟩)
                  exact mem_inter.mpr ⟨this, hzB⟩
            rw [hsub]
            have hy_not : y ∉ (V ∩ B i).erase x := by
              intro hy'
              exact hyV (mem_of_mem_erase hy')
            have hx_in : x ∈ V ∩ B i := mem_inter.mpr ⟨hxV, hxB⟩
            rw [card_insert_of_notMem hy_not, card_erase_of_mem hx_in]
            have : 0 < (V ∩ B i).card := card_pos.mpr ⟨x, hx_in⟩
            omega
          rw [this, hcard]
        have hshrink : ((V' ∩ B i) \ (W ∩ B i)).card < n := by
          have hx_not : x ∉ V' ∩ B i := by
            intro hx'
            have : x ∈ V' := (mem_inter.mp hx').1
            rw [hV'] at this
            rcases mem_insert.mp this with hxy | hxerase
            · have : x ≠ y := fun h => hxW (h ▸ mem_inter.mpr ⟨hyW, hyB⟩)
              exact this hxy
            · exact (mem_erase.mp hxerase).1 rfl
          have hy_in : y ∈ V' ∩ B i := by
            refine mem_inter.mpr ⟨?_, hyB⟩
            rw [hV']; exact mem_insert_self _ _
          have hset : (V' ∩ B i) \ (W ∩ B i) =
              ((V ∩ B i) \ (W ∩ B i)).erase x := by
            ext z
            constructor
            · intro hz
              have hzV' : z ∈ V' ∩ B i := (mem_sdiff.mp hz).1
              have hzW : z ∉ W ∩ B i := (mem_sdiff.mp hz).2
              have hzx : z ≠ x := fun h => hx_not (h ▸ hzV')
              have hz_old : z ∈ (V ∩ B i) \ (W ∩ B i) := by
                have hzB : z ∈ B i := (mem_inter.mp hzV').2
                have hzV'mem : z ∈ V' := (mem_inter.mp hzV').1
                rw [hV'] at hzV'mem
                rcases mem_insert.mp hzV'mem with rfl | hzV
                · exact (hzW (mem_inter.mpr ⟨hyW, hyB⟩)).elim
                · exact mem_sdiff.mpr
                    ⟨mem_inter.mpr ⟨(mem_erase.mp hzV).2, hzB⟩, hzW⟩
              exact mem_erase.mpr ⟨hzx, hz_old⟩
            · intro hz
              have hzx : z ≠ x := (mem_erase.mp hz).1
              have hzold : z ∈ (V ∩ B i) \ (W ∩ B i) := (mem_erase.mp hz).2
              have hzV : z ∈ V := (mem_inter.mp (mem_sdiff.mp hzold).1).1
              have hzB : z ∈ B i := (mem_inter.mp (mem_sdiff.mp hzold).1).2
              have hzW : z ∉ W ∩ B i := (mem_sdiff.mp hzold).2
              have hzy : z ≠ y := by
                intro hzy; subst hzy
                exact (mem_sdiff.mp hzold).2 (mem_inter.mpr ⟨hyW, hyB⟩)
              have : z ∈ V' := by
                rw [hV']
                exact mem_insert_of_mem (mem_erase.mpr ⟨hzx, hzV⟩)
              exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨this, hzB⟩, hzW⟩
          rw [hset, card_erase_of_mem hx]
          have : 0 < n := by
            rw [← hd]
            exact card_pos.mpr ⟨x, hx⟩
          omega
        have ih' := ih _ hshrink V' hother' hcard' rfl
        exact heval.symm.trans ih'
  -- Replace blocks one at a time, from `V` toward `W`.
  -- Build the mixed set with the first `t` blocks taken from `W`.
  let mix : ℕ → Finset (Fin N) := fun t =>
    (V.filter (fun x => ∀ i : Fin h, i.val < t → x ∉ B i)) ∪
    (W.filter (fun x => ∃ i : Fin h, i.val < t ∧ x ∈ B i))
  have hmix0 : mix 0 = V := by
    ext x
    constructor
    · intro hx
      rcases mem_union.mp hx with hxV | hxW
      · exact (mem_filter.mp hxV).1
      · obtain ⟨i, hi, _⟩ := (mem_filter.mp hxW).2
        exact (Nat.not_lt_zero _ hi).elim
    · intro hx
      refine mem_union_left _ (mem_filter.mpr ⟨hx, ?_⟩)
      intro i hi
      exact (Nat.not_lt_zero _ hi).elim
  have hmixh : mix h = W := by
    ext x
    constructor
    · intro hx
      rcases mem_union.mp hx with hxV | hxW
      · obtain ⟨hxV, hnone⟩ := mem_filter.mp hxV
        obtain ⟨i, hi⟩ := hB.2 x
        exact (hnone i i.isLt hi).elim
      · exact (mem_filter.mp hxW).1
    · intro hx
      obtain ⟨i, hi⟩ := hB.2 x
      refine mem_union_right _ (mem_filter.mpr ⟨hx, ⟨i, i.isLt, hi⟩⟩)
  have hmix_step : ∀ t, t < h → eval q (mix t) = eval q (mix (t + 1)) := by
    intro t ht
    let i : Fin h := ⟨t, ht⟩
    apply hstep i
    · intro i' hi'
      -- outside block `i`, `mix t` and `mix (t+1)` agree
      ext z
      constructor
      · intro hz
        have hzB : z ∈ B i' := (mem_inter.mp hz).2
        have hzmix : z ∈ mix t := (mem_inter.mp hz).1
        -- z cannot lie in block i
        have hzne : z ∉ B i := fun hzi =>
          disjoint_left.mp (hB.1 i' i hi') hzB hzi
        -- membership in mix depends only on whether the block index is < t
        have hsame : (i'.val < t) = (i'.val < t + 1) := by
          have : i'.val ≠ t := fun h => hi' (Fin.ext h)
          apply propext
          constructor <;> intro h <;> omega
        -- unpack mix membership
        have hz' : z ∈ mix (t + 1) := by
          rcases mem_union.mp hzmix with hzV | hzW
          · obtain ⟨hzV, hnone⟩ := mem_filter.mp hzV
            by_cases hlt : i'.val < t
            · -- then z ∈ B i' with i' < t, contradiction to filter
              exact (hnone i' hlt hzB).elim
            · refine mem_union_left _ (mem_filter.mpr ⟨hzV, ?_⟩)
              intro j hj
              by_cases hji : j = i
              · subst hji; exact hzne
              · have : j.val < t := by
                  have : j.val ≠ t := fun h => hji (Fin.ext h)
                  omega
                exact hnone j this
          · obtain ⟨hzW, j, hj, hzj⟩ := mem_filter.mp hzW
            have : j = i' := by
              by_contra hne
              exact disjoint_left.mp (hB.1 j i' hne) hzj hzB
            have hlt : i'.val < t + 1 := by
              rw [← this]
              exact Nat.lt_succ_of_lt hj
            exact mem_union_right _ (mem_filter.mpr ⟨hzW, ⟨i', hlt, hzB⟩⟩)
        exact mem_inter.mpr ⟨hz', hzB⟩
      · intro hz
        have hzB : z ∈ B i' := (mem_inter.mp hz).2
        have hzmix : z ∈ mix (t + 1) := (mem_inter.mp hz).1
        have hzne : z ∉ B i := fun hzi =>
          disjoint_left.mp (hB.1 i' i hi') hzB hzi
        have hz' : z ∈ mix t := by
          rcases mem_union.mp hzmix with hzV | hzW
          · obtain ⟨hzV, hnone⟩ := mem_filter.mp hzV
            refine mem_union_left _ (mem_filter.mpr ⟨hzV, ?_⟩)
            intro j hj
            have : j.val < t + 1 := Nat.lt_succ_of_lt hj
            exact hnone j this
          · obtain ⟨hzW, j, hj, hzj⟩ := mem_filter.mp hzW
            have : j = i' := by
              by_contra hne
              exact disjoint_left.mp (hB.1 j i' hne) hzj hzB
            have hlt : i'.val < t := by
              have hne : i'.val ≠ t := fun h => hi' (Fin.ext h)
              have hj' : j.val < t + 1 := hj
              have : j.val = i'.val := congrArg Fin.val this
              omega
            exact mem_union_right _ (mem_filter.mpr ⟨hzW, ⟨i', hlt, hzB⟩⟩)
        exact mem_inter.mpr ⟨hz', hzB⟩
    · -- block counts of mix t and mix (t+1) on block i equal those of V and W
      have hcountV : (mix t ∩ B i).card = (V ∩ B i).card := by
        congr 1
        ext z
        constructor
        · intro hz
          have hzmix : z ∈ mix t := (mem_inter.mp hz).1
          have hzB : z ∈ B i := (mem_inter.mp hz).2
          rcases mem_union.mp hzmix with hzV | hzW
          · exact mem_inter.mpr ⟨(mem_filter.mp hzV).1, hzB⟩
          · obtain ⟨j, hj, hzj⟩ := (mem_filter.mp hzW).2
            have : j = i := by
              by_contra hne
              exact disjoint_left.mp (hB.1 j i hne) hzj hzB
            subst this
            exact (Nat.not_lt.mpr (le_refl t) hj).elim
        · intro hz
          have hzV : z ∈ V := (mem_inter.mp hz).1
          have hzB : z ∈ B i := (mem_inter.mp hz).2
          refine mem_inter.mpr ⟨mem_union_left _ (mem_filter.mpr ⟨hzV, ?_⟩), hzB⟩
          intro j hj hzj
          have : j = i := by
            by_contra hne
            exact disjoint_left.mp (hB.1 j i hne) hzj hzB
          subst this
          exact Nat.not_lt.mpr (le_refl t) hj
      have hcountW : (mix (t + 1) ∩ B i).card = (W ∩ B i).card := by
        congr 1
        ext z
        constructor
        · intro hz
          have hzmix : z ∈ mix (t + 1) := (mem_inter.mp hz).1
          have hzB : z ∈ B i := (mem_inter.mp hz).2
          rcases mem_union.mp hzmix with hzV | hzW
          · obtain ⟨_, hnone⟩ := mem_filter.mp hzV
            exact (hnone i (Nat.lt_succ_self t) hzB).elim
          · exact mem_inter.mpr ⟨(mem_filter.mp hzW).1, hzB⟩
        · intro hz
          have hzW : z ∈ W := (mem_inter.mp hz).1
          have hzB : z ∈ B i := (mem_inter.mp hz).2
          refine mem_inter.mpr ⟨mem_union_right _ (mem_filter.mpr ⟨hzW, ⟨i, Nat.lt_succ_self t, hzB⟩⟩), hzB⟩
      rw [hcountV, hcountW, hwt i]
  -- chain the equalities
  have hchain : ∀ t, t ≤ h → eval q (mix 0) = eval q (mix t) := by
    intro t ht
    induction t with
    | zero => rfl
    | succ t ih =>
      have ht' : t < h := Nat.lt_of_succ_le ht
      exact (ih (Nat.le_of_lt ht')).trans (hmix_step t ht')
  rw [← hmix0, ← hmixh]
  exact hchain h le_rfl

/-! ## Grouping `A` bits inside each block -/

noncomputable def blockIndex {N h : ℕ} {B : Fin h → Finset (Fin N)}
    (hB : IsBlockPartition B) (x : Fin N) : Fin h :=
  Classical.choose (hB.2 x)

lemma blockIndex_mem {N h : ℕ} {B : Fin h → Finset (Fin N)}
    (hB : IsBlockPartition B) (x : Fin N) : x ∈ B (blockIndex hB x) :=
  Classical.choose_spec (hB.2 x)

lemma eq_blockIndex_of_mem {N h : ℕ} {B : Fin h → Finset (Fin N)}
    (hB : IsBlockPartition B) {x : Fin N} {i : Fin h} (hx : x ∈ B i) :
    blockIndex hB x = i := by
  by_contra hne
  exact disjoint_left.mp (hB.1 (blockIndex hB x) i hne) (blockIndex_mem hB x) hx

noncomputable def blockEmb {N h : ℕ} (B : Fin h → Finset (Fin N)) (i : Fin h)
    (j : Fin (B i).card) : Fin N :=
  (B i).orderEmbOfFin rfl j

lemma blockEmb_mem {N h : ℕ} (B : Fin h → Finset (Fin N)) (i : Fin h)
    (j : Fin (B i).card) : blockEmb B i j ∈ B i :=
  orderEmbOfFin_mem _ _ _

lemma blockEmb_injective {N h : ℕ} (B : Fin h → Finset (Fin N)) (i : Fin h) :
    Function.Injective (blockEmb B i) :=
  ((B i).orderEmbOfFin rfl).injective

lemma exists_blockEmb {N h : ℕ} (B : Fin h → Finset (Fin N)) {i : Fin h}
    {x : Fin N} (hx : x ∈ B i) : ∃ j : Fin (B i).card, blockEmb B i j = x := by
  have : x ∈ Set.range ((B i).orderEmbOfFin (rfl : (B i).card = (B i).card)) := by
    rw [range_orderEmbOfFin]
    exact hx
  obtain ⟨j, hj⟩ := this
  exact ⟨j, hj⟩

def groupsIn (A : ℕ) {N h : ℕ} (B : Fin h → Finset (Fin N)) (i : Fin h) : ℕ :=
  (B i).card / A

abbrev groupCount (A : ℕ) {N h : ℕ} (B : Fin h → Finset (Fin N)) : ℕ :=
  ∑ i : Fin h, groupsIn A B i

abbrev GroupIdx (A : ℕ) {N h : ℕ} (B : Fin h → Finset (Fin N)) :=
  Σ i : Fin h, Fin (groupsIn A B i)

lemma group_slot_lt {N h A : ℕ} (_hA : 0 < A) {B : Fin h → Finset (Fin N)}
    (p : GroupIdx A B) (j : Fin A) :
    A * p.2.val + j.val < (B p.1).card := by
  have hp : p.2.val + 1 ≤ groupsIn A B p.1 := Nat.succ_le_of_lt p.2.isLt
  have hmul : A * (p.2.val + 1) ≤ A * groupsIn A B p.1 :=
    Nat.mul_le_mul_left A hp
  have hdiv : A * groupsIn A B p.1 ≤ (B p.1).card := Nat.mul_div_le _ _
  have hj : j.val < A := j.isLt
  have : A * p.2.val + j.val < A * (p.2.val + 1) := by
    rw [Nat.mul_succ]
    omega
  exact lt_of_lt_of_le this (hmul.trans hdiv)

noncomputable def sigmaGroup {N h A : ℕ} (hA : 0 < A)
    (B : Fin h → Finset (Fin N)) (p : GroupIdx A B) : Finset (Fin N) :=
  (univ : Finset (Fin A)).image fun j =>
    blockEmb B p.1 ⟨A * p.2.val + j.val, group_slot_lt hA p j⟩

lemma mem_sigmaGroup {N h A : ℕ} (hA : 0 < A) {B : Fin h → Finset (Fin N)}
    {p : GroupIdx A B} {x : Fin N} :
    x ∈ sigmaGroup hA B p ↔
      ∃ j : Fin A, blockEmb B p.1 ⟨A * p.2.val + j.val, group_slot_lt hA p j⟩ = x := by
  simp [sigmaGroup]

lemma sigmaGroup_subset_block {N h A : ℕ} (hA : 0 < A)
    {B : Fin h → Finset (Fin N)} (p : GroupIdx A B) :
    sigmaGroup hA B p ⊆ B p.1 := by
  intro x hx
  obtain ⟨j, rfl⟩ := (mem_sigmaGroup hA).mp hx
  exact blockEmb_mem _ _ _

lemma sigmaGroup_card {N h A : ℕ} (hA : 0 < A)
    {B : Fin h → Finset (Fin N)} (p : GroupIdx A B) :
    (sigmaGroup hA B p).card = A := by
  rw [sigmaGroup, card_image_of_injective, card_univ, Fintype.card_fin]
  intro j j' heq
  have hidx :
      (⟨A * p.2.val + j.val, group_slot_lt hA p j⟩ : Fin (B p.1).card) =
        ⟨A * p.2.val + j'.val, group_slot_lt hA p j'⟩ :=
    blockEmb_injective B p.1 heq
  have : j.val = j'.val := by
    have := congrArg Fin.val hidx
    simp at this
    omega
  exact Fin.ext this

lemma sigmaGroup_disjoint {N h A : ℕ} (hA : 0 < A)
    {B : Fin h → Finset (Fin N)} (hB : IsBlockPartition B)
    {p p' : GroupIdx A B} (hne : p ≠ p') :
    Disjoint (sigmaGroup hA B p) (sigmaGroup hA B p') := by
  rw [disjoint_left]
  intro x hx hx'
  obtain ⟨j, hj⟩ := (mem_sigmaGroup hA).mp hx
  obtain ⟨j', hj'⟩ := (mem_sigmaGroup hA).mp hx'
  have hxB : x ∈ B p.1 := by
    rw [← hj]; exact blockEmb_mem _ _ _
  have hxB' : x ∈ B p'.1 := by
    rw [← hj']; exact blockEmb_mem _ _ _
  have hi : p.1 = p'.1 :=
    (eq_blockIndex_of_mem hB hxB).symm.trans (eq_blockIndex_of_mem hB hxB')
  -- same block: the ordered indices agree, so the group numbers agree
  have hidx :
      A * p.2.val + j.val = A * p'.2.val + j'.val := by
    have hemb : blockEmb B p.1 ⟨A * p.2.val + j.val, group_slot_lt hA p j⟩ =
        blockEmb B p'.1 ⟨A * p'.2.val + j'.val, group_slot_lt hA p' j'⟩ := by
      rw [hj, hj']
    cases p with
    | mk i t =>
      cases p' with
      | mk i' t' =>
        simp only at hi hemb ⊢
        subst hi
        exact congrArg Fin.val (blockEmb_injective B i hemb)
  have ht : p.2.val = p'.2.val := by
    have hjlt : j.val < A := j.isLt
    have hj'lt : j'.val < A := j'.isLt
    have hq : (A * p.2.val + j.val) / A = p.2.val := by
      rw [Nat.mul_add_div hA, Nat.div_eq_of_lt hjlt, add_zero]
    have hq' : (A * p'.2.val + j'.val) / A = p'.2.val := by
      rw [Nat.mul_add_div hA, Nat.div_eq_of_lt hj'lt, add_zero]
    rw [← hq, ← hq', hidx]
  have hp : p = p' := by
    cases p with
    | mk i t =>
      cases p' with
      | mk i' t' =>
        simp only at hi ht ⊢
        subst hi
        congr 1
        exact Fin.ext ht
  exact hne hp

noncomputable def flatGroup {N h A : ℕ} (hA : 0 < A)
    (B : Fin h → Finset (Fin N)) (ℓ : Fin (groupCount A B)) : Finset (Fin N) :=
  sigmaGroup hA B (finSigmaFinEquiv.symm ℓ)

lemma flatGroup_card {N h A : ℕ} (hA : 0 < A) {B : Fin h → Finset (Fin N)}
    (ℓ : Fin (groupCount A B)) : (flatGroup hA B ℓ).card = A :=
  sigmaGroup_card hA _

lemma flatGroup_disjoint {N h A : ℕ} (hA : 0 < A)
    {B : Fin h → Finset (Fin N)} (hB : IsBlockPartition B)
    {ℓ ℓ' : Fin (groupCount A B)} (hne : ℓ ≠ ℓ') :
    Disjoint (flatGroup hA B ℓ) (flatGroup hA B ℓ') := by
  apply sigmaGroup_disjoint hA hB
  intro heq
  exact hne (finSigmaFinEquiv.symm.injective heq)

lemma flatGroup_subset_block {N h A : ℕ} (hA : 0 < A)
    {B : Fin h → Finset (Fin N)} (ℓ : Fin (groupCount A B)) :
    ∃ i, flatGroup hA B ℓ ⊆ B i :=
  ⟨(finSigmaFinEquiv.symm ℓ).1, sigmaGroup_subset_block hA _⟩

noncomputable def leftoverSet {N h A : ℕ} (hA : 0 < A)
    (B : Fin h → Finset (Fin N)) : Finset (Fin N) :=
  univ \ univ.biUnion (flatGroup (N := N) hA B)

lemma leftover_disjoint_group {N h A : ℕ} (hA : 0 < A)
    {B : Fin h → Finset (Fin N)} (ℓ : Fin (groupCount A B)) :
    Disjoint (leftoverSet hA B) (flatGroup hA B ℓ) := by
  rw [disjoint_left]
  intro x hx hxG
  have : x ∈ univ.biUnion (flatGroup (N := N) hA B) :=
    mem_biUnion.mpr ⟨ℓ, mem_univ _, hxG⟩
  exact (mem_sdiff.mp hx).2 this

lemma leftover_union_groups {N h A : ℕ} (hA : 0 < A)
    {B : Fin h → Finset (Fin N)} :
    leftoverSet (N := N) hA B ∪ univ.biUnion (flatGroup (N := N) hA B) = univ := by
  ext x
  simp [leftoverSet]

lemma card_groups_in_block {N h A : ℕ} (_hA : 0 < A)
    {B : Fin h → Finset (Fin N)} (i : Fin h) :
    ((univ : Finset (Fin (groupCount A B))).filter
        (fun ℓ => (finSigmaFinEquiv.symm ℓ).1 = i)).card = groupsIn A B i := by
  classical
  let fib := (univ : Finset (Fin (groupCount A B))).filter
    (fun ℓ => (finSigmaFinEquiv.symm ℓ).1 = i)
  have himg : fib.image finSigmaFinEquiv.symm =
      (univ : Finset (GroupIdx A B)).filter (fun p => p.1 = i) := by
    ext p
    constructor
    · intro hp
      obtain ⟨ℓ, hℓ, rfl⟩ := mem_image.mp hp
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hℓ).2⟩
    · intro hp
      refine mem_image.mpr ⟨finSigmaFinEquiv p, ?_, ?_⟩
      · refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        simpa using (mem_filter.mp hp).2
      · simp
  have hcard : fib.card = ((univ : Finset (GroupIdx A B)).filter (fun p => p.1 = i)).card := by
    rw [← himg, card_image_of_injective _ finSigmaFinEquiv.symm.injective]
  -- the sigma fiber is equivalent to `Fin (groupsIn A B i)`
  let e : Fin (groupsIn A B i) → GroupIdx A B := fun t => ⟨i, t⟩
  have hfib : (univ : Finset (GroupIdx A B)).filter (fun p => p.1 = i) =
      (univ : Finset (Fin (groupsIn A B i))).image e := by
    ext p
    constructor
    · intro hp
      have hi : p.1 = i := (mem_filter.mp hp).2
      refine mem_image.mpr ⟨Fin.cast (congrArg (groupsIn A B) hi) p.2, mem_univ _, ?_⟩
      apply Sigma.ext hi.symm
      exact (Fin.heq_ext_iff (congrArg (groupsIn A B) hi.symm)).2 (by simp [e, Fin.cast])
    · intro hp
      obtain ⟨t, -, rfl⟩ := mem_image.mp hp
      exact mem_filter.mpr ⟨mem_univ _, rfl⟩
  rw [show ((univ : Finset (Fin (groupCount A B))).filter
      (fun ℓ => (finSigmaFinEquiv.symm ℓ).1 = i)) = fib from rfl, hcard, hfib,
    card_image_of_injective, card_univ, Fintype.card_fin]
  intro t t' heq
  exact eq_of_heq (Sigma.mk.inj_iff.mp heq).2

lemma leftover_inter_block_card {N h A : ℕ} (hA : 0 < A)
    {B : Fin h → Finset (Fin N)} (hB : IsBlockPartition B) (i : Fin h) :
    (leftoverSet hA B ∩ B i).card = (B i).card % A := by
  classical
  let Gi := (univ : Finset (Fin (groupCount A B))).filter
    (fun ℓ => (finSigmaFinEquiv.symm ℓ).1 = i)
  have hpart : B i = (leftoverSet hA B ∩ B i) ∪ Gi.biUnion (flatGroup hA B) := by
    ext x
    constructor
    · intro hx
      by_cases hL : x ∈ leftoverSet hA B
      · exact mem_union_left _ (mem_inter.mpr ⟨hL, hx⟩)
      · -- x lies in some group, and that group sits in block i
        have hxU : x ∈ univ.biUnion (flatGroup (N := N) hA B) := by
          have hxU' : x ∈ leftoverSet hA B ∪ univ.biUnion (flatGroup (N := N) hA B) := by
            rw [leftover_union_groups]
            exact mem_univ _
          rcases mem_union.mp hxU' with hxL | hxG
          · exact (hL hxL).elim
          · exact hxG
        obtain ⟨ℓ, -, hxG⟩ := mem_biUnion.mp hxU
        have hi : (finSigmaFinEquiv.symm ℓ).1 = i := by
          have hx' : x ∈ B (finSigmaFinEquiv.symm ℓ).1 :=
            sigmaGroup_subset_block hA _ hxG
          exact (eq_blockIndex_of_mem hB hx').symm.trans (eq_blockIndex_of_mem hB hx)
        exact mem_union_right _ (mem_biUnion.mpr ⟨ℓ, mem_filter.mpr ⟨mem_univ _, hi⟩, hxG⟩)
    · intro hx
      rcases mem_union.mp hx with hxL | hxG
      · exact (mem_inter.mp hxL).2
      · obtain ⟨ℓ, hℓ, hxG'⟩ := mem_biUnion.mp hxG
        have hi : (finSigmaFinEquiv.symm ℓ).1 = i := (mem_filter.mp hℓ).2
        have : x ∈ B (finSigmaFinEquiv.symm ℓ).1 :=
          sigmaGroup_subset_block hA _ hxG'
        simpa [hi] using this
  have hdisj : Disjoint (leftoverSet hA B ∩ B i) (Gi.biUnion (flatGroup hA B)) := by
    rw [disjoint_left]
    intro x hxL hxG
    obtain ⟨ℓ, -, hxG'⟩ := mem_biUnion.mp hxG
    exact (mem_sdiff.mp (mem_inter.mp hxL).1).2
      (mem_biUnion.mpr ⟨ℓ, mem_univ _, hxG'⟩)
  have hGcard : (Gi.biUnion (flatGroup hA B)).card = A * groupsIn A B i := by
    have hdisjG : ∀ ℓ ∈ Gi, ∀ ℓ' ∈ Gi, ℓ ≠ ℓ' →
        Disjoint (flatGroup hA B ℓ) (flatGroup hA B ℓ') :=
      fun ℓ _ ℓ' _ hne => flatGroup_disjoint hA hB hne
    rw [card_biUnion hdisjG]
    have hconst : ∀ ℓ ∈ Gi, (flatGroup hA B ℓ).card = A :=
      fun ℓ _ => flatGroup_card hA ℓ
    rw [sum_congr rfl hconst, sum_const, nsmul_eq_mul, mul_comm,
      card_groups_in_block hA i]
    rfl
  have hcard : (B i).card =
      (leftoverSet hA B ∩ B i).card + A * groupsIn A B i := by
    conv_lhs => rw [hpart]
    rw [card_union_of_disjoint hdisj, hGcard]
  have hmod : (B i).card % A + A * groupsIn A B i = (B i).card := by
    unfold groupsIn
    rw [add_comm, Nat.div_add_mod]
  omega

lemma leftover_card_le {N h A : ℕ} (hA : 0 < A)
    {B : Fin h → Finset (Fin N)} (hB : IsBlockPartition B) :
    (leftoverSet hA B).card ≤ h * (A - 1) := by
  have hcover : leftoverSet hA B =
      univ.biUnion (fun i : Fin h => leftoverSet hA B ∩ B i) :=
    block_cover hB _
  have hdisj : ∀ i ∈ (univ : Finset (Fin h)), ∀ i' ∈ univ, i ≠ i' →
      Disjoint (leftoverSet hA B ∩ B i) (leftoverSet hA B ∩ B i') := by
    intro i _ i' _ hne
    exact Disjoint.mono inter_subset_right inter_subset_right (hB.1 i i' hne)
  rw [hcover, card_biUnion hdisj]
  have hsum : ∑ i : Fin h, (leftoverSet hA B ∩ B i).card
      = ∑ i : Fin h, (B i).card % A :=
    sum_congr rfl (fun i _ => leftover_inter_block_card hA hB i)
  rw [hsum]
  have hle : ∀ i : Fin h, (B i).card % A ≤ A - 1 := by
    intro i
    have := Nat.mod_lt (B i).card hA
    omega
  calc ∑ i : Fin h, (B i).card % A
      ≤ ∑ _i : Fin h, (A - 1) := sum_le_sum (fun i _ => hle i)
    _ = h * (A - 1) := by simp [sum_const, card_univ, Fintype.card_fin]

lemma card_eq_groups_add_leftover {N h A : ℕ} (hA : 0 < A)
    {B : Fin h → Finset (Fin N)} (hB : IsBlockPartition B) :
    N = A * groupCount A B + (leftoverSet hA B).card := by
  have hdisjG : ∀ ℓ ∈ (univ : Finset (Fin (groupCount A B))),
      ∀ ℓ' ∈ univ, ℓ ≠ ℓ' → Disjoint (flatGroup hA B ℓ) (flatGroup hA B ℓ') :=
    fun ℓ _ ℓ' _ hne => flatGroup_disjoint hA hB hne
  have hGcard : (univ.biUnion (flatGroup (N := N) hA B)).card =
      A * groupCount A B := by
    rw [card_biUnion hdisjG]
    simp [flatGroup_card, sum_const, card_univ, Fintype.card_fin, mul_comm]
  have hdisjL : Disjoint (leftoverSet hA B) (univ.biUnion (flatGroup (N := N) hA B)) := by
    rw [disjoint_left]
    intro x hx hxG
    exact (mem_sdiff.mp hx).2 hxG
  have hunion := leftover_union_groups (N := N) (h := h) hA (B := B)
  have := congrArg Finset.card hunion
  rw [card_union_of_disjoint hdisjL, card_univ, Fintype.card_fin, hGcard] at this
  omega

lemma groupUnion_block_card {N h A : ℕ} (hA : 0 < A)
    {B : Fin h → Finset (Fin N)} (hB : IsBlockPartition B)
    (Y : Finset (Fin (groupCount A B))) (i : Fin h) :
    ((Y.biUnion (flatGroup hA B)) ∩ B i).card =
      A * (Y.filter (fun ℓ => (finSigmaFinEquiv.symm ℓ).1 = i)).card := by
  -- the intersection is the union of the selected groups that lie in block i
  let Yi := Y.filter (fun ℓ => (finSigmaFinEquiv.symm ℓ).1 = i)
  have hset : (Y.biUnion (flatGroup hA B)) ∩ B i = Yi.biUnion (flatGroup hA B) := by
    ext x
    constructor
    · intro hx
      obtain ⟨hxU, hxB⟩ := mem_inter.mp hx
      obtain ⟨ℓ, hℓY, hxG⟩ := mem_biUnion.mp hxU
      have hi : (finSigmaFinEquiv.symm ℓ).1 = i := by
        have hsub := sigmaGroup_subset_block hA (finSigmaFinEquiv.symm ℓ)
        have hx' : x ∈ B (finSigmaFinEquiv.symm ℓ).1 := hsub hxG
        exact (eq_blockIndex_of_mem hB hx').symm.trans (eq_blockIndex_of_mem hB hxB)
      exact mem_biUnion.mpr ⟨ℓ, mem_filter.mpr ⟨hℓY, hi⟩, hxG⟩
    · intro hx
      obtain ⟨ℓ, hℓ, hxG⟩ := mem_biUnion.mp hx
      have hℓY : ℓ ∈ Y := (mem_filter.mp hℓ).1
      have hi : (finSigmaFinEquiv.symm ℓ).1 = i := (mem_filter.mp hℓ).2
      refine mem_inter.mpr ⟨mem_biUnion.mpr ⟨ℓ, hℓY, hxG⟩, ?_⟩
      have := sigmaGroup_subset_block hA (finSigmaFinEquiv.symm ℓ) hxG
      simpa [hi] using this
  rw [hset]
  have hdisj : ∀ ℓ ∈ Yi, ∀ ℓ' ∈ Yi, ℓ ≠ ℓ' →
      Disjoint (flatGroup hA B ℓ) (flatGroup hA B ℓ') :=
    fun ℓ _ ℓ' _ hne => flatGroup_disjoint hA hB hne
  rw [card_biUnion hdisj]
  have hconst : ∀ ℓ ∈ Yi, (flatGroup hA B ℓ).card = A :=
    fun ℓ _ => flatGroup_card hA ℓ
  rw [sum_congr rfl hconst, sum_const, nsmul_eq_mul, mul_comm]
  rfl

lemma eval_groupUnion_eq_zero {N h a k : ℕ}
    (q : Poly (ZMod 2) (Fin N) a) {B : Fin h → Finset (Fin N)}
    (hB : IsBlockPartition B) (hinv : BlockInvariant q B)
    (ha : a < 2 ^ k) (Y : Finset (Fin (groupCount (2 ^ k) B))) :
    eval q (Y.biUnion (flatGroup (Nat.pow_pos (by decide : 0 < 2)) B)) = 0 := by
  let A := 2 ^ k
  have hA : 0 < A := Nat.pow_pos (by decide)
  have hmod : ∀ i, ((Y.biUnion (flatGroup hA B)) ∩ B i).card % A =
      ((∅ : Finset (Fin N)) ∩ B i).card % A := by
    intro i
    rw [groupUnion_block_card hA hB Y i]
    simp [Nat.mul_mod_right]
  have := eval_eq_of_block_counts_mod q hB hinv ha hmod
  rw [this, eval_empty]

/-! ## General `h`-block cap -/

/-- Origin-separator form of the interchangeable-block cap.
If `q` has degree `< A = 2^k` and depends only on the block weights,
and `P` is a ternary origin separator of degree `D`, then
`N ≤ A * D + h * (A - 1)`. -/
theorem block_card_le {N h a k D : ℕ}
    (q : Poly (ZMod 2) (Fin N) a) (P : BoolPoly N D)
    (hsep : OriginSep P q)
    {B : Fin h → Finset (Fin N)} (hB : IsBlockPartition B)
    (hinv : BlockInvariant q B) (ha : a < 2 ^ k) :
    N ≤ 2 ^ k * D + h * (2 ^ k - 1) := by
  classical
  let A := 2 ^ k
  have hA : 0 < A := Nat.pow_pos (by decide)
  have hL : groupCount A B ≤ D := by
    refine card_le_of_block_indicator (flatGroup hA B) P.coeff ?_ ?_ P.deg_le ?_
    · intro ℓ ℓ' hne
      exact flatGroup_disjoint hA hB hne
    · intro ℓ
      have hcard : (flatGroup hA B ℓ).card = A := flatGroup_card hA ℓ
      exact card_pos.mp (by omega)
    · intro Y
      have hsum :
          ∑ s ∈ (Y.biUnion (flatGroup hA B)).powerset, P.coeff s =
            bpEval P (indicator (Y.biUnion (flatGroup hA B))) := by
        rw [bpEval_indicator]
      rw [hsum]
      by_cases hY : Y = ∅
      · have hempty : Y.biUnion (flatGroup hA B) = ∅ := by simp [hY]
        have hind : indicator (∅ : Finset (Fin N)) = 0 := by
          ext i; simp [indicator]
        rw [hempty, hind, hsep.1]
        simp [hY]
      · have hne : (Y.biUnion (flatGroup hA B)).Nonempty := by
          obtain ⟨ℓ, hℓ⟩ := nonempty_of_ne_empty hY
          have hpos : 0 < (flatGroup hA B ℓ).card := by
            rw [flatGroup_card hA ℓ]; exact hA
          obtain ⟨x, hx⟩ := card_pos.mp hpos
          exact ⟨x, mem_biUnion.mpr ⟨ℓ, hℓ, hx⟩⟩
        have hind : indicator (Y.biUnion (flatGroup hA B)) ≠ 0 := by
          obtain ⟨x, hx⟩ := hne
          intro h0
          have := congrFun h0 x
          simp [indicator, hx] at this
        have hq0 :
            eval q (bSupp (indicator (Y.biUnion (flatGroup hA B)))) = 0 := by
          rw [bSupp_indicator]
          exact eval_groupUnion_eq_zero q hB hinv ha Y
        have := hsep.2 _ hind hq0
        simp [hY, this]
  have hN := card_eq_groups_add_leftover (N := N) hA hB
  have hR := leftover_card_le (N := N) hA hB
  have : A * groupCount A B ≤ A * D := Nat.mul_le_mul_left A hL
  change N ≤ A * D + h * (A - 1)
  omega

/-- The number of `A`-groups is at most the origin-separator degree. -/
lemma groupCount_le_degree {N h a k D : ℕ}
    (q : Poly (ZMod 2) (Fin N) a) (P : BoolPoly N D)
    (hsep : OriginSep P q)
    {B : Fin h → Finset (Fin N)} (hB : IsBlockPartition B)
    (hinv : BlockInvariant q B) (ha : a < 2 ^ k) :
    groupCount (2 ^ k) B ≤ D := by
  classical
  let A := 2 ^ k
  have hA : 0 < A := Nat.pow_pos (by decide)
  refine card_le_of_block_indicator (flatGroup hA B) P.coeff ?_ ?_ P.deg_le ?_
  · intro ℓ ℓ' hne
    exact flatGroup_disjoint hA hB hne
  · intro ℓ
    have hcard : (flatGroup hA B ℓ).card = A := flatGroup_card hA ℓ
    exact card_pos.mp (by omega)
  · intro Y
    have hsum :
        ∑ s ∈ (Y.biUnion (flatGroup hA B)).powerset, P.coeff s =
          bpEval P (indicator (Y.biUnion (flatGroup hA B))) := by
      rw [bpEval_indicator]
    rw [hsum]
    by_cases hY : Y = ∅
    · have hempty : Y.biUnion (flatGroup hA B) = ∅ := by simp [hY]
      have hind : indicator (∅ : Finset (Fin N)) = 0 := by
        ext i; simp [indicator]
      rw [hempty, hind, hsep.1]
      simp [hY]
    · have hne : (Y.biUnion (flatGroup hA B)).Nonempty := by
        obtain ⟨ℓ, hℓ⟩ := nonempty_of_ne_empty hY
        have hpos : 0 < (flatGroup hA B ℓ).card := by
          rw [flatGroup_card hA ℓ]; exact hA
        obtain ⟨x, hx⟩ := card_pos.mp hpos
        exact ⟨x, mem_biUnion.mpr ⟨ℓ, hℓ, hx⟩⟩
      have hind : indicator (Y.biUnion (flatGroup hA B)) ≠ 0 := by
        obtain ⟨x, hx⟩ := hne
        intro h0
        have := congrFun h0 x
        simp [indicator, hx] at this
      have hq0 :
          eval q (bSupp (indicator (Y.biUnion (flatGroup hA B)))) = 0 := by
        rw [bSupp_indicator]
        exact eval_groupUnion_eq_zero q hB hinv ha Y
      have := hsep.2 _ hind hq0
      simp [hY, this]

/-! ## Degree obstruction: the OR function needs degree `A` on `A` bits -/

lemma zmod2_eq_one_of_ne_zero {x : ZMod 2} (hx : x ≠ 0) : x = 1 := by
  fin_cases x
  · exact (hx rfl).elim
  · rfl

/-- A binary polynomial of degree `< A` on `A` bits cannot vanish only at the origin. -/
lemma no_or_of_degree_lt {A a : ℕ} (hA : 0 < A) (ha : a < A)
    (q : Poly (ZMod 2) (Fin A) a)
    (hvan : ∀ V : Finset (Fin A), V.Nonempty → eval q V ≠ 0) : False := by
  classical
  have hcoeff : q.coeff univ = 0 := by
    apply q.coeff_eq_zero
    right
    simpa using ha
  have hsum : q.coeff univ = ∑ V ∈ (univ : Finset (Fin A)).powerset, eval q V :=
    coeff_eq_sum_eval q univ
  have heval : ∀ V ∈ (univ : Finset (Fin A)).powerset,
      eval q V = if V = ∅ then (0 : ZMod 2) else 1 := by
    intro V _
    by_cases hV : V = ∅
    · subst hV; simp [eval_empty]
    · have : eval q V ≠ 0 := hvan V (nonempty_of_ne_empty hV)
      simp [hV, zmod2_eq_one_of_ne_zero this]
  have hcount :
      ∑ V ∈ (univ : Finset (Fin A)).powerset, (if V = ∅ then (0 : ZMod 2) else 1)
        = 1 := by
    -- Direct count: number of nonempty subsets is `2^A - 1`, odd.
    have hcard : ((univ : Finset (Fin A)).powerset.filter (fun V => V ≠ ∅)).card
        = 2 ^ A - 1 := by
      have htot : (univ : Finset (Fin A)).powerset.card = 2 ^ A := by
        rw [card_powerset, card_univ, Fintype.card_fin]
      have hempty : ((univ : Finset (Fin A)).powerset.filter (fun V => V = ∅)).card = 1 := by
        have : (univ : Finset (Fin A)).powerset.filter (fun V => V = ∅) = {∅} := by
          ext V; simp
        rw [this, card_singleton]
      have hpart := card_filter_add_card_filter_not
        (s := (univ : Finset (Fin A)).powerset) (fun V => V = ∅)
      -- filter = empty plus nonempty
      have hne : (univ : Finset (Fin A)).powerset.filter (fun V => ¬ V = ∅)
          = (univ : Finset (Fin A)).powerset.filter (fun V => V ≠ ∅) := by
        apply filter_congr; intro V _; simp
      rw [hne, hempty, htot] at hpart
      omega
    have hsum1 :
        ∑ V ∈ (univ : Finset (Fin A)).powerset, (if V = ∅ then (0 : ZMod 2) else 1)
          = (((univ : Finset (Fin A)).powerset.filter (fun V => V ≠ ∅)).card : ZMod 2) := by
      have hrew : ∀ V : Finset (Fin A),
          (if V = ∅ then (0 : ZMod 2) else 1) = if V ≠ ∅ then 1 else 0 := by
        intro V; by_cases hV : V = ∅ <;> simp [hV]
      simp_rw [hrew]
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    rw [hsum1, hcard]
    have hodd : (2 ^ A - 1) % 2 = 1 := by
      have hdiv : 2 ∣ 2 ^ A := dvd_pow_self 2 (Nat.ne_of_gt hA)
      have hpos : 1 ≤ 2 ^ A := Nat.one_le_pow _ _ (by decide)
      obtain ⟨m, hm⟩ := hdiv
      omega
    rw [← ZMod.natCast_mod (2 ^ A - 1) 2, hodd]
    rfl
  rw [hsum, sum_congr rfl heval, hcount] at hcoeff
  exact one_ne_zero hcoeff

/-! ## `F₄` exclusion of an affine origin separator on `2A` bits -/

lemma F4_add_self (x : F4) : x + x = 0 := by
  rw [← two_mul, F4.two_eq_zero, zero_mul]

lemma sum_powerset_eq_zero_of_indep {M : ℕ} (f : Finset (Fin M) → F4) {i : Fin M}
    (hf : ∀ V : Finset (Fin M), i ∉ V → f V = f (insert i V)) :
    ∑ V ∈ (univ : Finset (Fin M)).powerset, f V = 0 := by
  classical
  have hi : i ∈ (univ : Finset (Fin M)) := mem_univ _
  let s := (univ : Finset (Fin M)).erase i
  have hdisj : Disjoint s.powerset (s.powerset.image (insert i)) := by
    rw [disjoint_left]
    intro t ht ht'
    obtain ⟨u, hu, rfl⟩ := mem_image.mp ht'
    have : i ∈ insert i u := mem_insert_self _ _
    have : i ∉ insert i u := by
      have hsub : insert i u ⊆ s := mem_powerset.mp ht
      exact fun hi' => (mem_erase.mp (hsub hi')).1 rfl
    exact this ‹i ∈ insert i u›
  have hunion : (univ : Finset (Fin M)).powerset =
      s.powerset ∪ s.powerset.image (insert i) := by
    rw [← powerset_insert, insert_erase hi]
  have hinj : Set.InjOn (insert i) (s.powerset : Set (Finset (Fin M))) := by
    intro u hu v hv heq
    have hiu : i ∉ u := fun h => (mem_erase.mp (mem_powerset.mp hu h)).1 rfl
    have hiv : i ∉ v := fun h => (mem_erase.mp (mem_powerset.mp hv h)).1 rfl
    have := congrArg (fun t => t.erase i) heq
    simpa [erase_insert hiu, erase_insert hiv] using this
  rw [hunion, sum_union hdisj, sum_image hinj]
  have hpair : ∀ V ∈ s.powerset, f V + f (insert i V) = 0 := by
    intro V hV
    have hiV : i ∉ V := fun h => (mem_erase.mp (mem_powerset.mp hV h)).1 rfl
    rw [← hf V hiV, F4_add_self]
  rw [← sum_add_distrib, sum_eq_zero hpair]

lemma exists_missing_of_card_lt {A : ℕ} {s : Finset (Fin (2 * A))}
    (hs : s.card < A) (lo : Bool) :
    ∃ i : Fin (2 * A), i ∉ s ∧ (if lo then i.val < A else A ≤ i.val) := by
  classical
  let half : Finset (Fin (2 * A)) :=
    univ.filter fun i => if lo then i.val < A else A ≤ i.val
  have hhalf : half.card = A := by
    -- both halves have `A` elements
    cases lo
    · -- high half: `A ≤ val`
      have himg : half = (univ : Finset (Fin A)).image
          (fun j : Fin A => ⟨A + j.val, by have := j.isLt; omega⟩) := by
        ext i
        constructor
        · intro hi
          have hge : A ≤ i.val := by
            simpa [half] using (mem_filter.mp hi).2
          refine mem_image.mpr ⟨⟨i.val - A, by have := i.isLt; omega⟩, mem_univ _, ?_⟩
          apply Fin.ext
          simp
          omega
        · intro hi
          obtain ⟨j, -, rfl⟩ := mem_image.mp hi
          refine mem_filter.mpr ⟨mem_univ _, ?_⟩
          simp
      rw [himg, card_image_of_injective, card_univ, Fintype.card_fin]
      intro j j' heq
      apply Fin.ext
      have := congrArg Fin.val heq
      simp at this
      omega
    · -- low half
      have himg : half = (univ : Finset (Fin A)).image
          (fun j : Fin A => ⟨j.val, by have := j.isLt; omega⟩) := by
        ext i
        constructor
        · intro hi
          have hlt : i.val < A := by
            simpa [half] using (mem_filter.mp hi).2
          exact mem_image.mpr ⟨⟨i.val, hlt⟩, mem_univ _, Fin.ext rfl⟩
        · intro hi
          obtain ⟨j, -, rfl⟩ := mem_image.mp hi
          refine mem_filter.mpr ⟨mem_univ _, ?_⟩
          simp [j.isLt]
      rw [himg, card_image_of_injective, card_univ, Fintype.card_fin]
      intro j j' heq
      exact Fin.ext (congrArg (fun z : Fin (2 * A) => z.val) heq)
  have hnot : ¬ half ⊆ s := by
    intro hsub
    have := card_le_card hsub
    omega
  obtain ⟨i, hi, his⟩ := not_subset.mp hnot
  refine ⟨i, his, ?_⟩
  simpa [half] using (mem_filter.mp hi).2

lemma bpEval_affine {M : ℕ} (P : BoolPoly M 1) (V : Finset (Fin M)) :
    bpEval P (indicator V) = P.coeff ∅ + ∑ i ∈ V, P.coeff {i} := by
  classical
  rw [bpEval_indicator]
  have hsplit :
      ∑ s ∈ V.powerset, P.coeff s
        = P.coeff ∅ + ∑ i ∈ V, P.coeff {i}
          + ∑ s ∈ V.powerset.filter (fun s => 2 ≤ s.card), P.coeff s := by
    have hdisj1 : Disjoint ({∅} : Finset (Finset (Fin M)))
        (V.image fun i => ({i} : Finset (Fin M))) := by
      rw [disjoint_left]
      intro s hs hs'
      have : s = ∅ := mem_singleton.mp hs
      obtain ⟨i, -, hi⟩ := mem_image.mp hs'
      simp [this] at hi
    have hdisj2 : Disjoint
        (({∅} : Finset (Finset (Fin M))) ∪ V.image fun i => ({i} : Finset (Fin M)))
        (V.powerset.filter (fun s => 2 ≤ s.card)) := by
      rw [disjoint_left]
      intro s hs hs'
      have hcard : 2 ≤ s.card := (mem_filter.mp hs').2
      rcases mem_union.mp hs with hs0 | hs1
      · have : s = ∅ := mem_singleton.mp hs0
        simp [this] at hcard
      · obtain ⟨i, -, hi⟩ := mem_image.mp hs1
        simp [← hi] at hcard
    have hcover : V.powerset =
        ({∅} ∪ V.image fun i => ({i} : Finset (Fin M)))
          ∪ V.powerset.filter (fun s => 2 ≤ s.card) := by
      ext s
      constructor
      · intro hs
        have hsV : s ⊆ V := mem_powerset.mp hs
        by_cases h0 : s.card = 0
        · have : s = ∅ := card_eq_zero.mp h0
          simp [this]
        · by_cases h1 : s.card = 1
          · obtain ⟨i, hi⟩ := card_eq_one.mp h1
            refine mem_union_left _ (mem_union_right _ ?_)
            refine mem_image.mpr ⟨i, hsV (by simp [hi]), hi.symm⟩
          · refine mem_union_right _ (mem_filter.mpr ⟨hs, ?_⟩)
            omega
      · intro hs
        rcases mem_union.mp hs with hs0 | hs2
        · rcases mem_union.mp hs0 with hsE | hsS
          · have : s = ∅ := mem_singleton.mp hsE
            simp [this]
          · obtain ⟨i, hi, rfl⟩ := mem_image.mp hsS
            exact mem_powerset.mpr (singleton_subset_iff.mpr hi)
        · exact (mem_filter.mp hs2).1
    rw [hcover, sum_union hdisj2, sum_union hdisj1, sum_singleton]
    have himg : ∑ s ∈ V.image (fun i => ({i} : Finset (Fin M))), P.coeff s
        = ∑ i ∈ V, P.coeff {i} := by
      rw [sum_image]
      intro i _ j _ hij
      exact singleton_injective hij
    rw [himg]
    congr 1
    rw [← hcover]
  have hzero : ∑ s ∈ V.powerset.filter (fun s => 2 ≤ s.card), P.coeff s = 0 := by
    apply sum_eq_zero
    intro s hs
    exact P.deg_le s (by have := (mem_filter.mp hs).2; omega)
  rw [hsplit, hzero, add_zero]

lemma affine_origin_const {M a : ℕ} {q : Poly (ZMod 2) (Fin M) a}
    {P : BoolPoly M 1} (hsep : OriginSep P q) : P.coeff ∅ = 1 := by
  have h0 : indicator (∅ : Finset (Fin M)) = 0 := by
    ext i; simp [indicator]
  have := hsep.1
  rw [← h0, bpEval_affine] at this
  simpa using this

/-- No binary polynomial of degree `< A` on `2A` bits admits an affine
ternary origin separator. The obstruction is a pair of character sums over `F₄`. -/
theorem no_affine_originSep_two_mul {A a k : ℕ} (hA : A = 2 ^ k) (ha : a < A)
    (q : Poly (ZMod 2) (Fin (2 * A)) a)
    (P : BoolPoly (2 * A) 1) (hsep : OriginSep P q) : False := by
  classical
  have hApos : 0 < A := by
    rw [hA]; exact Nat.pow_pos (by decide)
  let c : Fin (2 * A) → ZMod 3 := fun i => P.coeff {i}
  let g : Finset (Fin (2 * A)) → ZMod 3 := fun V => 1 + ∑ i ∈ V, c i
  have hg : ∀ V, bpEval P (indicator V) = g V := by
    intro V
    rw [bpEval_affine, affine_origin_const hsep]
  let low : Finset (Fin (2 * A)) := univ.filter fun i => i.val < A
  let high : Finset (Fin (2 * A)) := univ.filter fun i => A ≤ i.val
  let W : Finset (Fin (2 * A)) → F4 := fun V =>
    F4.omegaPow (-∑ i ∈ V ∩ high, c i)
  let Plift : Finset (Fin (2 * A)) → F4 := fun V =>
    F4.ofF2 (1 + eval q V)
  -- pointwise vanishing of `P * (ω^g - 1)` away from the origin
  have hpoint : ∀ V : Finset (Fin (2 * A)),
      Plift V * (F4.omegaPow (g V) - 1) =
        if V = ∅ then F4.omega - 1 else 0 := by
    intro V
    by_cases hV : V = ∅
    · subst hV
      have hg0 : g ∅ = 1 := by simp [g]
      have hq0 : eval q ∅ = 0 := eval_empty q
      simp [Plift, hq0, hg0, F4.ofF2_one, F4.omegaPow_one]
    · by_cases hq : eval q V = 0
      · have hind : indicator V ≠ 0 := by
          obtain ⟨x, hx⟩ := nonempty_of_ne_empty hV
          intro h0
          have := congrFun h0 x
          simp [indicator, hx] at this
        have hP0 : bpEval P (indicator V) = 0 := by
          apply hsep.2 _ hind
          rwa [bSupp_indicator]
        have hg0 : g V = 0 := by rw [← hg, hP0]
        simp [Plift, hq, hg0, F4.ofF2_one, F4.omegaPow_zero, hV]
      · have hq1 : eval q V = 1 := zmod2_eq_one_of_ne_zero hq
        have htwo : (1 + 1 : ZMod 2) = 0 := by decide
        simp [Plift, hq1, htwo, F4.ofF2_zero, hV]
  -- first character sum vanishes
  have hsum1 : ∑ V ∈ (univ : Finset (Fin (2 * A))).powerset, Plift V * W V = 0 := by
    -- expand `1 + q` into monomials
    have hexpand : ∀ V,
        Plift V = F4.ofF2 1 + ∑ s ∈ (univ : Finset (Fin (2 * A))).powerset,
          F4.ofF2 (if s ⊆ V then q.coeff s else 0) := by
      intro V
      unfold Plift eval
      rw [F4.ofF2_add, F4.ofF2_sum]
      congr 1
      -- sum over subsets of V equals sum over all monomials of the restricted coefficients
      have hsub : V.powerset = (univ : Finset (Fin (2 * A))).powerset.filter (fun s => s ⊆ V) := by
        ext s; simp
      rw [hsub, sum_filter]
      apply sum_congr rfl
      intro s _
      by_cases hs : s ⊆ V <;> simp [hs, F4.ofF2_zero]
    -- it is enough to kill the constant and every monomial of degree `< A`
    have hconst : ∑ V ∈ (univ : Finset (Fin (2 * A))).powerset, F4.ofF2 1 * W V = 0 := by
      -- `W` is independent of a low coordinate, and the low half is nonempty
      obtain ⟨i, hi⟩ : ∃ i : Fin (2 * A), i.val < A := ⟨⟨0, by omega⟩, hApos⟩
      refine sum_powerset_eq_zero_of_indep (f := fun V => F4.ofF2 1 * W V) (i := i) ?_
      intro V hiV
      have hW : W V = W (insert i V) := by
        unfold W
        congr 1
        congr 1
        apply sum_congr
        · ext x
          constructor
          · intro hx
            exact mem_inter.mpr ⟨mem_insert_of_mem (mem_inter.mp hx).1, (mem_inter.mp hx).2⟩
          · intro hx
            have hxH : x ∈ high := (mem_inter.mp hx).2
            have hxV : x ∈ insert i V := (mem_inter.mp hx).1
            rcases mem_insert.mp hxV with hxi | hxV
            · have hge : A ≤ x.val := by simpa [high] using hxH
              have hlt : x.val < A := by simpa [hxi] using hi
              omega
            · exact mem_inter.mpr ⟨hxV, hxH⟩
        · intro x _; rfl
      simp [hW]
    have hmono : ∀ s ∈ (univ : Finset (Fin (2 * A))).powerset,
        ∑ V ∈ (univ : Finset (Fin (2 * A))).powerset,
          F4.ofF2 (if s ⊆ V then q.coeff s else 0) * W V = 0 := by
      intro s hs
      by_cases hdeg : A ≤ s.card
      · -- coefficients of degree `≥ A` vanish
        have : q.coeff s = 0 := q.coeff_eq_zero s (Or.inr (by omega))
        simp [this, F4.ofF2_zero]
      · have hslt : s.card < A := Nat.lt_of_not_ge hdeg
        obtain ⟨i, his, hlow⟩ := exists_missing_of_card_lt hslt true
        have hlow' : i.val < A := by simpa using hlow
        refine sum_powerset_eq_zero_of_indep
          (f := fun V => F4.ofF2 (if s ⊆ V then q.coeff s else 0) * W V) (i := i) ?_
        intro V hiV
        have hsiff : s ⊆ V ↔ s ⊆ insert i V := by
          constructor
          · exact fun h => Subset.trans h (subset_insert _ _)
          · intro h x hx
            have := h hx
            rcases mem_insert.mp this with rfl | hxV
            · exact (his hx).elim
            · exact hxV
        have hW : W V = W (insert i V) := by
          unfold W
          congr 1
          congr 1
          apply sum_congr
          · ext x
            constructor
            · intro hx
              exact mem_inter.mpr ⟨mem_insert_of_mem (mem_inter.mp hx).1, (mem_inter.mp hx).2⟩
            · intro hx
              have hxH : x ∈ high := (mem_inter.mp hx).2
              have hxV : x ∈ insert i V := (mem_inter.mp hx).1
              rcases mem_insert.mp hxV with hxi | hxV
              · have hge : A ≤ x.val := by simpa [high] using hxH
                have hlt : x.val < A := by simpa [hxi] using hlow'
                omega
              · exact mem_inter.mpr ⟨hxV, hxH⟩
          · intro x _; rfl
        simp [hsiff, hW]
    -- assemble
    have hsum_expand :
        ∑ V ∈ (univ : Finset (Fin (2 * A))).powerset, Plift V * W V
          = ∑ V ∈ (univ : Finset (Fin (2 * A))).powerset, F4.ofF2 1 * W V
            + ∑ s ∈ (univ : Finset (Fin (2 * A))).powerset,
                ∑ V ∈ (univ : Finset (Fin (2 * A))).powerset,
                  F4.ofF2 (if s ⊆ V then q.coeff s else 0) * W V := by
      simp_rw [hexpand, add_mul, sum_add_distrib, sum_mul]
      rw [sum_comm]
    rw [hsum_expand, hconst, sum_eq_zero hmono, add_zero]
  -- second character sum vanishes
  have hsum2 :
      ∑ V ∈ (univ : Finset (Fin (2 * A))).powerset,
        Plift V * F4.omegaPow (g V) * W V = 0 := by
    -- `ω^{g(V)} W(V) = ω * ω^{∑_{i in V ∩ low} c i}`
    have hfactor : ∀ V,
        F4.omegaPow (g V) * W V =
          F4.omega * F4.omegaPow (∑ i ∈ V ∩ low, c i) := by
      intro V
      unfold g W
      have hsplit : ∑ i ∈ V, c i = ∑ i ∈ V ∩ low, c i + ∑ i ∈ V ∩ high, c i := by
        have hdisj : Disjoint (V ∩ low) (V ∩ high) := by
          rw [disjoint_left]
          intro x hxL hxH
          have h1 : x.val < A := by simpa [low] using (mem_filter.mp (mem_inter.mp hxL).2).2
          have h2 : A ≤ x.val := by simpa [high] using (mem_filter.mp (mem_inter.mp hxH).2).2
          omega
        have hunion : (V ∩ low) ∪ (V ∩ high) = V := by
          ext x
          constructor
          · intro hx
            rcases mem_union.mp hx with hx | hx <;> exact (mem_inter.mp hx).1
          · intro hx
            by_cases hlt : x.val < A
            · exact mem_union_left _ (mem_inter.mpr ⟨hx, mem_filter.mpr ⟨mem_univ _, by simpa [low] using hlt⟩⟩)
            · have hge : A ≤ x.val := Nat.le_of_not_gt hlt
              exact mem_union_right _
                (mem_inter.mpr ⟨hx, mem_filter.mpr ⟨mem_univ _, by simpa [high] using hge⟩⟩)
        rw [← sum_union hdisj, hunion]
      rw [hsplit]
      -- ω^{1 + low + high} * ω^{-high} = ω * ω^{low}
      have hω : F4.omegaPow (1 + (∑ i ∈ V ∩ low, c i + ∑ i ∈ V ∩ high, c i))
          = F4.omega * F4.omegaPow (∑ i ∈ V ∩ low, c i) *
              F4.omegaPow (∑ i ∈ V ∩ high, c i) := by
        rw [F4.omegaPow_add, F4.omegaPow_one, F4.omegaPow_add]
        ring
      rw [hω]
      have hcancel : F4.omegaPow (∑ i ∈ V ∩ high, c i) *
          F4.omegaPow (-∑ i ∈ V ∩ high, c i) = 1 := by
        rw [mul_comm, F4.omegaPow_neg_mul]
      calc F4.omega * F4.omegaPow (∑ i ∈ V ∩ low, c i) *
              F4.omegaPow (∑ i ∈ V ∩ high, c i) *
              F4.omegaPow (-∑ i ∈ V ∩ high, c i)
          = F4.omega * F4.omegaPow (∑ i ∈ V ∩ low, c i) *
              (F4.omegaPow (∑ i ∈ V ∩ high, c i) *
                F4.omegaPow (-∑ i ∈ V ∩ high, c i)) := by ring
        _ = F4.omega * F4.omegaPow (∑ i ∈ V ∩ low, c i) := by rw [hcancel, mul_one]
    -- the low character is independent of every high coordinate
    have hsum_low :
        ∑ V ∈ (univ : Finset (Fin (2 * A))).powerset,
          Plift V * (F4.omega * F4.omegaPow (∑ i ∈ V ∩ low, c i)) = 0 := by
      -- same monomial expansion; each monomial misses a high coordinate
      have hexpand : ∀ V,
          Plift V = F4.ofF2 1 + ∑ s ∈ (univ : Finset (Fin (2 * A))).powerset,
            F4.ofF2 (if s ⊆ V then q.coeff s else 0) := by
        intro V
        unfold Plift eval
        rw [F4.ofF2_add, F4.ofF2_sum]
        congr 1
        have hsub : V.powerset =
            (univ : Finset (Fin (2 * A))).powerset.filter (fun s => s ⊆ V) := by
          ext s; simp
        rw [hsub, sum_filter]
        apply sum_congr rfl
        intro s _
        by_cases hs : s ⊆ V <;> simp [hs, F4.ofF2_zero]
      let χ : Finset (Fin (2 * A)) → F4 := fun V =>
        F4.omega * F4.omegaPow (∑ i ∈ V ∩ low, c i)
      have hχ : ∀ V i, i ∉ low → i ∉ V → χ V = χ (insert i V) := by
        intro V i hiL hiV
        unfold χ
        congr 1
        congr 1
        apply sum_congr
        · ext x
          constructor
          · intro hx
            exact mem_inter.mpr ⟨mem_insert_of_mem (mem_inter.mp hx).1, (mem_inter.mp hx).2⟩
          · intro hx
            have hxL : x ∈ low := (mem_inter.mp hx).2
            have hxV : x ∈ insert i V := (mem_inter.mp hx).1
            rcases mem_insert.mp hxV with rfl | hxV
            · exact (hiL hxL).elim
            · exact mem_inter.mpr ⟨hxV, hxL⟩
        · intro x _; rfl
      have hconst : ∑ V ∈ (univ : Finset (Fin (2 * A))).powerset,
          F4.ofF2 1 * χ V = 0 := by
        obtain ⟨i, hi⟩ : ∃ i : Fin (2 * A), A ≤ i.val :=
          ⟨⟨A, by have := hApos; omega⟩, le_rfl⟩
        have hiL : i ∉ low := by
          intro h
          have : i.val < A := by simpa [low] using (mem_filter.mp h).2
          omega
        refine sum_powerset_eq_zero_of_indep (f := fun V => F4.ofF2 1 * χ V) (i := i) ?_
        intro V hiV
        simp [hχ V i hiL hiV]
      have hmono : ∀ s ∈ (univ : Finset (Fin (2 * A))).powerset,
          ∑ V ∈ (univ : Finset (Fin (2 * A))).powerset,
            F4.ofF2 (if s ⊆ V then q.coeff s else 0) * χ V = 0 := by
        intro s hs
        by_cases hdeg : A ≤ s.card
        · have : q.coeff s = 0 := q.coeff_eq_zero s (Or.inr (by omega))
          simp [this, F4.ofF2_zero]
        · obtain ⟨i, his, hhigh⟩ :=
            exists_missing_of_card_lt (s := s) (Nat.lt_of_not_ge hdeg) false
          have hhigh' : A ≤ i.val := by simpa using hhigh
          have hiL : i ∉ low := by
            intro h
            have hlt : i.val < A := by simpa [low] using (mem_filter.mp h).2
            omega
          refine sum_powerset_eq_zero_of_indep
            (f := fun V => F4.ofF2 (if s ⊆ V then q.coeff s else 0) * χ V) (i := i) ?_
          intro V hiV
          have hsiff : s ⊆ V ↔ s ⊆ insert i V := by
            constructor
            · exact fun h => Subset.trans h (subset_insert _ _)
            · intro h x hx
              have := h hx
              rcases mem_insert.mp this with rfl | hxV
              · exact (his hx).elim
              · exact hxV
          simp [hsiff, hχ V i hiL hiV]
      have hsum_expand :
          ∑ V ∈ (univ : Finset (Fin (2 * A))).powerset, Plift V * χ V
            = ∑ V ∈ (univ : Finset (Fin (2 * A))).powerset, F4.ofF2 1 * χ V
              + ∑ s ∈ (univ : Finset (Fin (2 * A))).powerset,
                  ∑ V ∈ (univ : Finset (Fin (2 * A))).powerset,
                    F4.ofF2 (if s ⊆ V then q.coeff s else 0) * χ V := by
        simp_rw [hexpand, add_mul, sum_add_distrib, sum_mul]
        rw [sum_comm]
      rw [hsum_expand, hconst, sum_eq_zero hmono, add_zero]
    -- rewrite the original sum
    have hrew :
        ∑ V ∈ (univ : Finset (Fin (2 * A))).powerset,
          Plift V * F4.omegaPow (g V) * W V
          = ∑ V ∈ (univ : Finset (Fin (2 * A))).powerset,
              Plift V * (F4.omega * F4.omegaPow (∑ i ∈ V ∩ low, c i)) := by
      apply sum_congr rfl
      intro V _
      rw [mul_assoc, hfactor]
    rw [hrew, hsum_low]
  -- subtract: the weighted vanishing sum is zero, but only the origin contributes
  have hdiff :
      ∑ V ∈ (univ : Finset (Fin (2 * A))).powerset,
        Plift V * (F4.omegaPow (g V) - 1) * W V = 0 := by
    have hpt : ∀ V,
        Plift V * (F4.omegaPow (g V) - 1) * W V
          = Plift V * F4.omegaPow (g V) * W V - Plift V * W V := by
      intro V; ring
    simp_rw [hpt, sum_sub_distrib, hsum2, hsum1, sub_zero]
  have honly :
      ∑ V ∈ (univ : Finset (Fin (2 * A))).powerset,
        Plift V * (F4.omegaPow (g V) - 1) * W V
        = F4.omega - 1 := by
    have hpt : ∀ V ∈ (univ : Finset (Fin (2 * A))).powerset,
        Plift V * (F4.omegaPow (g V) - 1) * W V
          = if V = ∅ then F4.omega - 1 else 0 := by
      intro V _
      rw [hpoint V]
      by_cases hV : V = ∅
      · subst hV
        have hW0 : W ∅ = 1 := by
          simp [W, F4.omegaPow_zero]
        simp [hW0]
      · simp [hV]
    rw [sum_congr rfl hpt, sum_ite_eq']
    simp
  have hne : F4.omega - 1 ≠ 0 := by
    intro h
    exact F4.omega_ne_one (sub_eq_zero.mp h)
  exact hne (honly.symm.trans hdiff)

/-! ## Contraction onto the leftover bits -/

noncomputable def leftEmb {N h A : ℕ} (hA : 0 < A) (B : Fin h → Finset (Fin N))
    (j : Fin (leftoverSet hA B).card) : Fin N :=
  (leftoverSet hA B).orderEmbOfFin rfl j

lemma leftEmb_mem {N h A : ℕ} (hA : 0 < A) {B : Fin h → Finset (Fin N)}
    (j : Fin (leftoverSet hA B).card) : leftEmb hA B j ∈ leftoverSet hA B :=
  orderEmbOfFin_mem _ _ _

lemma leftEmb_injective {N h A : ℕ} (hA : 0 < A) {B : Fin h → Finset (Fin N)} :
    Function.Injective (leftEmb hA B) :=
  ((leftoverSet hA B).orderEmbOfFin (rfl : (leftoverSet hA B).card = _)).injective

lemma exists_leftEmb {N h A : ℕ} (hA : 0 < A) {B : Fin h → Finset (Fin N)}
    {x : Fin N} (hx : x ∈ leftoverSet hA B) :
    ∃ j, leftEmb hA B j = x := by
  have : x ∈ Set.range ((leftoverSet hA B).orderEmbOfFin
      (rfl : (leftoverSet hA B).card = (leftoverSet hA B).card)) := by
    rw [range_orderEmbOfFin]
    exact hx
  exact this

noncomputable def leftEmbedding {N h A : ℕ} (hA : 0 < A)
    (B : Fin h → Finset (Fin N)) :
    Fin (leftoverSet hA B).card ↪ Fin N :=
  ⟨leftEmb hA B, leftEmb_injective hA⟩

noncomputable def leftImage {N h A : ℕ} (hA : 0 < A) (B : Fin h → Finset (Fin N))
    (Z : Finset (Fin (leftoverSet hA B).card)) : Finset (Fin N) :=
  Z.image (leftEmb hA B)

lemma leftImage_subset {N h A : ℕ} (hA : 0 < A) {B : Fin h → Finset (Fin N)}
    (Z : Finset (Fin (leftoverSet hA B).card)) :
    leftImage hA B Z ⊆ leftoverSet hA B := by
  intro x hx
  obtain ⟨j, -, rfl⟩ := mem_image.mp hx
  exact leftEmb_mem hA j

lemma leftImage_card {N h A : ℕ} (hA : 0 < A) {B : Fin h → Finset (Fin N)}
    (Z : Finset (Fin (leftoverSet hA B).card)) :
    (leftImage hA B Z).card = Z.card :=
  card_image_of_injective _ (leftEmb_injective hA)

noncomputable def assembled {N h A : ℕ} (hA : 0 < A) (B : Fin h → Finset (Fin N))
    (Y : Finset (Fin (groupCount A B)))
    (Z : Finset (Fin (leftoverSet hA B).card)) : Finset (Fin N) :=
  Y.biUnion (flatGroup hA B) ∪ leftImage hA B Z

lemma assembled_block_card {N h A : ℕ} (hA : 0 < A)
    {B : Fin h → Finset (Fin N)} (hB : IsBlockPartition B)
    (Y : Finset (Fin (groupCount A B)))
    (Z : Finset (Fin (leftoverSet hA B).card)) (i : Fin h) :
    (assembled hA B Y Z ∩ B i).card =
      (leftImage hA B Z ∩ B i).card +
        A * (Y.filter (fun ℓ => (finSigmaFinEquiv.symm ℓ).1 = i)).card := by
  have hdisj : Disjoint (Y.biUnion (flatGroup hA B)) (leftImage hA B Z) := by
    rw [disjoint_left]
    intro x hxG hxL
    obtain ⟨ℓ, -, hxℓ⟩ := mem_biUnion.mp hxG
    exact (mem_sdiff.mp (leftImage_subset hA Z hxL)).2
      (mem_biUnion.mpr ⟨ℓ, mem_univ _, hxℓ⟩)
  have hsplit : assembled hA B Y Z ∩ B i =
      (Y.biUnion (flatGroup hA B) ∩ B i) ∪ (leftImage hA B Z ∩ B i) := by
    ext x
    simp only [assembled, mem_inter, mem_union]
    tauto
  have hdisj' : Disjoint (Y.biUnion (flatGroup hA B) ∩ B i)
      (leftImage hA B Z ∩ B i) :=
    Disjoint.mono inter_subset_left inter_subset_left hdisj
  rw [hsplit, card_union_of_disjoint hdisj', groupUnion_block_card hA hB, add_comm]

lemma eval_assembled_eq {N h a k : ℕ}
    (q : Poly (ZMod 2) (Fin N) a) {B : Fin h → Finset (Fin N)}
    (hB : IsBlockPartition B) (hinv : BlockInvariant q B)
    (ha : a < 2 ^ k)
    (Y : Finset (Fin (groupCount (2 ^ k) B)))
    (Z : Finset (Fin (leftoverSet (A := 2 ^ k) (Nat.pow_pos (by decide : 0 < 2)) B).card)) :
    eval q (assembled (A := 2 ^ k) (Nat.pow_pos (by decide : 0 < 2)) B Y Z) =
      eval q (leftImage (A := 2 ^ k) (Nat.pow_pos (by decide : 0 < 2)) B Z) := by
  let A := 2 ^ k
  have hA : 0 < A := Nat.pow_pos (by decide)
  apply eval_eq_of_block_counts_mod q hB hinv ha
  intro i
  rw [assembled_block_card hA hB Y Z i, Nat.add_mul_mod_self_left]

/-- Alternating sum of the separator over the group cube, for a fixed leftover set. -/
noncomputable def contractEval {N h A D : ℕ} (hA : 0 < A)
    (B : Fin h → Finset (Fin N)) (P : BoolPoly N D)
    (Z : Finset (Fin (leftoverSet hA B).card)) : ZMod 3 :=
  ∑ Y ∈ (univ : Finset (Fin (groupCount A B))).powerset,
    ((-1 : ZMod 3) ^ Y.card) * bpEval P (indicator (assembled hA B Y Z))

lemma sum_neg_one_pow_powerset {α : Type} [DecidableEq α] (s : Finset α) :
    ∑ t ∈ s.powerset, ((-1 : ZMod 3) ^ t.card) = if s = ∅ then 1 else 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [powerset_insert, sum_union, sum_image]
    · have hcard : ∀ t ∈ s.powerset, (insert a t).card = t.card + 1 := by
        intro t ht
        have : a ∉ t := fun h => ha (mem_powerset.mp ht h)
        exact card_insert_of_notMem this
      have hpow : ∀ t ∈ s.powerset,
          ((-1 : ZMod 3) ^ (insert a t).card) = - ((-1 : ZMod 3) ^ t.card) := by
        intro t ht
        rw [hcard t ht, pow_succ]
        ring
      rw [sum_congr rfl hpow, sum_neg_distrib, ih]
      have hs : insert a s ≠ ∅ := (insert_nonempty _ _).ne_empty
      by_cases hs0 : s = ∅
      · subst hs0; simp
      · simp [hs, hs0]
    · intro t ht t' ht' heq
      have hat : a ∉ t := fun h => ha (mem_powerset.mp ht h)
      have hat' : a ∉ t' := fun h => ha (mem_powerset.mp ht' h)
      have := congrArg (fun u => u.erase a) heq
      simpa [erase_insert hat, erase_insert hat'] using this
    · rw [disjoint_left]
      intro t ht ht'
      obtain ⟨u, hu, rfl⟩ := mem_image.mp ht'
      exact ha (mem_powerset.mp ht (mem_insert_self _ _))

lemma contractEval_empty {N h A D : ℕ} (hA : 0 < A)
    {B : Fin h → Finset (Fin N)} (P : BoolPoly N D)
    (h0 : bpEval P 0 = 1)
    (hvanish : ∀ Y : Finset (Fin (groupCount A B)), Y ≠ ∅ →
      bpEval P (indicator (assembled hA B Y ∅)) = 0) :
    contractEval hA B P ∅ = 1 := by
  classical
  unfold contractEval
  have hterm : ∀ Y ∈ (univ : Finset (Fin (groupCount A B))).powerset,
      ((-1 : ZMod 3) ^ Y.card) * bpEval P (indicator (assembled hA B Y ∅))
        = if Y = ∅ then 1 else 0 := by
    intro Y _
    by_cases hY : Y = ∅
    · subst hY
      have : assembled hA B ∅ ∅ = ∅ := by simp [assembled, leftImage]
      have hind : indicator (∅ : Finset (Fin N)) = 0 := by ext i; simp [indicator]
      simp [this, hind, h0]
    · simp [hY, hvanish Y hY]
  rw [sum_congr rfl hterm, sum_ite_eq']
  simp

lemma contractEval_eq_zero_of_left {N h a k D : ℕ}
    (q : Poly (ZMod 2) (Fin N) a) (P : BoolPoly N D) (hsep : OriginSep P q)
    {B : Fin h → Finset (Fin N)} (hB : IsBlockPartition B)
    (hinv : BlockInvariant q B) (ha : a < 2 ^ k)
    {Z : Finset (Fin (leftoverSet (A := 2 ^ k) (Nat.pow_pos (by decide : 0 < 2)) B).card)}
    (hZ : Z ≠ ∅)
    (hq : eval q (leftImage (A := 2 ^ k) (Nat.pow_pos (by decide : 0 < 2)) B Z) = 0) :
    contractEval (A := 2 ^ k) (Nat.pow_pos (by decide : 0 < 2)) B P Z = 0 := by
  classical
  let A := 2 ^ k
  have hA : 0 < A := Nat.pow_pos (by decide)
  unfold contractEval
  apply sum_eq_zero
  intro Y _
  have hqY : eval q (assembled hA B Y Z) = 0 := by
    rw [eval_assembled_eq q hB hinv ha Y Z, hq]
  have hne : assembled hA B Y Z ≠ ∅ := by
    obtain ⟨j, hj⟩ := nonempty_of_ne_empty hZ
    intro hempty
    have : leftEmb hA B j ∈ assembled hA B Y Z := by
      refine mem_union_right _ ?_
      exact mem_image.mpr ⟨j, hj, rfl⟩
    simp [hempty] at this
  have hind : indicator (assembled hA B Y Z) ≠ 0 := by
    obtain ⟨x, hx⟩ := nonempty_of_ne_empty hne
    intro h0
    have := congrFun h0 x
    simp [indicator, hx] at this
  have hP0 : bpEval P (indicator (assembled hA B Y Z)) = 0 := by
    apply hsep.2 _ hind
    rwa [bSupp_indicator]
  simp [hP0]

/-! Möbius inversion over `ZMod 3`. -/

noncomputable def mobiusCoeff {R : ℕ} (f : Finset (Fin R) → ZMod 3)
    (s : Finset (Fin R)) : ZMod 3 :=
  ∑ t ∈ s.powerset, ((-1 : ZMod 3) ^ (s.card - t.card)) * f t

lemma sum_mobiusCoeff {R : ℕ} (f : Finset (Fin R) → ZMod 3)
    (V : Finset (Fin R)) :
    ∑ s ∈ V.powerset, mobiusCoeff f s = f V := by
  classical
  unfold mobiusCoeff
  -- expand and collect the coefficient of each `f t`
  have hswap :
      ∑ s ∈ V.powerset, ∑ t ∈ s.powerset,
          ((-1 : ZMod 3) ^ (s.card - t.card)) * f t
        = ∑ t ∈ V.powerset, f t *
            ∑ s ∈ V.powerset, (if t ⊆ s then ((-1 : ZMod 3) ^ (s.card - t.card)) else 0) := by
    have hinner : ∀ s ∈ V.powerset,
        ∑ t ∈ s.powerset, ((-1 : ZMod 3) ^ (s.card - t.card)) * f t
          = ∑ t ∈ V.powerset,
              (if t ⊆ s then ((-1 : ZMod 3) ^ (s.card - t.card)) * f t else 0) := by
      intro s hs
      have hsV : s ⊆ V := mem_powerset.mp hs
      rw [← sum_subset (powerset_mono.mpr hsV)]
      · apply sum_congr rfl
        intro t ht
        have : t ⊆ s := mem_powerset.mp ht
        simp [this]
      · intro t ht hts
        have : ¬ t ⊆ s := fun h => hts (mem_powerset.mpr h)
        simp [this]
    rw [sum_congr rfl hinner, sum_comm]
    apply sum_congr rfl
    intro t ht
    rw [mul_sum]
    apply sum_congr rfl
    intro s hs
    split_ifs <;> ring
  rw [hswap]
  have hcoeff : ∀ t ∈ V.powerset,
      (∑ s ∈ V.powerset,
          (if t ⊆ s then ((-1 : ZMod 3) ^ (s.card - t.card)) else 0))
        = if t = V then 1 else 0 := by
    intro t ht
    have htV : t ⊆ V := mem_powerset.mp ht
    -- reindex supersets by the free part `V \ t`
    let free := V \ t
    have hbij :
        ∑ s ∈ V.powerset, (if t ⊆ s then ((-1 : ZMod 3) ^ (s.card - t.card)) else 0)
          = ∑ u ∈ free.powerset, ((-1 : ZMod 3) ^ u.card) := by
      have hfilter :
          ∑ s ∈ V.powerset, (if t ⊆ s then ((-1 : ZMod 3) ^ (s.card - t.card)) else 0)
            = ∑ s ∈ V.powerset.filter (fun s => t ⊆ s),
                ((-1 : ZMod 3) ^ (s.card - t.card)) := by
        rw [sum_filter]
      rw [hfilter]
      refine sum_bij (fun s _ => s \ t) ?_ ?_ ?_ ?_
      · intro s hs
        have hsV : s ⊆ V := mem_powerset.mp (mem_filter.mp hs).1
        exact mem_powerset.mpr (sdiff_subset_sdiff hsV (Subset.refl t))
      · intro s hs s' hs' heq
        have hts : t ⊆ s := (mem_filter.mp hs).2
        have hts' : t ⊆ s' := (mem_filter.mp hs').2
        have := congrArg (fun u => u ∪ t) heq
        simpa [sdiff_union_of_subset hts, sdiff_union_of_subset hts'] using this
      · intro u hu
        refine ⟨u ∪ t, ?_, ?_⟩
        · refine mem_filter.mpr ⟨mem_powerset.mpr ?_, subset_union_right⟩
          exact union_subset (Subset.trans (mem_powerset.mp hu) sdiff_subset) htV
        · have htu : Disjoint t u :=
            (disjoint_of_subset_left (mem_powerset.mp hu) sdiff_disjoint).symm
          rw [union_comm]
          exact union_sdiff_cancel_left htu
      · intro s hs
        have hts : t ⊆ s := (mem_filter.mp hs).2
        have hcard : (s \ t).card = s.card - t.card := by
          rw [card_sdiff, inter_eq_left.mpr hts]
        simp [hcard]
    rw [hbij, sum_neg_one_pow_powerset]
    by_cases htV' : t = V
    · subst htV'; simp [free]
    · have : free ≠ ∅ := by
        intro hempty
        have : V ⊆ t := sdiff_eq_empty_iff_subset.mp hempty
        exact htV' (Subset.antisymm htV this)
      simp [htV', this]
  have hmul : ∀ t ∈ V.powerset,
      f t * (∑ s ∈ V.powerset,
          (if t ⊆ s then ((-1 : ZMod 3) ^ (s.card - t.card)) else 0))
        = if t = V then f t else 0 := by
    intro t ht
    rw [hcoeff t ht]
    split_ifs <;> simp
  rw [sum_congr rfl hmul, sum_ite_eq']
  simp

lemma assembled_subset_groups_left {N h A : ℕ} (hA : 0 < A)
    {B : Fin h → Finset (Fin N)}
    (Y : Finset (Fin (groupCount A B)))
    (Z : Finset (Fin (leftoverSet hA B).card)) :
    assembled hA B Y Z ⊆
      (univ : Finset (Fin (groupCount A B))).biUnion (flatGroup hA B) ∪
        leftoverSet hA B := by
  intro x hx
  rcases mem_union.mp hx with hx | hx
  · obtain ⟨ℓ, -, hxℓ⟩ := mem_biUnion.mp hx
    exact mem_union_left _ (mem_biUnion.mpr ⟨ℓ, mem_univ _, hxℓ⟩)
  · exact mem_union_right _ (leftImage_subset hA Z hx)

lemma group_meets_iff {N h A : ℕ} (hA : 0 < A)
    {B : Fin h → Finset (Fin N)} (hB : IsBlockPartition B) {u : Finset (Fin N)}
    {Y : Finset (Fin (groupCount A B))}
    {Z : Finset (Fin (leftoverSet hA B).card)}
    (hu : u ⊆ assembled hA B Y Z) (ℓ : Fin (groupCount A B)) :
    (u ∩ flatGroup hA B ℓ).Nonempty → ℓ ∈ Y := by
  intro hmeet
  obtain ⟨x, hx⟩ := hmeet
  have hxu : x ∈ u := (mem_inter.mp hx).1
  have hxG : x ∈ flatGroup hA B ℓ := (mem_inter.mp hx).2
  have hxA : x ∈ assembled hA B Y Z := hu hxu
  rcases mem_union.mp hxA with hxY | hxL
  · obtain ⟨ℓ', hℓ'Y, hxℓ'⟩ := mem_biUnion.mp hxY
    have : ℓ' = ℓ := by
      by_contra hne
      exact disjoint_left.mp (flatGroup_disjoint hA hB hne) hxℓ' hxG
    exact this ▸ hℓ'Y
  · exact ((mem_sdiff.mp (leftImage_subset hA Z hxL)).2
      (mem_biUnion.mpr ⟨ℓ, mem_univ _, hxG⟩)).elim

/-- Groups met by a monomial. -/
noncomputable def groupsMet {N h A : ℕ} (hA : 0 < A) (B : Fin h → Finset (Fin N))
    (u : Finset (Fin N)) : Finset (Fin (groupCount A B)) :=
  univ.filter fun ℓ => (u ∩ flatGroup hA B ℓ).Nonempty

/-- Leftover coordinates met by a monomial. -/
noncomputable def leftCoords {N h A : ℕ} (hA : 0 < A) (B : Fin h → Finset (Fin N))
    (u : Finset (Fin N)) : Finset (Fin (leftoverSet hA B).card) :=
  univ.filter fun j => leftEmb hA B j ∈ u

lemma mem_groupsMet {N h A : ℕ} (hA : 0 < A) {B : Fin h → Finset (Fin N)}
    {u : Finset (Fin N)} {ℓ : Fin (groupCount A B)} :
    ℓ ∈ groupsMet hA B u ↔ (u ∩ flatGroup hA B ℓ).Nonempty := by
  simp [groupsMet]

lemma mem_leftCoords {N h A : ℕ} (hA : 0 < A) {B : Fin h → Finset (Fin N)}
    {u : Finset (Fin N)} {j : Fin (leftoverSet hA B).card} :
    j ∈ leftCoords hA B u ↔ leftEmb hA B j ∈ u := by
  simp [leftCoords]

lemma leftEmb_mem_leftImage_iff {N h A : ℕ} (hA : 0 < A)
    {B : Fin h → Finset (Fin N)}
    {Z : Finset (Fin (leftoverSet hA B).card)}
    {j : Fin (leftoverSet hA B).card} :
    leftEmb hA B j ∈ leftImage hA B Z ↔ j ∈ Z := by
  constructor
  · intro hj
    obtain ⟨j', hj', heq⟩ := mem_image.mp hj
    exact (leftEmb_injective hA heq) ▸ hj'
  · intro hj
    exact mem_image.mpr ⟨j, hj, rfl⟩

lemma mem_leftover_or_group {N h A : ℕ} (hA : 0 < A)
    {B : Fin h → Finset (Fin N)} (x : Fin N) :
    x ∈ leftoverSet hA B ∨ ∃ ℓ, x ∈ flatGroup hA B ℓ := by
  by_cases hx : x ∈ leftoverSet hA B
  · exact Or.inl hx
  · have hxU : x ∈ leftoverSet hA B ∪ univ.biUnion (flatGroup (N := N) hA B) := by
      rw [leftover_union_groups]; exact mem_univ _
    rcases mem_union.mp hxU with hxL | hxG
    · exact (hx hxL).elim
    · obtain ⟨ℓ, -, hxℓ⟩ := mem_biUnion.mp hxG
      exact Or.inr ⟨ℓ, hxℓ⟩

lemma subset_assembled_iff {N h A : ℕ} (hA : 0 < A)
    {B : Fin h → Finset (Fin N)} (hB : IsBlockPartition B)
    {u : Finset (Fin N)}
    {Y : Finset (Fin (groupCount A B))}
    {Z : Finset (Fin (leftoverSet hA B).card)} :
    u ⊆ assembled hA B Y Z ↔
      groupsMet hA B u ⊆ Y ∧ leftCoords hA B u ⊆ Z := by
  constructor
  · intro hu
    constructor
    · intro ℓ hℓ
      exact group_meets_iff hA hB hu ℓ ((mem_groupsMet hA).mp hℓ)
    · intro j hj
      have hx : leftEmb hA B j ∈ u := (mem_leftCoords hA).mp hj
      have hxA : leftEmb hA B j ∈ assembled hA B Y Z := hu hx
      rcases mem_union.mp hxA with hxY | hxL
      · obtain ⟨ℓ, -, hxℓ⟩ := mem_biUnion.mp hxY
        exact ((mem_sdiff.mp (leftEmb_mem hA j)).2
          (mem_biUnion.mpr ⟨ℓ, mem_univ _, hxℓ⟩)).elim
      · exact (leftEmb_mem_leftImage_iff hA).mp hxL
  · intro ⟨hG, hL⟩ x hx
    rcases mem_leftover_or_group hA x with hxL | ⟨ℓ, hxℓ⟩
    · obtain ⟨j, hj⟩ := exists_leftEmb hA hxL
      have hjc : j ∈ leftCoords hA B u := (mem_leftCoords hA).mpr (hj ▸ hx)
      have : leftEmb hA B j ∈ leftImage hA B Z :=
        (leftEmb_mem_leftImage_iff hA).mpr (hL hjc)
      exact mem_union_right _ (hj ▸ this)
    · have hmeet : (u ∩ flatGroup hA B ℓ).Nonempty := ⟨x, mem_inter.mpr ⟨hx, hxℓ⟩⟩
      have hℓ : ℓ ∈ Y := hG ((mem_groupsMet hA).mpr hmeet)
      exact mem_union_left _ (mem_biUnion.mpr ⟨ℓ, hℓ, hxℓ⟩)

lemma sum_ite_superset_neg_one {m : ℕ} (G : Finset (Fin m)) :
    ∑ Y ∈ (univ : Finset (Fin m)).powerset,
        (if G ⊆ Y then ((-1 : ZMod 3) ^ Y.card) else 0) =
      if G = univ then ((-1 : ZMod 3) ^ G.card) else 0 := by
  classical
  by_cases hG : G = univ
  · subst hG
    have honly : ∀ Y ∈ (univ : Finset (Fin m)).powerset,
        (if (univ : Finset (Fin m)) ⊆ Y then ((-1 : ZMod 3) ^ Y.card) else 0) =
          if Y = univ then ((-1 : ZMod 3) ^ Y.card) else 0 := by
      intro Y hY
      have hYu : Y ⊆ univ := mem_powerset.mp hY
      by_cases heq : Y = univ
      · subst heq; simp
      · have : ¬ univ ⊆ Y := fun h => heq (Subset.antisymm hYu h)
        simp [this, heq]
    rw [sum_congr rfl honly, sum_ite_eq']
    simp
  · have hfree : (univ : Finset (Fin m)) \ G ≠ ∅ := by
      intro hempty
      exact hG (Subset.antisymm (subset_univ _) (sdiff_eq_empty_iff_subset.mp hempty))
    have hbij :
        ∑ Y ∈ (univ : Finset (Fin m)).powerset,
            (if G ⊆ Y then ((-1 : ZMod 3) ^ Y.card) else 0) =
          ∑ W ∈ ((univ : Finset (Fin m)) \ G).powerset,
            ((-1 : ZMod 3) ^ (G.card + W.card)) := by
      rw [← sum_filter]
      refine sum_bij (fun Y _ => Y \ G) ?_ ?_ ?_ ?_
      · intro Y hY
        have hGY : G ⊆ Y := (mem_filter.mp hY).2
        have hYu : Y ⊆ univ := mem_powerset.mp (mem_filter.mp hY).1
        exact mem_powerset.mpr (sdiff_subset_sdiff hYu (Subset.refl G))
      · intro Y hY Y' hY' heq
        have hGY : G ⊆ Y := (mem_filter.mp hY).2
        have hGY' : G ⊆ Y' := (mem_filter.mp hY').2
        have := congrArg (fun W => W ∪ G) heq
        simpa [sdiff_union_of_subset hGY, sdiff_union_of_subset hGY'] using this
      · intro W hW
        refine ⟨W ∪ G, ?_, ?_⟩
        · refine mem_filter.mpr ⟨mem_powerset.mpr ?_, subset_union_right⟩
          exact union_subset (Subset.trans (mem_powerset.mp hW) sdiff_subset) (subset_univ _)
        · have hdisj : Disjoint G W :=
            (disjoint_of_subset_left (mem_powerset.mp hW) sdiff_disjoint).symm
          rw [union_comm]
          exact union_sdiff_cancel_left hdisj
      · intro Y hY
        have hGY : G ⊆ Y := (mem_filter.mp hY).2
        have hcard : (Y \ G).card = Y.card - G.card := by
          rw [card_sdiff, inter_eq_left.mpr hGY]
        have hYcard : G.card + (Y \ G).card = Y.card := by
          rw [hcard, Nat.add_sub_of_le (card_le_card hGY)]
        simp [hYcard]
    have hfactor :
        ∑ W ∈ ((univ : Finset (Fin m)) \ G).powerset,
            ((-1 : ZMod 3) ^ (G.card + W.card)) =
          ((-1 : ZMod 3) ^ G.card) *
            ∑ W ∈ ((univ : Finset (Fin m)) \ G).powerset,
              ((-1 : ZMod 3) ^ W.card) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro W _
      rw [pow_add]
    rw [hbij, hfactor, sum_neg_one_pow_powerset, ite_eq_right hfree, mul_zero, ite_eq_right hG]

lemma sum_superset_diff_neg_one {R : ℕ} {s t : Finset (Fin R)} (hts : t ⊆ s) :
    ∑ u ∈ s.powerset,
        (if t ⊆ u then ((-1 : ZMod 3) ^ (s.card - u.card)) else 0) =
      if t = s then 1 else 0 := by
  classical
  have hbij :
      ∑ u ∈ s.powerset,
          (if t ⊆ u then ((-1 : ZMod 3) ^ (s.card - u.card)) else 0) =
        ∑ W ∈ (s \ t).powerset,
          ((-1 : ZMod 3) ^ ((s \ t).card - W.card)) := by
    rw [← sum_filter]
    refine sum_bij (fun u _ => u \ t) ?_ ?_ ?_ ?_
    · intro u hu
      have htu : t ⊆ u := (mem_filter.mp hu).2
      have hus : u ⊆ s := mem_powerset.mp (mem_filter.mp hu).1
      exact mem_powerset.mpr (sdiff_subset_sdiff hus (Subset.refl t))
    · intro u hu u' hu' heq
      have htu : t ⊆ u := (mem_filter.mp hu).2
      have htu' : t ⊆ u' := (mem_filter.mp hu').2
      have := congrArg (fun W => W ∪ t) heq
      simpa [sdiff_union_of_subset htu, sdiff_union_of_subset htu'] using this
    · intro W hW
      refine ⟨W ∪ t, ?_, ?_⟩
      · refine mem_filter.mpr ⟨mem_powerset.mpr ?_, subset_union_right⟩
        exact union_subset (Subset.trans (mem_powerset.mp hW) sdiff_subset) hts
      · have hdisj : Disjoint t W :=
          (disjoint_of_subset_left (mem_powerset.mp hW) sdiff_disjoint).symm
        rw [union_comm]
        exact union_sdiff_cancel_left hdisj
    · intro u hu
      have htu : t ⊆ u := (mem_filter.mp hu).2
      have hus : u ⊆ s := mem_powerset.mp (mem_filter.mp hu).1
      have hucard : (u \ t).card = u.card - t.card := by
        rw [card_sdiff, inter_eq_left.mpr htu]
      have hscard : (s \ t).card = s.card - t.card := by
        rw [card_sdiff, inter_eq_left.mpr hts]
      have hsub : s.card - u.card = (s \ t).card - (u \ t).card := by
        rw [hscard, hucard]
        have hu_le : u.card ≤ s.card := card_le_card hus
        have ht_le : t.card ≤ u.card := card_le_card htu
        omega
      simp [hsub]
  rw [hbij]
  have hsum :
      ∑ W ∈ (s \ t).powerset,
          ((-1 : ZMod 3) ^ ((s \ t).card - W.card)) =
        ((-1 : ZMod 3) ^ (s \ t).card) *
          ∑ W ∈ (s \ t).powerset, ((-1 : ZMod 3) ^ W.card) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro W hW
    have hle : W.card ≤ (s \ t).card := card_le_card (mem_powerset.mp hW)
    have hiff : Even ((s \ t).card - W.card) ↔ Even ((s \ t).card + W.card) := by
      constructor
      · intro he
        rw [Nat.even_iff] at he ⊢
        omega
      · intro he
        rw [Nat.even_iff] at he ⊢
        omega
    have : ((-1 : ZMod 3) ^ ((s \ t).card - W.card)) =
        (-1 : ZMod 3) ^ ((s \ t).card + W.card) :=
      neg_one_pow_congr hiff
    rw [this, pow_add]
  rw [hsum, sum_neg_one_pow_powerset]
  by_cases heq : t = s
  · subst heq; simp
  · have hne : s \ t ≠ ∅ := by
      intro hempty
      exact heq (Subset.antisymm hts (sdiff_eq_empty_iff_subset.mp hempty))
    simp [heq, hne]

lemma inner_contract_sum {N h A : ℕ} (hA : 0 < A)
    {B : Fin h → Finset (Fin N)} (hB : IsBlockPartition B)
    (u : Finset (Fin N)) (Z : Finset (Fin (leftoverSet hA B).card)) :
    ∑ Y ∈ (univ : Finset (Fin (groupCount A B))).powerset,
        (if u ⊆ assembled hA B Y Z then ((-1 : ZMod 3) ^ Y.card) else 0) =
      if groupsMet hA B u = univ ∧ leftCoords hA B u ⊆ Z then
        ((-1 : ZMod 3) ^ groupCount A B) else 0 := by
  classical
  have hrew : ∀ Y ∈ (univ : Finset (Fin (groupCount A B))).powerset,
      (if u ⊆ assembled hA B Y Z then ((-1 : ZMod 3) ^ Y.card) else 0) =
        if leftCoords hA B u ⊆ Z then
          (if groupsMet hA B u ⊆ Y then ((-1 : ZMod 3) ^ Y.card) else 0)
        else 0 := by
    intro Y _
    by_cases hL : leftCoords hA B u ⊆ Z
    · by_cases hG : groupsMet hA B u ⊆ Y
      · have : u ⊆ assembled hA B Y Z := (subset_assembled_iff hA hB).mpr ⟨hG, hL⟩
        simp [this, hL, hG]
      · have : ¬ u ⊆ assembled hA B Y Z := by
          intro hu
          exact hG ((subset_assembled_iff hA hB).mp hu).1
        simp [this, hL, hG]
    · have : ¬ u ⊆ assembled hA B Y Z := by
        intro hu
        exact hL ((subset_assembled_iff hA hB).mp hu).2
      simp [this, hL]
  rw [sum_congr rfl hrew]
  by_cases hL : leftCoords hA B u ⊆ Z
  · simp only [hL, ↓reduceIte]
    rw [sum_ite_superset_neg_one]
    by_cases hG : groupsMet hA B u = univ
    · have hcard : (groupsMet hA B u).card = groupCount A B := by
        rw [hG, card_univ, Fintype.card_fin]
      simp [hG]
    · simp [hG]
  · simp [hL]

lemma bpEval_eq_sum_univ {N D : ℕ} (P : BoolPoly N D) (V : Finset (Fin N)) :
    bpEval P (indicator V) =
      ∑ u ∈ (univ : Finset (Fin N)).powerset,
        (if u ⊆ V then P.coeff u else 0) := by
  rw [bpEval_indicator]
  have hsub : V.powerset = (univ : Finset (Fin N)).powerset.filter (fun u => u ⊆ V) := by
    ext u; simp
  rw [hsub, sum_filter]

lemma contractEval_eq_full {N h A D : ℕ} (hA : 0 < A)
    {B : Fin h → Finset (Fin N)} (hB : IsBlockPartition B)
    (P : BoolPoly N D) (Z : Finset (Fin (leftoverSet hA B).card)) :
    contractEval hA B P Z =
      ∑ u ∈ (univ : Finset (Fin N)).powerset,
        (if groupsMet hA B u = univ ∧ leftCoords hA B u ⊆ Z then
          ((-1 : ZMod 3) ^ groupCount A B) * P.coeff u else 0) := by
  classical
  unfold contractEval
  have hexpand : ∀ Y ∈ (univ : Finset (Fin (groupCount A B))).powerset,
      ((-1 : ZMod 3) ^ Y.card) * bpEval P (indicator (assembled hA B Y Z)) =
        ∑ u ∈ (univ : Finset (Fin N)).powerset,
          ((-1 : ZMod 3) ^ Y.card) *
            (if u ⊆ assembled hA B Y Z then P.coeff u else 0) := by
    intro Y _
    rw [bpEval_eq_sum_univ, mul_sum]
  rw [sum_congr rfl hexpand, sum_comm]
  apply sum_congr rfl
  intro u _
  have hfactor :
      ∑ Y ∈ (univ : Finset (Fin (groupCount A B))).powerset,
          ((-1 : ZMod 3) ^ Y.card) *
            (if u ⊆ assembled hA B Y Z then P.coeff u else 0) =
        P.coeff u *
          ∑ Y ∈ (univ : Finset (Fin (groupCount A B))).powerset,
            (if u ⊆ assembled hA B Y Z then ((-1 : ZMod 3) ^ Y.card) else 0) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro Y _
    split_ifs <;> ring
  rw [hfactor, inner_contract_sum hA hB]
  split_ifs <;> ring

lemma mobius_contract_eq {N h A D : ℕ} (hA : 0 < A)
    {B : Fin h → Finset (Fin N)} (hB : IsBlockPartition B)
    (P : BoolPoly N D) (s : Finset (Fin (leftoverSet hA B).card)) :
    mobiusCoeff (contractEval hA B P) s =
      ∑ u ∈ (univ : Finset (Fin N)).powerset,
        (if groupsMet hA B u = univ ∧ leftCoords hA B u = s then
          ((-1 : ZMod 3) ^ groupCount A B) * P.coeff u else 0) := by
  classical
  unfold mobiusCoeff
  have hexpand : ∀ t ∈ s.powerset,
      ((-1 : ZMod 3) ^ (s.card - t.card)) * contractEval hA B P t =
        ∑ u ∈ (univ : Finset (Fin N)).powerset,
          ((-1 : ZMod 3) ^ (s.card - t.card)) *
            (if groupsMet hA B u = univ ∧ leftCoords hA B u ⊆ t then
              ((-1 : ZMod 3) ^ groupCount A B) * P.coeff u else 0) := by
    intro t _
    rw [contractEval_eq_full hA hB, mul_sum]
  rw [sum_congr rfl hexpand, sum_comm]
  apply sum_congr rfl
  intro u _
  by_cases hG : groupsMet hA B u = univ
  · by_cases hLs : leftCoords hA B u ⊆ s
    · have hinner :
          ∑ t ∈ s.powerset,
              ((-1 : ZMod 3) ^ (s.card - t.card)) *
                (if groupsMet hA B u = univ ∧ leftCoords hA B u ⊆ t then
                  ((-1 : ZMod 3) ^ groupCount A B) * P.coeff u else 0) =
            (((-1 : ZMod 3) ^ groupCount A B) * P.coeff u) *
              ∑ t ∈ s.powerset,
                (if leftCoords hA B u ⊆ t then
                  ((-1 : ZMod 3) ^ (s.card - t.card)) else 0) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro t _
        by_cases ht : leftCoords hA B u ⊆ t
        · simp [hG, ht]; ring
        · simp [hG, ht]
      rw [hinner, sum_superset_diff_neg_one hLs]
      by_cases heq : leftCoords hA B u = s
      · simp [hG, heq]
      · simp [hG, heq]
    · have hzero : ∀ t ∈ s.powerset,
          ((-1 : ZMod 3) ^ (s.card - t.card)) *
            (if groupsMet hA B u = univ ∧ leftCoords hA B u ⊆ t then
              ((-1 : ZMod 3) ^ groupCount A B) * P.coeff u else 0) = 0 := by
        intro t ht
        have : ¬ leftCoords hA B u ⊆ t := by
          intro hsub
          exact hLs (hsub.trans (mem_powerset.mp ht))
        simp [hG, this]
      rw [sum_congr rfl hzero, sum_const_zero]
      have : leftCoords hA B u ≠ s := fun heq => hLs (heq ▸ Subset.refl _)
      simp [hG, this]
  · have hzero : ∀ t ∈ s.powerset,
        ((-1 : ZMod 3) ^ (s.card - t.card)) *
          (if groupsMet hA B u = univ ∧ leftCoords hA B u ⊆ t then
            ((-1 : ZMod 3) ^ groupCount A B) * P.coeff u else 0) = 0 := by
      intro t _
      simp [hG]
    rw [sum_congr rfl hzero, sum_const_zero]
    simp [hG]

lemma leftCoords_image {N h A : ℕ} (hA : 0 < A)
    {B : Fin h → Finset (Fin N)} (u : Finset (Fin N)) :
    (leftCoords hA B u).image (leftEmb hA B) = u ∩ leftoverSet hA B := by
  ext x
  constructor
  · intro hx
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
    exact mem_inter.mpr ⟨(mem_leftCoords hA).mp hj, leftEmb_mem hA j⟩
  · intro hx
    have hxL : x ∈ leftoverSet hA B := (mem_inter.mp hx).2
    obtain ⟨j, hj⟩ := exists_leftEmb hA hxL
    refine mem_image.mpr ⟨j, ?_, hj⟩
    exact (mem_leftCoords hA).mpr (hj ▸ (mem_inter.mp hx).1)

lemma card_left_inter {N h A : ℕ} (hA : 0 < A)
    {B : Fin h → Finset (Fin N)} (u : Finset (Fin N)) :
    (u ∩ leftoverSet hA B).card = (leftCoords hA B u).card := by
  rw [← leftCoords_image hA u, card_image_of_injective _ (leftEmb_injective hA)]

lemma groups_union_eq_compl_leftover {N h A : ℕ} (hA : 0 < A)
    {B : Fin h → Finset (Fin N)} :
    univ.biUnion (flatGroup (N := N) hA B) = univ \ leftoverSet hA B := by
  ext x
  constructor
  · intro hx
    refine mem_sdiff.mpr ⟨mem_univ _, ?_⟩
    intro hxL
    exact (mem_sdiff.mp hxL).2 hx
  · intro hx
    have hxU : x ∈ leftoverSet hA B ∪ univ.biUnion (flatGroup (N := N) hA B) := by
      rw [leftover_union_groups]; exact mem_univ _
    rcases mem_union.mp hxU with hxL | hxG
    · exact ((mem_sdiff.mp hx).2 hxL).elim
    · exact hxG

lemma card_groups_inter {N h A : ℕ} (hA : 0 < A)
    {B : Fin h → Finset (Fin N)} (hB : IsBlockPartition B)
    (u : Finset (Fin N)) :
    (u ∩ univ.biUnion (flatGroup (N := N) hA B)).card =
      ∑ ℓ : Fin (groupCount A B), (u ∩ flatGroup hA B ℓ).card := by
  have hdisj : ∀ ℓ ∈ (univ : Finset (Fin (groupCount A B))),
      ∀ ℓ' ∈ univ, ℓ ≠ ℓ' →
        Disjoint (u ∩ flatGroup hA B ℓ) (u ∩ flatGroup hA B ℓ') := by
    intro ℓ _ ℓ' _ hne
    exact Disjoint.mono inter_subset_right inter_subset_right
      (flatGroup_disjoint hA hB hne)
  have hunion : u ∩ univ.biUnion (flatGroup (N := N) hA B) =
      univ.biUnion (fun ℓ => u ∩ flatGroup hA B ℓ) := by
    ext x
    simp only [mem_inter, mem_biUnion, mem_univ, true_and]
    constructor
    · rintro ⟨hx, ℓ, hxℓ⟩
      exact ⟨ℓ, hx, hxℓ⟩
    · rintro ⟨ℓ, hx, hxℓ⟩
      exact ⟨hx, ℓ, hxℓ⟩
  rw [hunion, card_biUnion hdisj]

lemma card_ge_of_meets_all_groups {N h A : ℕ} (hA : 0 < A)
    {B : Fin h → Finset (Fin N)} (hB : IsBlockPartition B)
    {u : Finset (Fin N)} (hG : groupsMet hA B u = univ) :
    groupCount A B ≤ (u ∩ univ.biUnion (flatGroup (N := N) hA B)).card := by
  rw [card_groups_inter hA hB]
  have hpos : ∀ ℓ : Fin (groupCount A B), 1 ≤ (u ∩ flatGroup hA B ℓ).card := by
    intro ℓ
    have : ℓ ∈ groupsMet hA B u := by rw [hG]; exact mem_univ _
    exact card_pos.mpr ((mem_groupsMet hA).mp this)
  calc groupCount A B
      = ∑ _ℓ : Fin (groupCount A B), 1 := by simp
    _ ≤ ∑ ℓ : Fin (groupCount A B), (u ∩ flatGroup hA B ℓ).card :=
        sum_le_sum (fun ℓ _ => hpos ℓ)

lemma card_ge_of_full_support {N h A : ℕ} (hA : 0 < A)
    {B : Fin h → Finset (Fin N)} (hB : IsBlockPartition B)
    {u : Finset (Fin N)} {s : Finset (Fin (leftoverSet hA B).card)}
    (hG : groupsMet hA B u = univ) (hL : leftCoords hA B u = s) :
    groupCount A B + s.card ≤ u.card := by
  have hsplit : (u ∩ leftoverSet hA B).card +
      (u ∩ univ.biUnion (flatGroup (N := N) hA B)).card = u.card := by
    have hdisj : Disjoint (u ∩ leftoverSet hA B)
        (u ∩ univ.biUnion (flatGroup (N := N) hA B)) := by
      rw [disjoint_left]
      intro x hxL hxG
      exact (mem_sdiff.mp (mem_inter.mp hxL).2).2 (mem_inter.mp hxG).2
    have hunion : (u ∩ leftoverSet hA B) ∪
        (u ∩ univ.biUnion (flatGroup (N := N) hA B)) = u := by
      ext x
      constructor
      · intro hx
        rcases mem_union.mp hx with hx | hx
        · exact (mem_inter.mp hx).1
        · exact (mem_inter.mp hx).1
      · intro hx
        by_cases hxL : x ∈ leftoverSet hA B
        · exact mem_union_left _ (mem_inter.mpr ⟨hx, hxL⟩)
        · have : x ∈ univ.biUnion (flatGroup (N := N) hA B) := by
            rw [groups_union_eq_compl_leftover hA]
            exact mem_sdiff.mpr ⟨mem_univ _, hxL⟩
          exact mem_union_right _ (mem_inter.mpr ⟨hx, this⟩)
    rw [← card_union_of_disjoint hdisj, hunion]
  have hleft : (u ∩ leftoverSet hA B).card = s.card := by
    rw [card_left_inter hA, hL]
  have hgrp := card_ge_of_meets_all_groups hA hB hG
  omega

lemma mobius_contract_eq_zero_of_card_gt {N h A D : ℕ} (hA : 0 < A)
    {B : Fin h → Finset (Fin N)} (hB : IsBlockPartition B)
    (P : BoolPoly N D) (hL : groupCount A B ≤ D)
    {s : Finset (Fin (leftoverSet hA B).card)}
    (hs : D - groupCount A B < s.card) :
    mobiusCoeff (contractEval hA B P) s = 0 := by
  classical
  rw [mobius_contract_eq hA hB]
  apply sum_eq_zero
  intro u _
  by_cases hsupp : groupsMet hA B u = univ ∧ leftCoords hA B u = s
  · have hcard : groupCount A B + s.card ≤ u.card :=
      card_ge_of_full_support hA hB hsupp.1 hsupp.2
    have hgt : D < u.card := by
      have : D < groupCount A B + s.card := by omega
      omega
    simp [hsupp, P.deg_le u hgt]
  · simp [hsupp]

/-- Contracted origin separator on the leftover bits, of degree `D - L`. -/
noncomputable def contractPoly {N h A D : ℕ} (hA : 0 < A)
    {B : Fin h → Finset (Fin N)} (hB : IsBlockPartition B)
    (P : BoolPoly N D) (hL : groupCount A B ≤ D) :
    BoolPoly (leftoverSet hA B).card (D - groupCount A B) where
  coeff := mobiusCoeff (contractEval hA B P)
  deg_le := fun _s hs => mobius_contract_eq_zero_of_card_gt hA hB P hL hs

lemma bpEval_contractPoly {N h A D : ℕ} (hA : 0 < A)
    {B : Fin h → Finset (Fin N)} (hB : IsBlockPartition B)
    (P : BoolPoly N D) (hL : groupCount A B ≤ D)
    (Z : Finset (Fin (leftoverSet hA B).card)) :
    bpEval (contractPoly hA hB P hL) (indicator Z) = contractEval hA B P Z := by
  rw [bpEval_indicator]
  exact sum_mobiusCoeff (contractEval hA B P) Z

lemma assembled_left_empty {N h A : ℕ} (hA : 0 < A)
    {B : Fin h → Finset (Fin N)} (Y : Finset (Fin (groupCount A B))) :
    assembled hA B Y ∅ = Y.biUnion (flatGroup hA B) := by
  simp [assembled, leftImage]

lemma contractEval_empty_of_sep {N h a k D : ℕ}
    (q : Poly (ZMod 2) (Fin N) a) (P : BoolPoly N D) (hsep : OriginSep P q)
    {B : Fin h → Finset (Fin N)} (hB : IsBlockPartition B)
    (hinv : BlockInvariant q B) (ha : a < 2 ^ k) :
    contractEval (A := 2 ^ k) (Nat.pow_pos (by decide : 0 < 2)) B P ∅ = 1 := by
  let A := 2 ^ k
  have hA : 0 < A := Nat.pow_pos (by decide)
  refine contractEval_empty (P := P) hA hsep.1 ?_
  intro Y hY
  have hne : assembled hA B Y ∅ ≠ ∅ := by
    obtain ⟨ℓ, hℓ⟩ := nonempty_of_ne_empty hY
    have hpos : 0 < (flatGroup hA B ℓ).card := by
      rw [flatGroup_card hA ℓ]; exact hA
    obtain ⟨x, hx⟩ := card_pos.mp hpos
    intro hempty
    have : x ∈ assembled hA B Y ∅ := by
      rw [assembled_left_empty]
      exact mem_biUnion.mpr ⟨ℓ, hℓ, hx⟩
    simp [hempty] at this
  have hind : indicator (assembled hA B Y ∅) ≠ 0 := by
    obtain ⟨x, hx⟩ := nonempty_of_ne_empty hne
    intro h0
    have := congrFun h0 x
    simp [indicator, hx] at this
  have hq0 : eval q (assembled hA B Y ∅) = 0 := by
    rw [assembled_left_empty]
    exact eval_groupUnion_eq_zero q hB hinv ha Y
  apply hsep.2 _ hind
  rwa [bSupp_indicator]

lemma originSep_contract {N h a k D : ℕ}
    (q : Poly (ZMod 2) (Fin N) a) (P : BoolPoly N D) (hsep : OriginSep P q)
    {B : Fin h → Finset (Fin N)} (hB : IsBlockPartition B)
    (hinv : BlockInvariant q B) (ha : a < 2 ^ k)
    (hL : groupCount (2 ^ k) B ≤ D) :
    OriginSep
      (contractPoly (A := 2 ^ k) (Nat.pow_pos (by decide : 0 < 2)) hB P hL)
      (pullPoly (leftEmbedding (A := 2 ^ k) (Nat.pow_pos (by decide : 0 < 2)) B) q) := by
  let A := 2 ^ k
  have hA : 0 < A := Nat.pow_pos (by decide)
  constructor
  · have h0 : indicator (∅ : Finset (Fin (leftoverSet hA B).card)) = 0 := by
      ext i; simp [indicator]
    rw [← h0, bpEval_contractPoly]
    exact contractEval_empty_of_sep q P hsep hB hinv ha
  · intro x hx hq
    have hZ : bSupp x ≠ ∅ := by
      intro hempty
      apply hx
      funext i
      have : ¬ x i ≠ 0 := by
        rw [← mem_bSupp]
        simp [hempty]
      simpa using this
    have hqL : eval q (leftImage hA B (bSupp x)) = 0 := by
      have : leftImage hA B (bSupp x) = (bSupp x).map (leftEmbedding hA B) := by
        ext y
        simp [leftImage, leftEmbedding, Finset.mem_map]
      rw [this, ← eval_pullPoly]
      exact hq
    have hcontr : contractEval hA B P (bSupp x) = 0 :=
      contractEval_eq_zero_of_left q P hsep hB hinv ha hZ hqL
    have hind : indicator (bSupp x) = x := by
      ext i
      by_cases hi : x i = 0
      · simp [indicator, mem_bSupp, hi]
      · have : x i = 1 := zmod2_eq_one_of_ne_zero hi
        simp [indicator, mem_bSupp, this]
    rw [← hind, bpEval_contractPoly, hcontr]

/-! ## Restriction to a coordinate subset -/

noncomputable def restrictBlocks {M N h : ℕ} (ι : Fin M ↪ Fin N)
    (B : Fin h → Finset (Fin N)) : Fin h → Finset (Fin M) :=
  fun i => univ.filter fun j => ι j ∈ B i

lemma mem_restrictBlocks {M N h : ℕ} {ι : Fin M ↪ Fin N}
    {B : Fin h → Finset (Fin N)} {i : Fin h} {j : Fin M} :
    j ∈ restrictBlocks ι B i ↔ ι j ∈ B i := by
  simp [restrictBlocks]

lemma isBlockPartition_restrict {M N h : ℕ} (ι : Fin M ↪ Fin N)
    {B : Fin h → Finset (Fin N)} (hB : IsBlockPartition B) :
    IsBlockPartition (restrictBlocks ι B) := by
  constructor
  · intro i i' hne
    rw [disjoint_left]
    intro j hj hj'
    exact disjoint_left.mp (hB.1 i i' hne)
      ((mem_restrictBlocks).mp hj) ((mem_restrictBlocks).mp hj')
  · intro j
    obtain ⟨i, hi⟩ := hB.2 (ι j)
    exact ⟨i, (mem_restrictBlocks).mpr hi⟩

lemma map_inter_restrict {M N h : ℕ} (ι : Fin M ↪ Fin N)
    {B : Fin h → Finset (Fin N)} (V : Finset (Fin M)) (i : Fin h) :
    (V.map ι) ∩ B i = (V ∩ restrictBlocks ι B i).map ι := by
  ext x
  constructor
  · intro hx
    have hxV : x ∈ V.map ι := (mem_inter.mp hx).1
    have hxB : x ∈ B i := (mem_inter.mp hx).2
    obtain ⟨j, hj, rfl⟩ := mem_map.mp hxV
    exact mem_map.mpr ⟨j, mem_inter.mpr ⟨hj, (mem_restrictBlocks).mpr hxB⟩, rfl⟩
  · intro hx
    obtain ⟨j, hj, rfl⟩ := mem_map.mp hx
    exact mem_inter.mpr ⟨mem_map.mpr ⟨j, (mem_inter.mp hj).1, rfl⟩,
      (mem_restrictBlocks).mp (mem_inter.mp hj).2⟩

lemma blockInvariant_pull {M N h a : ℕ} (ι : Fin M ↪ Fin N)
    (q : Poly (ZMod 2) (Fin N) a) {B : Fin h → Finset (Fin N)}
    (hinv : BlockInvariant q B) :
    BlockInvariant (pullPoly ι q) (restrictBlocks ι B) := by
  intro V W hcard
  rw [eval_pullPoly, eval_pullPoly]
  apply hinv
  intro i
  rw [map_inter_restrict, map_inter_restrict, card_map, card_map, hcard i]

/-! ## Sharp `h ≤ 3` cap -/

lemma bpEval_degree_zero {M : ℕ} (P : BoolPoly M 0) (x : Fin M → ZMod 2) :
    bpEval P x = P.coeff ∅ := by
  unfold bpEval
  have hmem : (∅ : Finset (Fin M)) ∈ (bSupp x).powerset := by simp
  rw [← sum_erase_add _ _ hmem]
  have hrest : ∑ t ∈ (bSupp x).powerset.erase ∅, P.coeff t = 0 := by
    apply sum_eq_zero
    intro t ht
    have hne : t ≠ ∅ := (mem_erase.mp ht).1
    have hpos : 0 < t.card := card_pos.mpr (nonempty_of_ne_empty hne)
    exact P.deg_le t hpos
  rw [hrest, zero_add]

lemma no_degree_zero_originSep {M a : ℕ} (hM : 0 < M) (ha : a < M)
    (q : Poly (ZMod 2) (Fin M) a) (P : BoolPoly M 0) (hsep : OriginSep P q) :
    False := by
  have hconst : P.coeff ∅ = 1 := by
    rw [← bpEval_degree_zero P 0]
    exact hsep.1
  refine no_or_of_degree_lt hM ha q ?_
  intro V hV hq
  have hind : indicator V ≠ 0 := by
    obtain ⟨x, hx⟩ := hV
    intro h0
    have := congrFun h0 x
    simp [indicator, hx] at this
  have hP0 : bpEval P (indicator V) = 0 := by
    apply hsep.2 _ hind
    rwa [bSupp_indicator]
  rw [bpEval_degree_zero, hconst] at hP0
  exact one_ne_zero hP0

noncomputable def castEmb {M M' : ℕ} (h : M = M') : Fin M ↪ Fin M' :=
  (Fin.castOrderIso h).toEquiv.toEmbedding

lemma leftover_card_cases {A R h : ℕ} (hA : 0 < A) (hh : h ≤ 3)
    (hR : R ≤ h * (A - 1)) (hmod : R % A = 0) :
    R = 0 ∨ R = A ∨ R = 2 * A := by
  have hlt : R < 3 * A := by
    have hle : h * (A - 1) ≤ 3 * (A - 1) := Nat.mul_le_mul_right _ hh
    have : 3 * (A - 1) < 3 * A := by omega
    omega
  have hdiv : R / A < 3 := Nat.div_lt_of_lt_mul (by rwa [mul_comm] at hlt)
  have hdecomp : A * (R / A) + R % A = R := Nat.div_add_mod R A
  rw [hmod, add_zero] at hdecomp
  have hquot : R / A = 0 ∨ R / A = 1 ∨ R / A = 2 := by
    have hle : R / A ≤ 2 := Nat.le_of_lt_succ hdiv
    by_cases h0 : R / A = 0
    · exact Or.inl h0
    · have hpos : 1 ≤ R / A := Nat.succ_le_of_lt (Nat.pos_of_ne_zero h0)
      by_cases h1 : R / A = 1
      · exact Or.inr (Or.inl h1)
      · have h2le : 2 ≤ R / A :=
          Nat.succ_le_of_lt (lt_of_le_of_ne hpos (Ne.symm h1))
        exact Or.inr (Or.inr (le_antisymm hle h2le))
  rcases hquot with h0 | h1 | h2
  · left; rw [← hdecomp, h0, mul_zero]
  · right; left; rw [← hdecomp, h1, mul_one]
  · right; right; rw [← hdecomp, h2, mul_comm]

/-- If `N = A * (D + 1)` with `A = 2^k` and `h ≤ 3`, an origin separator
of degree `D` cannot exist. -/
lemma sharp_contradiction {N h a k D : ℕ}
    (q : Poly (ZMod 2) (Fin N) a) (P : BoolPoly N D) (hsep : OriginSep P q)
    {B : Fin h → Finset (Fin N)} (hB : IsBlockPartition B)
    (hinv : BlockInvariant q B) (ha : a < 2 ^ k) (hh : h ≤ 3)
    (hN : N = 2 ^ k * (D + 1)) : False := by
  classical
  let A := 2 ^ k
  have hA : 0 < A := Nat.pow_pos (by decide)
  have hL : groupCount A B ≤ D := groupCount_le_degree q P hsep hB hinv ha
  have hcard := card_eq_groups_add_leftover (N := N) hA hB
  have hRle := leftover_card_le (N := N) hA hB
  have hR : (leftoverSet hA B).card = A * (D + 1 - groupCount A B) := by
    have hNA : N = A * (D + 1) := by simpa [A] using hN
    have hmul : A * groupCount A B ≤ A * (D + 1) :=
      Nat.mul_le_mul_left A (by omega)
    have : (leftoverSet hA B).card = A * (D + 1) - A * groupCount A B := by
      omega
    rw [this, ← Nat.mul_sub_left_distrib]
  have hmod : (leftoverSet hA B).card % A = 0 := by
    rw [hR, Nat.mul_mod_right]
  have hcases := leftover_card_cases hA hh hRle hmod
  rcases hcases with h0 | hAeq | h2A
  · have : D + 1 - groupCount A B = 0 := by
      have := hR
      rw [h0] at this
      have hmul0 : A * (D + 1 - groupCount A B) = 0 := this.symm
      exact (Nat.mul_eq_zero.mp hmul0).resolve_left (Nat.pos_iff_ne_zero.mp hA)
    omega
  · -- degree-0 separator on `A` leftover bits
    have hdeg : D - groupCount A B = 0 := by
      have : D + 1 - groupCount A B = 1 := by
        have := hR
        rw [hAeq] at this
        exact Nat.eq_of_mul_eq_mul_left hA (by simpa using this.symm)
      omega
    let qL := pullPoly (leftEmbedding hA B) q
    let PL0 : BoolPoly (leftoverSet hA B).card 0 :=
      { coeff := (contractPoly hA hB P hL).coeff
        deg_le := fun s hs => (contractPoly hA hB P hL).deg_le s (by omega) }
    have hsepL : OriginSep (contractPoly hA hB P hL) qL :=
      originSep_contract q P hsep hB hinv ha hL
    have hsep0 : OriginSep PL0 qL := by
      constructor
      · simpa [PL0, bpEval] using hsepL.1
      · intro x hx hq
        simpa [PL0, bpEval] using hsepL.2 x hx hq
    let ιA : Fin A ↪ Fin (leftoverSet hA B).card := castEmb hAeq.symm
    have hsepA : OriginSep (pullBool ιA PL0) (pullPoly ιA qL) :=
      origin_sep_monotone ιA qL PL0 hsep0
    exact no_degree_zero_originSep hA (by simpa [A] using ha)
      (pullPoly ιA qL) (pullBool ιA PL0) hsepA
  · -- affine separator on `2A` leftover bits
    have hdeg : D - groupCount A B = 1 := by
      have : D + 1 - groupCount A B = 2 := by
        have := hR
        rw [h2A] at this
        exact Nat.eq_of_mul_eq_mul_left hA (by simpa [mul_comm] using this.symm)
      omega
    let qL := pullPoly (leftEmbedding hA B) q
    let PL1 : BoolPoly (leftoverSet hA B).card 1 :=
      { coeff := (contractPoly hA hB P hL).coeff
        deg_le := fun s hs => (contractPoly hA hB P hL).deg_le s (by omega) }
    have hsepL : OriginSep (contractPoly hA hB P hL) qL :=
      originSep_contract q P hsep hB hinv ha hL
    have hsep1 : OriginSep PL1 qL := by
      constructor
      · simpa [PL1, bpEval] using hsepL.1
      · intro x hx hq
        simpa [PL1, bpEval] using hsepL.2 x hx hq
    let ι2 : Fin (2 * A) ↪ Fin (leftoverSet hA B).card := castEmb h2A.symm
    have hsep2 : OriginSep (pullBool ι2 PL1) (pullPoly ι2 qL) :=
      origin_sep_monotone ι2 qL PL1 hsep1
    exact no_affine_originSep_two_mul (A := A) (k := k) rfl (by simpa [A] using ha)
      (pullPoly ι2 qL) (pullBool ι2 PL1) hsep2

/-- Sharp interchangeable-block cap for at most three blocks:
`N ≤ A * (D + 1) - 1`. -/
theorem block_card_le_sharp {N h a k D : ℕ}
    (q : Poly (ZMod 2) (Fin N) a) (P : BoolPoly N D) (hsep : OriginSep P q)
    {B : Fin h → Finset (Fin N)} (hB : IsBlockPartition B)
    (hinv : BlockInvariant q B) (ha : a < 2 ^ k) (hh : h ≤ 3) :
    N ≤ 2 ^ k * (D + 1) - 1 := by
  classical
  by_contra hgt
  have hpos : 1 ≤ 2 ^ k * (D + 1) := by
    have : 0 < 2 ^ k := Nat.pow_pos (by decide)
    exact Nat.succ_le_of_lt (Nat.mul_pos this (Nat.succ_pos _))
  have hM : 2 ^ k * (D + 1) ≤ N := by omega
  let M := 2 ^ k * (D + 1)
  let ι : Fin M ↪ Fin N := Fin.castLEEmb hM
  let q' := pullPoly ι q
  let P' := pullBool ι P
  let B' := restrictBlocks ι B
  have hsep' : OriginSep P' q' := origin_sep_monotone ι q P hsep
  have hB' : IsBlockPartition B' := isBlockPartition_restrict ι hB
  have hinv' : BlockInvariant q' B' := blockInvariant_pull ι q hinv
  exact sharp_contradiction q' P' hsep' hB' hinv' ha hh rfl

/-! ## Actual-degree corollary -/

lemma lt_nextPow_two (a : ℕ) : a < nextPow 2 a := by
  cases a with
  | zero =>
    simp [nextPow]
  | succ a =>
    simpa [nextPow, Nat.succ_eq_add_one] using
      Nat.lt_pow_succ_log_self (b := 2) (by decide) (a + 1)

lemma nextPow_two_le_two_mul {a : ℕ} (ha : 1 ≤ a) : nextPow 2 a ≤ 2 * a := by
  have hpow : 2 ^ Nat.log 2 a ≤ a := Nat.pow_log_le_self 2 (by omega)
  calc nextPow 2 a
      = 2 ^ (Nat.log 2 a + 1) := rfl
    _ = 2 * 2 ^ Nat.log 2 a := by rw [pow_succ, mul_comm]
    _ ≤ 2 * a := Nat.mul_le_mul_left 2 hpow

lemma le_two_mul_sq_sub_one {d n : ℕ} (hd : 1 ≤ d) (hn : n ≤ d) :
    n ≤ 2 * d * (d + 1) - 1 := by
  have : d ≤ 2 * d * (d + 1) - 1 := by
    have hpos : 1 ≤ 2 * d * (d + 1) := by
      have : 0 < 2 * d * (d + 1) := by positivity
      omega
    have : d + 1 ≤ 2 * d * (d + 1) := by
      have : 2 ≤ 2 * d := by omega
      nlinarith
    omega
  omega

/-- Actual-degree form of the sharp cap, for at most three blocks:
if `d = max (deg q) D`, then `N ≤ 2 d (d + 1) - 1`. -/
theorem block_card_le_actual {N h a D : ℕ}
    (q : Poly (ZMod 2) (Fin N) a) (P : BoolPoly N D) (hsep : OriginSep P q)
    {B : Fin h → Finset (Fin N)} (hB : IsBlockPartition B)
    (hinv : BlockInvariant q B) (hh : h ≤ 3) :
    N ≤ 2 * max a D * (max a D + 1) - 1 := by
  classical
  let d := max a D
  by_cases ha0 : a = 0
  · -- degree `< 1`, so the period may be taken to be `1`
    have ha : a < 2 ^ 0 := by simp [ha0]
    have hsharp := block_card_le_sharp (k := 0) q P hsep hB hinv ha hh
    have hN : N ≤ D := by
      have : 2 ^ 0 * (D + 1) - 1 = D := by simp
      omega
    by_cases hd0 : d = 0
    · have hD0 : D = 0 := by
        have : max a D = 0 := hd0
        omega
      have : N ≤ 0 := by omega
      simp [d, hd0]
      omega
    · have hd1 : 1 ≤ d := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hd0)
      have hDd : D ≤ d := le_max_right _ _
      have := le_two_mul_sq_sub_one hd1 (hN.trans hDd)
      simpa [d] using this
  · have ha1 : 1 ≤ a := Nat.succ_le_of_lt (Nat.pos_of_ne_zero ha0)
    let k := Nat.log 2 a + 1
    have hA : 2 ^ k = nextPow 2 a := rfl
    have ha : a < 2 ^ k := by
      rw [hA]; exact lt_nextPow_two a
    have hsharp := block_card_le_sharp (k := k) q P hsep hB hinv ha hh
    have hAle : 2 ^ k ≤ 2 * a := by
      rw [hA]; exact nextPow_two_le_two_mul ha1
    have had : a ≤ d := le_max_left _ _
    have hDd : D ≤ d := le_max_right _ _
    have hd1 : 1 ≤ d := ha1.trans had
    have hbound : N ≤ 2 * a * (D + 1) - 1 := by
      have hmul : 2 ^ k * (D + 1) ≤ 2 * a * (D + 1) :=
        Nat.mul_le_mul_right _ hAle
      have hpos : 1 ≤ 2 ^ k * (D + 1) := by
        have : 0 < 2 ^ k := Nat.pow_pos (by decide)
        exact Nat.succ_le_of_lt (Nat.mul_pos this (Nat.succ_pos _))
      omega
    have hfinal : 2 * a * (D + 1) - 1 ≤ 2 * d * (d + 1) - 1 := by
      have : 2 * a * (D + 1) ≤ 2 * d * (d + 1) := by
        have h1 : a * (D + 1) ≤ d * (d + 1) :=
          Nat.mul_le_mul had (Nat.succ_le_succ hDd)
        simpa [mul_assoc] using Nat.mul_le_mul_left 2 h1
      have hpos : 1 ≤ 2 * a * (D + 1) := by
        have : 0 < 2 * a * (D + 1) := by positivity
        omega
      omega
    exact hbound.trans hfinal

/-! ## Weak-OR corollaries

The repository `WeakORPair` uses a ternary partner `F` with `F(∅) = 0` and
`F ≠ 0` on the nonempty zeros of `q`. The polynomial `1 - F²` is then an
origin separator of degree at most `2b`, so the separator bounds apply with
`D = 2b`. The `F₄` obstruction does not apply directly to `F`, because
`F(∅) = 0` forces `ω^{F(∅)} - 1 = 0`. -/

theorem weakOR_block_card_le {N h a k b : ℕ}
    (q : Poly (ZMod 2) (Fin N) a) (F : Poly (ZMod 3) (Fin N) b)
    (hpair : WeakORPair q F)
    {B : Fin h → Finset (Fin N)} (hB : IsBlockPartition B)
    (hinv : BlockInvariant q B) (ha : a < 2 ^ k) :
    N ≤ 2 ^ k * (2 * b) + h * (2 ^ k - 1) :=
  block_card_le q (separatorOf F) (originSep_of_weakOR q F hpair) hB hinv ha

theorem weakOR_block_card_le_sharp {N h a k b : ℕ}
    (q : Poly (ZMod 2) (Fin N) a) (F : Poly (ZMod 3) (Fin N) b)
    (hpair : WeakORPair q F)
    {B : Fin h → Finset (Fin N)} (hB : IsBlockPartition B)
    (hinv : BlockInvariant q B) (ha : a < 2 ^ k) (hh : h ≤ 3) :
    N ≤ 2 ^ k * (2 * b + 1) - 1 :=
  block_card_le_sharp q (separatorOf F) (originSep_of_weakOR q F hpair) hB hinv ha hh

theorem weakOR_block_card_le_actual {N h a b : ℕ}
    (q : Poly (ZMod 2) (Fin N) a) (F : Poly (ZMod 3) (Fin N) b)
    (hpair : WeakORPair q F)
    {B : Fin h → Finset (Fin N)} (hB : IsBlockPartition B)
    (hinv : BlockInvariant q B) (hh : h ≤ 3) :
    N ≤ 2 * max a (2 * b) * (max a (2 * b) + 1) - 1 :=
  block_card_le_actual q (separatorOf F) (originSep_of_weakOR q F hpair) hB hinv hh

end BlockCap
end Mod6Statements
