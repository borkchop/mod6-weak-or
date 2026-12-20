import Mod6WeakOR.CubeLemmas

/-!
# `(d+1)`-cube Möbius / Turán covering obstruction

A degree-`≤ d` multilinear polynomial over `ZMod 2` sums to `0` on every
coordinate subcube of dimension at least `d + 1`. Combined with the weak-OR
condition this forces the ternary partner `b` to be nonzero somewhere on
each such subcube, hence to contain a monomial supported inside it.

If `b` is purely homogeneous of degree `d`, every `(d+1)`-set is therefore
hit by a `d`-monomial of `b`. Double counting those incidences yields the
Turán bound
`(N - d) * |supp(b)| ≥ Nat.choose N (d + 1)`,
equivalently `(d + 1) * |supp(b)| ≥ Nat.choose N d`. At `d = 4` and
`N = 37` this is at least `13209` nonzero `4`-monomials.
-/

open Finset

namespace Mod6Statements
namespace SubcubeCovering

/-! ## Subcubes and supports -/

/-- Coordinate subcube of all inputs supported inside `S`. -/
def Subcube {N : ℕ} (S : Finset (Fin N)) : Finset (Finset (Fin N)) :=
  S.powerset

/-- Nonzero points of the coordinate subcube on `S`. -/
def SubcubeNonzero {N : ℕ} (S : Finset (Fin N)) : Finset (Finset (Fin N)) :=
  (Subcube S).erase ∅

lemma mem_SubcubeNonzero {N : ℕ} {S V : Finset (Fin N)} :
    V ∈ SubcubeNonzero S ↔ V ⊆ S ∧ V ≠ ∅ := by
  simp [SubcubeNonzero, Subcube, mem_erase, mem_powerset, and_comm]

lemma empty_mem_Subcube {N : ℕ} (S : Finset (Fin N)) : ∅ ∈ Subcube S :=
  empty_mem_powerset S

/-- Supports of monomials with nonzero coefficient. The empty monomial is
absent because every `Poly` has vanishing constant term. -/
def monomialSupp {R : Type} [Zero R] [DecidableEq R] {N d : ℕ}
    (p : Poly R (Fin N) d) : Finset (Finset (Fin N)) :=
  (univ : Finset (Fin N)).powerset.filter fun s => p.coeff s ≠ 0

lemma mem_monomialSupp {R : Type} [Zero R] [DecidableEq R] {N d : ℕ}
    {p : Poly R (Fin N) d} {s : Finset (Fin N)} :
    s ∈ monomialSupp p ↔ p.coeff s ≠ 0 := by
  simp only [monomialSupp, mem_filter, mem_powerset]
  constructor
  · exact And.right
  · intro hs
    refine ⟨subset_univ s, hs⟩

/-- `p` is purely homogeneous of degree `d`: every nonzero monomial has
size exactly `d`. -/
def IsHomogeneous {R : Type} [Zero R] {ι : Type} [DecidableEq ι] {d : ℕ}
    (p : Poly R ι d) : Prop :=
  ∀ s : Finset ι, p.coeff s ≠ 0 → s.card = d

lemma card_eq_of_homogeneous_monomialSupp {R : Type} [Zero R] [DecidableEq R]
    {N d : ℕ} {p : Poly R (Fin N) d} (hp : IsHomogeneous p)
    {s : Finset (Fin N)} (hs : s ∈ monomialSupp p) : s.card = d :=
  hp s (mem_monomialSupp.mp hs)

/-! ## Counting lemmas -/

lemma two_pow_eq_zero_zmod2 {k : ℕ} (hk : 1 ≤ k) :
    ((2 ^ k : ℕ) : ZMod 2) = 0 := by
  have hdiv : 2 ∣ 2 ^ k := dvd_pow_self 2 (Nat.pos_iff_ne_zero.mp hk)
  exact (ZMod.natCast_eq_zero_iff _ 2).2 hdiv

lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma zmod2_eq_one_of_ne_zero {x : ZMod 2} (hx : x ≠ 0) : x = 1 :=
  (zmod2_eq_zero_or_one x).resolve_left hx

/-- Subsets of `S` that contain `T` are in bijection with subsets of
`S \ T`. -/
lemma powerset_containing_eq_image {ι : Type*} [DecidableEq ι]
    {S T : Finset ι} (hTS : T ⊆ S) :
    S.powerset.filter (fun V => T ⊆ V) =
      (S \ T).powerset.image (fun U => U ∪ T) := by
  ext V
  constructor
  · intro hV
    have hVS : V ⊆ S := mem_powerset.mp (mem_filter.mp hV).1
    have hTV : T ⊆ V := (mem_filter.mp hV).2
    refine mem_image.mpr ⟨V \ T, mem_powerset.mpr ?_, ?_⟩
    · intro x hx
      exact mem_sdiff.mpr ⟨hVS (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2⟩
    · ext x
      constructor
      · intro hx
        rcases mem_union.mp hx with hxVT | hxT
        · exact (mem_sdiff.mp hxVT).1
        · exact hTV hxT
      · intro hxV
        by_cases hxT : x ∈ T
        · exact mem_union.mpr (Or.inr hxT)
        · exact mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨hxV, hxT⟩))
  · intro hV
    obtain ⟨U, hU, rfl⟩ := mem_image.mp hV
    have hUsub : U ⊆ S \ T := mem_powerset.mp hU
    refine mem_filter.mpr ⟨mem_powerset.mpr ?_, subset_union_right⟩
    intro x hx
    rcases mem_union.mp hx with hxU | hxT
    · exact (mem_sdiff.mp (hUsub hxU)).1
    · exact hTS hxT

lemma union_right_injOn_sdiff {ι : Type*} [DecidableEq ι] (S T : Finset ι) :
    Set.InjOn (fun U : Finset ι => U ∪ T) ↑(S \ T).powerset := by
  intro U hU V hV hUV
  have hUsub : U ⊆ S \ T := mem_powerset.mp hU
  have hVsub : V ⊆ S \ T := mem_powerset.mp hV
  have hUeq : U = (U ∪ T) \ T := by
    ext x
    constructor
    · intro hx
      exact mem_sdiff.mpr ⟨mem_union.mpr (Or.inl hx), (mem_sdiff.mp (hUsub hx)).2⟩
    · intro hx
      have hxUorT : x ∈ U ∨ x ∈ T := mem_union.mp (mem_sdiff.mp hx).1
      have hxnot : x ∉ T := (mem_sdiff.mp hx).2
      exact hxUorT.resolve_right hxnot
  have hVeq : V = (V ∪ T) \ T := by
    ext x
    constructor
    · intro hx
      exact mem_sdiff.mpr ⟨mem_union.mpr (Or.inl hx), (mem_sdiff.mp (hVsub hx)).2⟩
    · intro hx
      have hxVorT : x ∈ V ∨ x ∈ T := mem_union.mp (mem_sdiff.mp hx).1
      have hxnot : x ∉ T := (mem_sdiff.mp hx).2
      exact hxVorT.resolve_right hxnot
  rw [hUeq, hVeq]
  exact congrArg (fun W : Finset ι => W \ T) hUV

/-- Number of points of `Subcube(S)` whose support contains `T`. -/
lemma card_powerset_containing {ι : Type*} [DecidableEq ι]
    {S T : Finset ι} (hTS : T ⊆ S) :
    (S.powerset.filter fun V => T ⊆ V).card = 2 ^ (S.card - T.card) := by
  rw [powerset_containing_eq_image hTS, card_image_of_injOn (union_right_injOn_sdiff S T),
    card_powerset, card_sdiff_of_subset hTS]

/-- Evaluation rewritten as a sum over a larger powerset, with a
containment indicator. -/
lemma eval_eq_sum_ite {R : Type} [AddCommMonoid R] {ι : Type} [DecidableEq ι]
    {d : ℕ} (p : Poly R ι d) {S V : Finset ι} (hVS : V ⊆ S) :
    eval p V = ∑ T ∈ S.powerset, if T ⊆ V then p.coeff T else 0 := by
  unfold eval
  rw [← sum_filter]
  refine sum_congr ?_ ?_
  · ext T
    simp only [mem_powerset, mem_filter]
    constructor
    · intro hTV
      exact ⟨Subset.trans hTV hVS, hTV⟩
    · exact And.right
  · intro T _hT
    rfl

/-- Sum of evaluations on a coordinate subcube, expanded by monomials. -/
lemma sum_eval_Subcube_eq {R : Type} [AddCommMonoid R] {ι : Type} [DecidableEq ι]
    {d : ℕ} (p : Poly R ι d) (S : Finset ι) :
    ∑ V ∈ S.powerset, eval p V =
      ∑ T ∈ S.powerset,
        (S.powerset.filter fun V => T ⊆ V).card • p.coeff T := by
  have hrew : ∑ V ∈ S.powerset, eval p V =
      ∑ V ∈ S.powerset, ∑ T ∈ S.powerset, if T ⊆ V then p.coeff T else 0 := by
    refine sum_congr rfl ?_
    intro V hV
    exact eval_eq_sum_ite p (mem_powerset.mp hV)
  rw [hrew, sum_comm]
  refine sum_congr rfl ?_
  intro T _hT
  rw [← sum_filter, sum_const]

/-! ## Theorem 1: subcube parity / Möbius sum -/

/-- **Subcube Möbius sum.** A degree-`≤ d` polynomial over `ZMod 2` sums
to `0` on every coordinate subcube of dimension at least `d + 1`.

Every monomial `T` of `q` has `|T| ≤ d < |S|`. If `T ⊆ S`, it is contained
in exactly `2^{|S| - |T|}` points of `Subcube(S)`, an even count, hence `0`
in `ZMod 2`. The constant term vanishes, so the same sum over
`Subcube(S) \ {0}` is likewise `0`. -/
theorem sum_eval_Subcube_eq_zero {N d : ℕ}
    (q : Poly (ZMod 2) (Fin N) d) {S : Finset (Fin N)}
    (hS : d + 1 ≤ S.card) :
    ∑ V ∈ Subcube S, eval q V = 0 := by
  rw [Subcube, sum_eval_Subcube_eq]
  refine sum_eq_zero ?_
  intro T hT
  have hTS : T ⊆ S := mem_powerset.mp hT
  by_cases hdeg : T.card = 0 ∨ d < T.card
  · rw [q.coeff_eq_zero T hdeg, nsmul_zero]
  · have hcardT : T.card ≤ d := by
      push Not at hdeg
      omega
    have hlt : T.card < S.card :=
      Nat.lt_of_le_of_lt hcardT (Nat.lt_of_succ_le hS)
    have hpos : 1 ≤ S.card - T.card := Nat.sub_pos_of_lt hlt
    have hcount : (S.powerset.filter fun V => T ⊆ V).card =
        2 ^ (S.card - T.card) :=
      card_powerset_containing hTS
    rw [hcount, nsmul_eq_mul, two_pow_eq_zero_zmod2 hpos, zero_mul]

/-- Same Möbius sum, restricted to the nonzero points of the subcube. -/
theorem sum_eval_SubcubeNonzero_eq_zero {N d : ℕ}
    (q : Poly (ZMod 2) (Fin N) d) {S : Finset (Fin N)}
    (hS : d + 1 ≤ S.card) :
    ∑ V ∈ SubcubeNonzero S, eval q V = 0 := by
  have hsplit :
      ∑ V ∈ Subcube S, eval q V =
        eval q ∅ + ∑ V ∈ SubcubeNonzero S, eval q V := by
    rw [SubcubeNonzero, add_comm]
    exact (sum_erase_add (Subcube S) (fun V => eval q V) (empty_mem_Subcube S)).symm
  have h0 : eval q ∅ = 0 := eval_empty q
  have hsum := sum_eval_Subcube_eq_zero q hS
  rw [hsplit, h0, zero_add] at hsum
  exact hsum

/-! ## Theorem 2: `(d+1)`-cube non-vanishing obstruction for `b` -/

lemma card_SubcubeNonzero {N : ℕ} (S : Finset (Fin N)) :
    (SubcubeNonzero S).card = 2 ^ S.card - 1 := by
  rw [SubcubeNonzero, Subcube, card_erase_of_mem (empty_mem_powerset S), card_powerset]

lemma sum_one_SubcubeNonzero_zmod2 {N : ℕ} {S : Finset (Fin N)}
    (hS : 1 ≤ S.card) :
    ∑ _V ∈ SubcubeNonzero S, (1 : ZMod 2) = 1 := by
  rw [sum_const, card_SubcubeNonzero, nsmul_eq_mul, mul_one]
  have hpow : 1 ≤ 2 ^ S.card := Nat.one_le_pow _ _ (by decide)
  have hzero : ((2 ^ S.card : ℕ) : ZMod 2) = 0 := two_pow_eq_zero_zmod2 hS
  rw [Nat.cast_sub hpow, hzero]
  decide

/-- **Cube non-vanishing.** On every `(d+1)`-subcube, a weak-OR partner
`b` is nonzero at some nonempty input supported inside `S`.

If `b` vanished on all `2^{|S|} - 1` nonzero points of `Subcube(S)`, weak-OR
would force `q = 1` on those points. Their sum in `ZMod 2` is then `1`,
contradicting the Möbius sum `0`. -/
theorem exists_eval_b_ne_zero_on_Subcube {N d : ℕ}
    (q : Poly (ZMod 2) (Fin N) d) (b : Poly (ZMod 3) (Fin N) d)
    (hpair : WeakORPair q b) {S : Finset (Fin N)}
    (hS : d + 1 ≤ S.card) :
    ∃ V : Finset (Fin N), V.Nonempty ∧ V ⊆ S ∧ eval b V ≠ 0 := by
  by_contra hnone
  push Not at hnone
  have hSpos : 1 ≤ S.card := le_trans (Nat.succ_le_succ (Nat.zero_le d)) hS
  have hq1 : ∀ V ∈ SubcubeNonzero S, eval q V = 1 := by
    intro V hV
    have hVS : V ⊆ S := (mem_SubcubeNonzero.mp hV).1
    have hVne : V ≠ ∅ := (mem_SubcubeNonzero.mp hV).2
    have hVne' : V.Nonempty := (ne_empty_iff_nonempty).mp hVne
    have hb0 : eval b V = 0 := hnone V hVne' hVS
    have hqne : eval q V ≠ 0 := fun hq0 => hpair V hVne' ⟨hq0, hb0⟩
    exact zmod2_eq_one_of_ne_zero hqne
  have hsum1 : ∑ V ∈ SubcubeNonzero S, eval q V = 1 := by
    have hrew : ∑ V ∈ SubcubeNonzero S, eval q V =
        ∑ _V ∈ SubcubeNonzero S, (1 : ZMod 2) :=
      sum_congr rfl fun V hV => hq1 V hV
    rw [hrew]
    exact sum_one_SubcubeNonzero_zmod2 hSpos
  have hsum0 := sum_eval_SubcubeNonzero_eq_zero q hS
  rw [hsum0] at hsum1
  exact absurd hsum1 (by decide)

/-! ## Theorem 3: monomial-support covering -/

lemma eval_eq_zero_of_no_monomial_subset {R : Type} [AddCommMonoid R]
    {ι : Type} [DecidableEq ι] {d : ℕ} (p : Poly R ι d) {S V : Finset ι}
    (hVS : V ⊆ S) (hno : ∀ T : Finset ι, T ⊆ S → p.coeff T = 0) :
    eval p V = 0 := by
  unfold eval
  exact sum_eq_zero fun T hT => hno T (Subset.trans (mem_powerset.mp hT) hVS)

/-- **Monomial covering.** Every `(d+1)`-set contains a nonempty monomial
of `b` with nonzero coefficient.

If no monomial of `b` were supported inside `S`, then `b` would vanish on
every input supported on `S`, contradicting the cube non-vanishing
obstruction. -/
theorem exists_monomial_subset {N d : ℕ}
    (q : Poly (ZMod 2) (Fin N) d) (b : Poly (ZMod 3) (Fin N) d)
    (hpair : WeakORPair q b) {S : Finset (Fin N)}
    (hS : d + 1 ≤ S.card) :
    ∃ T : Finset (Fin N), T.Nonempty ∧ T ⊆ S ∧ b.coeff T ≠ 0 := by
  by_contra hnone
  push Not at hnone
  have hcoeff : ∀ T : Finset (Fin N), T ⊆ S → b.coeff T = 0 := by
    intro T hTS
    by_cases hT : T.Nonempty
    · exact hnone T hT hTS
    · have hTempty : T = ∅ := not_nonempty_iff_eq_empty.mp hT
      subst hTempty
      exact b.coeff_eq_zero ∅ (Or.inl rfl)
  obtain ⟨V, hVne, hVS, hbne⟩ := exists_eval_b_ne_zero_on_Subcube q b hpair hS
  exact hbne (eval_eq_zero_of_no_monomial_subset b hVS hcoeff)

lemma exists_monomialSupp_subset {N d : ℕ}
    (q : Poly (ZMod 2) (Fin N) d) (b : Poly (ZMod 3) (Fin N) d)
    (hpair : WeakORPair q b) {S : Finset (Fin N)}
    (hS : d + 1 ≤ S.card) :
    ∃ T ∈ monomialSupp b, T ⊆ S := by
  obtain ⟨T, _hTne, hTS, hcoeff⟩ := exists_monomial_subset q b hpair hS
  exact ⟨T, mem_monomialSupp.mpr hcoeff, hTS⟩

/-! ## Theorem 4: Turán double counting -/

lemma insert_injOn_sdiff {N : ℕ} (T : Finset (Fin N)) :
    Set.InjOn (fun x : Fin N => insert x T) ↑((univ : Finset (Fin N)) \ T) := by
  intro x hx y _hy hxy
  have hxT : x ∉ T := (mem_sdiff.mp hx).2
  have hxy' : insert x T = insert y T := hxy
  have hxmem : x ∈ insert y T := by
    rw [← hxy']
    exact mem_insert_self x T
  rcases mem_insert.mp hxmem with h | h
  · exact h
  · exact (hxT h).elim

/-- A `d`-set is contained in exactly `N - d` many `(d+1)`-subsets of
`Fin N`. -/
lemma powersetCard_succ_containing_eq_image {N d : ℕ} {T : Finset (Fin N)}
    (hT : T.card = d) :
    ((univ : Finset (Fin N)).powersetCard (d + 1)).filter (fun S => T ⊆ S) =
      ((univ : Finset (Fin N)) \ T).image (fun x => insert x T) := by
  ext S
  constructor
  · intro hS
    have hScard : S.card = d + 1 := (mem_powersetCard.mp (mem_filter.mp hS).1).2
    have hTS : T ⊆ S := (mem_filter.mp hS).2
    have hdiff : (S \ T).card = 1 := by
      rw [card_sdiff_of_subset hTS, hScard, hT]
      omega
    obtain ⟨x, hx⟩ := card_eq_one.mp hdiff
    have hxmem : x ∈ S \ T := by
      rw [hx]
      exact mem_singleton_self x
    have hxT : x ∉ T := (mem_sdiff.mp hxmem).2
    have hxS : x ∈ S := (mem_sdiff.mp hxmem).1
    refine mem_image.mpr ⟨x, mem_sdiff.mpr ⟨mem_univ x, hxT⟩, ?_⟩
    apply eq_of_subset_of_card_le
    · intro y hy
      rcases mem_insert.mp hy with rfl | hyT
      · exact hxS
      · exact hTS hyT
    · rw [card_insert_of_notMem hxT, hT, hScard]
  · intro hS
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hS
    have hxT : x ∉ T := (mem_sdiff.mp hx).2
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, subset_insert x T⟩
    rw [card_insert_of_notMem hxT, hT]

lemma card_powersetCard_succ_containing {N d : ℕ} {T : Finset (Fin N)}
    (hT : T.card = d) :
    (((univ : Finset (Fin N)).powersetCard (d + 1)).filter fun S => T ⊆ S).card =
      N - d := by
  rw [powersetCard_succ_containing_eq_image hT,
    card_image_of_injOn (insert_injOn_sdiff T), card_sdiff_of_subset (subset_univ T),
    card_univ, Fintype.card_fin, hT]

/-- Incidence count: summing, over `(d+1)`-sets, the number of support
monomials they contain equals summing, over support monomials, the number
of `(d+1)`-sets containing them. -/
lemma sum_card_filter_subset_comm {N d : ℕ}
    (ℬ : Finset (Finset (Fin N))) :
    ∑ S ∈ (univ : Finset (Fin N)).powersetCard (d + 1),
        (ℬ.filter fun T => T ⊆ S).card =
      ∑ T ∈ ℬ,
        (((univ : Finset (Fin N)).powersetCard (d + 1)).filter fun S => T ⊆ S).card := by
  have hL : ∀ S : Finset (Fin N),
      (ℬ.filter fun T => T ⊆ S).card =
        ∑ T ∈ ℬ, if T ⊆ S then (1 : ℕ) else 0 := by
    intro S
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
  have hR : ∀ T : Finset (Fin N),
      (((univ : Finset (Fin N)).powersetCard (d + 1)).filter fun S => T ⊆ S).card =
        ∑ S ∈ (univ : Finset (Fin N)).powersetCard (d + 1),
          if T ⊆ S then (1 : ℕ) else 0 := by
    intro T
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
  simp_rw [hL, hR]
  exact sum_comm

/-- **Turán covering bound.** If `b` is purely homogeneous of degree `d`,
then
`(N - d) * |supp(b)| ≥ Nat.choose N (d + 1)`.

Every `(d+1)`-set contains at least one support monomial of `b`. Each
`d`-monomial lies in exactly `N - d` many `(d+1)`-sets. -/
theorem homogeneous_support_mul_card_ge_choose {N d : ℕ}
    (q : Poly (ZMod 2) (Fin N) d) (b : Poly (ZMod 3) (Fin N) d)
    (hpair : WeakORPair q b) (hhom : IsHomogeneous b) :
    (N - d) * (monomialSupp b).card ≥ Nat.choose N (d + 1) := by
  set 𝒜 := (univ : Finset (Fin N)).powersetCard (d + 1)
  set ℬ := monomialSupp b
  have hhit : ∀ S ∈ 𝒜, 1 ≤ (ℬ.filter fun T => T ⊆ S).card := by
    intro S hS
    have hScard : S.card = d + 1 := (mem_powersetCard.mp hS).2
    obtain ⟨T, hT, hTS⟩ :=
      exists_monomialSupp_subset q b hpair (S := S) (by omega)
    exact card_pos.mpr ⟨T, mem_filter.mpr ⟨hT, hTS⟩⟩
  have hleft : Nat.choose N (d + 1) ≤ ∑ S ∈ 𝒜, (ℬ.filter fun T => T ⊆ S).card := by
    have h𝒜 : 𝒜.card = Nat.choose N (d + 1) := by
      rw [card_powersetCard, card_univ, Fintype.card_fin]
    rw [← h𝒜]
    calc 𝒜.card = ∑ _S ∈ 𝒜, (1 : ℕ) := by simp
      _ ≤ ∑ S ∈ 𝒜, (ℬ.filter fun T => T ⊆ S).card :=
        sum_le_sum hhit
  have hright :
      ∑ T ∈ ℬ,
          (((univ : Finset (Fin N)).powersetCard (d + 1)).filter fun S => T ⊆ S).card =
        (N - d) * ℬ.card := by
    have hconst : ∀ T ∈ ℬ,
        (((univ : Finset (Fin N)).powersetCard (d + 1)).filter fun S => T ⊆ S).card =
          N - d := by
      intro T hT
      exact card_powersetCard_succ_containing (card_eq_of_homogeneous_monomialSupp hhom hT)
    rw [sum_congr rfl hconst, sum_const, smul_eq_mul, mul_comm]
  have hswap := sum_card_filter_subset_comm (d := d) ℬ
  rw [hswap, hright] at hleft
  exact hleft

/-- Equivalent Turán form: `(d + 1) * |supp(b)| ≥ Nat.choose N d`, for
`d < N`. -/
theorem homogeneous_support_succ_mul_card_ge_choose {N d : ℕ}
    (q : Poly (ZMod 2) (Fin N) d) (b : Poly (ZMod 3) (Fin N) d)
    (hpair : WeakORPair q b) (hhom : IsHomogeneous b) (hdN : d < N) :
    (d + 1) * (monomialSupp b).card ≥ Nat.choose N d := by
  have hturan := homogeneous_support_mul_card_ge_choose q b hpair hhom
  have hNd : 1 ≤ N - d := Nat.sub_pos_of_lt hdN
  have hid : Nat.choose N (d + 1) * (d + 1) = Nat.choose N d * (N - d) :=
    Nat.choose_succ_right_eq N d
  have hmul :
      (d + 1) * ((N - d) * (monomialSupp b).card) ≥
        (d + 1) * Nat.choose N (d + 1) :=
    Nat.mul_le_mul_left (d + 1) hturan
  have hmul' :
      (N - d) * ((d + 1) * (monomialSupp b).card) ≥
        (N - d) * Nat.choose N d := by
    calc (N - d) * ((d + 1) * (monomialSupp b).card)
        = (d + 1) * ((N - d) * (monomialSupp b).card) := by ring
      _ ≥ (d + 1) * Nat.choose N (d + 1) := hmul
      _ = Nat.choose N (d + 1) * (d + 1) := by ring
      _ = Nat.choose N d * (N - d) := hid
      _ = (N - d) * Nat.choose N d := by ring
  exact Nat.le_of_mul_le_mul_left hmul' hNd

lemma choose_37_5 : Nat.choose 37 5 = 435897 := by
  decide

/-- **`d = 4`, `N = 37`.** Any pure degree-`4` ternary partner in a valid
weak-OR pair has at least `13209` nonzero `4`-monomials. Sparse
`4`-uniform hypergraphs of average degree `6`–`10` therefore cannot work
unless lower-degree covering terms are present. -/
theorem d4_N37_homogeneous_support_card_ge
    (q : Poly (ZMod 2) (Fin 37) 4) (b : Poly (ZMod 3) (Fin 37) 4)
    (hpair : WeakORPair q b) (hhom : IsHomogeneous b) :
    13209 ≤ (monomialSupp b).card := by
  have h := homogeneous_support_mul_card_ge_choose q b hpair hhom
  have hN : 37 - 4 = 33 := by decide
  rw [hN, choose_37_5] at h
  have hmul : 33 * 13209 = 435897 := by decide
  have : 33 * 13209 ≤ 33 * (monomialSupp b).card := by
    rwa [hmul]
  exact Nat.le_of_mul_le_mul_left this (by decide)

end SubcubeCovering
end Mod6Statements
