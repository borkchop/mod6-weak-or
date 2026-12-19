import Mod6WeakOR.Basic

open Finset

namespace Mod6Statements

/-! ## General `H₃` coset-collapse obstruction

Let `G` be a finite group acting on a finite type `ι`. A multilinear
polynomial is `G`-invariant when its coefficients are constant on
`G`-orbits of monomials. Write `c_O(V)` for the number of members of a
monomial orbit `O` that are contained in a set `V`.

The four structural facts are:

* **Orbit-divisibility vanishing.** If `F` is `G`-invariant of degree
  `≤ d` over `ZMod 3` and `3 ∣ c_O(V)` for every orbit of size `1..d`,
  then `F(1_V) = 0`.
* **Order-3 action.** An element `h` with `h³ = 1` that preserves `V`
  partitions `{S ∈ O | S ⊆ V}` into orbits of size `1` or `3`, so
  `c_O(V)` is congruent modulo `3` to the number of `h`-fixed members.
  Free unions of `3k` orbits of size `3` make even the fixed triples
  count to a multiple of `3`.
* **Forced `q`-equation.** A `G`-invariant weak-OR pair therefore
  satisfies `q(1_V) = 1` on every such nonempty `V`.
* **Certificate inconsistency.** An odd family of forced equations whose
  orbit-counts XOR to zero is impossible.

A symmetric BBR pair on five points survives: the forced equations are
consistent, so no odd XOR certificate exists.
-/

variable {G : Type} [Group G] [Fintype G] [DecidableEq G]
variable {ι : Type} [Fintype ι] [DecidableEq ι] [MulAction G ι]

/-! ### Action on monomials -/

/-- Image of a finite set of points under a group element. -/
def smulFinset (g : G) (s : Finset ι) : Finset ι :=
  s.image fun x => g • x

lemma smulFinset_card (g : G) (s : Finset ι) :
    (smulFinset (G := G) g s).card = s.card :=
  card_image_of_injective s (MulAction.injective g)

lemma smulFinset_one (s : Finset ι) : smulFinset (G := G) (1 : G) s = s := by
  simp [smulFinset]

lemma smulFinset_mul (g h : G) (s : Finset ι) :
    smulFinset (G := G) (g * h) s =
      smulFinset (G := G) g (smulFinset (G := G) h s) := by
  ext x
  simp [smulFinset, mul_smul]

lemma mem_smulFinset {g : G} {s : Finset ι} {x : ι} :
    x ∈ smulFinset (G := G) g s ↔ ∃ y ∈ s, g • y = x :=
  mem_image

lemma smulFinset_inv_smul (g : G) (s : Finset ι) :
    smulFinset (G := G) g⁻¹ (smulFinset (G := G) g s) = s := by
  rw [← smulFinset_mul, inv_mul_cancel, smulFinset_one]

lemma smulFinset_injective (g : G) :
    Function.Injective (smulFinset (G := G) (ι := ι) g) := by
  intro a b hab
  have := congrArg (smulFinset (G := G) g⁻¹) hab
  simpa [smulFinset_inv_smul] using this

lemma subset_smulFinset_iff {g : G} {s V : Finset ι} :
    s ⊆ V ↔ smulFinset (G := G) g s ⊆ smulFinset (G := G) g V := by
  constructor
  · intro h; exact image_subset_image h
  · intro h x hx
    have hx' : g • x ∈ smulFinset (G := G) g V :=
      h (mem_image.mpr ⟨x, hx, rfl⟩)
    obtain ⟨y, hy, hyx⟩ := mem_image.mp hx'
    exact (MulAction.injective g hyx) ▸ hy

lemma smulFinset_invariant_iff {g : G} {V : Finset ι} :
    smulFinset (G := G) g V = V ↔ ∀ x ∈ V, g • x ∈ V := by
  constructor
  · intro h x hx
    have : g • x ∈ smulFinset (G := G) g V := mem_image.mpr ⟨x, hx, rfl⟩
    rwa [h] at this
  · intro h
    refine eq_of_subset_of_card_le ?_ ?_
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
      exact h y hy
    · simp [smulFinset_card]

lemma subset_smul_iff_of_set_invariant {g : G} {s V : Finset ι}
    (hV : smulFinset (G := G) g V = V) :
    smulFinset (G := G) g s ⊆ V ↔ s ⊆ V := by
  have hVinv : smulFinset (G := G) g⁻¹ V = V := by
    have := congrArg (smulFinset (G := G) g⁻¹) hV
    simpa [smulFinset_inv_smul] using this.symm
  constructor
  · intro hs
    have hs' : smulFinset (G := G) g⁻¹ (smulFinset (G := G) g s) ⊆
        smulFinset (G := G) g⁻¹ V :=
      (subset_smulFinset_iff (g := g⁻¹)).1 hs
    simpa [smulFinset_inv_smul, hVinv] using hs'
  · intro hs
    have : smulFinset (G := G) g s ⊆ smulFinset (G := G) g V :=
      image_subset_image hs
    exact hV ▸ this

/-- `p` is invariant under the `G`-action on monomials. -/
def GroupInvariant {R : Type} [Zero R] {d : ℕ} (p : Poly R ι d) : Prop :=
  ∀ (g : G) (s : Finset ι), p.coeff (smulFinset (G := G) g s) = p.coeff s

/-- The `G`-orbit of a monomial. -/
def monomialOrbit (s : Finset ι) : Finset (Finset ι) :=
  (univ : Finset G).image fun g => smulFinset (G := G) g s

/-- All monomial orbits of the `G`-action. -/
def allMonomialOrbits : Finset (Finset (Finset ι)) :=
  (univ : Finset (Finset ι)).image (monomialOrbit (G := G))

lemma mem_monomialOrbit_self (s : Finset ι) :
    s ∈ monomialOrbit (G := G) s :=
  mem_image.mpr ⟨1, mem_univ _, smulFinset_one s⟩

lemma mem_monomialOrbit_smul (g : G) (s : Finset ι) :
    smulFinset (G := G) g s ∈ monomialOrbit (G := G) s :=
  mem_image.mpr ⟨g, mem_univ _, rfl⟩

lemma monomialOrbit_eq_of_mem {s t : Finset ι}
    (ht : t ∈ monomialOrbit (G := G) s) :
    monomialOrbit (G := G) t = monomialOrbit (G := G) s := by
  obtain ⟨g, -, rfl⟩ := mem_image.mp ht
  ext u
  constructor
  · intro hu
    obtain ⟨k, -, rfl⟩ := mem_image.mp hu
    exact mem_image.mpr ⟨k * g, mem_univ _, by simp [smulFinset_mul]⟩
  · intro hu
    obtain ⟨k, -, rfl⟩ := mem_image.mp hu
    refine mem_image.mpr ⟨k * g⁻¹, mem_univ _, ?_⟩
    rw [smulFinset_mul, smulFinset_inv_smul]

lemma card_eq_of_mem_monomialOrbit {s t : Finset ι}
    (ht : t ∈ monomialOrbit (G := G) s) : t.card = s.card := by
  obtain ⟨g, -, rfl⟩ := mem_image.mp ht
  exact smulFinset_card g s

lemma coeff_eq_of_mem_monomialOrbit {R : Type} [Zero R] {d : ℕ}
    {p : Poly R ι d} (hp : GroupInvariant (G := G) p) {s t : Finset ι}
    (ht : t ∈ monomialOrbit (G := G) s) : p.coeff t = p.coeff s := by
  obtain ⟨g, -, rfl⟩ := mem_image.mp ht
  exact hp g s

lemma monomialOrbit_mem_all (s : Finset ι) :
    monomialOrbit (G := G) s ∈ allMonomialOrbits (G := G) (ι := ι) :=
  mem_image.mpr ⟨s, mem_univ _, rfl⟩

lemma exists_rep_of_mem_allMonomialOrbits {O : Finset (Finset ι)}
    (hO : O ∈ allMonomialOrbits (G := G) (ι := ι)) :
    ∃ s : Finset ι, monomialOrbit (G := G) s = O :=
  let ⟨s, _, hs⟩ := mem_image.mp hO; ⟨s, hs⟩

/-- Orbit count `c_O(V) = #{S ∈ O | S ⊆ V}`. -/
def orbitCount (O : Finset (Finset ι)) (V : Finset ι) : ℕ :=
  (O.filter fun s => s ⊆ V).card

lemma orbitCount_eq_fiber (s : Finset ι) (V : Finset ι) :
    orbitCount (monomialOrbit (G := G) s) V =
      (V.powerset.filter fun t =>
        monomialOrbit (G := G) t = monomialOrbit (G := G) s).card := by
  refine congrArg card ?_
  ext t
  simp only [mem_filter, mem_powerset]
  constructor
  · intro ⟨htO, htV⟩
    exact ⟨htV, monomialOrbit_eq_of_mem htO⟩
  · intro ⟨htV, htO⟩
    refine ⟨?_, htV⟩
    have htself : t ∈ monomialOrbit (G := G) t := mem_monomialOrbit_self t
    rwa [htO] at htself

lemma orbitCount_eq_of_monomialOrbit_eq {s t : Finset ι} {V : Finset ι}
    (h : monomialOrbit (G := G) s = monomialOrbit (G := G) t) :
    orbitCount (monomialOrbit (G := G) s) V =
      orbitCount (monomialOrbit (G := G) t) V := by
  simp [h]

/-! ### Orbit-divisibility vanishing -/

lemma eval_eq_sum_all_orbit_fibers {R : Type} [CommSemiring R] {d : ℕ}
    (p : Poly R ι d) (V : Finset ι) :
    eval p V =
      ∑ O ∈ allMonomialOrbits (G := G) (ι := ι),
        ∑ t ∈ V.powerset.filter (fun t => monomialOrbit (G := G) t = O),
          p.coeff t := by
  unfold eval
  have hmaps : ∀ t ∈ V.powerset,
      monomialOrbit (G := G) t ∈ allMonomialOrbits (G := G) (ι := ι) :=
    fun t _ => monomialOrbit_mem_all t
  rw [← sum_fiberwise_of_maps_to hmaps]

lemma fiber_sum_eq_coeff_mul_count {R : Type} [CommSemiring R] {d : ℕ}
    (p : Poly R ι d) (hp : GroupInvariant (G := G) p)
    (V : Finset ι) {O : Finset (Finset ι)}
    (hO : O ∈ allMonomialOrbits (G := G) (ι := ι)) :
    ∑ t ∈ V.powerset.filter (fun t => monomialOrbit (G := G) t = O),
        p.coeff t =
      p.coeff (Classical.choose (exists_rep_of_mem_allMonomialOrbits hO)) *
        (orbitCount O V : R) := by
  set s := Classical.choose (exists_rep_of_mem_allMonomialOrbits hO)
  have hsO : monomialOrbit (G := G) s = O :=
    Classical.choose_spec (exists_rep_of_mem_allMonomialOrbits hO)
  have hfiber :
      V.powerset.filter (fun t => monomialOrbit (G := G) t = O) =
        O.filter fun t => t ⊆ V := by
    ext t
    simp only [mem_filter, mem_powerset]
    constructor
    · intro ⟨htV, htO⟩
      refine ⟨?_, htV⟩
      have htself : t ∈ monomialOrbit (G := G) t := mem_monomialOrbit_self t
      rwa [htO] at htself
    · intro ⟨htO, htV⟩
      refine ⟨htV, ?_⟩
      have : monomialOrbit (G := G) t = monomialOrbit (G := G) s :=
        monomialOrbit_eq_of_mem (hsO ▸ htO)
      exact this.trans hsO
  have hconst : ∀ t ∈ O.filter (fun t => t ⊆ V), p.coeff t = p.coeff s := by
    intro t ht
    have htO : t ∈ O := (mem_filter.mp ht).1
    have : t ∈ monomialOrbit (G := G) s := hsO.symm ▸ htO
    exact coeff_eq_of_mem_monomialOrbit hp this
  rw [hfiber, sum_congr rfl hconst, sum_const, nsmul_eq_mul, orbitCount]
  ring

/-- Evaluation of a `G`-invariant polynomial as a linear combination of
orbit counts. -/
lemma eval_eq_sum_orbitCount {R : Type} [CommSemiring R] {d : ℕ}
    (p : Poly R ι d) (hp : GroupInvariant (G := G) p) (V : Finset ι) :
    eval p V =
      ∑ O ∈ (allMonomialOrbits (G := G) (ι := ι)).attach,
        p.coeff (Classical.choose
            (exists_rep_of_mem_allMonomialOrbits O.2)) *
          (orbitCount O.1 V : R) := by
  rw [eval_eq_sum_all_orbit_fibers (G := G) p V]
  refine (sum_attach _ _).symm.trans ?_
  refine sum_congr rfl ?_
  intro O _
  exact fiber_sum_eq_coeff_mul_count p hp V O.2

lemma orbit_rep_card {O : Finset (Finset ι)}
    (hO : O ∈ allMonomialOrbits (G := G) (ι := ι)) {t : Finset ι}
    (ht : t ∈ O) :
    t.card =
      (Classical.choose (exists_rep_of_mem_allMonomialOrbits hO)).card := by
  set s := Classical.choose (exists_rep_of_mem_allMonomialOrbits hO)
  have hsO : monomialOrbit (G := G) s = O :=
    Classical.choose_spec (exists_rep_of_mem_allMonomialOrbits hO)
  exact card_eq_of_mem_monomialOrbit (hsO.symm ▸ ht)

/-- **Orbit-divisibility vanishing lemma.** Let `F` be a `G`-invariant
multilinear polynomial over `ZMod 3` of degree `≤ d`. If every monomial
orbit `O` of size `1 ≤ |S| ≤ d` satisfies `3 ∣ c_O(V)`, then
`F(1_V) = 0` in `ZMod 3`. -/
theorem orbit_divisibility_vanishing {d : ℕ}
    (F : Poly (ZMod 3) ι d) (hF : GroupInvariant (G := G) F)
    (V : Finset ι)
    (hdiv : ∀ s : Finset ι, 1 ≤ s.card → s.card ≤ d →
      3 ∣ orbitCount (monomialOrbit (G := G) s) V) :
    eval F V = 0 := by
  rw [eval_eq_sum_orbitCount F hF V]
  refine sum_eq_zero ?_
  intro O _
  set s := Classical.choose (exists_rep_of_mem_allMonomialOrbits O.2)
  have hsO : monomialOrbit (G := G) s = O.1 :=
    Classical.choose_spec (exists_rep_of_mem_allMonomialOrbits O.2)
  by_cases hdeg : s.card = 0 ∨ d < s.card
  · have hcoeff : F.coeff s = 0 := F.coeff_eq_zero s hdeg
    simp [s, hcoeff]
  · have hpos : 1 ≤ s.card :=
      Nat.succ_le_of_lt (Nat.pos_of_ne_zero fun h0 => hdeg (Or.inl h0))
    have hle : s.card ≤ d := Nat.le_of_not_gt fun hgt => hdeg (Or.inr hgt)
    have hdivO : 3 ∣ orbitCount O.1 V := by
      simpa [hsO] using hdiv s hpos hle
    have hz : (orbitCount O.1 V : ZMod 3) = 0 :=
      (ZMod.natCast_eq_zero_iff (orbitCount O.1 V) 3).2 hdivO
    simp [hz]

/-! ### Order-3 action mechanism -/

lemma pow_three_eq_mul (h : G) : h ^ 3 = h * h * h := by
  rw [pow_succ, pow_succ, pow_one, mul_assoc]

lemma smul_three_eq_self {h : G} (hh : h ^ 3 = 1) (x : ι) :
    h • h • h • x = x := by
  have : (h * h * h) • x = x := by
    rw [← pow_three_eq_mul, hh, one_smul]
  simpa [mul_smul] using this

lemma smulFinset_three_eq_self {h : G} (hh : h ^ 3 = 1) (s : Finset ι) :
    smulFinset (G := G) h
        (smulFinset (G := G) h (smulFinset (G := G) h s)) = s := by
  have hmul : h * h * h = 1 := by rw [← pow_three_eq_mul, hh]
  calc
    smulFinset (G := G) h
        (smulFinset (G := G) h (smulFinset (G := G) h s)) =
        smulFinset (G := G) (h * h * h) s := by simp [smulFinset_mul]
    _ = smulFinset (G := G) (1 : G) s := by rw [hmul]
    _ = s := smulFinset_one s

lemma smul_ne_self_iterate {h : G} (hh : h ^ 3 = 1) {x : ι}
    (hx : h • x ≠ x) : h • h • x ≠ x ∧ h • h • x ≠ h • x := by
  constructor
  · intro h2
    apply hx
    have := congrArg (fun z => h • z) h2
    simpa [smul_three_eq_self hh] using this.symm
  · intro h2
    exact hx (MulAction.injective h h2)

lemma step_injective_of_order_three {α : Type*} (step : α → α)
    (h3 : ∀ x, step (step (step x)) = x) : Function.Injective step := by
  intro a b hab
  have := congrArg (fun z => step (step z)) hab
  simpa [h3] using this

/-- A finite set closed under an order-3 step with no fixed points has
cardinality divisible by `3`. -/
lemma three_dvd_card_of_order_three_free {α : Type*} [DecidableEq α]
    (step : α → α) (h3 : ∀ x, step (step (step x)) = x)
    {X : Finset α}
    (hclosed : ∀ x ∈ X, step x ∈ X)
    (hfree : ∀ x ∈ X, step x ≠ x) :
    3 ∣ X.card := by
  suffices ∀ n, ∀ X : Finset α, X.card = n →
      (∀ x ∈ X, step x ∈ X) → (∀ x ∈ X, step x ≠ x) → 3 ∣ n by
    exact this X.card X rfl hclosed hfree
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro X hcard hclosed hfree
    by_cases hX : X = ∅
    · simp [hX] at hcard; simp [← hcard]
    · obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.mpr hX
      have hx1 : step x ∈ X := hclosed x hx
      have hx2 : step (step x) ∈ X := hclosed _ hx1
      have hne1 : step x ≠ x := hfree x hx
      have hinj := step_injective_of_order_three step h3
      have hne2 : step (step x) ≠ x := by
        intro h2
        exact hne1 (by simpa [h3] using (congrArg step h2).symm)
      have hne3 : step (step x) ≠ step x := by
        intro h2
        exact hne1 (hinj h2)
      let T : Finset α := {x, step x, step (step x)}
      have hx_notin : x ∉ ({step x, step (step x)} : Finset α) := by
        simp [hne1.symm, hne2.symm]
      have hx1_notin : step x ∉ ({step (step x)} : Finset α) := by
        simp [hne3.symm]
      have hTcard : T.card = 3 := by
        simp [T, card_insert_of_notMem, hx_notin, hx1_notin]
      have hTX : T ⊆ X := by
        intro y hy
        simp only [T, mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl | rfl
        · exact hx
        · exact hx1
        · exact hx2
      have hTclosed : ∀ z ∈ T, step z ∈ T := by
        intro z hz
        simp only [T, mem_insert, mem_singleton] at hz ⊢
        rcases hz with rfl | rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · exact Or.inl (h3 x)
      have hX'closed : ∀ y ∈ X \ T, step y ∈ X \ T := by
        intro y hy
        obtain ⟨hyX, hyT⟩ := mem_sdiff.mp hy
        refine mem_sdiff.mpr ⟨hclosed y hyX, ?_⟩
        intro hstepT
        apply hyT
        have hyeq : y = step (step (step y)) := (h3 y).symm
        have hstep2 : step (step y) ∈ T := hTclosed (step y) hstepT
        have : step (step (step y)) ∈ T := hTclosed (step (step y)) hstep2
        rwa [← hyeq] at this
      have hX'free : ∀ y ∈ X \ T, step y ≠ y :=
        fun y hy => hfree y (mem_sdiff.mp hy).1
      have hlt : (X \ T).card < n := by
        have hcard' : (X \ T).card = n - 3 := by
          rw [card_sdiff_of_subset hTX, hcard, hTcard]
        have hn3 : 3 ≤ n := by
          have : 3 ≤ X.card := by
            simpa [hTcard] using card_le_card hTX
          omega
        omega
      have hdiv' : 3 ∣ (X \ T).card :=
        ih (X \ T).card hlt (X \ T) rfl hX'closed hX'free
      have hsum : n = (X \ T).card + 3 := by
        have := card_sdiff_add_card_eq_card hTX
        omega
      rw [hsum]
      exact Nat.dvd_add hdiv' (dvd_refl 3)

lemma monomialOrbit_closed_under {h : G} {s t : Finset ι}
    (ht : t ∈ monomialOrbit (G := G) s) :
    smulFinset (G := G) h t ∈ monomialOrbit (G := G) s := by
  obtain ⟨g, -, rfl⟩ := mem_image.mp ht
  exact mem_image.mpr ⟨h * g, mem_univ _, by simp [smulFinset_mul]⟩

/-- The slice `{S ∈ O | S ⊆ V}` is stable under an element that
preserves `V`. -/
lemma orbitSlice_closed {h : G} {O : Finset (Finset ι)} {V : Finset ι}
    (hO : ∀ t ∈ O, smulFinset (G := G) h t ∈ O)
    (hV : smulFinset (G := G) h V = V) :
    ∀ t ∈ O.filter (fun t => t ⊆ V),
      smulFinset (G := G) h t ∈ O.filter (fun t => t ⊆ V) := by
  intro t ht
  obtain ⟨htO, htV⟩ := mem_filter.mp ht
  refine mem_filter.mpr ⟨hO t htO, ?_⟩
  exact (subset_smul_iff_of_set_invariant hV).2 htV

/-- **Order-3 action mechanism.** If `h³ = 1` and `h` preserves `V`,
then `h` partitions `{S ∈ O | S ⊆ V}` into orbits of size `1` or `3`.
Consequently `c_O(V)` is congruent modulo `3` to the number of
`h`-fixed members of that slice. -/
theorem order_three_orbitCount_modEq_fixed {h : G} (hh : h ^ 3 = 1)
    {O : Finset (Finset ι)} {V : Finset ι}
    (hO : ∀ t ∈ O, smulFinset (G := G) h t ∈ O)
    (hV : smulFinset (G := G) h V = V) :
    orbitCount O V % 3 =
      ((O.filter fun t => t ⊆ V).filter
        fun t => smulFinset (G := G) h t = t).card % 3 := by
  let X := O.filter fun t => t ⊆ V
  let Fix := X.filter fun t => smulFinset (G := G) h t = t
  let Moved := X.filter fun t => smulFinset (G := G) h t ≠ t
  have hpart : X.card = Fix.card + Moved.card := by
    have := card_filter_add_card_filter_not
      (s := X) (fun t => smulFinset (G := G) h t = t)
    simpa [Fix, Moved] using this.symm
  have hclosedX := orbitSlice_closed (G := G) hO hV
  have hclosedMoved : ∀ t ∈ Moved, smulFinset (G := G) h t ∈ Moved := by
    intro t ht
    obtain ⟨htX, htne⟩ := mem_filter.mp ht
    have hhtX : smulFinset (G := G) h t ∈ X := hclosedX t htX
    refine mem_filter.mpr ⟨hhtX, ?_⟩
    intro hfix
    apply htne
    -- `h • (h • t) = h • t` and `h³ = 1` force `h • t = t`.
    have h2 : smulFinset (G := G) h (smulFinset (G := G) h t) =
        smulFinset (G := G) h t := hfix
    have h3t := smulFinset_three_eq_self (G := G) hh t
    have ht_eq_h2 : t =
        smulFinset (G := G) h (smulFinset (G := G) h t) := by
      have := congrArg (smulFinset (G := G) h) h2
      exact h3t.symm.trans this
    exact (ht_eq_h2.trans h2).symm
  have hfreeMoved : ∀ t ∈ Moved, smulFinset (G := G) h t ≠ t :=
    fun t ht => (mem_filter.mp ht).2
  have hdiv : 3 ∣ Moved.card :=
    three_dvd_card_of_order_three_free
      (smulFinset (G := G) h)
      (smulFinset_three_eq_self hh)
      hclosedMoved hfreeMoved
  have : X.card % 3 = Fix.card % 3 := by
    rw [hpart, Nat.add_mod, Nat.mod_eq_zero_of_dvd hdiv, add_zero, Nat.mod_mod]
  simpa [orbitCount, X, Fix] using this

/-- If no monomial of `O` contained in `V` is `h`-fixed, then
`3 ∣ c_O(V)`. -/
theorem order_three_dvd_orbitCount_of_no_fixed {h : G} (hh : h ^ 3 = 1)
    {O : Finset (Finset ι)} {V : Finset ι}
    (hO : ∀ t ∈ O, smulFinset (G := G) h t ∈ O)
    (hV : smulFinset (G := G) h V = V)
    (hnone : ∀ t ∈ O, t ⊆ V → smulFinset (G := G) h t ≠ t) :
    3 ∣ orbitCount O V := by
  have hmod := order_three_orbitCount_modEq_fixed (G := G) hh hO hV
  have hFix0 :
      ((O.filter fun t => t ⊆ V).filter
        fun t => smulFinset (G := G) h t = t).card = 0 := by
    refine card_eq_zero.mpr ?_
    refine eq_empty_of_forall_notMem ?_
    intro t ht
    obtain ⟨htX, htfix⟩ := mem_filter.mp ht
    obtain ⟨htO, htV⟩ := mem_filter.mp htX
    exact hnone t htO htV htfix
  have : orbitCount O V % 3 = 0 := by simpa [hFix0] using hmod
  exact Nat.dvd_of_mod_eq_zero this

lemma monomialOrbit_closed (s : Finset ι) (h : G) :
    ∀ t ∈ monomialOrbit (G := G) s,
      smulFinset (G := G) h t ∈ monomialOrbit (G := G) s :=
  fun _ ht => monomialOrbit_closed_under ht

/-- A free order-3 action cannot fix a set whose cardinality is not
divisible by `3`. -/
theorem order_three_free_not_fixed_of_not_dvd_card {h : G} (hh : h ^ 3 = 1)
    {V S : Finset ι}
    (hV : smulFinset (G := G) h V = V)
    (hfree : ∀ x ∈ V, h • x ≠ x)
    (hS : S ⊆ V) (hcard : ¬ 3 ∣ S.card) :
    smulFinset (G := G) h S ≠ S := by
  intro hfix
  have hclosed : ∀ x ∈ S, h • x ∈ S :=
    (smulFinset_invariant_iff (G := G)).1 hfix
  have hfreeS : ∀ x ∈ S, h • x ≠ x := fun x hx => hfree x (hS hx)
  exact hcard (three_dvd_card_of_order_three_free (fun x => h • x)
    (smul_three_eq_self hh) hclosed hfreeS)

/-- Consequently, on a free `h`-invariant set, every orbit of monomials
whose size is not divisible by `3` automatically satisfies
`3 ∣ c_O(V)`. -/
theorem order_three_dvd_orbitCount_of_free_not_dvd_card {h : G}
    (hh : h ^ 3 = 1) {s V : Finset ι}
    (hV : smulFinset (G := G) h V = V)
    (hfree : ∀ x ∈ V, h • x ≠ x)
    (hcard : ¬ 3 ∣ s.card) :
    3 ∣ orbitCount (monomialOrbit (G := G) s) V := by
  refine order_three_dvd_orbitCount_of_no_fixed hh
    (monomialOrbit_closed s h) hV ?_
  intro t ht htV
  have htcard : t.card = s.card := card_eq_of_mem_monomialOrbit ht
  exact order_three_free_not_fixed_of_not_dvd_card hh hV hfree htV
    (by simpa [htcard] using hcard)

/-- The `h`-orbit of a point, as a 3-element set. -/
def pointOrbit3 (h : G) (x : ι) : Finset ι :=
  {x, h • x, h • h • x}

lemma pointOrbit3_card {h : G} (hh : h ^ 3 = 1) {x : ι}
    (hx : h • x ≠ x) : (pointOrbit3 (G := G) h x).card = 3 := by
  have hne := smul_ne_self_iterate (G := G) hh hx
  have hx_notin : x ∉ ({h • x, h • h • x} : Finset ι) := by
    simp [hx.symm, hne.1.symm]
  have hx1_notin : h • x ∉ ({h • h • x} : Finset ι) := by
    simp [hne.2.symm]
  simp [pointOrbit3, card_insert_of_notMem, hx_notin, hx1_notin]

lemma mem_pointOrbit3_self (h : G) (x : ι) :
    x ∈ pointOrbit3 (G := G) h x := by
  simp [pointOrbit3]

lemma pointOrbit3_subset_of_invariant {h : G} {V : Finset ι}
    (hV : smulFinset (G := G) h V = V) {x : ι} (hx : x ∈ V) :
    pointOrbit3 (G := G) h x ⊆ V := by
  have hclosed := (smulFinset_invariant_iff (G := G)).1 hV
  intro y hy
  simp only [pointOrbit3, mem_insert, mem_singleton] at hy
  rcases hy with rfl | rfl | rfl
  · exact hx
  · exact hclosed x hx
  · exact hclosed _ (hclosed x hx)

lemma mem_pointOrbit3 {h : G} {x y : ι} :
    y ∈ pointOrbit3 (G := G) h x ↔ y = x ∨ y = h • x ∨ y = h • h • x := by
  simp [pointOrbit3]

lemma smulFinset_pointOrbit3 {h : G} (hh : h ^ 3 = 1) (x : ι) :
    smulFinset (G := G) h (pointOrbit3 (G := G) h x) =
      pointOrbit3 (G := G) h x := by
  ext y
  constructor
  · intro hy
    obtain ⟨z, hz, hyz⟩ := mem_image.mp hy
    subst hyz
    rcases (mem_pointOrbit3 (G := G)).1 hz with hz | hz | hz
    · subst hz
      exact (mem_pointOrbit3 (G := G)).2 (Or.inr (Or.inl rfl))
    · subst hz
      exact (mem_pointOrbit3 (G := G)).2 (Or.inr (Or.inr rfl))
    · subst hz
      exact (mem_pointOrbit3 (G := G)).2 (Or.inl (smul_three_eq_self hh x))
  · intro hy
    rcases (mem_pointOrbit3 (G := G)).1 hy with hyx | hyx | hyx
    · rw [hyx]
      refine mem_image.mpr ⟨h • h • x,
        (mem_pointOrbit3 (G := G)).2 (Or.inr (Or.inr rfl)), smul_three_eq_self hh x⟩
    · rw [hyx]
      exact mem_image.mpr ⟨x, (mem_pointOrbit3 (G := G)).2 (Or.inl rfl), rfl⟩
    · rw [hyx]
      exact mem_image.mpr ⟨h • x, (mem_pointOrbit3 (G := G)).2 (Or.inr (Or.inl rfl)), rfl⟩

/-- `h`-fixed 3-element subsets of `V`. -/
def fixedTriplesIn (h : G) (V : Finset ι) : Finset (Finset ι) :=
  V.powerset.filter fun S => S.card = 3 ∧ smulFinset (G := G) h S = S

/-- The free `h`-orbits contained in `V`, as 3-element sets. -/
def freeOrbitSets (h : G) (V : Finset ι) : Finset (Finset ι) :=
  V.image (pointOrbit3 (G := G) h)

lemma fixed_triple_eq_pointOrbit {h : G} (hh : h ^ 3 = 1)
    {V S : Finset ι}
    (hV : smulFinset (G := G) h V = V)
    (hfree : ∀ x ∈ V, h • x ≠ x)
    (hS : S ⊆ V) (hcard : S.card = 3)
    (hfix : smulFinset (G := G) h S = S) :
    ∃ x ∈ S, S = pointOrbit3 (G := G) h x := by
  obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < S.card)
  refine ⟨x, hx, ?_⟩
  have hclosed := (smulFinset_invariant_iff (G := G)).1 hfix
  have hsub : pointOrbit3 (G := G) h x ⊆ S := by
    intro y hy
    simp only [pointOrbit3, mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · exact hx
    · exact hclosed x hx
    · exact hclosed _ (hclosed x hx)
  have hxV : x ∈ V := hS hx
  have hcard3 : (pointOrbit3 (G := G) h x).card = 3 :=
    pointOrbit3_card hh (hfree x hxV)
  exact (eq_of_subset_of_card_le hsub (by simp [hcard, hcard3])).symm

lemma fixedTriplesIn_eq_freeOrbitSets {h : G} (hh : h ^ 3 = 1)
    {V : Finset ι}
    (hV : smulFinset (G := G) h V = V)
    (hfree : ∀ x ∈ V, h • x ≠ x) :
    fixedTriplesIn (G := G) h V = freeOrbitSets (G := G) h V := by
  ext S
  constructor
  · intro hS
    obtain ⟨hSV, hcard, hfix⟩ := by
      simpa [fixedTriplesIn] using hS
    obtain ⟨x, hxS, rfl⟩ :=
      fixed_triple_eq_pointOrbit hh hV hfree hSV hcard hfix
    exact mem_image.mpr ⟨x, hSV hxS, rfl⟩
  · intro hS
    obtain ⟨x, hxV, rfl⟩ := mem_image.mp hS
    refine mem_filter.mpr ⟨mem_powerset.mpr ?_, ?_, ?_⟩
    · exact pointOrbit3_subset_of_invariant hV hxV
    · exact pointOrbit3_card hh (hfree x hxV)
    · exact smulFinset_pointOrbit3 hh x

lemma three_mul_freeOrbitSets_card {h : G} (hh : h ^ 3 = 1)
    {V : Finset ι}
    (hV : smulFinset (G := G) h V = V)
    (hfree : ∀ x ∈ V, h • x ≠ x) :
    3 * (freeOrbitSets (G := G) h V).card = V.card := by
  -- each point lies in a unique free orbit, and each orbit has 3 points
  have hcover : V = (freeOrbitSets (G := G) h V).biUnion id := by
    ext x
    constructor
    · intro hx
      refine mem_biUnion.mpr ⟨pointOrbit3 h x, mem_image.mpr ⟨x, hx, rfl⟩, ?_⟩
      exact mem_pointOrbit3_self h x
    · intro hx
      obtain ⟨S, hS, hxS⟩ := mem_biUnion.mp hx
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hS
      exact pointOrbit3_subset_of_invariant hV hy hxS
  have hdisj : ((freeOrbitSets (G := G) h V : Finset (Finset ι)) : Set (Finset ι)).PairwiseDisjoint id := by
    intro S hS T hT hne
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hS
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hT
    refine disjoint_left.mpr ?_
    intro z hzS hzT
    apply hne
    -- z in both orbits ⇒ the two orbits coincide
    have hzV : z ∈ V := pointOrbit3_subset_of_invariant hV hx hzS
    have eqx : pointOrbit3 (G := G) h z = pointOrbit3 (G := G) h x := by
      have hsub : pointOrbit3 (G := G) h z ⊆ pointOrbit3 (G := G) h x := by
        intro w hw
        have hzS' : z ∈ pointOrbit3 (G := G) h x := hzS
        have hclosed := (smulFinset_invariant_iff (G := G)).1
          (smulFinset_pointOrbit3 (G := G) hh x)
        rcases (mem_pointOrbit3 (G := G)).1 hw with rfl | rfl | rfl
        · exact hzS'
        · exact hclosed z hzS'
        · exact hclosed _ (hclosed z hzS')
      exact eq_of_subset_of_card_le hsub (by
        simp [pointOrbit3_card hh (hfree z hzV),
          pointOrbit3_card hh (hfree x hx)])
    have eqy : pointOrbit3 (G := G) h z = pointOrbit3 (G := G) h y := by
      have hzT' : z ∈ pointOrbit3 (G := G) h y := hzT
      have hsub : pointOrbit3 (G := G) h z ⊆ pointOrbit3 (G := G) h y := by
        intro w hw
        have hclosed := (smulFinset_invariant_iff (G := G)).1
          (smulFinset_pointOrbit3 (G := G) hh y)
        rcases (mem_pointOrbit3 (G := G)).1 hw with rfl | rfl | rfl
        · exact hzT'
        · exact hclosed z hzT'
        · exact hclosed _ (hclosed z hzT')
      exact eq_of_subset_of_card_le hsub (by
        simp [pointOrbit3_card hh (hfree z hzV),
          pointOrbit3_card hh (hfree y hy)])
    exact eqx.symm.trans eqy
  have hcardU := card_biUnion hdisj (s := freeOrbitSets (G := G) h V) (t := id)
  have hsum :
      ∑ S ∈ freeOrbitSets (G := G) h V, (id S).card =
        ∑ _S ∈ freeOrbitSets (G := G) h V, 3 := by
    refine sum_congr rfl ?_
    intro S hS
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hS
    simp [pointOrbit3_card hh (hfree x hx)]
  calc
    3 * (freeOrbitSets (G := G) h V).card
        = ∑ _S ∈ freeOrbitSets (G := G) h V, 3 := by
          simp [mul_comm]
    _ = ∑ S ∈ freeOrbitSets (G := G) h V, (id S).card := hsum.symm
    _ = ((freeOrbitSets (G := G) h V).biUnion id).card := hcardU.symm
    _ = V.card := by rw [← hcover]

/-- If `V` is a union of free `h`-orbits of size `3`, the `h`-fixed
3-element monomials contained in `V` are exactly those orbits. -/
theorem order_three_fixed_triples_eq_free_orbits {h : G} (hh : h ^ 3 = 1)
    {V : Finset ι}
    (hV : smulFinset (G := G) h V = V)
    (hfree : ∀ x ∈ V, h • x ≠ x) :
    fixedTriplesIn (G := G) h V = freeOrbitSets (G := G) h V :=
  fixedTriplesIn_eq_freeOrbitSets hh hV hfree

/-- **Degree-3 free-orbit count.** If `V` is a union of `3k` free
`h`-orbits, the `h`-fixed 3-element monomials contained in `V` number
`3k ≡ 0 (mod 3)`. -/
theorem order_three_fixed_triples_card {h : G} (hh : h ^ 3 = 1)
    {V : Finset ι} {k : ℕ}
    (hV : smulFinset (G := G) h V = V)
    (hfree : ∀ x ∈ V, h • x ≠ x)
    (hk : (freeOrbitSets (G := G) h V).card = 3 * k) :
    (fixedTriplesIn (G := G) h V).card = 3 * k ∧
      3 ∣ (fixedTriplesIn (G := G) h V).card := by
  have heq := fixedTriplesIn_eq_freeOrbitSets (G := G) hh hV hfree
  constructor
  · simp [heq, hk]
  · simp [heq, hk]

/-- If every `h`-fixed triple inside `V` lies in a degree-3 orbit `O`,
and `V` is a union of `3k` free orbits, then `3 ∣ c_O(V)`. -/
theorem order_three_dvd_degree_three_orbitCount {h : G} (hh : h ^ 3 = 1)
    {O : Finset (Finset ι)} {V : Finset ι} {k : ℕ}
    (hO : ∀ t ∈ O, smulFinset (G := G) h t ∈ O)
    (hOcard : ∀ t ∈ O, t.card = 3)
    (hV : smulFinset (G := G) h V = V)
    (hfree : ∀ x ∈ V, h • x ≠ x)
    (hcover : fixedTriplesIn (G := G) h V ⊆ O)
    (hk : (freeOrbitSets (G := G) h V).card = 3 * k) :
    3 ∣ orbitCount O V := by
  have hmod := order_three_orbitCount_modEq_fixed (G := G) hh hO hV
  have hFix :
      ((O.filter fun t => t ⊆ V).filter
        fun t => smulFinset (G := G) h t = t) =
        fixedTriplesIn (G := G) h V := by
    ext t
    simp only [fixedTriplesIn, mem_filter, mem_powerset]
    constructor
    · intro ⟨⟨htO, htV⟩, htfix⟩
      exact ⟨htV, hOcard t htO, htfix⟩
    · intro ⟨htV, htcard, htfix⟩
      have htO : t ∈ O := hcover (mem_filter.mpr
        ⟨mem_powerset.mpr htV, htcard, htfix⟩)
      exact ⟨⟨htO, htV⟩, htfix⟩
  have hcardFix : 3 ∣ (fixedTriplesIn (G := G) h V).card :=
    (order_three_fixed_triples_card hh hV hfree hk).2
  have : orbitCount O V % 3 = 0 := by
    have := hmod
    rw [hFix] at this
    rw [this, Nat.mod_eq_zero_of_dvd hcardFix]
  exact Nat.dvd_of_mod_eq_zero this

/-! ### Forced `q`-equations -/

lemma zmod2_eq_one_of_ne_zero {x : ZMod 2} (hx : x ≠ 0) : x = 1 := by
  have h : x = 0 ∨ x = 1 := by revert x; decide
  exact h.resolve_left hx

/-- **Forced-`q` equation lemma.** For a `G`-invariant weak-OR pair of
degree `≤ d`, every nonempty `V` with `3 ∣ c_O(V)` for every orbit of
size `1..d` forces `q(1_V) = 1` in `ZMod 2`. -/
theorem forced_q_equation {d : ℕ}
    (q : Poly (ZMod 2) ι d) (F : Poly (ZMod 3) ι d)
    (_hq : GroupInvariant (G := G) q) (hF : GroupInvariant (G := G) F)
    (hpair : WeakORPair q F)
    (V : Finset ι) (hV : V.Nonempty)
    (hdiv : ∀ s : Finset ι, 1 ≤ s.card → s.card ≤ d →
      3 ∣ orbitCount (monomialOrbit (G := G) s) V) :
    eval q V = 1 := by
  have hF0 : eval F V = 0 :=
    orbit_divisibility_vanishing F hF V hdiv
  have hnq : eval q V ≠ 0 := by
    intro hq0
    exact hpair V hV ⟨hq0, hF0⟩
  exact zmod2_eq_one_of_ne_zero hnq

/-! ### Certificate inconsistency -/

lemma sum_orbitCount_cast_zmod2 {m : ℕ} (I : Finset (Fin m))
    (O : Finset (Finset ι)) (Vs : Fin m → Finset ι)
    (heven : Even (∑ i ∈ I, orbitCount O (Vs i))) :
    ∑ i ∈ I, (orbitCount O (Vs i) : ZMod 2) = 0 := by
  have : ((∑ i ∈ I, orbitCount O (Vs i) : ℕ) : ZMod 2) = 0 :=
    Even.natCast_zmod_two heven
  simpa [Nat.cast_sum] using this

/-- **General `H₃` certificate inconsistency theorem.** Let
`V₁, …, V_m` be nonempty sets each satisfying `3 ∣ c_O(V_i)` for every
monomial orbit of size `1..d`. If an odd subfamily `I` has
`∑_{i ∈ I} c_O(V_i)` even for every such orbit, then no `G`-invariant
degree-`≤ d` weak-OR pair exists. -/
theorem h3_certificate_inconsistency {d m : ℕ}
    (Vs : Fin m → Finset ι)
    (hV : ∀ i, (Vs i).Nonempty)
    (hdiv : ∀ i, ∀ s : Finset ι, 1 ≤ s.card → s.card ≤ d →
      3 ∣ orbitCount (monomialOrbit (G := G) s) (Vs i))
    (I : Finset (Fin m)) (hodd : Odd I.card)
    (hxor : ∀ s : Finset ι, 1 ≤ s.card → s.card ≤ d →
      Even (∑ i ∈ I, orbitCount (monomialOrbit (G := G) s) (Vs i))) :
    ¬ ∃ (q : Poly (ZMod 2) ι d) (F : Poly (ZMod 3) ι d),
        GroupInvariant (G := G) q ∧ GroupInvariant (G := G) F ∧
          WeakORPair q F := by
  rintro ⟨q, F, hq, hF, hpair⟩
  have hforced : ∀ i, eval q (Vs i) = 1 := fun i =>
    forced_q_equation q F hq hF hpair (Vs i) (hV i) (hdiv i)
  have hsum_one : ∑ i ∈ I, eval q (Vs i) = (I.card : ZMod 2) := by
    simp [hforced, sum_const, nsmul_eq_mul]
  have hone : (I.card : ZMod 2) = 1 := Odd.natCast_zmod_two hodd
  have hsum_zero : ∑ i ∈ I, eval q (Vs i) = 0 := by
    simp_rw [eval_eq_sum_orbitCount q hq]
    rw [sum_comm]
    refine sum_eq_zero ?_
    intro O _
    set a := q.coeff (Classical.choose
      (exists_rep_of_mem_allMonomialOrbits (G := G) O.2))
    have hfactor :
        ∑ i ∈ I, a * (orbitCount O.1 (Vs i) : ZMod 2) =
          a * ∑ i ∈ I, (orbitCount O.1 (Vs i) : ZMod 2) := by
      simp [mul_sum]
    rw [hfactor]
    set s := Classical.choose (exists_rep_of_mem_allMonomialOrbits (G := G) O.2)
    have hsO : monomialOrbit (G := G) s = O.1 :=
      Classical.choose_spec (exists_rep_of_mem_allMonomialOrbits (G := G) O.2)
    by_cases hdeg : s.card = 0 ∨ d < s.card
    · have : q.coeff s = 0 := q.coeff_eq_zero s hdeg
      simp [a, s, this]
    · have hpos : 1 ≤ s.card :=
        Nat.succ_le_of_lt (Nat.pos_of_ne_zero fun h0 => hdeg (Or.inl h0))
      have hle : s.card ≤ d := Nat.le_of_not_gt fun hgt => hdeg (Or.inr hgt)
      have heven : Even (∑ i ∈ I, orbitCount O.1 (Vs i)) := by
        simpa [hsO] using hxor s hpos hle
      have : ∑ i ∈ I, (orbitCount O.1 (Vs i) : ZMod 2) = 0 :=
        sum_orbitCount_cast_zmod2 I O.1 Vs heven
      simp [this]
  have : (1 : ZMod 2) = 0 := by
    calc
      (1 : ZMod 2) = (I.card : ZMod 2) := hone.symm
      _ = ∑ i ∈ I, eval q (Vs i) := hsum_one.symm
      _ = 0 := hsum_zero
  exact absurd this (by decide)

/-- Contrapositive: a `G`-invariant weak-OR pair precludes every odd
XOR-to-zero `H₃` certificate. -/
theorem h3_no_certificate_of_pair {d m : ℕ}
    (q : Poly (ZMod 2) ι d) (F : Poly (ZMod 3) ι d)
    (hq : GroupInvariant (G := G) q) (hF : GroupInvariant (G := G) F)
    (hpair : WeakORPair q F)
    (Vs : Fin m → Finset ι)
    (hV : ∀ i, (Vs i).Nonempty)
    (hdiv : ∀ i, ∀ s : Finset ι, 1 ≤ s.card → s.card ≤ d →
      3 ∣ orbitCount (monomialOrbit (G := G) s) (Vs i)) :
    ¬ ∃ I : Finset (Fin m), Odd I.card ∧
        ∀ s : Finset ι, 1 ≤ s.card → s.card ≤ d →
          Even (∑ i ∈ I, orbitCount (monomialOrbit (G := G) s) (Vs i)) := by
  rintro ⟨I, hodd, hxor⟩
  exact h3_certificate_inconsistency Vs hV hdiv I hodd hxor
    ⟨q, F, hq, hF, hpair⟩

/-! ### Symmetric BBR pair on five points -/

/-- Symmetric degree-`≤ 2` copy of `e₁` over `ZMod 2` on five points. -/
def bbr5q : Poly (ZMod 2) (Fin 5) 2 where
  coeff s := if s.card = 1 then 1 else 0
  coeff_eq_zero := by
    intro s hs
    rcases hs with h0 | hgt
    · simp [h0]
    · have : s.card ≠ 1 := by omega
      simp [this]

/-- Symmetric degree-`≤ 2` copy of `e₁` over `ZMod 3` on five points. -/
def bbr5F : Poly (ZMod 3) (Fin 5) 2 where
  coeff s := if s.card = 1 then 1 else 0
  coeff_eq_zero := by
    intro s hs
    rcases hs with h0 | hgt
    · simp [h0]
    · have : s.card ≠ 1 := by omega
      simp [this]

lemma eval_bbr5q (V : Finset (Fin 5)) : eval bbr5q V = (V.card : ZMod 2) := by
  revert V; decide

lemma eval_bbr5F (V : Finset (Fin 5)) : eval bbr5F V = (V.card : ZMod 3) := by
  revert V; decide

/-- The symmetric pair `(e₁, e₁)` is a weak-OR pair on five points:
a common zero would need weight divisible by `6`. -/
theorem bbr5_weakORPair : WeakORPair bbr5q bbr5F := by
  intro V hV hboth
  have hall : ∀ W : Finset (Fin 5),
      W.Nonempty → ¬ (eval bbr5q W = 0 ∧ eval bbr5F W = 0) := by
    decide
  exact hall V hV hboth

lemma perm_smulFinset_card (g : Equiv.Perm (Fin 5)) (s : Finset (Fin 5)) :
    (s.image fun x => g • x).card = s.card :=
  card_image_of_injective s (MulAction.injective g)

theorem bbr5q_groupInvariant :
    GroupInvariant (G := Equiv.Perm (Fin 5)) bbr5q := by
  intro g s
  simp [bbr5q, smulFinset_card]

theorem bbr5F_groupInvariant :
    GroupInvariant (G := Equiv.Perm (Fin 5)) bbr5F := by
  intro g s
  simp [bbr5F, smulFinset_card]

/-- The `H₃` forced equations are consistent for the symmetric BBR pair:
every nonempty `V` with vanishing orbit counts evaluates to `q = 1`. -/
theorem bbr5_forced_equations_consistent
    (V : Finset (Fin 5)) (hV : V.Nonempty)
    (hdiv : ∀ s : Finset (Fin 5), 1 ≤ s.card → s.card ≤ 2 →
      3 ∣ orbitCount (monomialOrbit (G := Equiv.Perm (Fin 5)) s) V) :
    eval bbr5q V = 1 :=
  forced_q_equation (G := Equiv.Perm (Fin 5)) bbr5q bbr5F
    bbr5q_groupInvariant bbr5F_groupInvariant bbr5_weakORPair V hV hdiv

/-- **BBR non-exclusion.** The general certificate theorem does not
exclude the symmetric BBR pair on five points: no odd XOR-to-zero
certificate exists, by the contrapositive of
`h3_certificate_inconsistency`. -/
theorem bbr5_h3_nonexclusion {m : ℕ}
    (Vs : Fin m → Finset (Fin 5))
    (hV : ∀ i, (Vs i).Nonempty)
    (hdiv : ∀ i, ∀ s : Finset (Fin 5), 1 ≤ s.card → s.card ≤ 2 →
      3 ∣ orbitCount (monomialOrbit (G := Equiv.Perm (Fin 5)) s) (Vs i)) :
    ¬ ∃ I : Finset (Fin m), Odd I.card ∧
        ∀ s : Finset (Fin 5), 1 ≤ s.card → s.card ≤ 2 →
          Even (∑ i ∈ I,
            orbitCount (monomialOrbit (G := Equiv.Perm (Fin 5)) s) (Vs i)) :=
  h3_no_certificate_of_pair (G := Equiv.Perm (Fin 5))
    bbr5q bbr5F bbr5q_groupInvariant bbr5F_groupInvariant bbr5_weakORPair
    Vs hV hdiv

/-! ### Concrete application: `C₃` acting on two disjoint 3-cycles -/

/-- The cyclic group of order `3`, as a fully computable inductive type. -/
inductive Cyc3 where
  | r0 | r1 | r2
  deriving DecidableEq, Repr

instance : Fintype Cyc3 where
  elems := {.r0, .r1, .r2}
  complete := by
    intro x
    cases x <;> simp

def Cyc3.mul : Cyc3 → Cyc3 → Cyc3
  | .r0, x => x
  | x, .r0 => x
  | .r1, .r1 => .r2
  | .r1, .r2 => .r0
  | .r2, .r1 => .r0
  | .r2, .r2 => .r1

def Cyc3.inv : Cyc3 → Cyc3
  | .r0 => .r0
  | .r1 => .r2
  | .r2 => .r1

instance : Mul Cyc3 := ⟨Cyc3.mul⟩
instance : One Cyc3 := ⟨.r0⟩
instance : Inv Cyc3 := ⟨Cyc3.inv⟩

instance : Group Cyc3 :=
  Group.ofLeftAxioms (by decide) (by decide) (by decide)

/-- Rotation of `{0,1,2}` and `{3,4,5}` by one step. -/
def cyc3rot1 : Fin 6 → Fin 6
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 0
  | ⟨3, _⟩ => 4
  | ⟨4, _⟩ => 5
  | ⟨5, _⟩ => 3

/-- Rotation of `{0,1,2}` and `{3,4,5}` by two steps. -/
def cyc3rot2 : Fin 6 → Fin 6
  | ⟨0, _⟩ => 2
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => 5
  | ⟨4, _⟩ => 3
  | ⟨5, _⟩ => 4

/-- `C₃` acting on `Fin 6` by cycling `{0,1,2}` and `{3,4,5}`. -/
def cyc3smul : Cyc3 → Fin 6 → Fin 6
  | .r0, x => x
  | .r1, x => cyc3rot1 x
  | .r2, x => cyc3rot2 x

instance : SMul Cyc3 (Fin 6) := ⟨cyc3smul⟩

instance : MulAction Cyc3 (Fin 6) where
  one_smul := by
    intro x
    fin_cases x <;> rfl
  mul_smul := by
    intro g h x
    cases g <;> cases h <;> fin_cases x <;> rfl

/-- First free `C₃`-orbit. -/
def c3V0 : Finset (Fin 6) := {0, 1, 2}

/-- Second free `C₃`-orbit. -/
def c3V1 : Finset (Fin 6) := {3, 4, 5}

/-- Union of the two free orbits. -/
def c3V2 : Finset (Fin 6) := univ

def c3Vs : Fin 3 → Finset (Fin 6)
  | ⟨0, _⟩ => c3V0
  | ⟨1, _⟩ => c3V1
  | ⟨2, _⟩ => c3V2

lemma c3Vs_nonempty : ∀ i : Fin 3, (c3Vs i).Nonempty := by
  intro i; fin_cases i <;> decide

lemma c3_order_three : (Cyc3.r1 : Cyc3) ^ 3 = 1 := by
  decide

lemma c3_preserves_blocks :
    smulFinset (G := Cyc3) Cyc3.r1 c3V0 = c3V0 ∧
      smulFinset (G := Cyc3) Cyc3.r1 c3V1 = c3V1 ∧
      smulFinset (G := Cyc3) Cyc3.r1 c3V2 = c3V2 := by
  decide

lemma c3_free_on_univ :
    ∀ x : Fin 6, (Cyc3.r1 : Cyc3) • x ≠ x := by
  decide

/-- Degree-1 orbit counts on the three certificate sets are multiples
of `3`, by the free order-3 action. -/
lemma c3_orbit_divisibility :
    ∀ i : Fin 3, ∀ s : Finset (Fin 6), 1 ≤ s.card → s.card ≤ 1 →
      3 ∣ orbitCount (monomialOrbit (G := Cyc3) s) (c3Vs i) := by
  decide

lemma c3_xor_certificate :
    Odd (univ : Finset (Fin 3)).card ∧
      ∀ s : Finset (Fin 6), 1 ≤ s.card → s.card ≤ 1 →
        Even (∑ i ∈ (univ : Finset (Fin 3)),
          orbitCount (monomialOrbit (G := Cyc3) s) (c3Vs i)) := by
  decide

/-- **Concrete `C₃` application.** There is no `C₃`-invariant
degree-`≤ 1` weak-OR pair on six points: the three sets
`{0,1,2}`, `{3,4,5}` and the full set form an odd XOR-to-zero
certificate. -/
theorem c3_fin6_degree_one_unsat :
    ¬ ∃ (q : Poly (ZMod 2) (Fin 6) 1) (F : Poly (ZMod 3) (Fin 6) 1),
        GroupInvariant (G := Cyc3) q ∧ GroupInvariant (G := Cyc3) F ∧
          WeakORPair q F :=
  h3_certificate_inconsistency (G := Cyc3) c3Vs c3Vs_nonempty
    c3_orbit_divisibility univ c3_xor_certificate.1 c3_xor_certificate.2

end Mod6Statements
