/-
  Knuth TAOCP Volume 4, Pre-Fascicle 8A, Exercise 225, length 3.

  This file is the start of a core-Lean formalization. It defines SB(m, 3),
  the explicit successor, and proves that every step is a legal edge and that
  the successor is bijective. The single-cycle theorem for every m > 1 is not
  proved in this file.
-/

namespace KnuthEx225

/-- A length-3 vertex with coordinates in `0 .. m-1`. -/
structure Vertex (m : Nat) where
  x : Nat
  y : Nat
  z : Nat
  hx : x < m
  hy : y < m
  hz : z < m
deriving DecidableEq, Repr

/-- The length-3 bump rule. `true` means bump; `false` means save. -/
def bump (m y z : Nat) : Bool :=
  let k := m / 2 + 1
  let save := (y ≥ k && z < k) || (y == 0 && z != 0) || (z == 1 && y ≥ 2)
  let save := if m % 2 == 1 && m ≥ 7 && z == 1 && y ≥ k + 1 then false else save
  !save

/-- Left cyclic shift, the SAVE arc. -/
def shift (m : Nat) (v : Vertex m) : Vertex m :=
  { x := v.y, y := v.z, z := v.x, hx := v.hy, hy := v.hz, hz := v.hx }

/-- Bumped left shift, the BUMP arc. -/
def bumpedShift (m : Nat) (hm : m > 0) (v : Vertex m) : Vertex m :=
  let bumped := (v.x + 1) % m
  { x := v.y, y := v.z, z := bumped
    hx := v.hy, hy := v.hz, hz := Nat.mod_lt _ hm }

/-- The explicit successor. -/
def next (m : Nat) (hm : m > 1) (v : Vertex m) : Vertex m :=
  if bump m v.y v.z then bumpedShift m (Nat.lt_trans Nat.zero_lt_one hm) v
  else shift m v

/-- A directed edge of SB(m, 3) is a SAVE arc or a BUMP arc. -/
def IsEdge (m : Nat) (hm : m > 0) (u v : Vertex m) : Prop :=
  v = shift m u ∨ v = bumpedShift m hm u

theorem next_is_edge (m : Nat) (hm : m > 1) (v : Vertex m) :
    IsEdge m (Nat.lt_trans Nat.zero_lt_one hm) v (next m hm v) := by
  unfold next IsEdge
  split
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- Predecessor of a vertex, inverse to `next`. -/
def prev (m : Nat) (hm : m > 1) (v : Vertex m) : Vertex m :=
  let y := v.x
  let z := v.y
  let w := v.z
  if bump m y z then
    let x := (w + m - 1) % m
    { x := x, y := y, z := z
      hx := Nat.mod_lt _ (Nat.lt_trans Nat.zero_lt_one hm)
      hy := v.hx, hz := v.hy }
  else
    { x := w, y := y, z := z, hx := v.hz, hy := v.hx, hz := v.hy }

theorem Vertex.ext {m : Nat} {u v : Vertex m}
    (hx : u.x = v.x) (hy : u.y = v.y) (hz : u.z = v.z) : u = v := by
  cases u; cases v; simp_all

theorem bump_mod (m z : Nat) (hm : m > 0) (hz : z < m) :
    ((z + m - 1) % m + 1) % m = z := by
  cases z with
  | zero =>
    have h1 : (m - 1) % m = m - 1 := Nat.mod_eq_of_lt (Nat.sub_lt hm (by decide))
    have h2 : m - 1 + 1 = m := Nat.sub_add_cancel (Nat.succ_le_of_lt hm)
    simp [h1, h2, Nat.mod_self]
  | succ z =>
    have hzlt : z + 1 < m := hz
    have hred : (z + 1 + m - 1) % m = z := by
      have heq : z + 1 + m - 1 = m + z := by omega
      rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt (Nat.lt_of_succ_lt hzlt)]
    rw [hred]
    exact Nat.mod_eq_of_lt hzlt

theorem unbump_mod (m x : Nat) (hm : m > 0) (hx : x < m) :
    ((x + 1) % m + m - 1) % m = x := by
  by_cases h : x + 1 < m
  · have hx1 : (x + 1) % m = x + 1 := Nat.mod_eq_of_lt h
    rw [hx1]
    have heq : x + 1 + m - 1 = m + x := by omega
    rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt hx]
  · have heq : x + 1 = m := by omega
    have hx1 : (x + 1) % m = 0 := by simp [heq, Nat.mod_self]
    rw [hx1]
    have : (0 + m - 1) = m - 1 := by omega
    rw [this, Nat.mod_eq_of_lt (Nat.sub_lt hm (by decide))]
    omega

theorem next_prev (m : Nat) (hm : m > 1) (v : Vertex m) :
    next m hm (prev m hm v) = v := by
  cases v with
  | mk x y z hx hy hz =>
    have hm0 : m > 0 := Nat.lt_trans Nat.zero_lt_one hm
    unfold next prev
    by_cases hb : bump m x y = true
    · simp [hb, bumpedShift]
      have hsum : z + m - 1 + 1 = m + z := by omega
      rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt hz]
    · simp [hb, shift]

theorem prev_next (m : Nat) (hm : m > 1) (v : Vertex m) :
    prev m hm (next m hm v) = v := by
  cases v with
  | mk x y z hx hy hz =>
    have hm0 : m > 0 := Nat.lt_trans Nat.zero_lt_one hm
    unfold next prev
    by_cases hb : bump m y z = true
    · simp [hb, bumpedShift]
      exact unbump_mod m x hm0 hx
    · simp [hb, shift]

theorem next_injective (m : Nat) (hm : m > 1) : Function.Injective (next m hm) := by
  intro a b h
  have := congrArg (prev m hm) h
  simpa [prev_next] using this

theorem next_surjective (m : Nat) (hm : m > 1) : Function.Surjective (next m hm) := by
  intro v
  exact ⟨prev m hm v, next_prev m hm v⟩

/-- Conjunction of injectivity and surjectivity. Lean 4.37 core has no `Function.Bijective`. -/
def Bijective {α β} (f : α → β) : Prop :=
  Function.Injective f ∧ Function.Surjective f

theorem next_bijective (m : Nat) (hm : m > 1) : Bijective (next m hm) :=
  ⟨next_injective m hm, next_surjective m hm⟩

/-- Iterate a function `n` times. -/
def iterate {α} (f : α → α) : Nat → α → α
  | 0, a => a
  | n + 1, a => f (iterate f n a)

def origin (m : Nat) (hm : m > 1) : Vertex m :=
  { x := 0, y := 0, z := 0
    hx := Nat.lt_trans Nat.zero_lt_one hm
    hy := Nat.lt_trans Nat.zero_lt_one hm
    hz := Nat.lt_trans Nat.zero_lt_one hm }

/-- Boolean check that the walk from `000` has period `m^3` and visits every vertex. -/
def visit (m : Nat) (hm : m > 1) (N : Nat) (start : Vertex m) :
    Nat → Nat → Vertex m → List (Vertex m) → Bool
  | 0, _, v, seen => v == start && seen.length == N
  | fuel + 1, k, v, seen =>
    if k == N then
      v == start && seen.length == N
    else if seen.contains v then
      false
    else
      visit m hm N start fuel (k + 1) (next m hm v) (v :: seen)

def hamiltonianCheck (m : Nat) (hm : m > 1) : Bool :=
  let N := m * m * m
  visit m hm N (origin m hm) (N + 1) 0 (origin m hm) []

-- Finite checks for the boundary moduli. These are kernel evaluations.
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
theorem hamiltonian_m2 : hamiltonianCheck 2 (by decide) = true := by decide
theorem hamiltonian_m3 : hamiltonianCheck 3 (by decide) = true := by decide
theorem hamiltonian_m4 : hamiltonianCheck 4 (by decide) = true := by decide
theorem hamiltonian_m5 : hamiltonianCheck 5 (by decide) = true := by decide

#print axioms next_is_edge
#print axioms next_bijective
#print axioms hamiltonian_m2
#print axioms hamiltonian_m3
#print axioms hamiltonian_m4
#print axioms hamiltonian_m5

end KnuthEx225
