/-
  Core definitions for SB(m, 3).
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

theorem Vertex.ext {m : Nat} {u v : Vertex m}
    (hx : u.x = v.x) (hy : u.y = v.y) (hz : u.z = v.z) : u = v := by
  cases u; cases v; simp_all

/-- The length-3 bump rule. `true` means bump; `false` means save. -/
def bump (m y z : Nat) : Bool :=
  let k := m / 2 + 1
  let save := (y ≥ k && z < k) || (y == 0 && z != 0) || (z == 1 && y ≥ 2)
  let save := if m % 2 == 1 && m ≥ 7 && z == 1 && y ≥ k + 1 then false else save
  !save

def save (m y z : Nat) : Bool := !bump m y z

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

theorem next_x (m : Nat) (hm : m > 1) (v : Vertex m) : (next m hm v).x = v.y := by
  unfold next
  split <;> rfl

theorem next_y (m : Nat) (hm : m > 1) (v : Vertex m) : (next m hm v).y = v.z := by
  unfold next
  split <;> rfl

theorem next_z_save (m : Nat) (hm : m > 1) (v : Vertex m) (h : bump m v.y v.z = false) :
    (next m hm v).z = v.x := by
  unfold next
  simp [h, shift]

theorem next_z_bump (m : Nat) (hm : m > 1) (v : Vertex m) (h : bump m v.y v.z = true) :
    (next m hm v).z = (v.x + 1) % m := by
  unfold next
  simp [h, bumpedShift]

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

theorem bump_mod (m z : Nat) (hm : m > 0) (hz : z < m) :
    (z + m - 1 + 1) % m = z := by
  have hsum : z + m - 1 + 1 = m + z := by omega
  rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt hz]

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
      exact bump_mod m z hm0 hz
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

@[simp] theorem iterate_zero {α} (f : α → α) (a : α) : iterate f 0 a = a := rfl

@[simp] theorem iterate_succ {α} (f : α → α) (n : Nat) (a : α) :
    iterate f (n + 1) a = f (iterate f n a) := rfl

theorem iterate_succ' {α} (f : α → α) (n : Nat) (a : α) :
    iterate f (n + 1) a = iterate f n (f a) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    change f (iterate f (n + 1) a) = f (iterate f n (f a))
    rw [ih a]

theorem iterate_add_left {α} (f : α → α) (a b : Nat) (x : α) :
    iterate f (a + b) x = iterate f a (iterate f b x) := by
  induction b generalizing x with
  | zero =>
    simp [Nat.add_zero]
  | succ b ih =>
    rw [Nat.add_succ]
    change f (iterate f (a + b) x) = iterate f a (iterate f (b + 1) x)
    rw [ih]
    have hL : f (iterate f a (iterate f b x)) = iterate f (a + 1) (iterate f b x) :=
      (iterate_succ f a (iterate f b x)).symm
    have hR : iterate f a (iterate f (b + 1) x) = iterate f (a + 1) (iterate f b x) := by
      rw [iterate_succ, iterate_succ']
    rw [hL, hR]

theorem iterate_add {α} (f : α → α) (a b : Nat) (x : α) :
    iterate f (a + b) x = iterate f b (iterate f a x) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    change f (iterate f (a + b) x) = f (iterate f b (iterate f a x))
    rw [ih]

theorem iterate_injective {α} (f : α → α) (hf : Function.Injective f) (n : Nat) :
    Function.Injective (iterate f n) := by
  induction n with
  | zero => intro a b h; exact h
  | succ n ih =>
    intro a b h
    exact ih (hf h)

def origin (m : Nat) (hm : m > 1) : Vertex m :=
  { x := 0, y := 0, z := 0
    hx := Nat.lt_trans Nat.zero_lt_one hm
    hy := Nat.lt_trans Nat.zero_lt_one hm
    hz := Nat.lt_trans Nat.zero_lt_one hm }

def coordSum (v : Vertex m) : Nat := v.x + v.y + v.z

def nonzero (v : Vertex m) : Prop := v.x ≠ 0 ∧ v.y ≠ 0 ∧ v.z ≠ 0

end KnuthEx225
