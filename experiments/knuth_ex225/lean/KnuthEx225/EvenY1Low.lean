/-
  Even row `y = 1`, columns `2 ≤ z ≤ k - 2`.
-/
import KnuthEx225.EvenLoop

namespace KnuthEx225

/-- One rise step: the first two coordinates increase and the column stays `z + m/2`. -/
theorem y1rise_block (m : Nat) (hm : m > 1) (heven : m % 2 = 0) (hm4 : 4 ≤ m)
    (z x y : Nat) (hz2 : 2 ≤ z) (hzlo : z ≤ m / 2 - 1)
    (hylo : m / 2 + 1 - z + 1 ≤ y) (hyhi : y + 1 < m / 2 + 1)
    (hx : x + 1 = y + z) (hxlt : x < m) (hx1 : x + 1 < m) :
    next m hm (next m hm (next m hm
      { x := x, y := y, z := z + m / 2
        hx := hxlt, hy := by omega, hz := by omega })) =
      { x := x + 1, y := y + 1, z := z + m / 2
        hx := hx1, hy := by omega, hz := by omega } := by
  let a : Vertex m :=
    { x := x, y := y, z := z + m / 2, hx := hxlt, hy := by omega, hz := by omega }
  have hb0 : bump m a.y a.z = true := by
    simpa [a] using bump_of_low_row m y (z + m / 2) (by omega) (by omega) (by omega)
  let b : Vertex m :=
    { x := y, y := z + m / 2, z := x + 1, hx := by omega, hy := by omega, hz := hx1 }
  have hab : next m hm a = b := by
    apply Vertex.ext
    · simp [next_x, a, b]
    · simp [next_y, a, b]
    · have hz' := next_z_bump m hm a hb0
      change (next m hm a).z = x + 1
      rw [hz']
      simp [a, Nat.mod_eq_of_lt hx1]
  have hb1 : bump m b.y b.z = true := by
    simpa [b] using bump_high_high m (z + m / 2) (x + 1) hm (by omega) (by omega)
  let c : Vertex m :=
    { x := z + m / 2, y := x + 1, z := y + 1, hx := by omega, hy := hx1, hz := by omega }
  have hbc : next m hm b = c := by
    apply Vertex.ext
    · simp [next_x, b, c]
    · simp [next_y, b, c]
    · have hz' := next_z_bump m hm b hb1
      change (next m hm b).z = y + 1
      rw [hz']
      simp [b, Nat.mod_eq_of_lt (show y + 1 < m by omega)]
  have hb2 : bump m c.y c.z = false := by
    have hex : ¬ (m % 2 = 1 ∧ 7 ≤ m ∧ y + 1 = 1 ∧ m / 2 + 2 ≤ x + 1) := by intro h; omega
    simpa [c] using save_high_low m (x + 1) (y + 1) (by omega) (by omega) hex
  have hstep : next m hm c =
      { x := x + 1, y := y + 1, z := z + m / 2
        hx := hx1, hy := by omega, hz := by omega } := by
    apply Vertex.ext
    · simp [next_x, c]
    · simp [next_y, c]
    · have hz' := next_z_save m hm c hb2
      simp [hz', c]
  change next m hm (next m hm (next m hm a)) = _
  rw [hab, hbc, hstep]

/-- Final climb: all three coordinates increase, modulo `m` in the last column. -/
theorem y1final_block (m : Nat) (hm : m > 1) (hm4 : 4 ≤ m)
    (x y z : Nat) (hxk : m / 2 + 1 ≤ x) (hx : x + 1 < m) (hyk : m / 2 + 1 ≤ y) (hy : y + 1 < m)
    (hzk : m / 2 + 1 ≤ z) (hz1 : z + 1 < m) :
    next m hm (next m hm (next m hm
      { x := x, y := y, z := z, hx := by omega, hy := by omega, hz := by omega })) =
      { x := x + 1, y := y + 1, z := z + 1
        hx := hx, hy := hy, hz := hz1 } := by
  let a : Vertex m := { x := x, y := y, z := z, hx := by omega, hy := by omega, hz := by omega }
  have hb0 : bump m a.y a.z = true := by
    simpa [a] using bump_high_high m y z hm hyk hzk
  let b : Vertex m :=
    { x := y, y := z, z := x + 1, hx := by omega, hy := by omega, hz := hx }
  have hab : next m hm a = b := by
    apply Vertex.ext
    · simp [next_x, a, b]
    · simp [next_y, a, b]
    · have hz' := next_z_bump m hm a hb0
      change (next m hm a).z = x + 1
      rw [hz']
      simp [a, Nat.mod_eq_of_lt hx]
  have hb1 : bump m b.y b.z = true := by
    simpa [b] using bump_high_high m z (x + 1) hm hzk (by omega)
  let c : Vertex m :=
    { x := z, y := x + 1, z := y + 1, hx := by omega, hy := hx, hz := hy }
  have hbc : next m hm b = c := by
    apply Vertex.ext
    · simp [next_x, b, c]
    · simp [next_y, b, c]
    · have hz' := next_z_bump m hm b hb1
      change (next m hm b).z = y + 1
      rw [hz']
      simp [b, Nat.mod_eq_of_lt hy]
  have hb2 : bump m c.y c.z = true := by
    simpa [c] using bump_high_high m (x + 1) (y + 1) hm (by omega) (by omega)
  have hstep : next m hm c =
      { x := x + 1, y := y + 1, z := z + 1
        hx := hx, hy := hy, hz := hz1 } := by
    apply Vertex.ext
    · simp [next_x, c]
    · simp [next_y, c]
    · have hz' := next_z_bump m hm c hb2
      change (next m hm c).z = z + 1
      rw [hz']
      simp [c, Nat.mod_eq_of_lt hz1]
  change next m hm (next m hm (next m hm a)) = _
  rw [hab, hbc, hstep]

end KnuthEx225

