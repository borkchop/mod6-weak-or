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

theorem y1diag_iterate (m : Nat) (hm : m > 1) (hm4 : 4 ≤ m)
    (z n : Nat) (hz2 : 2 ≤ z) (hn : z + n < m / 2 + 1) :
    iterate (next m hm) (3 * n) (y1Diag m z 1 (by omega) (by omega)) =
      y1Diag m z (n + 1) (by omega) (by omega) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hn' : z + n < m / 2 + 1 := by omega
    have hprev := ih hn'
    have hblock := y1diag_block m hm hm4 z (n + 1) hz2 (by omega) (by omega) (by omega)
    have hadd : iterate (next m hm) (3 * (n + 1)) (y1Diag m z 1 (by omega) (by omega)) =
        iterate (next m hm) 3 (iterate (next m hm) (3 * n) (y1Diag m z 1 (by omega) (by omega))) := by
      have := iterate_add (next m hm) (3 * n) 3 (y1Diag m z 1 (by omega) (by omega))
      simpa [Nat.mul_succ, Nat.add_comm] using this
    rw [hadd, hprev]
    exact hblock

theorem y1hold_iterate (m : Nat) (hm : m > 1) (heven : m % 2 = 0) (hm4 : 4 ≤ m)
    (z n : Nat) (hz2 : 2 ≤ z) (hzlo : z ≤ m / 2 - 1)
    (hn : m / 2 + 1 - z + n < m / 2 + 1) :
    iterate (next m hm) (3 * n)
        (y1Hold m z (m / 2 + 1 - z) (by omega) (by omega) (by omega)) =
      y1Hold m z (m / 2 + 1 - z + n) (by omega) (by omega) (by omega) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hn' : m / 2 + 1 - z + n < m / 2 + 1 := by omega
    have hprev := ih hn'
    have hblock := y1hold_block m hm heven hm4 z (m / 2 + 1 - z + n) hz2 hzlo (by omega) (by omega)
    have hadd :
        iterate (next m hm) (3 * (n + 1))
            (y1Hold m z (m / 2 + 1 - z) (by omega) (by omega) (by omega)) =
          iterate (next m hm) 3
            (iterate (next m hm) (3 * n)
              (y1Hold m z (m / 2 + 1 - z) (by omega) (by omega) (by omega))) := by
      have := iterate_add (next m hm) (3 * n) 3
        (y1Hold m z (m / 2 + 1 - z) (by omega) (by omega) (by omega))
      simpa [Nat.mul_succ, Nat.add_comm] using this
    rw [hadd, hprev]
    exact hblock

/-- Hold end advances to the rise start `(k, k - z + 1, z + m/2)`. -/
theorem y1hold_to_rise (m : Nat) (hm : m > 1) (heven : m % 2 = 0) (hm4 : 4 ≤ m)
    (z : Nat) (hz2 : 2 ≤ z) (hzlo : z ≤ m / 2 - 1) :
    next m hm (next m hm (next m hm
        (y1Hold m z (m / 2) (by omega) (by omega) (by omega)))) =
      { x := m / 2 + 1, y := m / 2 + 1 - z + 1, z := z + m / 2
        hx := by omega, hy := by omega, hz := by omega } := by
  let a := y1Hold m z (m / 2) (by omega) (by omega) (by omega)
  have ha : a.x = m / 2 ∧ a.y = m / 2 + 1 - z ∧ a.z = z + m / 2 := by
    simp [a, y1Hold]
  have hb0 : bump m a.y a.z = true := by
    rw [ha.2.1, ha.2.2]
    exact bump_of_low_row m (m / 2 + 1 - z) (z + m / 2) (by omega) (by omega) (by omega)
  let b : Vertex m :=
    { x := m / 2 + 1 - z, y := z + m / 2, z := m / 2 + 1
      hx := by omega, hy := by omega, hz := by omega }
  have hab : next m hm a = b := by
    apply Vertex.ext
    · simp [next_x, b, ha.2.1]
    · simp [next_y, b, ha.2.2]
    · have hz' := next_z_bump m hm a hb0
      change (next m hm a).z = m / 2 + 1
      rw [hz', ha.1]
      exact Nat.mod_eq_of_lt (by omega)
  have hb1 : bump m b.y b.z = true := by
    simpa [b] using bump_high_high m (z + m / 2) (m / 2 + 1) hm (by omega) (by omega)
  let c : Vertex m :=
    { x := z + m / 2, y := m / 2 + 1, z := m / 2 + 1 - z + 1
      hx := by omega, hy := by omega, hz := by omega }
  have hbc : next m hm b = c := by
    apply Vertex.ext
    · simp [next_x, b, c]
    · simp [next_y, b, c]
    · have hz' := next_z_bump m hm b hb1
      change (next m hm b).z = m / 2 + 1 - z + 1
      rw [hz']
      have : m / 2 + 1 - z + 1 < m := by omega
      simp [b, Nat.mod_eq_of_lt this]
  have hb2 : bump m c.y c.z = false := by
    have hex : ¬ (m % 2 = 1 ∧ 7 ≤ m ∧ m / 2 + 1 - z + 1 = 1 ∧ m / 2 + 2 ≤ m / 2 + 1) := by
      intro h; omega
    simpa [c] using save_high_low m (m / 2 + 1) (m / 2 + 1 - z + 1) (by omega) (by omega) hex
  have hstep : next m hm c =
      { x := m / 2 + 1, y := m / 2 + 1 - z + 1, z := z + m / 2
        hx := by omega, hy := by omega, hz := by omega } := by
    apply Vertex.ext
    · simp [next_x, c]
    · simp [next_y, c]
    · have hz' := next_z_save m hm c hb2
      simp [hz', c]
  rw [hab, hbc, hstep]

def y1RiseState (m z y : Nat) (hx : y + z - 1 < m) (hy : y < m) (hz : z + m / 2 < m) : Vertex m :=
  { x := y + z - 1, y := y, z := z + m / 2
    hx := hx, hy := hy, hz := hz }

theorem y1rise_iterate (m : Nat) (hm : m > 1) (heven : m % 2 = 0) (hm4 : 4 ≤ m)
    (z n : Nat) (hz2 : 2 ≤ z) (hzlo : z ≤ m / 2 - 1)
    (hn : m / 2 + 1 - z + 1 + n < m / 2 + 1) :
    iterate (next m hm) (3 * n)
        (y1RiseState m z (m / 2 + 1 - z + 1) (by omega) (by omega) (by omega)) =
      y1RiseState m z (m / 2 + 1 - z + 1 + n) (by omega) (by omega) (by omega) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hn' : m / 2 + 1 - z + 1 + n < m / 2 + 1 := by omega
    have hprev := ih hn'
    let y := m / 2 + 1 - z + 1 + n
    have hblock := y1rise_block m hm heven hm4 z (y + z - 1) y hz2 hzlo (by omega) (by omega)
      (by omega) (by omega) (by omega)
    have hadd :
        iterate (next m hm) (3 * (n + 1))
            (y1RiseState m z (m / 2 + 1 - z + 1) (by omega) (by omega) (by omega)) =
          iterate (next m hm) 3
            (iterate (next m hm) (3 * n)
              (y1RiseState m z (m / 2 + 1 - z + 1) (by omega) (by omega) (by omega))) := by
      have := iterate_add (next m hm) (3 * n) 3
        (y1RiseState m z (m / 2 + 1 - z + 1) (by omega) (by omega) (by omega))
      simpa [Nat.mul_succ, Nat.add_comm] using this
    rw [hadd, hprev]
    change next m hm (next m hm (next m hm (y1RiseState m z y (by omega) (by omega) (by omega)))) = _
    have hblock' :
        next m hm (next m hm (next m hm (y1RiseState m z y (by omega) (by omega) (by omega)))) =
          { x := y + z - 1 + 1, y := y + 1, z := z + m / 2
            hx := by omega, hy := by omega, hz := by omega } := by
      simpa [y1RiseState, y] using hblock
    rw [hblock']
    apply Vertex.ext <;> simp [y1RiseState, y] <;> omega

/-- Rise end advances to the final-climb start, when that start has not yet wrapped. -/
theorem y1rise_to_final (m : Nat) (hm : m > 1) (heven : m % 2 = 0) (hm4 : 4 ≤ m)
    (z : Nat) (hz2 : 2 ≤ z) (hzlo : z ≤ m / 2 - 2) :
    next m hm (next m hm (next m hm
        (y1RiseState m z (m / 2) (by omega) (by omega) (by omega)))) =
      { x := m / 2 + z, y := m / 2 + 1, z := z + m / 2 + 1
        hx := by omega, hy := by omega, hz := by omega } := by
  let a := y1RiseState m z (m / 2) (by omega) (by omega) (by omega)
  have ha : a.x = m / 2 + z - 1 ∧ a.y = m / 2 ∧ a.z = z + m / 2 := by
    simp [a, y1RiseState]
  have hb0 : bump m a.y a.z = true := by
    rw [ha.2.1, ha.2.2]
    exact bump_of_low_row m (m / 2) (z + m / 2) (by omega) (by omega) (by omega)
  let b : Vertex m :=
    { x := m / 2, y := z + m / 2, z := m / 2 + z
      hx := by omega, hy := by omega, hz := by omega }
  have hab : next m hm a = b := by
    apply Vertex.ext
    · simp [next_x, b, ha.2.1]
    · simp [next_y, b, ha.2.2]
    · have hz' := next_z_bump m hm a hb0
      change (next m hm a).z = m / 2 + z
      rw [hz', ha.1]
      have : m / 2 + z - 1 + 1 = m / 2 + z := by omega
      simp [this, Nat.mod_eq_of_lt (show m / 2 + z < m by omega)]
  have hb1 : bump m b.y b.z = true := by
    simpa [b] using bump_high_high m (z + m / 2) (m / 2 + z) hm (by omega) (by omega)
  let c : Vertex m :=
    { x := z + m / 2, y := m / 2 + z, z := m / 2 + 1
      hx := by omega, hy := by omega, hz := by omega }
  have hbc : next m hm b = c := by
    apply Vertex.ext
    · simp [next_x, b, c]
    · simp [next_y, b, c]
    · have hz' := next_z_bump m hm b hb1
      change (next m hm b).z = m / 2 + 1
      rw [hz']
      simp [b, Nat.mod_eq_of_lt (show m / 2 + 1 < m by omega)]
  have hb2 : bump m c.y c.z = true := by
    simpa [c] using bump_high_high m (m / 2 + z) (m / 2 + 1) hm (by omega) (by omega)
  have hstep : next m hm c =
      { x := m / 2 + z, y := m / 2 + 1, z := z + m / 2 + 1
        hx := by omega, hy := by omega, hz := by omega } := by
    apply Vertex.ext
    · simp [next_x, c]
    · simp [next_y, c]
    · have hz' := next_z_bump m hm c hb2
      change (next m hm c).z = z + m / 2 + 1
      rw [hz']
      have hlt : z + m / 2 + 1 < m := by omega
      simp [c, Nat.mod_eq_of_lt hlt]
  rw [hab, hbc, hstep]

def y1FinalState (m z n : Nat) (hx : m / 2 + z + n < m) (hy : m / 2 + 1 + n < m)
    (hz : z + m / 2 + 1 + n < m) : Vertex m :=
  { x := m / 2 + z + n, y := m / 2 + 1 + n, z := z + m / 2 + 1 + n
    hx := hx, hy := hy, hz := hz }

theorem y1final_iterate (m : Nat) (hm : m > 1) (hm4 : 4 ≤ m)
    (z n : Nat) (hz2 : 2 ≤ z) (hzlo : z ≤ m / 2 - 2)
    (hn : m / 2 + z + n < m - 1) :
    iterate (next m hm) (3 * n)
        (y1FinalState m z 0 (by omega) (by omega) (by omega)) =
      y1FinalState m z n (by omega) (by omega) (by omega) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hn' : m / 2 + z + n < m - 1 := by omega
    have hprev := ih hn'
    have hblock := y1final_block m hm hm4 (m / 2 + z + n) (m / 2 + 1 + n) (z + m / 2 + 1 + n)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have hadd :
        iterate (next m hm) (3 * (n + 1)) (y1FinalState m z 0 (by omega) (by omega) (by omega)) =
          iterate (next m hm) 3
            (iterate (next m hm) (3 * n) (y1FinalState m z 0 (by omega) (by omega) (by omega))) := by
      have := iterate_add (next m hm) (3 * n) 3 (y1FinalState m z 0 (by omega) (by omega) (by omega))
      simpa [Nat.mul_succ, Nat.add_comm] using this
    rw [hadd, hprev]
    change next m hm (next m hm (next m hm
        (y1FinalState m z n (by omega) (by omega) (by omega)))) = _
    simpa [y1FinalState, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hblock

/-- The last climb block wraps the third coordinate to `0`. -/
theorem y1final_wrap (m : Nat) (hm : m > 1) (hm4 : 4 ≤ m)
    (z : Nat) (hz2 : 2 ≤ z) (hzlo : z ≤ m / 2 - 1) :
    next m hm (next m hm (next m hm
      { x := m - 2, y := m - z - 1, z := m - 1
        hx := by omega, hy := by omega, hz := by omega })) =
      { x := m - 1, y := m - z, z := 0
        hx := by omega, hy := by omega, hz := Nat.lt_trans Nat.zero_lt_one hm } := by
  let a : Vertex m :=
    { x := m - 2, y := m - z - 1, z := m - 1, hx := by omega, hy := by omega, hz := by omega }
  have hb0 : bump m a.y a.z = true := by
    by_cases hyk : m / 2 + 1 ≤ m - z - 1
    · simpa [a] using bump_high_high m (m - z - 1) (m - 1) hm hyk (by omega)
    · have hy : m - z - 1 < m / 2 + 1 := by omega
      simpa [a] using bump_of_low_row m (m - z - 1) (m - 1) hy (by omega) (by omega)
  let b : Vertex m :=
    { x := m - z - 1, y := m - 1, z := m - 1, hx := by omega, hy := by omega, hz := by omega }
  have hab : next m hm a = b := by
    apply Vertex.ext
    · simp [next_x, a, b]
    · simp [next_y, a, b]
    · have hz' := next_z_bump m hm a hb0
      change (next m hm a).z = m - 1
      rw [hz']
      have : m - 2 + 1 = m - 1 := by omega
      simp [a, this, Nat.mod_eq_of_lt (show m - 1 < m by omega)]
  have hb1 : bump m b.y b.z = true := by
    simpa [b] using bump_high_high m (m - 1) (m - 1) hm (by omega) (by omega)
  let c : Vertex m :=
    { x := m - 1, y := m - 1, z := m - z, hx := by omega, hy := by omega, hz := by omega }
  have hbc : next m hm b = c := by
    apply Vertex.ext
    · simp [next_x, b, c]
    · simp [next_y, b, c]
    · have hz' := next_z_bump m hm b hb1
      change (next m hm b).z = m - z
      rw [hz']
      have : m - z - 1 + 1 = m - z := by omega
      simp [b, this, Nat.mod_eq_of_lt (show m - z < m by omega)]
  have hb2 : bump m c.y c.z = true := by
    simpa [c] using bump_high_high m (m - 1) (m - z) hm (by omega) (by omega)
  have hstep : next m hm c =
      { x := m - 1, y := m - z, z := 0
        hx := by omega, hy := by omega, hz := Nat.lt_trans Nat.zero_lt_one hm } := by
    apply Vertex.ext
    · simp [next_x, c]
    · simp [next_y, c]
    · have hz' := next_z_bump m hm c hb2
      change (next m hm c).z = 0
      rw [hz']
      have : m - 1 + 1 = m := Nat.sub_add_cancel (by omega)
      simp [c, this, Nat.mod_self]
  rw [hab, hbc, hstep]

/-- From `(m-1, m-z, 0)` the walk returns to `(0, m-1, m-z)`. -/
theorem y1_tail (m : Nat) (hm : m > 1) (hm4 : 4 ≤ m)
    (z : Nat) (hz2 : 2 ≤ z) (hzlo : z ≤ m / 2 - 1) :
    next m hm (next m hm
      { x := m - 1, y := m - z, z := 0
        hx := by omega, hy := by omega, hz := Nat.lt_trans Nat.zero_lt_one hm }) =
      sectionPoint m (m - 1) (m - z) (by omega) (by omega) hm := by
  let a : Vertex m :=
    { x := m - 1, y := m - z, z := 0, hx := by omega, hy := by omega, hz := Nat.lt_trans Nat.zero_lt_one hm }
  have hb0 : bump m a.y a.z = false := by
    have hex : ¬ (m % 2 = 1 ∧ 7 ≤ m ∧ (0 : Nat) = 1 ∧ m / 2 + 2 ≤ m - z) := by intro h; omega
    simpa [a] using save_high_low m (m - z) 0 (by omega) (by omega) hex
  let b : Vertex m :=
    { x := m - z, y := 0, z := m - 1, hx := by omega, hy := Nat.lt_trans Nat.zero_lt_one hm, hz := by omega }
  have hab : next m hm a = b := by
    apply Vertex.ext
    · simp [next_x, a, b]
    · simp [next_y, a, b]
    · have hz' := next_z_save m hm a hb0
      simp [hz', a, b]
  have hb1 : bump m b.y b.z = false := by
    simpa [b] using save_zero_nonzero m (m - 1) (by omega)
  let c := sectionPoint m (m - 1) (m - z) (by omega) (by omega) hm
  have hbc : next m hm b = c := by
    apply Vertex.ext
    · simp [next_x, b, c, sectionPoint]
    · simp [next_y, b, c, sectionPoint]
    · have hz' := next_z_save m hm b hb1
      simp [hz', b, c, sectionPoint]
  rw [hab, hbc]

end KnuthEx225




