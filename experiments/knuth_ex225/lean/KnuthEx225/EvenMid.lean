/-
  Even middle rows `2 ≤ y < k` and columns `2 ≤ z ≤ k - 2`.
-/
import KnuthEx225.EvenY1Return

namespace KnuthEx225

def midClimb (m y z t : Nat) (ht : t < m) (hy : y + t - 1 < m) (hz : z + t < m) : Vertex m :=
  { x := t, y := y + t - 1, z := z + t, hx := ht, hy := hy, hz := hz }

/-- One climb block on an even middle row, while both moving coordinates stay at most `k`. -/
theorem midclimb_block (m : Nat) (hm : m > 1) (hm4 : 4 ≤ m)
    (y z t : Nat) (hy2 : 2 ≤ y) (hz2 : 2 ≤ z)
    (ht1 : 1 ≤ t) (hsec : y + t - 1 ≤ m / 2 + 1) (hthird : z + t ≤ m / 2 + 1)
    (hnextSec : y + t ≤ m / 2 + 1) (hnextThird : z + t + 1 ≤ m / 2 + 1) :
    next m hm (next m hm (next m hm
        (midClimb m y z t (by omega) (by omega) (by omega)))) =
      midClimb m y z (t + 1) (by omega) (by omega) (by omega) := by
  let a := midClimb m y z t (by omega) (by omega) (by omega)
  have hb0 : bump m a.y a.z = true := by
    by_cases ht : t = 1
    · subst ht
      -- second coordinate is `y`, which may be below `k`
      by_cases hyk : y < m / 2 + 1
      · simpa [a, midClimb] using bump_of_low_row m y (z + 1) hyk (by omega) (by omega)
      · have : y = m / 2 + 1 := by omega
        subst this
        simpa [a, midClimb] using bump_high_high m (m / 2 + 1) (z + 1) hm (by omega) (by omega)
    · by_cases hlow : y + t - 1 < m / 2 + 1
      · simpa [a, midClimb] using bump_of_low_row m (y + t - 1) (z + t) hlow (by omega) (by omega)
      · have : y + t - 1 = m / 2 + 1 := by omega
        rw [show a.y = y + t - 1 by simp [a, midClimb], show a.z = z + t by simp [a, midClimb], this]
        exact bump_high_high m (m / 2 + 1) (z + t) hm (by omega) (by omega)
  let b : Vertex m :=
    { x := y + t - 1, y := z + t, z := t + 1
      hx := by omega, hy := by omega, hz := by omega }
  have hab : next m hm a = b := by
    apply Vertex.ext
    · simp [next_x, a, b, midClimb]
    · simp [next_y, a, b, midClimb]
    · have hz' := next_z_bump m hm a hb0
      change (next m hm a).z = t + 1
      rw [hz']
      simp [a, midClimb, Nat.mod_eq_of_lt (show t + 1 < m by omega)]
  have hb1 : bump m b.y b.z = true := by
    by_cases hlow : z + t < m / 2 + 1
    · simpa [b] using bump_of_low_row m (z + t) (t + 1) hlow (by omega) (by omega)
    · have : z + t = m / 2 + 1 := by omega
      rw [show b.y = z + t by simp [b], this]
      exact bump_high_high m (m / 2 + 1) (t + 1) hm (by omega) (by omega)
  let c : Vertex m :=
    { x := z + t, y := t + 1, z := y + t
      hx := by omega, hy := by omega, hz := by omega }
  have hbc : next m hm b = c := by
    apply Vertex.ext
    · simp [next_x, b, c]
    · simp [next_y, b, c]
    · have hz' := next_z_bump m hm b hb1
      change (next m hm b).z = y + t
      rw [hz']
      have : y + t - 1 + 1 = y + t := by omega
      simp [b, this, Nat.mod_eq_of_lt (show y + t < m by omega)]
  have hb2 : bump m c.y c.z = true := by
    by_cases hlow : t + 1 < m / 2 + 1
    · simpa [c] using bump_of_low_row m (t + 1) (y + t) hlow (by omega) (by omega)
    · have : t + 1 = m / 2 + 1 := by omega
      rw [show c.y = t + 1 by simp [c], this]
      exact bump_high_high m (m / 2 + 1) (y + t) hm (by omega) (by omega)
  have hstep : next m hm c = midClimb m y z (t + 1) (by omega) (by omega) (by omega) := by
    apply Vertex.ext
    · simp [next_x, c, midClimb]
    · rw [next_y]
      change c.z = y + (t + 1) - 1
      simp [c]
    · have hz' := next_z_bump m hm c hb2
      change (next m hm c).z = z + (t + 1)
      rw [hz']
      have hlt : z + t + 1 < m := by omega
      have : (c.x + 1) % m = z + t + 1 := by
        simp [c, Nat.mod_eq_of_lt hlt]
      rw [this]
      omega
  rw [hab, hbc, hstep]

theorem even_not_odd_exception (m y z : Nat) (heven : m % 2 = 0) :
    ¬ (m % 2 = 1 ∧ 7 ≤ m ∧ z = 1 ∧ m / 2 + 2 ≤ y) := by
  intro h
  omega

theorem mid_prefix (m : Nat) (hm : m > 1) (hm4 : 4 ≤ m)
    (y z : Nat) (hy : y < m) (hz : z < m)
    (hy2 : 2 ≤ y) (hyk : y < m / 2 + 1) (hz2 : 2 ≤ z) (hzlo : z ≤ m / 2 - 1) :
    iterate (next m hm) 3 (sectionPoint m y z hy hz hm) =
      midClimb m y z 1 (by omega) (by omega) (by omega) := by
  let v0 := sectionPoint m y z hy hz hm
  have hb0 : bump m v0.y v0.z = true := by
    simpa [v0, sectionPoint] using bump_of_low_row m y z hyk (by omega) (by omega)
  let v1 : Vertex m :=
    { x := y, y := z, z := 1, hx := hy, hy := hz, hz := by omega }
  have h1 : next m hm v0 = v1 := by
    apply Vertex.ext
    · simp [next_x, v0, v1, sectionPoint]
    · simp [next_y, v0, v1, sectionPoint]
    · have hz' := next_z_bump m hm v0 hb0
      change (next m hm v0).z = 1
      rw [hz']
      simp [v0, sectionPoint, Nat.mod_eq_of_lt (show 1 < m by omega)]
  have hb1 : bump m v1.y v1.z = false := by
    have hex : ¬ (m % 2 = 1 ∧ 7 ≤ m ∧ m / 2 + 2 ≤ z) := by intro h; omega
    simpa [v1] using save_z_one m z hz2 hex
  let v2 : Vertex m :=
    { x := z, y := 1, z := y, hx := hz, hy := by omega, hz := hy }
  have h2 : next m hm v1 = v2 := by
    apply Vertex.ext
    · simp [next_x, v1, v2]
    · simp [next_y, v1, v2]
    · have hz' := next_z_save m hm v1 hb1
      simp [hz', v1, v2]
  have hb2 : bump m v2.y v2.z = true := by
    simpa [v2] using bump_of_y_one m y hm
  have h3 : next m hm v2 = midClimb m y z 1 (by omega) (by omega) (by omega) := by
    apply Vertex.ext
    · simp [next_x, v2, midClimb]
    · simp [next_y, v2, midClimb]
    · have hz' := next_z_bump m hm v2 hb2
      change (next m hm v2).z = z + 1
      rw [hz']
      have : z + 1 < m := by omega
      simp [v2, Nat.mod_eq_of_lt this]
  change next m hm (next m hm (next m hm v0)) = _
  rw [h1, h2, h3]

theorem midclimb_iterate (m : Nat) (hm : m > 1) (hm4 : 4 ≤ m)
    (y z n : Nat) (hy2 : 2 ≤ y) (hz2 : 2 ≤ z)
    (hsec : y + n ≤ m / 2 + 1) (hthird : z + n + 1 ≤ m / 2 + 1) :
    iterate (next m hm) (3 * n) (midClimb m y z 1 (by omega) (by omega) (by omega)) =
      midClimb m y z (n + 1) (by omega) (by omega) (by omega) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hprev := ih (by omega) (by omega)
    have hblock := midclimb_block m hm hm4 y z (n + 1) hy2 hz2 (by omega)
      (by omega) (by omega) (by omega) (by omega)
    have hadd :
        iterate (next m hm) (3 * (n + 1)) (midClimb m y z 1 (by omega) (by omega) (by omega)) =
          iterate (next m hm) 3
            (iterate (next m hm) (3 * n) (midClimb m y z 1 (by omega) (by omega) (by omega))) := by
      have := iterate_add (next m hm) (3 * n) 3 (midClimb m y z 1 (by omega) (by omega) (by omega))
      simpa [Nat.mul_succ, Nat.add_comm] using this
    rw [hadd, hprev]
    exact hblock

def midHold (m col t third : Nat) (ht : t < m) (hc : col < m) (hz : third < m) : Vertex m :=
  { x := t, y := col, z := third, hx := ht, hy := hc, hz := hz }

/-- Hold block: the middle coordinate stays fixed while the first and third rise. -/
theorem midhold_block (m : Nat) (hm : m > 1) (heven : m % 2 = 0) (hm4 : 4 ≤ m)
    (col t third : Nat)
    (hcol : 2 ≤ col) (ht : 2 ≤ t) (htk : t + 1 < m / 2 + 1)
    (hthird : m / 2 + 1 ≤ third) (hthird1 : third + 1 < m) (hcolM : col < m) :
    next m hm (next m hm (next m hm
        (midHold m col t third (by omega) hcolM (by omega)))) =
      midHold m col (t + 1) (third + 1) (by omega) hcolM (by omega) := by
  let a := midHold m col t third (by omega) hcolM (by omega)
  have hb0 : bump m a.y a.z = true := by
    by_cases hlow : col < m / 2 + 1
    · simpa [a, midHold] using bump_of_low_row m col third hlow (by omega) (by omega)
    · have hck : m / 2 + 1 ≤ col := by omega
      simpa [a, midHold] using bump_high_high m col third hm hck hthird
  let b : Vertex m :=
    { x := col, y := third, z := t + 1, hx := hcolM, hy := by omega, hz := by omega }
  have hab : next m hm a = b := by
    apply Vertex.ext
    · simp [next_x, a, b, midHold]
    · simp [next_y, a, b, midHold]
    · have hz' := next_z_bump m hm a hb0
      change (next m hm a).z = t + 1
      rw [hz']
      simp [a, midHold, Nat.mod_eq_of_lt (show t + 1 < m by omega)]
  have hb1 : bump m b.y b.z = false := by
    have hex := even_not_odd_exception m third (t + 1) heven
    simpa [b] using save_high_low m third (t + 1) hthird (by omega) hex
  let c : Vertex m :=
    { x := third, y := t + 1, z := col, hx := by omega, hy := by omega, hz := hcolM }
  have hbc : next m hm b = c := by
    apply Vertex.ext
    · simp [next_x, b, c]
    · simp [next_y, b, c]
    · have hz' := next_z_save m hm b hb1
      simp [hz', b, c]
  have hb2 : bump m c.y c.z = true := by
    simpa [c] using bump_of_low_row m (t + 1) col (by omega) (by omega) (by omega)
  have hstep : next m hm c = midHold m col (t + 1) (third + 1) (by omega) hcolM (by omega) := by
    apply Vertex.ext
    · simp [next_x, c, midHold]
    · simp [next_y, c, midHold]
    · have hz' := next_z_bump m hm c hb2
      change (next m hm c).z = third + 1
      rw [hz']
      simp [c, Nat.mod_eq_of_lt hthird1]
  rw [hab, hbc, hstep]

theorem midhold_iterate (m : Nat) (hm : m > 1) (heven : m % 2 = 0) (hm4 : 4 ≤ m)
    (col t0 third0 n : Nat)
    (hcol : 2 ≤ col) (ht0 : 2 ≤ t0) (hcolM : col < m)
    (hthird : m / 2 + 1 ≤ third0)
    (hn : t0 + n < m / 2 + 1) (hthirdN : third0 + n < m) :
    iterate (next m hm) (3 * n) (midHold m col t0 third0 (by omega) hcolM (by omega)) =
      midHold m col (t0 + n) (third0 + n) (by omega) hcolM (by omega) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hprev := ih (by omega) (by omega)
    have hblock := midhold_block m hm heven hm4 col (t0 + n) (third0 + n)
      hcol (by omega) (by omega) (by omega) (by omega) hcolM
    have hadd :
        iterate (next m hm) (3 * (n + 1)) (midHold m col t0 third0 (by omega) hcolM (by omega)) =
          iterate (next m hm) 3
            (iterate (next m hm) (3 * n) (midHold m col t0 third0 (by omega) hcolM (by omega))) := by
      have := iterate_add (next m hm) (3 * n) 3
        (midHold m col t0 third0 (by omega) hcolM (by omega))
      simpa [Nat.mul_succ, Nat.add_comm] using this
    rw [hadd, hprev]
    exact hblock

def midVert (m x yv zv : Nat) (hx : x < m) (hy : yv < m) (hz : zv < m) : Vertex m :=
  { x := x, y := yv, z := zv, hx := hx, hy := hy, hz := hz }

/-- Vertical block: the first coordinate stays fixed while the other two rise. -/
theorem midvert_block (m : Nat) (hm : m > 1) (heven : m % 2 = 0) (hm4 : 4 ≤ m)
    (x yv zv : Nat)
    (hx2 : 2 ≤ x) (hxk : x < m / 2 + 1)
    (hyk : m / 2 + 1 ≤ yv) (hy1 : yv + 1 < m)
    (hz2 : 2 ≤ zv) (hzk : zv < m / 2 + 1) :
    next m hm (next m hm (next m hm
        (midVert m x yv zv (by omega) (by omega) (by omega)))) =
      midVert m x (yv + 1) (zv + 1) (by omega) (by omega) (by omega) := by
  let a := midVert m x yv zv (by omega) (by omega) (by omega)
  have hb0 : bump m a.y a.z = false := by
    have hex := even_not_odd_exception m yv zv heven
    simpa [a, midVert] using save_high_low m yv zv hyk hzk hex
  let b : Vertex m :=
    { x := yv, y := zv, z := x, hx := by omega, hy := by omega, hz := by omega }
  have hab : next m hm a = b := by
    apply Vertex.ext
    · simp [next_x, a, b, midVert]
    · simp [next_y, a, b, midVert]
    · have hz' := next_z_save m hm a hb0
      rw [hz']
      simp [a, b, midVert]
  have hb1 : bump m b.y b.z = true := by
    simpa [b] using bump_of_low_row m zv x hzk (by omega) (by omega)
  let c : Vertex m :=
    { x := zv, y := x, z := yv + 1, hx := by omega, hy := by omega, hz := by omega }
  have hbc : next m hm b = c := by
    apply Vertex.ext
    · simp [next_x, b, c]
    · simp [next_y, b, c]
    · have hz' := next_z_bump m hm b hb1
      change (next m hm b).z = yv + 1
      rw [hz']
      simp [b, Nat.mod_eq_of_lt hy1]
  have hb2 : bump m c.y c.z = true := by
    simpa [c] using bump_of_low_row m x (yv + 1) hxk (by omega) (by omega)
  have hstep : next m hm c = midVert m x (yv + 1) (zv + 1) (by omega) (by omega) (by omega) := by
    apply Vertex.ext
    · simp [next_x, c, midVert]
    · simp [next_y, c, midVert]
    · have hz' := next_z_bump m hm c hb2
      change (next m hm c).z = zv + 1
      rw [hz']
      have : zv + 1 < m := by omega
      simp [c, Nat.mod_eq_of_lt this]
  rw [hab, hbc, hstep]

theorem midvert_iterate (m : Nat) (hm : m > 1) (heven : m % 2 = 0) (hm4 : 4 ≤ m)
    (x y0 z0 n : Nat)
    (hx2 : 2 ≤ x) (hxk : x < m / 2 + 1)
    (hyk : m / 2 + 1 ≤ y0) (hz2 : 2 ≤ z0)
    (hn : z0 + n ≤ m / 2 + 1) (hyN : y0 + n < m) :
    iterate (next m hm) (3 * n) (midVert m x y0 z0 (by omega) (by omega) (by omega)) =
      midVert m x (y0 + n) (z0 + n) (by omega) (by omega) (by omega) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hprev := ih (by omega) (by omega)
    have hblock := midvert_block m hm heven hm4 x (y0 + n) (z0 + n)
      hx2 hxk (by omega) (by omega) (by omega) (by omega)
    have hadd :
        iterate (next m hm) (3 * (n + 1)) (midVert m x y0 z0 (by omega) (by omega) (by omega)) =
          iterate (next m hm) 3
            (iterate (next m hm) (3 * n) (midVert m x y0 z0 (by omega) (by omega) (by omega))) := by
      have := iterate_add (next m hm) (3 * n) 3
        (midVert m x y0 z0 (by omega) (by omega) (by omega))
      simpa [Nat.mul_succ, Nat.add_comm] using this
    rw [hadd, hprev]
    exact hblock

/-- Rise block: the third coordinate stays fixed while the first two rise. -/
theorem midrise_block (m : Nat) (hm : m > 1) (heven : m % 2 = 0) (hm4 : 4 ≤ m)
    (t col third : Nat)
    (ht : m / 2 + 1 ≤ t + 1) (ht1 : t + 1 < m)
    (hcol : 2 ≤ col) (hcolk : col + 1 < m / 2 + 1)
    (hthird : m / 2 + 1 ≤ third) (hthirdM : third < m) :
    next m hm (next m hm (next m hm
        (midHold m col t third (by omega) (by omega) hthirdM))) =
      midHold m (col + 1) (t + 1) third (by omega) (by omega) hthirdM := by
  let a := midHold m col t third (by omega) (by omega) hthirdM
  have hb0 : bump m a.y a.z = true := by
    simpa [a, midHold] using bump_of_low_row m col third (by omega) (by omega) (by omega)
  let b : Vertex m :=
    { x := col, y := third, z := t + 1, hx := by omega, hy := hthirdM, hz := by omega }
  have hab : next m hm a = b := by
    apply Vertex.ext
    · simp [next_x, a, b, midHold]
    · simp [next_y, a, b, midHold]
    · have hz' := next_z_bump m hm a hb0
      change (next m hm a).z = t + 1
      rw [hz']
      simp [a, midHold, Nat.mod_eq_of_lt ht1]
  have hb1 : bump m b.y b.z = true := by
    simpa [b] using bump_high_high m third (t + 1) hm hthird ht
  let c : Vertex m :=
    { x := third, y := t + 1, z := col + 1, hx := hthirdM, hy := by omega, hz := by omega }
  have hbc : next m hm b = c := by
    apply Vertex.ext
    · simp [next_x, b, c]
    · simp [next_y, b, c]
    · have hz' := next_z_bump m hm b hb1
      change (next m hm b).z = col + 1
      rw [hz']
      simp [b, Nat.mod_eq_of_lt (show col + 1 < m by omega)]
  have hb2 : bump m c.y c.z = false := by
    have hex := even_not_odd_exception m (t + 1) (col + 1) heven
    simpa [c] using save_high_low m (t + 1) (col + 1) ht (by omega) hex
  have hstep : next m hm c = midHold m (col + 1) (t + 1) third (by omega) (by omega) hthirdM := by
    apply Vertex.ext
    · simp [next_x, c, midHold]
    · simp [next_y, c, midHold]
    · have hz' := next_z_save m hm c hb2
      simp [hz', c, midHold]
  rw [hab, hbc, hstep]

theorem midrise_iterate (m : Nat) (hm : m > 1) (heven : m % 2 = 0) (hm4 : 4 ≤ m)
    (t0 col0 third n : Nat)
    (ht0 : m / 2 ≤ t0) (hcol0 : 2 ≤ col0)
    (hthird : m / 2 + 1 ≤ third) (hthirdM : third < m)
    (hn : col0 + n < m / 2 + 1) (htN : t0 + n < m) :
    iterate (next m hm) (3 * n) (midHold m col0 t0 third (by omega) (by omega) hthirdM) =
      midHold m (col0 + n) (t0 + n) third (by omega) (by omega) hthirdM := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hprev := ih (by omega) (by omega)
    have hblock := midrise_block m hm heven hm4 (t0 + n) (col0 + n) third
      (by omega) (by omega) (by omega) (by omega) hthird hthirdM
    have hadd :
        iterate (next m hm) (3 * (n + 1)) (midHold m col0 t0 third (by omega) (by omega) hthirdM) =
          iterate (next m hm) 3
            (iterate (next m hm) (3 * n) (midHold m col0 t0 third (by omega) (by omega) hthirdM)) := by
      have := iterate_add (next m hm) (3 * n) 3
        (midHold m col0 t0 third (by omega) (by omega) hthirdM)
      simpa [Nat.mul_succ, Nat.add_comm] using this
    rw [hadd, hprev]
    exact hblock

def midFinal (m x y z : Nat) (hx : x < m) (hy : y < m) (hz : z < m) : Vertex m :=
  { x := x, y := y, z := z, hx := hx, hy := hy, hz := hz }

/-- Final climb: all three coordinates rise by one. -/
theorem midfinal_block (m : Nat) (hm : m > 1) (hm4 : 4 ≤ m)
    (x y z : Nat)
    (hx : m / 2 ≤ x) (hx1 : x + 1 < m)
    (hy : m / 2 ≤ y) (hy1 : y + 1 < m)
    (hz : m / 2 + 1 ≤ z) (hz1 : z + 1 < m) :
    next m hm (next m hm (next m hm
        (midFinal m x y z (by omega) (by omega) (by omega)))) =
      midFinal m (x + 1) (y + 1) (z + 1) (by omega) (by omega) (by omega) := by
  let a := midFinal m x y z (by omega) (by omega) (by omega)
  have hb0 : bump m a.y a.z = true := by
    by_cases hlow : y < m / 2 + 1
    · simpa [a, midFinal] using bump_of_low_row m y z hlow (by omega) (by omega)
    · have hyk : m / 2 + 1 ≤ y := by omega
      simpa [a, midFinal] using bump_high_high m y z hm hyk hz
  let b : Vertex m :=
    { x := y, y := z, z := x + 1, hx := by omega, hy := by omega, hz := by omega }
  have hab : next m hm a = b := by
    apply Vertex.ext
    · simp [next_x, a, b, midFinal]
    · simp [next_y, a, b, midFinal]
    · have hz' := next_z_bump m hm a hb0
      change (next m hm a).z = x + 1
      rw [hz']
      simp [a, midFinal, Nat.mod_eq_of_lt hx1]
  have hb1 : bump m b.y b.z = true := by
    simpa [b] using bump_high_high m z (x + 1) hm hz (by omega)
  let c : Vertex m :=
    { x := z, y := x + 1, z := y + 1, hx := by omega, hy := by omega, hz := by omega }
  have hbc : next m hm b = c := by
    apply Vertex.ext
    · simp [next_x, b, c]
    · simp [next_y, b, c]
    · have hz' := next_z_bump m hm b hb1
      change (next m hm b).z = y + 1
      rw [hz']
      simp [b, Nat.mod_eq_of_lt hy1]
  have hb2 : bump m c.y c.z = true := by
    simpa [c] using bump_high_high m (x + 1) (y + 1) hm (by omega) (by omega)
  have hstep : next m hm c = midFinal m (x + 1) (y + 1) (z + 1) (by omega) (by omega) (by omega) := by
    apply Vertex.ext
    · simp [next_x, c, midFinal]
    · simp [next_y, c, midFinal]
    · have hz' := next_z_bump m hm c hb2
      change (next m hm c).z = z + 1
      rw [hz']
      simp [c, Nat.mod_eq_of_lt hz1]
  rw [hab, hbc, hstep]

theorem midfinal_iterate (m : Nat) (hm : m > 1) (hm4 : 4 ≤ m)
    (x0 y0 z0 n : Nat)
    (hx0 : m / 2 ≤ x0) (hy0 : m / 2 ≤ y0) (hz0 : m / 2 + 1 ≤ z0)
    (hnx : x0 + n < m) (hny : y0 + n < m) (hnz : z0 + n < m) :
    iterate (next m hm) (3 * n) (midFinal m x0 y0 z0 (by omega) (by omega) (by omega)) =
      midFinal m (x0 + n) (y0 + n) (z0 + n) (by omega) (by omega) (by omega) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hprev := ih (by omega) (by omega) (by omega)
    have hblock := midfinal_block m hm hm4 (x0 + n) (y0 + n) (z0 + n)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have hadd :
        iterate (next m hm) (3 * (n + 1)) (midFinal m x0 y0 z0 (by omega) (by omega) (by omega)) =
          iterate (next m hm) 3
            (iterate (next m hm) (3 * n) (midFinal m x0 y0 z0 (by omega) (by omega) (by omega))) := by
      have := iterate_add (next m hm) (3 * n) 3
        (midFinal m x0 y0 z0 (by omega) (by omega) (by omega))
      simpa [Nat.mul_succ, Nat.add_comm] using this
    rw [hadd, hprev]
    exact hblock

/-- Wrap from a state whose third coordinate is `m - 1`. -/
theorem mid_wrap (m : Nat) (hm : m > 1) (hm4 : 4 ≤ m)
    (x y : Nat) (hx : m / 2 ≤ x) (hx1 : x + 1 < m)
    (hy : m / 2 ≤ y) (hy1 : y + 1 < m) :
    next m hm (next m hm (next m hm
        (midFinal m x y (m - 1) (by omega) (by omega) (by omega)))) =
      midFinal m (x + 1) (y + 1) 0 (by omega) (by omega) (Nat.lt_trans Nat.zero_lt_one hm) := by
  let a := midFinal m x y (m - 1) (by omega) (by omega) (by omega)
  have hb0 : bump m a.y a.z = true := by
    by_cases hlow : y < m / 2 + 1
    · simpa [a, midFinal] using bump_of_low_row m y (m - 1) hlow (by omega) (by omega)
    · have hyk : m / 2 + 1 ≤ y := by omega
      simpa [a, midFinal] using bump_high_high m y (m - 1) hm hyk (by omega)
  let b : Vertex m :=
    { x := y, y := m - 1, z := x + 1, hx := by omega, hy := by omega, hz := by omega }
  have hab : next m hm a = b := by
    apply Vertex.ext
    · simp [next_x, a, b, midFinal]
    · simp [next_y, a, b, midFinal]
    · have hz' := next_z_bump m hm a hb0
      change (next m hm a).z = x + 1
      rw [hz']
      simp [a, midFinal, Nat.mod_eq_of_lt hx1]
  have hb1 : bump m b.y b.z = true := by
    simpa [b] using bump_high_high m (m - 1) (x + 1) hm (by omega) (by omega)
  let c : Vertex m :=
    { x := m - 1, y := x + 1, z := y + 1, hx := by omega, hy := by omega, hz := by omega }
  have hbc : next m hm b = c := by
    apply Vertex.ext
    · simp [next_x, b, c]
    · simp [next_y, b, c]
    · have hz' := next_z_bump m hm b hb1
      change (next m hm b).z = y + 1
      rw [hz']
      have : y + 1 < m := hy1
      have hxeq : y + 1 = y + 1 := rfl
      simp [b, Nat.mod_eq_of_lt this]
  have hb2 : bump m c.y c.z = true := by
    simpa [c] using bump_high_high m (x + 1) (y + 1) hm (by omega) (by omega)
  have hstep : next m hm c =
      midFinal m (x + 1) (y + 1) 0 (by omega) (by omega) (Nat.lt_trans Nat.zero_lt_one hm) := by
    apply Vertex.ext
    · simp [next_x, c, midFinal]
    · simp [next_y, c, midFinal]
    · have hz' := next_z_bump m hm c hb2
      change (next m hm c).z = 0
      rw [hz']
      have : m - 1 + 1 = m := Nat.sub_add_cancel (by omega)
      simp [c, this, Nat.mod_self]
  rw [hab, hbc, hstep]

/-- Two-step return from `(x, y, 0)` once `y ≥ k`. -/
theorem mid_tail (m : Nat) (hm : m > 1) (heven : m % 2 = 0)
    (x y : Nat) (hx : x < m) (hx1 : 1 ≤ x) (hyk : m / 2 + 1 ≤ y) (hy : y < m) :
    next m hm (next m hm (midFinal m x y 0 hx hy (Nat.lt_trans Nat.zero_lt_one hm))) =
      sectionPoint m x y hx hy hm := by
  let a := midFinal m x y 0 hx hy (Nat.lt_trans Nat.zero_lt_one hm)
  have hb0 : bump m a.y a.z = false := by
    have hex := even_not_odd_exception m y 0 heven
    simpa [a, midFinal] using save_high_low m y 0 hyk (by omega) hex
  let b : Vertex m :=
    { x := y, y := 0, z := x, hx := hy, hy := Nat.lt_trans Nat.zero_lt_one hm, hz := hx }
  have hab : next m hm a = b := by
    apply Vertex.ext
    · simp [next_x, a, b, midFinal]
    · simp [next_y, a, b, midFinal]
    · have hz' := next_z_save m hm a hb0
      rw [hz']
      simp [a, b, midFinal]
  have hb1 : bump m b.y b.z = false := by
    simpa [b] using save_zero_nonzero m x (by omega)
  have hbc : next m hm b = sectionPoint m x y hx hy hm := by
    apply Vertex.ext
    · simp [next_x, b, sectionPoint]
    · simp [next_y, b, sectionPoint]
    · have hz' := next_z_save m hm b hb1
      simp [hz', b, sectionPoint]
  rw [hab, hbc]

end KnuthEx225

