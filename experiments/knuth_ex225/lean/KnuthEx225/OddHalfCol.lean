/-
  Odd middle-row return on column `m/2`.
-/
import KnuthEx225.OddY1

namespace KnuthEx225

def oddHalfState (m y s : Nat) (hs : s < m) (hy : y < m) (hz : m / 2 + s < m) : Vertex m :=
  { x := s, y := y, z := m / 2 + s, hx := hs, hy := hy, hz := hz }

theorem odd_halfcol_open (m : Nat) (hm : m > 1) (hm11 : 11 ≤ m)
    (y : Nat) (hy : y < m) (hy2 : 2 ≤ y) (hyh : y ≤ m / 2) :
    iterate (next m hm) 3 (sectionPoint m y (m / 2) hy (by omega) hm) =
      oddHalfState m y 1 (by omega) hy (by omega) := by
  let v0 := sectionPoint m y (m / 2) hy (by omega) hm
  have hb0 : bump m v0.y v0.z = true := by
    have hy' : v0.y = y := rfl
    have hz' : v0.z = m / 2 := rfl
    rw [hy', hz']
    exact bump_of_low_row m y (m / 2) (by omega) (by omega) (by omega)
  let v1 : Vertex m :=
    { x := y, y := m / 2, z := 1, hx := hy, hy := by omega, hz := by omega }
  have h1 : next m hm v0 = v1 := by
    apply Vertex.ext
    · simp [next_x, v0, v1, sectionPoint]
    · simp [next_y, v0, v1, sectionPoint]
    · have hz' := next_z_bump m hm v0 hb0
      change (next m hm v0).z = 1
      rw [hz']
      simp [v0, sectionPoint, Nat.mod_eq_of_lt (show 1 < m by omega)]
  have hb1 : bump m v1.y v1.z = false := by
    have hex : ¬ (m % 2 = 1 ∧ 7 ≤ m ∧ m / 2 + 2 ≤ m / 2) := by intro h; omega
    simpa [v1] using save_z_one m (m / 2) (by omega) hex
  let v2 : Vertex m :=
    { x := m / 2, y := 1, z := y, hx := by omega, hy := by omega, hz := hy }
  have h2 : next m hm v1 = v2 := by
    apply Vertex.ext
    · simp [next_x, v1, v2]
    · simp [next_y, v1, v2]
    · have hz' := next_z_save m hm v1 hb1
      simp [hz', v1, v2]
  have hb2 : bump m v2.y v2.z = true := by
    simpa [v2] using bump_of_y_one m y hm
  have h3 : next m hm v2 = oddHalfState m y 1 (by omega) hy (by omega) := by
    apply Vertex.ext
    · simp [next_x, v2, oddHalfState]
    · simp [next_y, v2, oddHalfState]
    · have hz' := next_z_bump m hm v2 hb2
      change (next m hm v2).z = m / 2 + 1
      rw [hz']
      have hx : v2.x = m / 2 := rfl
      rw [hx]
      exact Nat.mod_eq_of_lt (by omega)
  change next m hm (next m hm (next m hm v0)) = _
  rw [h1, h2, h3]

theorem odd_halfcol_block (m : Nat) (hm : m > 1)
    (y s : Nat) (hy : y < m) (hy2 : 2 ≤ y) (hyh : y ≤ m / 2)
    (hs : 1 ≤ s) (hs' : s + 1 < m) (hzs : m / 2 + s + 1 < m) :
    next m hm (next m hm (next m hm (oddHalfState m y s (by omega) hy (by omega)))) =
      oddHalfState m y (s + 1) hs' hy hzs := by
  let a := oddHalfState m y s (by omega) hy (by omega)
  have hb0 : bump m a.y a.z = true := by
    have hy' : a.y = y := rfl
    have hz' : a.z = m / 2 + s := rfl
    rw [hy', hz']
    exact bump_of_low_row m y (m / 2 + s) (by omega) (by omega) (by omega)
  let b : Vertex m :=
    { x := y, y := m / 2 + s, z := s + 1, hx := hy, hy := by omega, hz := hs' }
  have hab : next m hm a = b := by
    apply Vertex.ext
    · simp [next_x, a, b, oddHalfState]
    · simp [next_y, a, b, oddHalfState]
    · have hz' := next_z_bump m hm a hb0
      have hx : a.x = s := rfl
      rw [hz', hx, Nat.mod_eq_of_lt hs']
  have hb1 : bump m b.y b.z = false := by
    have hcol : m / 2 + 1 ≤ m / 2 + s := by omega
    have hlow : s + 1 < m / 2 + 1 := by omega
    have hex : ¬ (m % 2 = 1 ∧ 7 ≤ m ∧ s + 1 = 1 ∧ m / 2 + 2 ≤ m / 2 + s) := by
      intro h; omega
    simpa [b] using save_high_low m (m / 2 + s) (s + 1) hcol hlow hex
  let c : Vertex m :=
    { x := m / 2 + s, y := s + 1, z := y, hx := by omega, hy := hs', hz := hy }
  have hbc : next m hm b = c := by
    apply Vertex.ext
    · simp [next_x, b, c]
    · simp [next_y, b, c]
    · have hz' := next_z_save m hm b hb1
      simp [hz', b, c]
  have hb2 : bump m c.y c.z = true := by
    have hs1 : s + 1 ≠ 0 := by omega
    have hy1 : y ≠ 1 := by omega
    have hsk : s + 1 < m / 2 + 1 := by omega
    simpa [c] using bump_of_low_row m (s + 1) y hsk hs1 hy1
  have hcd : next m hm c = oddHalfState m y (s + 1) hs' hy hzs := by
    apply Vertex.ext
    · simp [next_x, c, oddHalfState]
    · simp [next_y, c, oddHalfState]
    · have hz' := next_z_bump m hm c hb2
      have hx : c.x = m / 2 + s := rfl
      rw [hz', hx]
      have hmod : (m / 2 + s + 1) % m = m / 2 + s + 1 := Nat.mod_eq_of_lt hzs
      rw [hmod]
      simp [oddHalfState]
      omega
  change next m hm (next m hm (next m hm a)) = _
  rw [hab, hbc, hcd]

theorem odd_halfcol_iterate (m : Nat) (hm : m > 1) (hodd : m % 2 = 1) (hm11 : 11 ≤ m)
    (y n : Nat) (hy : y < m) (hy2 : 2 ≤ y) (hyh : y ≤ m / 2)
    (hn1 : 1 ≤ n) (hn : n ≤ m / 2) :
    iterate (next m hm) (3 * n) (sectionPoint m y (m / 2) hy (by omega) hm) =
      oddHalfState m y n (by omega) hy (by omega) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hn0 : n = 0
    · subst hn0
      simpa using odd_halfcol_open m hm hm11 y hy hy2 hyh
    · have hprev := ih (by omega) (by omega)
      have hblock := odd_halfcol_block m hm y n hy hy2 hyh (by omega) (by omega) (by omega)
      have hadd :
          iterate (next m hm) (3 * (n + 1)) (sectionPoint m y (m / 2) hy (by omega) hm) =
            iterate (next m hm) 3
              (iterate (next m hm) (3 * n) (sectionPoint m y (m / 2) hy (by omega) hm)) := by
        have := iterate_add (next m hm) (3 * n) 3 (sectionPoint m y (m / 2) hy (by omega) hm)
        simpa [Nat.mul_succ, Nat.add_comm] using this
      rw [hadd, hprev]
      exact hblock

def oddHalfBState (m y t : Nat) (hx : m / 2 + t < m) (hy : y + t < m) : Vertex m :=
  { x := m / 2 + t, y := y + t, z := m - 1, hx := hx, hy := hy, hz := by omega }

theorem odd_halfcol_bblock (m : Nat) (hm : m > 1) (hm11 : 11 ≤ m)
    (y t : Nat) (hy2 : 2 ≤ y) (ht : y + t < m / 2) :
    next m hm (next m hm (next m hm
      (oddHalfBState m y t (by omega) (by omega)))) =
      oddHalfBState m y (t + 1) (by omega) (by omega) := by
  let a := oddHalfBState m y t (by omega) (by omega)
  have hb0 : bump m a.y a.z = true := by
    have hy' : a.y = y + t := rfl
    have hz' : a.z = m - 1 := rfl
    rw [hy', hz']
    exact bump_of_low_row m (y + t) (m - 1) (by omega) (by omega) (by omega)
  let b : Vertex m :=
    { x := y + t, y := m - 1, z := m / 2 + t + 1
      hx := by omega, hy := by omega, hz := by omega }
  have hab : next m hm a = b := by
    apply Vertex.ext
    · simp [next_x, a, b, oddHalfBState]
    · simp [next_y, a, b, oddHalfBState]
    · have hz' := next_z_bump m hm a hb0
      have hx : a.x = m / 2 + t := rfl
      rw [hz', hx]
      exact Nat.mod_eq_of_lt (by omega)
  have hb1 : bump m b.y b.z = true := by
    have hz1 : m / 2 + t + 1 ≠ 1 := by omega
    simpa [b] using bump_high_high m (m - 1) (m / 2 + t + 1) hm (by omega) (by omega)
  let c : Vertex m :=
    { x := m - 1, y := m / 2 + t + 1, z := y + t + 1
      hx := by omega, hy := by omega, hz := by omega }
  have hbc : next m hm b = c := by
    apply Vertex.ext
    · simp [next_x, b, c]
    · simp [next_y, b, c]
    · have hz' := next_z_bump m hm b hb1
      have hx : b.x = y + t := rfl
      rw [hz', hx]
      exact Nat.mod_eq_of_lt (by omega)
  have hb2 : bump m c.y c.z = false := by
    have hcol : m / 2 + 1 ≤ m / 2 + t + 1 := by omega
    have hlow : y + t + 1 < m / 2 + 1 := by omega
    have hex : ¬ (m % 2 = 1 ∧ 7 ≤ m ∧ y + t + 1 = 1 ∧ m / 2 + 2 ≤ m / 2 + t + 1) := by
      intro h; omega
    simpa [c] using save_high_low m (m / 2 + t + 1) (y + t + 1) hcol hlow hex
  have hcd : next m hm c = oddHalfBState m y (t + 1) (by omega) (by omega) := by
    apply Vertex.ext
    · simp [next_x, c, oddHalfBState]; omega
    · simp [next_y, c, oddHalfBState]; omega
    · have hz' := next_z_save m hm c hb2
      simp [hz', c, oddHalfBState]
  change next m hm (next m hm (next m hm a)) = _
  rw [hab, hbc, hcd]

theorem odd_halfcol_wrap (m : Nat) (hm : m > 1) (hodd : m % 2 = 1) (hm11 : 11 ≤ m)
    (y : Nat) (hy2 : 2 ≤ y) (hyh : y ≤ m / 2) :
    next m hm (next m hm (next m hm
      (oddHalfBState m y (m / 2 - y) (by omega) (by omega)))) =
      { x := m - y, y := m / 2 + 1, z := 0
        hx := by omega, hy := by omega, hz := Nat.lt_trans Nat.zero_lt_one hm } := by
  let t := m / 2 - y
  let a := oddHalfBState m y t (by omega) (by omega)
  have hy' : a.y = m / 2 := by simp [a, oddHalfBState, t]; omega
  have hb0 : bump m a.y a.z = true := by
    have hz' : a.z = m - 1 := rfl
    rw [hy', hz']
    exact bump_of_low_row m (m / 2) (m - 1) (by omega) (by omega) (by omega)
  let b : Vertex m :=
    { x := m / 2, y := m - 1, z := m - y
      hx := by omega, hy := by omega, hz := by omega }
  have hab : next m hm a = b := by
    apply Vertex.ext
    · simp [next_x, a, b, hy']
    · simp [next_y, a, b, oddHalfBState]
    · have hz' := next_z_bump m hm a hb0
      have hx : a.x = m / 2 + t := rfl
      rw [hz', hx]
      have : m / 2 + t + 1 = m - y := by
        have : m = 2 * (m / 2) + 1 := by omega
        omega
      rw [this]
      exact Nat.mod_eq_of_lt (by omega)
  have hb1 : bump m b.y b.z = true := by
    simpa [b] using bump_high_high m (m - 1) (m - y) hm (by omega) (by omega)
  let c : Vertex m :=
    { x := m - 1, y := m - y, z := m / 2 + 1
      hx := by omega, hy := by omega, hz := by omega }
  have hbc : next m hm b = c := by
    apply Vertex.ext
    · simp [next_x, b, c]
    · simp [next_y, b, c]
    · have hz' := next_z_bump m hm b hb1
      have hx : b.x = m / 2 := rfl
      rw [hz', hx]
      exact Nat.mod_eq_of_lt (by omega)
  have hb2 : bump m c.y c.z = true := by
    simpa [c] using bump_high_high m (m - y) (m / 2 + 1) hm (by omega) (by omega)
  let d : Vertex m :=
    { x := m - y, y := m / 2 + 1, z := 0
      hx := by omega, hy := by omega, hz := Nat.lt_trans Nat.zero_lt_one hm }
  have hcd : next m hm c = d := by
    apply Vertex.ext
    · simp [next_x, c, d]
    · simp [next_y, c, d]
    · have hz' := next_z_bump m hm c hb2
      have hx : c.x = m - 1 := rfl
      rw [hz', hx]
      have : m - 1 + 1 = m := Nat.sub_add_cancel (by omega)
      simp [this, Nat.mod_self, d]
  change next m hm (next m hm (next m hm a)) = d
  rw [hab, hbc, hcd]

theorem odd_halfcol_biterate (m : Nat) (hm : m > 1) (hm11 : 11 ≤ m)
    (y t : Nat) (hy2 : 2 ≤ y) (ht : y + t ≤ m / 2) :
    iterate (next m hm) (3 * t) (oddHalfBState m y 0 (by omega) (by omega)) =
      oddHalfBState m y t (by omega) (by omega) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hprev := ih (by omega)
    have hblock := odd_halfcol_bblock m hm hm11 y t hy2 (by omega)
    have hadd :
        iterate (next m hm) (3 * (t + 1)) (oddHalfBState m y 0 (by omega) (by omega)) =
          iterate (next m hm) 3
            (iterate (next m hm) (3 * t) (oddHalfBState m y 0 (by omega) (by omega))) := by
      have := iterate_add (next m hm) (3 * t) 3 (oddHalfBState m y 0 (by omega) (by omega))
      simpa [Nat.mul_succ, Nat.add_comm] using this
    rw [hadd, hprev]
    exact hblock

/-- Middle rows `2 ≤ y ≤ m/2` on column `m/2` return to `(m - y, k)`. -/
theorem return_odd_mid_half (m : Nat) (hm : m > 1) (hodd : m % 2 = 1) (hm11 : 11 ≤ m)
    (y : Nat) (hy : y < m) (hy2 : 2 ≤ y) (hyh : y ≤ m / 2) :
    firstReturn m hm y (m / 2) hy (by omega) =
      sectionPoint m (m - y) (m / 2 + 1) (by omega) (by omega) hm := by
  let v0 := sectionPoint m y (m / 2) hy (by omega) hm
  let nA := m / 2
  have hA := odd_halfcol_iterate m hm hodd hm11 y nA hy hy2 hyh (by omega) (by omega)
  have hA' : iterate (next m hm) (3 * nA) v0 =
      oddHalfBState m y 0 (by omega) (by omega) := by
    rw [hA]
    apply Vertex.ext <;> simp [oddHalfState, oddHalfBState, nA] <;> omega
  let nB := m / 2 - y
  have hB := odd_halfcol_biterate m hm hm11 y nB hy2 (by omega)
  have htoB : iterate (next m hm) (3 * nA + 3 * nB) v0 =
      oddHalfBState m y nB (by omega) (by omega) := by
    rw [iterate_add, hA', hB]
  have hwrap := odd_halfcol_wrap m hm hodd hm11 y hy2 hyh
  let vlast : Vertex m :=
    { x := m - y, y := m / 2 + 1, z := 0
      hx := by omega, hy := by omega, hz := Nat.lt_trans Nat.zero_lt_one hm }
  have hto : iterate (next m hm) (3 * nA + 3 * nB + 3) v0 = vlast := by
    rw [iterate_add, htoB]
    exact hwrap
  have hbL : bump m vlast.y vlast.z = false := by
    simpa [vlast] using save_high_zero m (m / 2 + 1) (by omega)
  let vtail : Vertex m :=
    { x := m / 2 + 1, y := 0, z := m - y
      hx := by omega, hy := Nat.lt_trans Nat.zero_lt_one hm, hz := by omega }
  have htail1 : next m hm vlast = vtail := by
    apply Vertex.ext
    · simp [next_x, vlast, vtail]
    · simp [next_y, vlast, vtail]
    · have hz' := next_z_save m hm vlast hbL
      simp [hz', vlast, vtail]
  have hbT : bump m vtail.y vtail.z = false := by
    simpa [vtail] using save_zero_nonzero m (m - y) (by omega)
  let target := sectionPoint m (m - y) (m / 2 + 1) (by omega) (by omega) hm
  have htail2 : next m hm vtail = target := by
    apply Vertex.ext
    · simp [next_x, vtail, target, sectionPoint]
    · simp [next_y, vtail, target, sectionPoint]
    · have hz' := next_z_save m hm vtail hbT
      simp [hz', vtail, target, sectionPoint]
  let nret := 3 * nA + 3 * nB + 5
  have hhit : iterate (next m hm) nret v0 = target := by
    have hs : nret = (3 * nA + 3 * nB + 3) + 2 := by omega
    rw [hs, iterate_add, hto]
    change next m hm (next m hm vlast) = target
    rw [htail1, htail2]
  have hmin : ∀ j, 1 ≤ j → j < nret → (iterate (next m hm) j v0).x ≠ 0 := by
    intro j hj1 hj2
    by_cases hsmall : j ≤ 3 * nA
    · let q := j / 3
      let r := j % 3
      by_cases hq0 : q = 0
      · have : j = 1 ∨ j = 2 := by omega
        rcases this with hj | hj
        · rw [hj]; simp [iterate, next_x, v0, sectionPoint]; omega
        · rw [hj]
          have hb0 : bump m v0.y v0.z = true := by
            have hy' : v0.y = y := rfl
            have hz' : v0.z = m / 2 := rfl
            rw [hy', hz']
            exact bump_of_low_row m y (m / 2) (by omega) (by omega) (by omega)
          let v1 : Vertex m :=
            { x := y, y := m / 2, z := 1, hx := hy, hy := by omega, hz := by omega }
          have h1 : next m hm v0 = v1 := by
            apply Vertex.ext
            · simp [next_x, v0, v1, sectionPoint]
            · simp [next_y, v0, v1, sectionPoint]
            · have hz' := next_z_bump m hm v0 hb0
              change (next m hm v0).z = 1
              rw [hz']
              simp [v0, sectionPoint, Nat.mod_eq_of_lt (show 1 < m by omega)]
          have hx2 : (next m hm v1).x = m / 2 := by simp [next_x, v1]
          simp [iterate, h1, hx2]
          omega
      · have hq1 : 1 ≤ q := by omega
        have hqA : q ≤ nA := by omega
        have hstate := odd_halfcol_iterate m hm hodd hm11 y q hy hy2 hyh hq1 hqA
        by_cases hr0 : r = 0
        · have : j = 3 * q := by omega
          rw [this, hstate]; simp [oddHalfState]; omega
        · by_cases hr1 : r = 1
          · have : j = 3 * q + 1 := by omega
            have hstep : iterate (next m hm) (3 * q + 1) v0 =
                next m hm (iterate (next m hm) (3 * q) v0) :=
              iterate_succ (next m hm) (3 * q) v0
            rw [this, hstep, hstate]; simp [next_x, oddHalfState]; omega
          · have : j = 3 * q + 2 := by omega
            have hstep : iterate (next m hm) (3 * q + 2) v0 =
                next m hm (next m hm (iterate (next m hm) (3 * q) v0)) := by
              have hA := iterate_succ (next m hm) (3 * q + 1) v0
              have hB := iterate_succ (next m hm) (3 * q) v0
              simpa [hB] using hA
            rw [this, hstep, hstate]; simp [next_x, next_y, oddHalfState]; omega
    · by_cases hBnd : j ≤ 3 * nA + 3 * nB
      · let q := (j - 3 * nA) / 3
        let r := (j - 3 * nA) % 3
        have hq : q ≤ nB := by omega
        have hstate : iterate (next m hm) (3 * nA + 3 * q) v0 =
            oddHalfBState m y q (by omega) (by omega) := by
          have hb := odd_halfcol_biterate m hm hm11 y q hy2 (by omega)
          rw [iterate_add, hA', hb]
        by_cases hr0 : r = 0
        · have : j = 3 * nA + 3 * q := by omega
          rw [this, hstate]; simp [oddHalfBState]; omega
        · by_cases hr1 : r = 1
          · have : j = 3 * nA + 3 * q + 1 := by omega
            have hstep : iterate (next m hm) (3 * nA + 3 * q + 1) v0 =
                next m hm (iterate (next m hm) (3 * nA + 3 * q) v0) :=
              iterate_succ (next m hm) (3 * nA + 3 * q) v0
            rw [this, hstep, hstate]; simp [next_x, oddHalfBState]; omega
          · have : j = 3 * nA + 3 * q + 2 := by omega
            have hstep : iterate (next m hm) (3 * nA + 3 * q + 2) v0 =
                next m hm (next m hm (iterate (next m hm) (3 * nA + 3 * q) v0)) := by
              have hA := iterate_succ (next m hm) (3 * nA + 3 * q + 1) v0
              have hB := iterate_succ (next m hm) (3 * nA + 3 * q) v0
              simpa [hB] using hA
            rw [this, hstep, hstate]; simp [next_x, next_y, oddHalfBState]; omega
      · have hj : j = 3 * nA + 3 * nB + 1 ∨ j = 3 * nA + 3 * nB + 2 ∨
            j = 3 * nA + 3 * nB + 3 ∨ j = 3 * nA + 3 * nB + 4 := by omega
        have hstate : iterate (next m hm) (3 * nA + 3 * nB) v0 =
            oddHalfBState m y nB (by omega) (by omega) := htoB
        rcases hj with hj | hj | hj | hj
        · rw [hj]
          have hstep : iterate (next m hm) (3 * nA + 3 * nB + 1) v0 =
              next m hm (iterate (next m hm) (3 * nA + 3 * nB) v0) :=
            iterate_succ _ _ _
          rw [hstep, hstate]; simp [next_x, oddHalfBState]; omega
        · rw [hj]
          have hstep : iterate (next m hm) (3 * nA + 3 * nB + 2) v0 =
              next m hm (next m hm (iterate (next m hm) (3 * nA + 3 * nB) v0)) := by
            have hA := iterate_succ (next m hm) (3 * nA + 3 * nB + 1) v0
            have hB := iterate_succ (next m hm) (3 * nA + 3 * nB) v0
            simpa [hB] using hA
          rw [hstep, hstate]; simp [next_x, next_y, oddHalfBState]; omega
        · rw [hj, hto]; simp [vlast]; omega
        · rw [hj]
          have hstep : iterate (next m hm) (3 * nA + 3 * nB + 4) v0 =
              next m hm (iterate (next m hm) (3 * nA + 3 * nB + 3) v0) :=
            iterate_succ _ _ _
          rw [hstep, hto, htail1]; simp [vtail]
  unfold firstReturn
  exact firstReturnAux_eq m hm _ nret v0 target (by omega) (by omega) hhit
    (by simp [target, sectionPoint]) hmin

end KnuthEx225
