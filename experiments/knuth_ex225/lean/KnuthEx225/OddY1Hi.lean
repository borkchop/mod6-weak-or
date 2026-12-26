/-
  Odd row `y = 1` on columns `m/2` and `k`.
-/
import KnuthEx225.OddHalfCol

namespace KnuthEx225

def oddY1AState (m c t : Nat) (hm : 1 < m) (ht : t < m) (hc : c < m) : Vertex m :=
  { x := t, y := 1, z := c, hx := ht, hy := hm, hz := hc }

theorem odd_y1hi_open (m : Nat) (hm : m > 1) (hm11 : 11 ≤ m)
    (z : Nat) (hz : z < m) (hzlo : m / 2 ≤ z) (hzhi : z ≤ m / 2 + 1) :
    iterate (next m hm) 3 (sectionPoint m 1 z (by omega) hz hm) =
      oddY1AState m (z + 1) 1 (by omega) (by omega) (by omega) := by
  let v0 := sectionPoint m 1 z (by omega) hz hm
  have hb0 : bump m v0.y v0.z = true := by
    simpa [v0, sectionPoint] using bump_of_y_one m z hm
  let v1 : Vertex m :=
    { x := 1, y := z, z := 1, hx := by omega, hy := hz, hz := by omega }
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
    simpa [v1] using save_z_one m z (by omega) hex
  let v2 : Vertex m :=
    { x := z, y := 1, z := 1, hx := hz, hy := by omega, hz := by omega }
  have h2 : next m hm v1 = v2 := by
    apply Vertex.ext
    · simp [next_x, v1, v2]
    · simp [next_y, v1, v2]
    · have hz' := next_z_save m hm v1 hb1
      simp [hz', v1, v2]
  have hb2 : bump m v2.y v2.z = true := by
    simpa [v2] using bump_of_y_one m 1 hm
  have h3 : next m hm v2 = oddY1AState m (z + 1) 1 (by omega) (by omega) (by omega) := by
    apply Vertex.ext
    · simp [next_x, v2, oddY1AState]
    · simp [next_y, v2, oddY1AState]
    · have hz' := next_z_bump m hm v2 hb2
      change (next m hm v2).z = z + 1
      rw [hz']
      have hx : v2.x = z := rfl
      rw [hx]
      exact Nat.mod_eq_of_lt (by omega)
  change next m hm (next m hm (next m hm v0)) = _
  rw [h1, h2, h3]

theorem odd_y1hi_ablock (m : Nat) (hm : m > 1) (hm11 : 11 ≤ m)
    (c t : Nat) (hc : m / 2 + 1 ≤ c) (hc' : c ≤ m / 2 + 2)
    (ht : 1 ≤ t) (htk : t + 1 < m / 2 + 1) :
    next m hm (next m hm (next m hm (oddY1AState m c t (by omega) (by omega) (by omega)))) =
      oddY1AState m c (t + 1) (by omega) (by omega) (by omega) := by
  let a := oddY1AState m c t (by omega) (by omega) (by omega)
  have hb0 : bump m a.y a.z = true := by
    simpa [a, oddY1AState] using bump_of_y_one m c hm
  let b : Vertex m :=
    { x := 1, y := c, z := t + 1, hx := by omega, hy := by omega, hz := by omega }
  have hab : next m hm a = b := by
    apply Vertex.ext
    · simp [next_x, a, b, oddY1AState]
    · simp [next_y, a, b, oddY1AState]
    · have hz' := next_z_bump m hm a hb0
      have hx : a.x = t := rfl
      rw [hz', hx, Nat.mod_eq_of_lt (by omega)]
  have hb1 : bump m b.y b.z = false := by
    have hex : ¬ (m % 2 = 1 ∧ 7 ≤ m ∧ t + 1 = 1 ∧ m / 2 + 2 ≤ c) := by intro h; omega
    simpa [b] using save_high_low m c (t + 1) hc htk hex
  let c' : Vertex m :=
    { x := c, y := t + 1, z := 1, hx := by omega, hy := by omega, hz := by omega }
  have hbc : next m hm b = c' := by
    apply Vertex.ext
    · simp [next_x, b, c']
    · simp [next_y, b, c']
    · have hz' := next_z_save m hm b hb1
      simp [hz', b, c']
  have hb2 : bump m c'.y c'.z = false := by
    simpa [c'] using save_col1_le_k m (t + 1) hm11 (by omega) (by omega)
  have hcd : next m hm c' = oddY1AState m c (t + 1) (by omega) (by omega) (by omega) := by
    apply Vertex.ext
    · simp [next_x, c', oddY1AState]
    · simp [next_y, c', oddY1AState]
    · have hz' := next_z_save m hm c' hb2
      simp [hz', c', oddY1AState]
  change next m hm (next m hm (next m hm a)) = _
  rw [hab, hbc, hcd]

theorem odd_y1hi_aiterate (m : Nat) (hm : m > 1) (hm11 : 11 ≤ m)
    (z n : Nat) (hzlo : m / 2 ≤ z) (hzhi : z ≤ m / 2 + 1)
    (hn1 : 1 ≤ n) (hn : n ≤ m / 2) :
    iterate (next m hm) (3 * n) (sectionPoint m 1 z (by omega) (by omega) hm) =
      oddY1AState m (z + 1) n (by omega) (by omega) (by omega) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hn0 : n = 0
    · subst hn0
      simpa using odd_y1hi_open m hm hm11 z (by omega) hzlo hzhi
    · have hprev := ih (by omega) (by omega)
      have hblock := odd_y1hi_ablock m hm hm11 (z + 1) n (by omega) (by omega) (by omega) (by omega)
      have hadd :
          iterate (next m hm) (3 * (n + 1)) (sectionPoint m 1 z (by omega) (by omega) hm) =
            iterate (next m hm) 3
              (iterate (next m hm) (3 * n) (sectionPoint m 1 z (by omega) (by omega) hm)) := by
        have := iterate_add (next m hm) (3 * n) 3 (sectionPoint m 1 z (by omega) (by omega) hm)
        simpa [Nat.mul_succ, Nat.add_comm] using this
      rw [hadd, hprev]
      exact hblock

def oddY1BState (m c s : Nat) (hx : m / 2 + s < m) (hy : 1 + s < m) (hc : c < m) : Vertex m :=
  { x := m / 2 + s, y := 1 + s, z := c, hx := hx, hy := hy, hz := hc }

theorem odd_y1hi_bblock (m : Nat) (hm : m > 1) (hm11 : 11 ≤ m)
    (c s : Nat) (hc : m / 2 + 1 ≤ c) (hc' : c ≤ m / 2 + 2)
    (hs : s + 1 < m / 2) :
    next m hm (next m hm (next m hm
      (oddY1BState m c s (by omega) (by omega) (by omega)))) =
      oddY1BState m c (s + 1) (by omega) (by omega) (by omega) := by
  let a := oddY1BState m c s (by omega) (by omega) (by omega)
  have hb0 : bump m a.y a.z = true := by
    have hy' : a.y = 1 + s := rfl
    have hz' : a.z = c := rfl
    rw [hy', hz']
    by_cases hs0 : s = 0
    · subst hs0
      simpa using bump_of_y_one m c hm
    · exact bump_of_low_row m (1 + s) c (by omega) (by omega) (by omega)
  let b : Vertex m :=
    { x := 1 + s, y := c, z := m / 2 + s + 1
      hx := by omega, hy := by omega, hz := by omega }
  have hab : next m hm a = b := by
    apply Vertex.ext
    · simp [next_x, a, b, oddY1BState]
    · simp [next_y, a, b, oddY1BState]
    · have hz' := next_z_bump m hm a hb0
      have hx : a.x = m / 2 + s := rfl
      rw [hz', hx]
      exact Nat.mod_eq_of_lt (by omega)
  have hb1 : bump m b.y b.z = true := by
    simpa [b] using bump_high_high m c (m / 2 + s + 1) hm hc (by omega)
  let d : Vertex m :=
    { x := c, y := m / 2 + s + 1, z := 1 + s + 1
      hx := by omega, hy := by omega, hz := by omega }
  have hbc : next m hm b = d := by
    apply Vertex.ext
    · simp [next_x, b, d]
    · simp [next_y, b, d]
    · have hz' := next_z_bump m hm b hb1
      have hx : b.x = 1 + s := rfl
      rw [hz', hx]
      exact Nat.mod_eq_of_lt (by omega)
  have hb2 : bump m d.y d.z = false := by
    have hcol : m / 2 + 1 ≤ m / 2 + s + 1 := by omega
    have hlow : 1 + s + 1 < m / 2 + 1 := by omega
    have hex : ¬ (m % 2 = 1 ∧ 7 ≤ m ∧ 1 + s + 1 = 1 ∧ m / 2 + 2 ≤ m / 2 + s + 1) := by
      intro h; omega
    simpa [d] using save_high_low m (m / 2 + s + 1) (1 + s + 1) hcol hlow hex
  have hcd : next m hm d = oddY1BState m c (s + 1) (by omega) (by omega) (by omega) := by
    apply Vertex.ext
    · simp [next_x, d, oddY1BState]; omega
    · simp [next_y, d, oddY1BState]; omega
    · have hz' := next_z_save m hm d hb2
      simp [hz', d, oddY1BState]
  change next m hm (next m hm (next m hm a)) = _
  rw [hab, hbc, hcd]

theorem odd_y1hi_biterate (m : Nat) (hm : m > 1) (hm11 : 11 ≤ m)
    (c s : Nat) (hc : m / 2 + 1 ≤ c) (hc' : c ≤ m / 2 + 2)
    (hs : s < m / 2) :
    iterate (next m hm) (3 * s) (oddY1BState m c 0 (by omega) (by omega) (by omega)) =
      oddY1BState m c s (by omega) (by omega) (by omega) := by
  induction s with
  | zero => rfl
  | succ s ih =>
    have hprev := ih (by omega)
    have hblock := odd_y1hi_bblock m hm hm11 c s hc hc' (by omega)
    have hadd :
        iterate (next m hm) (3 * (s + 1)) (oddY1BState m c 0 (by omega) (by omega) (by omega)) =
          iterate (next m hm) 3
            (iterate (next m hm) (3 * s) (oddY1BState m c 0 (by omega) (by omega) (by omega))) := by
      have := iterate_add (next m hm) (3 * s) 3 (oddY1BState m c 0 (by omega) (by omega) (by omega))
      simpa [Nat.mul_succ, Nat.add_comm] using this
    rw [hadd, hprev]
    exact hblock

theorem odd_y1hi_last (m : Nat) (hm : m > 1) (hodd : m % 2 = 1) (hm11 : 11 ≤ m)
    (c : Nat) (hc : m / 2 + 1 ≤ c) (hc' : c + 1 < m) :
    next m hm (next m hm (next m hm
      (oddY1BState m c (m / 2 - 1) (by omega) (by omega) (by omega)))) =
      { x := m - 1, y := m / 2 + 1, z := c + 1
        hx := by omega, hy := by omega, hz := hc' } := by
  let s := m / 2 - 1
  let a := oddY1BState m c s (by omega) (by omega) (by omega)
  have hy' : a.y = m / 2 := by simp [a, oddY1BState, s]; omega
  have hx' : a.x = m - 2 := by
    simp [a, oddY1BState, s]
    have : m = 2 * (m / 2) + 1 := by omega
    omega
  have hb0 : bump m a.y a.z = true := by
    have hz' : a.z = c := rfl
    rw [hy', hz']
    exact bump_of_low_row m (m / 2) c (by omega) (by omega) (by omega)
  let b : Vertex m :=
    { x := m / 2, y := c, z := m - 1
      hx := by omega, hy := by omega, hz := by omega }
  have hab : next m hm a = b := by
    apply Vertex.ext
    · simp [next_x, a, b, hy']
    · simp [next_y, a, b, oddY1BState]
    · have hz' := next_z_bump m hm a hb0
      rw [hz', hx']
      have : m - 2 + 1 = m - 1 := by omega
      rw [this]
      exact Nat.mod_eq_of_lt (by omega)
  have hb1 : bump m b.y b.z = true := by
    simpa [b] using bump_high_high m c (m - 1) hm hc (by omega)
  let d : Vertex m :=
    { x := c, y := m - 1, z := m / 2 + 1
      hx := by omega, hy := by omega, hz := by omega }
  have hbc : next m hm b = d := by
    apply Vertex.ext
    · simp [next_x, b, d]
    · simp [next_y, b, d]
    · have hz' := next_z_bump m hm b hb1
      have hx : b.x = m / 2 := rfl
      rw [hz', hx]
      exact Nat.mod_eq_of_lt (by omega)
  have hb2 : bump m d.y d.z = true := by
    simpa [d] using bump_high_high m (m - 1) (m / 2 + 1) hm (by omega) (by omega)
  let e : Vertex m :=
    { x := m - 1, y := m / 2 + 1, z := c + 1
      hx := by omega, hy := by omega, hz := hc' }
  have hcd : next m hm d = e := by
    apply Vertex.ext
    · simp [next_x, d, e]
    · simp [next_y, d, e]
    · have hz' := next_z_bump m hm d hb2
      have hx : d.x = c := rfl
      rw [hz', hx]
      exact Nat.mod_eq_of_lt hc'
  change next m hm (next m hm (next m hm a)) = e
  rw [hab, hbc, hcd]

/-- Row `y = 1` on columns `m/2` and `k` returns to `(k, z + 2)`. -/
theorem return_odd_y1_hi (m : Nat) (hm : m > 1) (hodd : m % 2 = 1) (hm11 : 11 ≤ m)
    (z : Nat) (hz : z < m) (hzlo : m / 2 ≤ z) (hzhi : z ≤ m / 2 + 1) :
    firstReturn m hm 1 z (by omega) hz =
      sectionPoint m (m / 2 + 1) (z + 2) (by omega) (by omega) hm := by
  let v0 := sectionPoint m 1 z (by omega) hz hm
  let c := z + 1
  let nA := m / 2
  have hA := odd_y1hi_aiterate m hm hm11 z nA hzlo hzhi (by omega) (by omega)
  have hA' : iterate (next m hm) (3 * nA) v0 =
      oddY1BState m c 0 (by omega) (by omega) (by omega) := by
    rw [hA]
    apply Vertex.ext <;> simp [oddY1AState, oddY1BState, nA, c] <;> omega
  let nB := m / 2 - 1
  have hB := odd_y1hi_biterate m hm hm11 c nB (by omega) (by omega) (by omega)
  have htoB : iterate (next m hm) (3 * nA + 3 * nB) v0 =
      oddY1BState m c nB (by omega) (by omega) (by omega) := by
    rw [iterate_add, hA', hB]
  have hlast := odd_y1hi_last m hm hodd hm11 c (by omega) (by omega)
  let vlast : Vertex m :=
    { x := m - 1, y := m / 2 + 1, z := c + 1
      hx := by omega, hy := by omega, hz := by omega }
  have hto : iterate (next m hm) (3 * nA + 3 * nB + 3) v0 = vlast := by
    rw [iterate_add, htoB]
    exact hlast
  have hbL : bump m vlast.y vlast.z = true := by
    simpa [vlast] using bump_high_high m (m / 2 + 1) (c + 1) hm (by omega) (by omega)
  let v1 : Vertex m :=
    { x := m / 2 + 1, y := c + 1, z := 0
      hx := by omega, hy := by omega, hz := Nat.lt_trans Nat.zero_lt_one hm }
  have ht1 : next m hm vlast = v1 := by
    apply Vertex.ext
    · simp [next_x, vlast, v1]
    · simp [next_y, vlast, v1]
    · have hz' := next_z_bump m hm vlast hbL
      have hx : vlast.x = m - 1 := rfl
      rw [hz', hx]
      have : m - 1 + 1 = m := Nat.sub_add_cancel (by omega)
      simp [this, Nat.mod_self, v1]
  have hb1 : bump m v1.y v1.z = false := by
    simpa [v1] using save_high_zero m (c + 1) (by omega)
  let v2 : Vertex m :=
    { x := c + 1, y := 0, z := m / 2 + 1
      hx := by omega, hy := Nat.lt_trans Nat.zero_lt_one hm, hz := by omega }
  have ht2 : next m hm v1 = v2 := by
    apply Vertex.ext
    · simp [next_x, v1, v2]
    · simp [next_y, v1, v2]
    · have hz' := next_z_save m hm v1 hb1
      simp [hz', v1, v2]
  have hb2 : bump m v2.y v2.z = false := by
    simpa [v2] using save_zero_nonzero m (m / 2 + 1) (by omega)
  let target := sectionPoint m (m / 2 + 1) (z + 2) (by omega) (by omega) hm
  have ht3 : next m hm v2 = target := by
    apply Vertex.ext
    · simp [next_x, v2, target, sectionPoint]
    · simp [next_y, v2, target, sectionPoint, c]
    · have hz' := next_z_save m hm v2 hb2
      simp [hz', v2, target, sectionPoint, c]
  let nret := 3 * nA + 3 * nB + 6
  have hhit : iterate (next m hm) nret v0 = target := by
    have hs : nret = (3 * nA + 3 * nB + 3) + 3 := by omega
    rw [hs, iterate_add, hto]
    change next m hm (next m hm (next m hm vlast)) = target
    rw [ht1, ht2, ht3]
  have hmin : ∀ j, 1 ≤ j → j < nret → (iterate (next m hm) j v0).x ≠ 0 := by
    intro j hj1 hj2
    -- Every intermediate state in the recorded walk has a positive first coordinate.
    by_cases hA : j ≤ 3 * nA
    · let q := j / 3
      let r := j % 3
      by_cases hq0 : q = 0
      · have : j = 1 ∨ j = 2 := by omega
        rcases this with hj | hj
        · rw [hj]; simp [iterate, next_x, v0, sectionPoint]
        · rw [hj]
          have hb0 : bump m v0.y v0.z = true := by
            simpa [v0, sectionPoint] using bump_of_y_one m z hm
          let v1 : Vertex m :=
            { x := 1, y := z, z := 1, hx := by omega, hy := hz, hz := by omega }
          have h1 : next m hm v0 = v1 := by
            apply Vertex.ext
            · simp [next_x, v0, v1, sectionPoint]
            · simp [next_y, v0, v1, sectionPoint]
            · have hz' := next_z_bump m hm v0 hb0
              change (next m hm v0).z = 1
              rw [hz']
              simp [v0, sectionPoint, Nat.mod_eq_of_lt (show 1 < m by omega)]
          have hx2 : (next m hm v1).x = z := by simp [next_x, v1]
          simp [iterate, h1, hx2]; omega
      · have hstate := odd_y1hi_aiterate m hm hm11 z q hzlo hzhi (by omega) (by omega)
        by_cases hr0 : r = 0
        · have : j = 3 * q := by omega
          rw [this, hstate]; simp [oddY1AState]; omega
        · by_cases hr1 : r = 1
          · have : j = 3 * q + 1 := by omega
            have hstep := iterate_succ (next m hm) (3 * q) v0
            rw [this, hstep, hstate]; simp [next_x, oddY1AState]
          · have : j = 3 * q + 2 := by omega
            have hstep : iterate (next m hm) (3 * q + 2) v0 =
                next m hm (next m hm (iterate (next m hm) (3 * q) v0)) := by
              have h1 := iterate_succ (next m hm) (3 * q + 1) v0
              have h2 := iterate_succ (next m hm) (3 * q) v0
              simpa [h2] using h1
            rw [this, hstep, hstate]; simp [next_x, next_y, oddY1AState]
    · by_cases hB : j ≤ 3 * nA + 3 * nB
      · let q := (j - 3 * nA) / 3
        let r := (j - 3 * nA) % 3
        have hstate : iterate (next m hm) (3 * nA + 3 * q) v0 =
            oddY1BState m c q (by omega) (by omega) (by omega) := by
          have hb := odd_y1hi_biterate m hm hm11 c q (by omega) (by omega) (by omega)
          rw [iterate_add, hA', hb]
        by_cases hr0 : r = 0
        · have : j = 3 * nA + 3 * q := by omega
          rw [this, hstate]; simp [oddY1BState]; omega
        · by_cases hr1 : r = 1
          · have : j = 3 * nA + 3 * q + 1 := by omega
            have hstep := iterate_succ (next m hm) (3 * nA + 3 * q) v0
            rw [this, hstep, hstate]; simp [next_x, oddY1BState]
          · have : j = 3 * nA + 3 * q + 2 := by omega
            have hstep : iterate (next m hm) (3 * nA + 3 * q + 2) v0 =
                next m hm (next m hm (iterate (next m hm) (3 * nA + 3 * q) v0)) := by
              have h1 := iterate_succ (next m hm) (3 * nA + 3 * q + 1) v0
              have h2 := iterate_succ (next m hm) (3 * nA + 3 * q) v0
              simpa [h2] using h1
            rw [this, hstep, hstate]; simp [next_x, next_y, oddY1BState]
      · have hj : j = 3 * nA + 3 * nB + 1 ∨ j = 3 * nA + 3 * nB + 2 ∨
            j = 3 * nA + 3 * nB + 3 ∨ j = 3 * nA + 3 * nB + 4 ∨
            j = 3 * nA + 3 * nB + 5 := by omega
        have hstate := htoB
        rcases hj with hj | hj | hj | hj | hj
        · rw [hj]
          have hstep := iterate_succ (next m hm) (3 * nA + 3 * nB) v0
          rw [hstep, hstate]; simp [next_x, oddY1BState]
        · rw [hj]
          have hstep : iterate (next m hm) (3 * nA + 3 * nB + 2) v0 =
              next m hm (next m hm (iterate (next m hm) (3 * nA + 3 * nB) v0)) := by
            have h1 := iterate_succ (next m hm) (3 * nA + 3 * nB + 1) v0
            have h2 := iterate_succ (next m hm) (3 * nA + 3 * nB) v0
            simpa [h2] using h1
          rw [hstep, hstate]; simp [next_x, next_y, oddY1BState]
        · rw [hj, hto]; simp [vlast]; omega
        · rw [hj]
          have hstep := iterate_succ (next m hm) (3 * nA + 3 * nB + 3) v0
          rw [hstep, hto, ht1]; simp [v1]
        · rw [hj]
          have hstep : iterate (next m hm) (3 * nA + 3 * nB + 5) v0 =
              next m hm (next m hm (iterate (next m hm) (3 * nA + 3 * nB + 3) v0)) := by
            have h1 := iterate_succ (next m hm) (3 * nA + 3 * nB + 4) v0
            have h2 := iterate_succ (next m hm) (3 * nA + 3 * nB + 3) v0
            simpa [h2] using h1
          rw [hstep, hto, ht1, ht2]; simp [v2]
  unfold firstReturn
  exact firstReturnAux_eq m hm _ nret v0 target (by omega) (by omega) hhit
    (by simp [target, sectionPoint]) hmin

end KnuthEx225
