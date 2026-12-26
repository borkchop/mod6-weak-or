/-
  High-row reductions for the odd return map.
-/
import KnuthEx225.OddReach

namespace KnuthEx225

theorem oddNext_y1_last (m : Nat) (hm11 : 11 ≤ m) : oddNext m 1 (m - 1) = (2, 2) :=
  oddNext_lastcol_low m 1 hm11 (by omega) (by omega)

theorem oddIter_two (m y z : Nat) :
    oddIter m 2 (y, z) = oddNext m (oddNext m y z).1 (oddNext m y z).2 := by
  rw [show (2 : Nat) = 1 + 1 from rfl, oddIter_succ, oddIter_one]

theorem oddIter_three (m y z : Nat) :
    oddIter m 3 (y, z) =
      oddNext m (oddNext m (oddNext m y z).1 (oddNext m y z).2).1
        (oddNext m (oddNext m y z).1 (oddNext m y z).2).2 := by
  rw [show (3 : Nat) = 2 + 1 from rfl, oddIter_succ, oddIter_two]

theorem oddIter_kk (m : Nat) (hm11 : 11 ≤ m) :
    oddIter m 2 (m / 2 + 1, m / 2 + 1) = (m / 2 + 1, m / 2) := by
  have h1 : oddNext m (m / 2 + 1) (m / 2 + 1) = (m / 2, m / 2 + 1) :=
    oddNext_high_k m (m / 2 + 1) hm11 (by omega) (by omega)
  have h2 : oddNext m (m / 2) (m / 2 + 1) = (m / 2 + 1, m / 2) :=
    oddNext_mid_k m (m / 2) hm11 (by omega) (by omega)
  rw [oddIter_two, h1, h2]

theorem oddIter_yk (m y : Nat) (hm11 : 11 ≤ m)
    (hyk : m / 2 + 2 ≤ y) (hylast : y + 1 < m) :
    oddIter m 3 (y, m / 2 + 1) = (m / 2 + 1, m - y) := by
  have h1 : oddNext m y (m / 2 + 1) = (m / 2, y) :=
    oddNext_high_k m y hm11 (by omega) hylast
  have h2 : oddNext m (m / 2) y = (m - y, m / 2 + 1) :=
    oddNext_half_hi m y hm11 (by omega) (by omega)
  have h3 : oddNext m (m - y) (m / 2 + 1) = (m / 2 + 1, m - y) :=
    oddNext_mid_k m (m - y) hm11 (by omega) (by omega)
  rw [oddIter_three, h1, h2, h3]

/-- Three returns on a high row with column at least `k+2` either drop the column by one
or raise the row by one. -/
theorem oddIter_high_block (m y z : Nat) (hm11 : 11 ≤ m) (hodd : m % 2 = 1)
    (hyk : m / 2 + 1 ≤ y) (hylast : y + 1 < m)
    (hzk : m / 2 + 3 ≤ z) (hzm : z < m) :
    oddIter m 3 (y, z) = if z ≤ y + 1 then (y, z - 1) else (y + 1, z) := by
  by_cases hzlast : z = m - 1
  · subst hzlast
    have h1 : oddNext m y (m - 1) = (1, y + 1) :=
      oddNext_high_lastcol m y hm11 hyk hylast
    by_cases hyend : y = m - 2
    · subst hyend
      have hcol : m - 2 + 1 = m - 1 := by omega
      have h2 : oddNext m 1 (m - 2 + 1) = (2, 2) := by
        rw [hcol]
        exact oddNext_y1_last m hm11
      have h3 : oddNext m 2 2 = (m - 2, m - 2) := by
        have hlow := oddNext_mid_low m 2 2 hm11 (by omega) (by omega) (by omega) (by omega)
        simpa using hlow
      have hle : m - 1 ≤ m - 2 + 1 := by omega
      have hz : m - 1 - 1 = m - 2 := by omega
      rw [oddIter_three, h1, h2, h3]
      simp [hle, hz]
    · have h2 : oddNext m 1 (y + 1) = (m - y, 2) := by
        have hrest := oddNext_y1_rest m (y + 1) hm11 (by omega) (by omega)
        have : m - (y + 1) + 1 = m - y := by omega
        simpa [this] using hrest
      have h3 : oddNext m (m - y) 2 = (y + 1, m - 1) := by
        have hlow := oddNext_mid_low m (m - y) 2 hm11 (by omega) (by omega) (by omega) (by omega)
        have hgt : ¬ m - y ≤ 2 := by omega
        have hy' : m - (m - y) + 1 = y + 1 := by omega
        have hz' : m - 2 + 1 = m - 1 := by omega
        simpa [hgt, hy', hz'] using hlow
      have hnle : ¬ m - 1 ≤ y + 1 := by omega
      rw [oddIter_three, h1, h2, h3]
      simp [hnle]
  · have hzlt : z + 1 < m := by omega
    have h1 : oddNext m y z = (m - z, y + 1) :=
      oddNext_high_hi m y z hm11 hyk hylast (by omega) hzlt
    by_cases hle : z ≤ y + 1
    · by_cases hycol : y + 1 = m - 1
      · have hyend : y = m - 2 := by omega
        subst hyend
        have h2 : oddNext m (m - z) (m - 1) = (2, m - z + 1) :=
          oddNext_lastcol_low m (m - z) hm11 (by omega) (by omega)
        have h3 : oddNext m 2 (m - z + 1) = (m - 2, z - 1) := by
          have hcol : m - z + 1 ≤ m / 2 - 1 := by omega
          have hlow := oddNext_mid_low m 2 (m - z + 1) hm11
            (by omega) (by omega) (by omega) hcol
          have hle2 : (2 : Nat) ≤ m - z + 1 := by omega
          have hz' : m - (m - z + 1) = z - 1 := by omega
          simpa [hle2, hz'] using hlow
        have hle' : z ≤ m - 1 := by omega
        rw [oddIter_three, h1, hycol, h2, h3]
        simp [hle']
      · have hy1lt : y + 2 < m := by omega
        have h2 : oddNext m (m - z) (y + 1) = (m - y, m - z + 1) := by
          have hmid := oddNext_mid_hi m (m - z) (y + 1) hm11 (by omega) (by omega) (by omega) hy1lt
          have : m - (y + 1) + 1 = m - y := by omega
          simpa [this] using hmid
        have h3 : oddNext m (m - y) (m - z + 1) = (y, z - 1) := by
          have hrow : m - y < m / 2 + 1 := by omega
          have hcol : m - z + 1 ≤ m / 2 - 1 := by omega
          have hlow := oddNext_mid_low m (m - y) (m - z + 1) hm11
            (by omega) hrow (by omega) hcol
          have hle2 : m - y ≤ m - z + 1 := by omega
          have hy' : m - (m - y) = y := by omega
          have hz' : m - (m - z + 1) = z - 1 := by omega
          simpa [hle2, hy', hz'] using hlow
        rw [oddIter_three, h1, h2, h3]
        simp [hle]
    · have hy1lt : y + 2 < m := by omega
      have h2 : oddNext m (m - z) (y + 1) = (m - y, m - z + 1) := by
        have hmid := oddNext_mid_hi m (m - z) (y + 1) hm11 (by omega) (by omega) (by omega) hy1lt
        have : m - (y + 1) + 1 = m - y := by omega
        simpa [this] using hmid
      have h3 : oddNext m (m - y) (m - z + 1) = (y + 1, z) := by
        have hrow : m - y < m / 2 + 1 := by omega
        have hcol : m - z + 1 ≤ m / 2 - 1 := by omega
        have hlow := oddNext_mid_low m (m - y) (m - z + 1) hm11
          (by omega) hrow (by omega) hcol
        have hgt : ¬ m - y ≤ m - z + 1 := by omega
        have hy' : m - (m - y) + 1 = y + 1 := by omega
        have hz' : m - (m - z + 1) + 1 = z := by omega
        simpa [hgt, hy', hz'] using hlow
      rw [oddIter_three, h1, h2, h3]
      simp [hle]

theorem oddIter_k_succ (m : Nat) (hm11 : 11 ≤ m) (_hodd : m % 2 = 1) :
    oddIter m 5 (m / 2 + 1, m / 2 + 2) = (m / 2 + 1, m / 2) := by
  have s1 : oddNext m (m / 2 + 1) (m / 2 + 2) = (m / 2 - 1, m / 2 + 2) := by
    have h := oddNext_high_hi m (m / 2 + 1) (m / 2 + 2) hm11 (by omega) (by omega) (by omega) (by omega)
    have : m - (m / 2 + 2) = m / 2 - 1 := by omega
    simpa [this] using h
  have s2 : oddNext m (m / 2 - 1) (m / 2 + 2) = (m / 2, m / 2) := by
    have h := oddNext_mid_hi m (m / 2 - 1) (m / 2 + 2) hm11 (by omega) (by omega) (by omega) (by omega)
    have hy : m - (m / 2 + 2) + 1 = m / 2 := by omega
    have hz : m / 2 - 1 + 1 = m / 2 := by omega
    simpa [hy, hz] using h
  have s3 : oddNext m (m / 2) (m / 2) = (m / 2 + 1, m / 2 + 1) := by
    have h := oddNext_mid_half m (m / 2) hm11 (by omega) (by omega)
    have : m - m / 2 = m / 2 + 1 := by omega
    simpa [this] using h
  have s4 : oddNext m (m / 2 + 1) (m / 2 + 1) = (m / 2, m / 2 + 1) :=
    oddNext_high_k m (m / 2 + 1) hm11 (by omega) (by omega)
  have s5 : oddNext m (m / 2) (m / 2 + 1) = (m / 2 + 1, m / 2) :=
    oddNext_mid_k m (m / 2) hm11 (by omega) (by omega)
  simp [oddIter, s1, s2, s3, s4, s5]

theorem oddIter_y_succ (m y : Nat) (hm11 : 11 ≤ m) (_hodd : m % 2 = 1)
    (hyk : m / 2 + 2 ≤ y) (hylast : y + 1 < m) :
    oddIter m 6 (y, m / 2 + 2) = (m / 2 + 1, m - y) := by
  have s1 : oddNext m y (m / 2 + 2) = (m / 2 - 1, y + 1) := by
    have h := oddNext_high_hi m y (m / 2 + 2) hm11 (by omega) hylast (by omega) (by omega)
    have : m - (m / 2 + 2) = m / 2 - 1 := by omega
    simpa [this] using h
  have s2 : oddNext m (m / 2 - 1) (y + 1) = (m - y, m / 2) := by
    by_cases hlast : y + 1 = m - 1
    · have hy : y = m - 2 := by omega
      subst hy
      have h := oddNext_lastcol_low m (m / 2 - 1) hm11 (by omega) (by omega)
      have hcol : m - 2 + 1 = m - 1 := by omega
      have hy' : m - (m - 2) = 2 := by omega
      have hz' : m / 2 - 1 + 1 = m / 2 := by omega
      rw [hcol, h, hy', hz']
    · have h := oddNext_mid_hi m (m / 2 - 1) (y + 1) hm11 (by omega) (by omega) (by omega) (by omega)
      have hy' : m - (y + 1) + 1 = m - y := by omega
      have hz' : m / 2 - 1 + 1 = m / 2 := by omega
      simpa [hy', hz'] using h
  have s3 : oddNext m (m - y) (m / 2) = (y, m / 2 + 1) := by
    have h := oddNext_mid_half m (m - y) hm11 (by omega) (by omega)
    have : m - (m - y) = y := by omega
    simpa [this] using h
  have s4 : oddNext m y (m / 2 + 1) = (m / 2, y) :=
    oddNext_high_k m y hm11 (by omega) hylast
  have s5 : oddNext m (m / 2) y = (m - y, m / 2 + 1) :=
    oddNext_half_hi m y hm11 (by omega) (by omega)
  have s6 : oddNext m (m - y) (m / 2 + 1) = (m / 2 + 1, m - y) :=
    oddNext_mid_k m (m - y) hm11 (by omega) (by omega)
  simp [oddIter, s1, s2, s3, s4, s5, s6]

end KnuthEx225
