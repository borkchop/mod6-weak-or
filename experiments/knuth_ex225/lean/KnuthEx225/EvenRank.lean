/-
  Region formulas for the even return map and its distance to `y = 0`.
-/
import KnuthEx225.EvenCover

namespace KnuthEx225

theorem evenNext_row0_zero (m : Nat) : evenNext m 0 0 = (0, 1) := by
  simp [evenNext]

theorem evenNext_row0 (m z : Nat) (hz0 : z ≠ 0) : evenNext m 0 z = (z, 0) := by
  simp [evenNext, hz0]

theorem evenNext_col0_low (m y : Nat) (hy0 : y ≠ 0) (hyk : y < m / 2 + 1) :
    evenNext m y 0 = (1, y) := by
  simp [evenNext, hy0, hyk]

theorem evenNext_col0_high (m y : Nat) (hy0 : y ≠ 0) (hyk : ¬ y < m / 2 + 1) (hylast : y + 1 < m) :
    evenNext m y 0 = (0, y + 1) := by
  simp [evenNext, hy0, hyk, hylast]

theorem evenNext_col0_last (m : Nat) (hm12 : 12 ≤ m) :
    evenNext m (m - 1) 0 = (0, 0) := by
  have hy0 : m - 1 ≠ 0 := by omega
  have hyk : ¬ m - 1 < m / 2 + 1 := by omega
  have hylast : ¬ m - 1 + 1 < m := by omega
  simp [evenNext, hy0, hyk, hylast]

theorem evenNext_one_one (m : Nat) (hm12 : 12 ≤ m) :
    evenNext m 1 1 = (m - 1, m - 1) := by
  simp [evenNext]

theorem evenNext_col1 (m y : Nat) (hm12 : 12 ≤ m) (hy2 : 2 ≤ y) (hylast : y + 1 < m) :
    evenNext m y 1 = (y + 1, 1) := by
  have hy0 : y ≠ 0 := by omega
  have hz0 : ¬ (1 : Nat) = 0 := by omega
  have hy1 : y ≠ 1 := by omega
  simp [evenNext, hy0, hz0, hy1, hylast]

theorem evenNext_col1_last (m : Nat) (hm12 : 12 ≤ m) :
    evenNext m (m - 1) 1 = (0, 2) := by
  have hy0 : m - 1 ≠ 0 := by omega
  have hz0 : ¬ (1 : Nat) = 0 := by omega
  have hy1 : m - 1 ≠ 1 := by omega
  have hylast : ¬ m - 1 + 1 < m := by omega
  simp [evenNext, hy0, hz0, hy1, hylast]

theorem evenNext_high_low (m y z : Nat) (hyk : m / 2 + 1 ≤ y) (hylast : y + 1 < m)
    (hz1 : 1 ≤ z) (hzk : z < m / 2 + 1) (hzne1 : z ≠ 1) :
    evenNext m y z = (y + 1, z) := by
  have hy0 : y ≠ 0 := by omega
  have hz0 : z ≠ 0 := by omega
  simp [evenNext, hy0, hz0, hzne1, hyk, hzk, hylast]

theorem evenNext_last_row_low (m z : Nat) (hm12 : 12 ≤ m)
    (hz1 : 1 ≤ z) (hzk : z < m / 2 + 1) (hzne1 : z ≠ 1) :
    evenNext m (m - 1) z = (0, z + 1) := by
  have hy0 : m - 1 ≠ 0 := by omega
  have hz0 : z ≠ 0 := by omega
  have hyk : m / 2 + 1 ≤ m - 1 := by omega
  have hylast : ¬ m - 1 + 1 < m := by omega
  simp [evenNext, hy0, hz0, hzne1, hyk, hzk, hylast]

theorem evenNext_high_high (m y z : Nat) (hm12 : 12 ≤ m)
    (hyk : m / 2 + 1 ≤ y) (hzk : m / 2 + 1 ≤ z) (hzne1 : z ≠ 1) :
    evenNext m y z = (m - z, y) := by
  have hy0 : y ≠ 0 := by omega
  have hz0 : z ≠ 0 := by omega
  have hznlt : ¬ z < m / 2 + 1 := by omega
  simp [evenNext, hy0, hz0, hzne1, hyk, hznlt, hzk]

theorem evenNext_lastcol (m y : Nat) (hm12 : 12 ≤ m)
    (hy1 : 1 ≤ y) (hyk : y < m / 2 + 1) :
    evenNext m y (m - 1) = (2, y) := by
  have hy0 : y ≠ 0 := by omega
  have hz0 : m - 1 ≠ 0 := by omega
  have hz1 : m - 1 ≠ 1 := by omega
  have hynk : ¬ m / 2 + 1 ≤ y := by omega
  simp [evenNext, hy0, hz0, hz1, hynk, hy1, hyk]

theorem evenNext_y1_hi (m z : Nat) (hm12 : 12 ≤ m)
    (hzlo : m / 2 ≤ z) (hzhi : z + 1 < m) (hzne1 : z ≠ 1) :
    evenNext m 1 z = (m / 2, z + 1) := by
  have hy0 : ¬ (1 : Nat) = 0 := by omega
  have hz0 : z ≠ 0 := by omega
  have hyk : ¬ m / 2 + 1 ≤ 1 := by omega
  have hzlast : z ≠ m - 1 := by omega
  simp [evenNext, hy0, hz0, hzne1, hyk, hzlast, hzlo, hzhi]

theorem evenNext_y1_low (m z : Nat) (hm12 : 12 ≤ m)
    (hz2 : 2 ≤ z) (hzlo : z ≤ m / 2 - 1) :
    evenNext m 1 z = (m - 1, m - z) := by
  have hy0 : ¬ (1 : Nat) = 0 := by omega
  have hz0 : z ≠ 0 := by omega
  have hz1 : z ≠ 1 := by omega
  have hyk : ¬ m / 2 + 1 ≤ 1 := by omega
  have hzlast : z ≠ m - 1 := by omega
  have hzhi : ¬ m / 2 ≤ z := by omega
  simp [evenNext, hy0, hz0, hz1, hyk, hzlast, hzhi, hz2, hzlo]

theorem evenNext_mid_k (m y : Nat) (hm12 : 12 ≤ m)
    (hy2 : 2 ≤ y) (hyk : y < m / 2 + 1) :
    evenNext m y (m / 2) = (m / 2 + 1, y) := by
  have hy0 : y ≠ 0 := by omega
  have hz0 : m / 2 ≠ 0 := by omega
  have hz1 : m / 2 ≠ 1 := by omega
  have hynk : ¬ m / 2 + 1 ≤ y := by omega
  have hzlast : m / 2 ≠ m - 1 := by omega
  have hy1 : y ≠ 1 := by omega
  simp [evenNext, hy0, hz0, hz1, hynk, hzlast, hy1, hy2, hyk]

theorem evenNext_mid_hi (m y z : Nat) (hm12 : 12 ≤ m)
    (hy2 : 2 ≤ y) (hyk : y < m / 2 + 1) (hzk : m / 2 + 1 ≤ z) (hzne1 : z ≠ 1) :
    evenNext m y z = (m - z + 1, y) := by
  have hy0 : y ≠ 0 := by omega
  have hz0 : z ≠ 0 := by omega
  have hynk : ¬ m / 2 + 1 ≤ y := by omega
  have hzlast : z ≠ m - 1 ∨ z = m - 1 := by omega
  have hy1 : y ≠ 1 := by omega
  have hzk1 : z ≠ m / 2 := by omega
  -- last column is included in the mid-high formula
  by_cases hzlast' : z = m - 1
  · subst hzlast'
    have h := evenNext_lastcol m y hm12 (by omega) hyk
    have hcoord : m - (m - 1) + 1 = 2 := by omega
    simpa [hcoord] using h
  · simp [evenNext, hy0, hz0, hzne1, hynk, hzlast', hy1, hy2, hyk, hzk1, hzk]

theorem evenNext_mid_low_le (m y z : Nat) (hm12 : 12 ≤ m)
    (hy2 : 2 ≤ y) (hyk : y < m / 2 + 1) (hz2 : 2 ≤ z) (hzlo : z ≤ m / 2 - 1) (hyz : y ≤ z) :
    evenNext m y z = (m - y, m - z) := by
  have hy0 : y ≠ 0 := by omega
  have hz0 : z ≠ 0 := by omega
  have hz1 : z ≠ 1 := by omega
  have hynk : ¬ m / 2 + 1 ≤ y := by omega
  have hzlast : z ≠ m - 1 := by omega
  have hy1 : y ≠ 1 := by omega
  have hzk1 : z ≠ m / 2 := by omega
  have hznk : ¬ m / 2 + 1 ≤ z := by omega
  simp [evenNext, hy0, hz0, hz1, hynk, hzlast, hy1, hy2, hyk, hzk1, hznk, hz2, hzlo, hyz]

theorem evenNext_mid_low_gt (m y z : Nat) (hm12 : 12 ≤ m)
    (hy2 : 2 ≤ y) (hyk : y < m / 2 + 1) (hz2 : 2 ≤ z) (hzlo : z ≤ m / 2 - 1) (hyz : ¬ y ≤ z) :
    evenNext m y z = (m - y + 1, m - z + 1) := by
  have hy0 : y ≠ 0 := by omega
  have hz0 : z ≠ 0 := by omega
  have hz1 : z ≠ 1 := by omega
  have hynk : ¬ m / 2 + 1 ≤ y := by omega
  have hzlast : z ≠ m - 1 := by omega
  have hy1 : y ≠ 1 := by omega
  have hzk1 : z ≠ m / 2 := by omega
  have hznk : ¬ m / 2 + 1 ≤ z := by omega
  simp [evenNext, hy0, hz0, hz1, hynk, hzlast, hy1, hy2, hyk, hzk1, hznk, hz2, hzlo, hyz]

theorem evenRank_row1_low (m z : Nat) (hm12 : 12 ≤ m) (hz2 : 2 ≤ z) (hzlo : z ≤ m / 2 - 1) :
    evenRank m 1 z = 6 * z + (m / 2 + 1) - 3 := by
  have hy0 : ¬ (1 : Nat) = 0 := by omega
  have hz0 : z ≠ 0 := by omega
  have hz1 : z ≠ 1 := by omega
  have hyk : ¬ m / 2 + 1 ≤ 1 := by omega
  have hzlast : z ≠ m - 1 := by omega
  have hzhi : ¬ m / 2 ≤ z := by omega
  simp [evenRank, hy0, hz0, hz1, hyk, hzlast, hzhi]

theorem evenRank_row1_hi (m z : Nat) (hm12 : 12 ≤ m) (hzlo : m / 2 ≤ z) (hzhi : z + 1 < m) :
    evenRank m 1 z = m / 2 + 2 := by
  have hy0 : ¬ (1 : Nat) = 0 := by omega
  have hz0 : z ≠ 0 := by omega
  have hz1 : z ≠ 1 := by omega
  have hyk : ¬ m / 2 + 1 ≤ 1 := by omega
  have hzlast : z ≠ m - 1 := by omega
  simp [evenRank, hy0, hz0, hz1, hyk, hzlast, hzlo]

theorem evenRank_row1_last (m : Nat) (hm12 : 12 ≤ m) : evenRank m 1 (m - 1) = m - 1 := by
  have hy0 : ¬ (1 : Nat) = 0 := by omega
  have hz0 : m - 1 ≠ 0 := by omega
  have hz1 : m - 1 ≠ 1 := by omega
  have hyk : ¬ m / 2 + 1 ≤ 1 := by omega
  simp [evenRank, hy0, hz0, hz1, hyk]

theorem evenRank_col1 (m y : Nat) (hm12 : 12 ≤ m) (hy2 : 2 ≤ y) (hy : y < m) :
    evenRank m y 1 = m - y := by
  have hy0 : y ≠ 0 := by omega
  have hz0 : ¬ (1 : Nat) = 0 := by omega
  have hy1 : y ≠ 1 := by omega
  simp [evenRank, hy0, hz0, hy1]

theorem evenRank_one_one (m : Nat) (hm12 : 12 ≤ m) : evenRank m 1 1 = m + 1 := by
  simp [evenRank]

theorem evenRank_high_low (m y z : Nat) (hm12 : 12 ≤ m)
    (hy : y < m) (hyk : m / 2 + 1 ≤ y) (hz1 : 1 ≤ z) (hzk : z < m / 2 + 1) (hzne1 : z ≠ 1) :
    evenRank m y z = m - y := by
  have hy0 : y ≠ 0 := by omega
  have hz0 : z ≠ 0 := by omega
  simp [evenRank, hy0, hz0, hzne1, hyk, hzk]

theorem evenRank_high_high (m y z : Nat) (hm12 : 12 ≤ m)
    (hy : y < m) (hz : z < m) (hyk : m / 2 + 1 ≤ y) (hzk : m / 2 + 1 ≤ z)
    (hcorner : ¬ (y = m - 1 ∧ z = m - 1)) (hyz : y ≤ z) :
    evenRank m y z = 3 * (m - z) + m / 2 := by
  have hy0 : y ≠ 0 := by omega
  have hz0 : z ≠ 0 := by omega
  have hz1 : z ≠ 1 := by omega
  have hznlt : ¬ z < m / 2 + 1 := by omega
  simp [evenRank, hy0, hz0, hz1, hyk, hznlt, hzk, hcorner, hyz]

theorem evenRank_high_high_gt (m y z : Nat) (hm12 : 12 ≤ m)
    (hy : y < m) (hz : z < m) (hyk : m / 2 + 1 ≤ y) (hzk : m / 2 + 1 ≤ z)
    (hcorner : ¬ (y = m - 1 ∧ z = m - 1)) (hyz : ¬ y ≤ z) :
    evenRank m y z = 3 * (m - z) + m / 2 + 3 * (y - z) := by
  have hy0 : y ≠ 0 := by omega
  have hz0 : z ≠ 0 := by omega
  have hz1 : z ≠ 1 := by omega
  have hznlt : ¬ z < m / 2 + 1 := by omega
  simp [evenRank, hy0, hz0, hz1, hyk, hznlt, hzk, hcorner, hyz]

theorem evenRank_corner (m : Nat) (hm12 : 12 ≤ m) : evenRank m (m - 1) (m - 1) = m := by
  have hy0 : m - 1 ≠ 0 := by omega
  have hz0 : m - 1 ≠ 0 := by omega
  have hz1 : m - 1 ≠ 1 := by omega
  have hyk : m / 2 + 1 ≤ m - 1 := by omega
  have hzk : m / 2 + 1 ≤ m - 1 := by omega
  have hznlt : ¬ m - 1 < m / 2 + 1 := by omega
  simp [evenRank, hy0, hz0, hz1, hyk, hznlt, hzk]

theorem evenRank_mid_k (m y : Nat) (hm12 : 12 ≤ m) (hy2 : 2 ≤ y) (hyk : y < m / 2 + 1) :
    evenRank m y (m / 2) = m - (m / 2 + 1) + 1 := by
  have hy0 : y ≠ 0 := by omega
  have hz0 : m / 2 ≠ 0 := by omega
  have hz1 : m / 2 ≠ 1 := by omega
  have hynk : ¬ m / 2 + 1 ≤ y := by omega
  have hy1 : y ≠ 1 := by omega
  have hzlast : m / 2 ≠ m - 1 := by omega
  simp [evenRank, hy0, hz0, hz1, hynk, hy1, hzlast]

theorem evenRank_mid_low (m y z : Nat) (hm12 : 12 ≤ m)
    (hy2 : 2 ≤ y) (hyk : y < m / 2 + 1) (hz2 : 2 ≤ z) (hzlo : z ≤ m / 2 - 1) :
    evenRank m y z = midLowRank m y z := by
  have hy0 : y ≠ 0 := by omega
  have hz0 : z ≠ 0 := by omega
  have hz1 : z ≠ 1 := by omega
  have hynk : ¬ m / 2 + 1 ≤ y := by omega
  have hy1 : y ≠ 1 := by omega
  have hzlast : z ≠ m - 1 := by omega
  have hzk1 : z ≠ m / 2 := by omega
  have hznk : ¬ m / 2 + 1 ≤ z := by omega
  simp [evenRank, hy0, hz0, hz1, hynk, hy1, hzlast, hzk1, hznk]

theorem evenRank_lastcol_end (m : Nat) (hm12 : 12 ≤ m) :
    evenRank m (m / 2) (m - 1) = 1 + (m - (m / 2 + 1) + 1) := by
  have hy0 : m / 2 ≠ 0 := by omega
  have hz0 : m - 1 ≠ 0 := by omega
  have hz1 : m - 1 ≠ 1 := by omega
  have hyk : ¬ m / 2 + 1 ≤ m / 2 := by omega
  have hy1 : m / 2 ≠ 1 := by omega
  simp [evenRank, hy0, hz0, hz1, hyk, hy1]

theorem evenRank_lastcol_mid (m y : Nat) (hm12 : 12 ≤ m)
    (hy2 : 2 ≤ y) (hylt : y < m / 2) :
    evenRank m y (m - 1) = 1 + midLowRank m 2 y := by
  have hy0 : y ≠ 0 := by omega
  have hz0 : m - 1 ≠ 0 := by omega
  have hz1 : m - 1 ≠ 1 := by omega
  have hyk : ¬ m / 2 + 1 ≤ y := by omega
  have hy1 : y ≠ 1 := by omega
  have hyend : y ≠ m / 2 := by omega
  simp [evenRank, hy0, hz0, hz1, hyk, hy1, hyend]

theorem evenRank_mid_hi_end (m z : Nat) (hm12 : 12 ≤ m) (hzk : m / 2 + 1 ≤ z) (hz : z < m) :
    evenRank m (m / 2) z = 1 + (m - (m / 2 + 1) + 1) := by
  have hy0 : m / 2 ≠ 0 := by omega
  have hz0 : z ≠ 0 := by omega
  have hz1 : z ≠ 1 := by omega
  have hyk : ¬ m / 2 + 1 ≤ m / 2 := by omega
  have hy1 : m / 2 ≠ 1 := by omega
  have hzlast : z ≠ m - 1 ∨ z = m - 1 := by omega
  by_cases hzlast' : z = m - 1
  · subst hzlast'
    exact evenRank_lastcol_end m hm12
  · have hzk1 : z ≠ m / 2 := by omega
    simp [evenRank, hy0, hz0, hz1, hyk, hy1, hzlast', hzk1, hzk]

theorem evenRank_mid_hi (m y z : Nat) (hm12 : 12 ≤ m)
    (hy2 : 2 ≤ y) (hylt : y < m / 2) (hzk : m / 2 + 1 ≤ z) (hz : z < m) :
    evenRank m y z = 1 + midLowRank m (m - z + 1) y := by
  have hy0 : y ≠ 0 := by omega
  have hz0 : z ≠ 0 := by omega
  have hz1 : z ≠ 1 := by omega
  have hyk : ¬ m / 2 + 1 ≤ y := by omega
  have hy1 : y ≠ 1 := by omega
  by_cases hzlast : z = m - 1
  · subst hzlast
    have hcoord : m - (m - 1) + 1 = 2 := by omega
    simpa [hcoord] using evenRank_lastcol_mid m y hm12 hy2 hylt
  · have hzk1 : z ≠ m / 2 := by omega
    have hyend : y ≠ m / 2 := by omega
    simp [evenRank, hy0, hz0, hz1, hyk, hy1, hzlast, hzk1, hzk, hyend]

theorem midLowRank_lt (m y z : Nat) (h : y < z) :
    midLowRank m y z = 6 * z - 3 * y + (m / 2 + 1) := by
  simp [midLowRank, h]

theorem midLowRank_eq (m y : Nat) : midLowRank m y y = 3 * y + (m / 2 + 1) := by
  have : ¬ y < y := by omega
  simp [midLowRank, this]

theorem midLowRank_gt (m y z : Nat) (h : z < y) :
    midLowRank m y z = 3 * z + (m / 2 + 1) - 3 := by
  have h1 : ¬ y < z := by omega
  have h2 : y ≠ z := by omega
  simp [midLowRank, h1, h2]

/-- One even return lowers the distance to `y = 0` by one. -/
theorem evenRank_step (m y z : Nat) (hm12 : 12 ≤ m) (heven : m % 2 = 0)
    (hy : y < m) (hz : z < m) (hy0 : y ≠ 0) :
    evenRank m (evenNext m y z).1 (evenNext m y z).2 + 1 = evenRank m y z := by
  by_cases hz0 : z = 0
  · subst hz0
    by_cases hyk : y < m / 2 + 1
    · rw [evenNext_col0_low m y hy0 hyk]
      by_cases hy1 : y = 1
      · subst hy1
        rw [evenRank_col0_one m hm12, evenRank_one_one m hm12]
      · have hy2 : 2 ≤ y := by omega
        by_cases hyle : y ≤ m / 2 - 1
        · rw [evenRank_row1_low m y hm12 hy2 hyle]
          have hyk' : ¬ m / 2 + 1 ≤ y := by omega
          have hy1' : y ≠ 1 := hy1
          have hle : y ≤ m / 2 + 1 - 2 := by omega
          have hsrc : evenRank m y 0 = 6 * y + (m / 2 + 1) - 2 := by
            simp [evenRank, hy0, hyk', hy1', hle, hyle]
          rw [hsrc]
          omega
        · have hyend : y = m / 2 := by omega
          subst hyend
          have hzhi : m / 2 ≤ m / 2 := by omega
          have hzlt : m / 2 + 1 < m := by omega
          rw [evenRank_row1_hi m (m / 2) hm12 hzhi hzlt]
          have hy0' : m / 2 ≠ 0 := by omega
          have hyk' : ¬ m / 2 + 1 ≤ m / 2 := by omega
          have hy1' : m / 2 ≠ 1 := by omega
          have hle : ¬ m / 2 ≤ m / 2 + 1 - 2 := by omega
          simp [evenRank, hy0', hyk', hy1', hle]
          omega
    · by_cases hylast : y + 1 < m
      · rw [evenNext_col0_high m y hy0 hyk hylast]
        have hyk' : m / 2 + 1 ≤ y := by omega
        rw [evenRank_col0_high m y hy0 hyk']
        simp [evenRank]
      · have hyend : y = m - 1 := by omega
        subst hyend
        rw [evenNext_col0_last m hm12]
        have hyk' : m / 2 + 1 ≤ m - 1 := by omega
        have hy0' : m - 1 ≠ 0 := by omega
        rw [evenRank_col0_high m (m - 1) hy0' hyk']
        simp [evenRank]
  · by_cases hz1 : z = 1
    · subst hz1
      by_cases hy1 : y = 1
      · subst hy1
        rw [evenNext_one_one m hm12, evenRank_one_one m hm12, evenRank_corner m hm12]
      · have hy2 : 2 ≤ y := by omega
        by_cases hylast : y + 1 < m
        · rw [evenNext_col1 m y hm12 hy2 hylast, evenRank_col1 m y hm12 hy2 hy]
          have hy2' : 2 ≤ y + 1 := by omega
          have hy' : y + 1 < m := hylast
          rw [evenRank_col1 m (y + 1) hm12 hy2' hy']
          omega
        · have hyend : y = m - 1 := by omega
          subst hyend
          rw [evenNext_col1_last m hm12]
          have hy0' : m - 1 ≠ 0 := by omega
          have hy2' : 2 ≤ m - 1 := by omega
          rw [evenRank_col1 m (m - 1) hm12 hy2' (by omega)]
          simp [evenRank]
          omega
    · by_cases hyk : m / 2 + 1 ≤ y
      · by_cases hzk : z < m / 2 + 1
        · have hzle : 1 ≤ z := by omega
          by_cases hylast : y + 1 < m
          · rw [evenNext_high_low m y z hyk hylast hzle hzk hz1]
            rw [evenRank_high_low m y z hm12 hy hyk hzle hzk hz1]
            have hy' : y + 1 < m := hylast
            have hyk' : m / 2 + 1 ≤ y + 1 := by omega
            rw [evenRank_high_low m (y + 1) z hm12 hy' hyk' hzle hzk hz1]
            omega
          · have hyend : y = m - 1 := by omega
            subst hyend
            rw [evenNext_last_row_low m z hm12 hzle hzk hz1]
            rw [evenRank_high_low m (m - 1) z hm12 (by omega) hyk hzle hzk hz1]
            simp [evenRank]
            omega
        · have hzk' : m / 2 + 1 ≤ z := by omega
          rw [evenNext_high_high m y z hm12 hyk hzk' hz1]
          -- Image row `m - z` is at most `k - 2`.
          by_cases hcorner : y = m - 1 ∧ z = m - 1
          · rcases hcorner with ⟨rfl, rfl⟩
            have : m - (m - 1) = 1 := by omega
            simp [this]
            rw [evenRank_corner m hm12, evenRank_row1_last m hm12]
            exact Nat.sub_add_cancel (by omega)
          · by_cases hzlast : z = m - 1
            · subst hzlast
              have hyne : y ≠ m - 1 := by
                intro h; exact hcorner ⟨h, rfl⟩
              have : m - (m - 1) = 1 := by omega
              simp [this]
              by_cases hyz : y ≤ m - 1
              · rw [evenRank_high_high m y (m - 1) hm12 hy hz hyk hzk' hcorner hyz]
                by_cases hy1 : y = 1
                · omega
                · -- image column y ≥ k ≥ 2, and y ≠ m-1
                  have hy2 : 2 ≤ y := by omega
                  have hylast : y + 1 < m := by omega
                  -- (1, y) with k ≤ y ≤ m-2 is a high column on row 1
                  have hzlo : m / 2 ≤ y := by omega
                  rw [evenRank_row1_hi m y hm12 hzlo hylast]
                  omega
              · omega
            · have hrow2 : 2 ≤ m - z := by omega
              have hrowk : m - z < m / 2 + 1 := by omega
              have hrowlt : m - z < m / 2 ∨ m - z = m / 2 := by omega
              -- image is a middle row, column y ≥ k
              by_cases hyz : y ≤ z
              · rw [evenRank_high_high m y z hm12 hy hz hyk hzk' hcorner hyz]
                by_cases hrowend : m - z = m / 2
                · have himg := evenRank_mid_hi_end m y hm12 hyk hy
                  rw [hrowend]
                  omega
                · have hrowlt' : m - z < m / 2 := by omega
                  have himg := evenRank_mid_hi m (m - z) y hm12 hrow2 hrowlt' hyk hy
                  rw [himg]
                  by_cases hcmp : m - y + 1 < m - z
                  · rw [midLowRank_lt m (m - y + 1) (m - z) hcmp]; omega
                  · by_cases heq : m - y + 1 = m - z
                    · rw [heq, midLowRank_eq]; omega
                    · have : m - z < m - y + 1 := by omega
                      rw [midLowRank_gt m (m - y + 1) (m - z) this]; omega
              · rw [evenRank_high_high_gt m y z hm12 hy hz hyk hzk' hcorner hyz]
                by_cases hrowend : m - z = m / 2
                · have himg := evenRank_mid_hi_end m y hm12 hyk hy
                  rw [hrowend]
                  omega
                · have hrowlt' : m - z < m / 2 := by omega
                  have himg := evenRank_mid_hi m (m - z) y hm12 hrow2 hrowlt' hyk hy
                  rw [himg]
                  by_cases hcmp : m - y + 1 < m - z
                  · rw [midLowRank_lt m (m - y + 1) (m - z) hcmp]; omega
                  · by_cases heq : m - y + 1 = m - z
                    · rw [heq, midLowRank_eq]; omega
                    · have : m - z < m - y + 1 := by omega
                      rw [midLowRank_gt m (m - y + 1) (m - z) this]; omega
      · -- low rows, z ≥ 2
        have hylow : y < m / 2 + 1 := by omega
        by_cases hzlast : z = m - 1
        · subst hzlast
          have hy1le : 1 ≤ y := by omega
          rw [evenNext_lastcol m y hm12 hy1le hylow]
          by_cases hy1 : y = 1
          · subst hy1
            rw [evenRank_row1_last m hm12]
            -- image (2, 1), rank m-2
            have himg := evenRank_col1 m 2 hm12 (by omega) (by omega)
            rw [himg]
            omega
          · have hy2 : 2 ≤ y := by omega
            by_cases hyend : y = m / 2
            · subst hyend
              rw [evenRank_lastcol_end m hm12]
              -- image (2, k-1) = mid k
              have himg := evenRank_mid_k m 2 hm12 (by omega) (by omega)
              rw [himg]
              omega
            · have hylt : y < m / 2 := by omega
              rw [evenRank_lastcol_mid m y hm12 hy2 hylt]
              -- image (2, y): mid low
              have hyimg : y ≤ m / 2 - 1 := by omega
              rw [evenRank_mid_low m 2 y hm12 (by omega) (by omega) hy2 hyimg]
              by_cases h2y : 2 < y
              · omega
              · have : y = 2 := by omega
                subst this
                omega
        · by_cases hy1 : y = 1
          · subst hy1
            by_cases hzhi : m / 2 ≤ z
            · have hzlt : z + 1 < m := by omega
              rw [evenNext_y1_hi m z hm12 hzhi hzlt hz1, evenRank_row1_hi m z hm12 hzhi hzlt]
              -- image (k-1, z+1)
              have hz' : z + 1 < m := hzlt
              by_cases hzlast' : z + 1 = m - 1
              · -- z = m-2, image column m-1, last col end
                have : z = m - 2 := by omega
                subst this
                have hcol : m - 2 + 1 = m - 1 := by omega
                simp [hcol]
                rw [evenRank_lastcol_end m hm12]
                omega
              · have hcolhi : m / 2 + 1 ≤ z + 1 := by omega
                rw [evenRank_mid_hi_end m (z + 1) hm12 hcolhi hz']
                omega
            · have hz2 : 2 ≤ z := by omega
              have hzlo : z ≤ m / 2 - 1 := by omega
              rw [evenNext_y1_low m z hm12 hz2 hzlo, evenRank_row1_low m z hm12 hz2 hzlo]
              -- image (m-1, m-z), high-high, row > column
              have hzkimg : m / 2 + 1 ≤ m - z := by omega
              have himg : m - z < m := by omega
              have hcorner : ¬ (m - 1 = m - 1 ∧ m - z = m - 1) := by omega
              have hgt : ¬ m - 1 ≤ m - z := by omega
              rw [evenRank_high_high_gt m (m - 1) (m - z) hm12 (by omega) himg (by omega) hzkimg hcorner hgt]
              omega
          · have hy2 : 2 ≤ y := by omega
            by_cases hzk1 : z = m / 2
            · subst hzk1
              rw [evenNext_mid_k m y hm12 hy2 hylow, evenRank_mid_k m y hm12 hy2 hylow]
              -- image (k, y), high low
              have hy' : y < m := hy
              rw [evenRank_high_low m (m / 2 + 1) y hm12 (by omega) (by omega) (by omega) (by omega) (by omega)]
              try omega
            · by_cases hzk : m / 2 + 1 ≤ z
              · rw [evenNext_mid_hi m y z hm12 hy2 hylow hzk hz1]
                by_cases hyend : y = m / 2
                · subst hyend
                  rw [evenRank_mid_hi_end m z hm12 hzk hz]
                  -- image row m-z+1, column k-1
                  have hrow : m - z + 1 < m / 2 + 1 := by omega
                  have hrow2 : 1 ≤ m - z + 1 := by omega
                  by_cases hrow1 : m - z + 1 = 1
                  · -- z = m-1, but z = m-1 was excluded
                    omega
                  · have hrow2' : 2 ≤ m - z + 1 := by omega
                    have hylt : m - z + 1 < m / 2 ∨ m - z + 1 = m / 2 := by omega
                    by_cases hend : m - z + 1 = m / 2
                    · rw [hend, evenRank_mid_k m (m / 2) hm12 (by omega) (by omega)]
                      omega
                    · have hlt : m - z + 1 < m / 2 := by
                        cases hylt with
                        | inl h => exact h
                        | inr h => exact False.elim (hend h)
                      have hrowk : m - z + 1 < m / 2 + 1 := by omega
                      rw [evenRank_mid_k m (m - z + 1) hm12 hrow2' hrowk]
                      omega
                · have hylt : y < m / 2 := by omega
                  rw [evenRank_mid_hi m y z hm12 hy2 hylt hzk hz]
                  have hrow2 : 2 ≤ m - z + 1 := by omega
                  have hrowk : m - z + 1 < m / 2 + 1 := by omega
                  -- image column y is between 2 and k-2
                  rw [evenRank_mid_low m (m - z + 1) y hm12 hrow2 hrowk hy2 (by omega)]
                  by_cases hcmp : m - z + 1 < y
                  · rw [midLowRank_lt m (m - z + 1) y hcmp]; ac_rfl
                  · by_cases heq : m - z + 1 = y
                    · subst heq; rw [midLowRank_eq]; ac_rfl
                    · have : y < m - z + 1 := by omega
                      rw [midLowRank_gt m (m - z + 1) y this]; omega
              · have hz2 : 2 ≤ z := by omega
                have hzlo : z ≤ m / 2 - 1 := by omega
                by_cases hyz : y ≤ z
                · rw [evenNext_mid_low_le m y z hm12 hy2 hylow hz2 hzlo hyz]
                  rw [evenRank_mid_low m y z hm12 hy2 hylow hz2 hzlo]
                  -- image (m-y, m-z) is high-high
                  have hyimg : m / 2 + 1 ≤ m - y := by omega
                  have hzimg : m / 2 + 1 ≤ m - z := by omega
                  have hcorner : ¬ (m - y = m - 1 ∧ m - z = m - 1) := by omega
                  by_cases hle : m - y ≤ m - z
                  · rw [evenRank_high_high m (m - y) (m - z) hm12 (by omega) (by omega) hyimg hzimg hcorner hle]
                    by_cases hyze : y = z
                    · subst hyze
                      rw [midLowRank_eq]
                      omega
                    · have : y < z := by omega
                      rw [midLowRank_lt m y z this]
                      omega
                  · rw [evenRank_high_high_gt m (m - y) (m - z) hm12 (by omega) (by omega) hyimg hzimg hcorner hle]
                    have : y < z := by omega
                    rw [midLowRank_lt m y z this]
                    omega
                · rw [evenNext_mid_low_gt m y z hm12 hy2 hylow hz2 hzlo hyz]
                  rw [evenRank_mid_low m y z hm12 hy2 hylow hz2 hzlo]
                  have : z < y := by omega
                  rw [midLowRank_gt m y z this]
                  have hyimg : m / 2 + 1 ≤ m - y + 1 := by omega
                  have hzimg : m / 2 + 1 ≤ m - z + 1 := by omega
                  have hcorner : ¬ (m - y + 1 = m - 1 ∧ m - z + 1 = m - 1) := by omega
                  have hle : m - y + 1 ≤ m - z + 1 := by omega
                  rw [evenRank_high_high m (m - y + 1) (m - z + 1) hm12 (by omega) (by omega) hyimg hzimg hcorner hle]
                  omega

def evenIter (m : Nat) : Nat → Nat × Nat → Nat × Nat
  | 0, p => p
  | n + 1, p => evenIter m n (evenNext m p.1 p.2)

theorem evenIter_succ (m n y z : Nat) :
    evenIter m (n + 1) (y, z) = evenIter m n (evenNext m y z) :=
  rfl

theorem reaches_y0_aux (m n y z : Nat) (hm12 : 12 ≤ m) (heven : m % 2 = 0)
    (hy : y < m) (hz : z < m) (hn : evenRank m y z = n) :
    (evenIter m n (y, z)).1 = 0 := by
  induction n generalizing y z with
  | zero =>
    have hy0 : y = 0 := (evenRank_zero m y z hm12 hy hz).1 hn
    simp [evenIter, hy0]
  | succ n ih =>
    have hy0 : y ≠ 0 := by
      intro h
      subst h
      have := (evenRank_zero m 0 z hm12 hy hz).2 rfl
      omega
    have hstep := evenRank_step m y z hm12 heven hy hz hy0
    have hb := evenNext_bounds m y z (by omega) hy hz
    have hn' : evenRank m (evenNext m y z).1 (evenNext m y z).2 = n := by omega
    have hrec := ih (evenNext m y z).1 (evenNext m y z).2 hb.1 hb.2 hn'
    simpa [evenIter] using hrec

/-- Every even section point reaches the slice `y = 0` under the return map. -/
theorem reaches_y0_even (m y z : Nat) (hm12 : 12 ≤ m) (heven : m % 2 = 0)
    (hy : y < m) (hz : z < m) :
    ∃ n, (evenIter m n (y, z)).1 = 0 :=
  ⟨evenRank m y z, reaches_y0_aux m (evenRank m y z) y z hm12 heven hy hz rfl⟩

end KnuthEx225

