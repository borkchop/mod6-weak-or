/-
  Even section cover for `m ≥ 12`.
-/
import KnuthEx225.EvenMidReturn
import KnuthEx225.Hamiltonian

namespace KnuthEx225

/-- Coordinate form of the even first-return map. -/
def evenNext (m y z : Nat) : Nat × Nat :=
  if y = 0 ∧ z = 0 then (0, 1)
  else if y = 0 then (z, 0)
  else if z = 0 then
    if y < m / 2 + 1 then (1, y)
    else if y + 1 < m then (0, y + 1)
    else (0, 0)
  else if y = 1 ∧ z = 1 then (m - 1, m - 1)
  else if z = 1 then
    if y + 1 < m then (y + 1, 1) else (0, 2)
  else if m / 2 + 1 ≤ y ∧ z < m / 2 + 1 then
    if y + 1 < m then (y + 1, z) else (0, z + 1)
  else if m / 2 + 1 ≤ y ∧ m / 2 + 1 ≤ z then (m - z, y)
  else if z = m - 1 ∧ 1 ≤ y ∧ y < m / 2 + 1 then (2, y)
  else if y = 1 ∧ m / 2 ≤ z ∧ z + 1 < m then (m / 2, z + 1)
  else if y = 1 ∧ 2 ≤ z ∧ z ≤ m / 2 - 1 then (m - 1, m - z)
  else if 2 ≤ y ∧ y < m / 2 + 1 ∧ z = m / 2 then (m / 2 + 1, y)
  else if 2 ≤ y ∧ y < m / 2 + 1 ∧ m / 2 + 1 ≤ z then (m - z + 1, y)
  else if 2 ≤ y ∧ y < m / 2 + 1 ∧ 2 ≤ z ∧ z ≤ m / 2 - 1 then
    if y ≤ z then (m - y, m - z) else (m - y + 1, m - z + 1)
  else (y, z)

theorem evenNext_bounds (m y z : Nat) (hm : m > 1) (hy : y < m) (hz : z < m) :
    (evenNext m y z).1 < m ∧ (evenNext m y z).2 < m := by
  by_cases hy0 : y = 0
  · subst hy0
    by_cases hz0 : z = 0
    · subst hz0; simp [evenNext]; omega
    · simp [evenNext, hz0]; omega
  · by_cases hz0 : z = 0
    · subst hz0
      by_cases hyk : y < m / 2 + 1
      · simp [evenNext, hy0, hyk]; omega
      · by_cases hylast : y + 1 < m
        · simp [evenNext, hy0, hyk, hylast]; omega
        · simp [evenNext, hy0, hyk, hylast]; omega
    · by_cases hz1 : z = 1
      · subst hz1
        by_cases hy1 : y = 1
        · subst hy1; simp [evenNext, hy0, hz0]; omega
        · by_cases hylast : y + 1 < m
          · simp [evenNext, hy0, hz0, hy1, hylast]; omega
          · simp [evenNext, hy0, hz0, hy1, hylast]; omega
      · by_cases hyk : m / 2 + 1 ≤ y
        · by_cases hzk : z < m / 2 + 1
          · by_cases hylast : y + 1 < m
            · simp [evenNext, hy0, hz0, hz1, hyk, hzk, hylast]; omega
            · simp [evenNext, hy0, hz0, hz1, hyk, hzk, hylast]; omega
          · have hzk' : m / 2 + 1 ≤ z := by omega
            simp [evenNext, hy0, hz0, hz1, hyk, hzk, hzk']; omega
        · by_cases hzlast : z = m - 1
          · subst hzlast
            have hy1 : 1 ≤ y := by omega
            have hylow : y < m / 2 + 1 := by omega
            simp [evenNext, hy0, hz0, hz1, hyk, hy1, hylow]; omega
          · by_cases hy1 : y = 1
            · subst hy1
              by_cases hzhi : m / 2 ≤ z
              · have hzlt : z + 1 < m := by omega
                simp [evenNext, hy0, hz0, hz1, hyk, hzlast, hzhi, hzlt]; omega
              · have hz2 : 2 ≤ z := by omega
                have hzlo : z ≤ m / 2 - 1 := by omega
                simp [evenNext, hy0, hz0, hz1, hyk, hzlast, hzhi, hz2, hzlo]; omega
            · have hy2 : 2 ≤ y := by omega
              have hylow : y < m / 2 + 1 := by omega
              by_cases hzk1 : z = m / 2
              · subst hzk1
                simp [evenNext, hy0, hz0, hz1, hyk, hzlast, hy1, hy2, hylow]; omega
              · by_cases hzk : m / 2 + 1 ≤ z
                · simp [evenNext, hy0, hz0, hz1, hyk, hzlast, hy1, hy2, hylow, hzk1, hzk]; omega
                · have hz2 : 2 ≤ z := by omega
                  have hzlo : z ≤ m / 2 - 1 := by omega
                  by_cases hyz : y ≤ z
                  · simp [evenNext, hy0, hz0, hz1, hyk, hzlast, hy1, hy2, hylow, hzk1, hzk,
                      hz2, hzlo, hyz]; omega
                  · simp [evenNext, hy0, hz0, hz1, hyk, hzlast, hy1, hy2, hylow, hzk1, hzk,
                      hz2, hzlo, hyz]; omega

/-- Reduce `evenNext` once the governing case is known. -/
theorem even_firstReturn (m : Nat) (hm : m > 1) (heven : m % 2 = 0) (hm12 : 12 ≤ m)
    (y z : Nat) (hy : y < m) (hz : z < m) :
    firstReturn m hm y z hy hz =
      sectionPoint m (evenNext m y z).1 (evenNext m y z).2
        (evenNext_bounds m y z hm hy hz).1
        (evenNext_bounds m y z hm hy hz).2 hm := by
  have hm4 : 4 ≤ m := by omega
  by_cases hy0 : y = 0
  · subst hy0
    by_cases hz0 : z = 0
    · subst hz0
      have hnext : evenNext m 0 0 = (0, 1) := by simp [evenNext]
      simp [hnext]
      simpa [sectionPoint] using return_origin m hm
    · have hnext : evenNext m 0 z = (z, 0) := by simp [evenNext, hz0]
      simp [hnext]
      simpa [sectionPoint] using return_row0 m hm z hz hz0
  · by_cases hz0 : z = 0
    · subst hz0
      have hy1 : 1 ≤ y := by omega
      by_cases hyk : y < m / 2 + 1
      · have hnext : evenNext m y 0 = (1, y) := by simp [evenNext, hy0, hyk]
        simp [hnext]
        simpa [sectionPoint] using return_col0_low m hm y hy hy1 hyk
      · have hyk' : m / 2 + 1 ≤ y := by omega
        by_cases hylast : y + 1 < m
        · have hnext : evenNext m y 0 = (0, y + 1) := by simp [evenNext, hy0, hyk, hylast]
          simp [hnext]
          simpa [sectionPoint] using return_col0_high m hm y hy hyk' hylast
        · have hyend : y = m - 1 := by omega
          subst hyend
          have hnext : evenNext m (m - 1) 0 = (0, 0) := by
            simp [evenNext, hy0, hyk, hylast]
          simp [hnext]
          simpa [sectionPoint] using return_col0_last m hm (by omega)
    · by_cases hz1 : z = 1
      · subst hz1
        by_cases hy1 : y = 1
        · subst hy1
          have hnext : evenNext m 1 1 = (m - 1, m - 1) := by simp [evenNext, hy0, hz0]
          simp [hnext]
          simpa [sectionPoint] using return_one_one m hm (by omega)
        · have hy2 : 2 ≤ y := by omega
          by_cases hylast : y + 1 < m
          · have hnext : evenNext m y 1 = (y + 1, 1) := by
              simp [evenNext, hy0, hz0, hy1, hylast]
            simp [hnext]
            have hex : ¬ (m % 2 = 1 ∧ 7 ≤ m ∧ m / 2 + 2 ≤ y) := by omega
            simpa [sectionPoint] using return_col1_mid m hm y hy hy2 hylast hex
          · have hyend : y = m - 1 := by omega
            subst hyend
            have hnext : evenNext m (m - 1) 1 = (0, 2) := by
              simp [evenNext, hy0, hz0, hy1, hylast]
            simp [hnext]
            simpa [sectionPoint] using
              return_even_last_row_low m hm heven hm4 1 (by omega) (by omega) (by omega)
      · by_cases hyk : m / 2 + 1 ≤ y
        · by_cases hzk : z < m / 2 + 1
          · have hzle : 1 ≤ z := by omega
            by_cases hylast : y + 1 < m
            · have hnext : evenNext m y z = (y + 1, z) := by
                simp [evenNext, hy0, hz0, hz1, hyk, hzk, hylast]
              simp [hnext]
              have hex : ¬ (m % 2 = 1 ∧ 7 ≤ m ∧ z = 1 ∧ m / 2 + 2 ≤ y) := by omega
              simpa [sectionPoint] using
                return_high_mid m hm y z hy hz hyk hylast hzle hzk hex
            · have hyend : y = m - 1 := by omega
              subst hyend
              have hnext : evenNext m (m - 1) z = (0, z + 1) := by
                simp [evenNext, hy0, hz0, hz1, hyk, hzk, hylast]
              simp [hnext]
              simpa [sectionPoint] using
                return_even_last_row_low m hm heven hm4 z hz hzle hzk
          · have hzk' : m / 2 + 1 ≤ z := by omega
            have hnext : evenNext m y z = (m - z, y) := by
              simp [evenNext, hy0, hz0, hz1, hyk, hzk, hzk']
            simp [hnext]
            simpa [sectionPoint] using return_high_hi_even m hm heven y z hy hz hyk hzk'
        · have hylow : y < m / 2 + 1 := by omega
          by_cases hzlast : z = m - 1
          · subst hzlast
            have hy1 : 1 ≤ y := by omega
            have hnext : evenNext m y (m - 1) = (2, y) := by
              simp [evenNext, hy0, hz0, hz1, hyk, hy1, hylow]
            simp [hnext]
            simpa [sectionPoint] using return_even_lastcol_low m hm heven hm4 y hy hy1 hylow
          · by_cases hy1 : y = 1
            · subst hy1
              by_cases hzhi : m / 2 ≤ z
              · have hzlt : z + 1 < m := by omega
                have hnext : evenNext m 1 z = (m / 2, z + 1) := by
                  simp [evenNext, hy0, hz0, hz1, hyk, hzlast, hzhi, hzlt]
                simp [hnext]
                simpa [sectionPoint] using return_even_y1_hi m hm heven hm4 z hz hzhi hzlt
              · have hz2 : 2 ≤ z := by omega
                have hzlo : z ≤ m / 2 - 1 := by omega
                have hnext : evenNext m 1 z = (m - 1, m - z) := by
                  simp [evenNext, hy0, hz0, hz1, hyk, hzlast, hzhi, hz2, hzlo]
                simp [hnext]
                simpa [sectionPoint] using return_even_y1_low m hm heven hm4 z hz hz2 hzlo
            · have hy2 : 2 ≤ y := by omega
              by_cases hzk1 : z = m / 2
              · subst hzk1
                have hnext : evenNext m y (m / 2) = (m / 2 + 1, y) := by
                  simp [evenNext, hy0, hz0, hz1, hyk, hzlast, hy1, hy2, hylow]
                simp [hnext]
                simpa [sectionPoint] using return_even_mid_k m hm heven hm4 y hy hy2 hylow
              · by_cases hzk : m / 2 + 1 ≤ z
                · have hnext : evenNext m y z = (m - z + 1, y) := by
                    simp [evenNext, hy0, hz0, hz1, hyk, hzlast, hy1, hy2, hylow, hzk1, hzk]
                  simp [hnext]
                  simpa [sectionPoint] using
                    return_even_mid_hi m hm heven hm4 y z hy hz hy2 hylow hzk
                · have hz2 : 2 ≤ z := by omega
                  have hzlo : z ≤ m / 2 - 1 := by omega
                  have hret := return_even_mid_low m hm heven hm4 y z hy hz hy2 hylow hz2 hzlo
                  by_cases hyz : y ≤ z
                  · have hnext : evenNext m y z = (m - y, m - z) := by
                      simp [evenNext, hy0, hz0, hz1, hyk, hzlast, hy1, hy2, hylow, hzk1, hzk,
                        hz2, hzlo, hyz]
                    simp [hnext]
                    simp [hyz] at hret
                    simpa [sectionPoint] using hret
                  · have hnext : evenNext m y z = (m - y + 1, m - z + 1) := by
                      simp [evenNext, hy0, hz0, hz1, hyk, hzlast, hy1, hy2, hylow, hzk1, hzk,
                        hz2, hzlo, hyz]
                    simp [hnext]
                    simp [hyz] at hret
                    simpa [sectionPoint] using hret

/-- Mid-low contribution used by the even distance formula. -/
def midLowRank (m y z : Nat) : Nat :=
  if y < z then 6 * z - 3 * y + (m / 2 + 1)
  else if y = z then 3 * y + (m / 2 + 1)
  else 3 * z + (m / 2 + 1) - 3

/-- Distance from an even section point to the slice `y = 0`. -/
def evenRank (m y z : Nat) : Nat :=
  if y = 0 then 0
  else if z = 0 then
    if m / 2 + 1 ≤ y then 1
    else if y = 1 then m + 2
    else if y ≤ m / 2 + 1 - 2 then 6 * y + (m / 2 + 1) - 2
    else (m / 2 + 1) + 2
  else if z = 1 then
    if y = 1 then m + 1 else m - y
  else if m / 2 + 1 ≤ y ∧ z < m / 2 + 1 then m - y
  else if m / 2 + 1 ≤ y ∧ m / 2 + 1 ≤ z then
    if y = m - 1 ∧ z = m - 1 then m
    else
      let base := 3 * (m - z) + (m / 2 + 1 - 1)
      if y ≤ z then base else base + 3 * (y - z)
  else if y = 1 ∧ z = m - 1 then m - 1
  else if y = 1 ∧ m / 2 + 1 - 1 ≤ z then (m / 2 + 1) + 1
  else if y = 1 then 6 * z + (m / 2 + 1) - 3
  else if z = m - 1 then
    if y = m / 2 + 1 - 1 then 1 + (m - (m / 2 + 1) + 1)
    else 1 + midLowRank m 2 y
  else if z = m / 2 + 1 - 1 then m - (m / 2 + 1) + 1
  else if m / 2 + 1 ≤ z then
    if y = m / 2 + 1 - 1 then 1 + (m - (m / 2 + 1) + 1)
    else 1 + midLowRank m (m - z + 1) y
  else midLowRank m y z

theorem evenRank_of_zero (m z : Nat) : evenRank m 0 z = 0 := by
  simp [evenRank]

theorem evenRank_col0_high (m y : Nat) (hy0 : y ≠ 0) (hyk : m / 2 + 1 ≤ y) :
    evenRank m y 0 = 1 := by
  simp [evenRank, hy0, hyk]

theorem evenRank_col0_one (m : Nat) (hm12 : 12 ≤ m) : evenRank m 1 0 = m + 2 := by
  have hy0 : ¬ (1 : Nat) = 0 := by omega
  have hyk : ¬ m / 2 + 1 ≤ 1 := by omega
  simp [evenRank, hy0, hyk]

theorem evenRank_pos (m y z : Nat) (hm12 : 12 ≤ m) (hy : y < m) (hz : z < m) (hy0 : y ≠ 0) :
    1 ≤ evenRank m y z := by
  by_cases hz0 : z = 0
  · subst hz0
    by_cases hyk : m / 2 + 1 ≤ y
    · have := evenRank_col0_high m y hy0 hyk
      omega
    · by_cases hy1 : y = 1
      · subst hy1
        have := evenRank_col0_one m hm12
        omega
      · -- y ≥ 2 and y < k
        have hy2 : 2 ≤ y := by omega
        have hyle : y ≤ m / 2 - 1 ∨ y = m / 2 := by omega
        cases hyle with
        | inl hle =>
          unfold evenRank
          simp [hy0, hyk, hy1, hle]
          omega
        | inr heq =>
          subst heq
          unfold evenRank
          have : ¬ m / 2 ≤ m / 2 - 1 := by omega
          simp [hy0, hyk, hy1, this]
          try omega
  · -- y ≠ 0 and z ≠ 0: every remaining formula is visibly positive once reduced.
    unfold evenRank midLowRank
    simp [hy0, hz0]
    -- Split the remaining decidable tests.
    by_cases hz1 : z = 1
    · subst hz1
      simp
      by_cases hy1 : y = 1 <;> simp [hy1] <;> omega
    · simp [hz1]
      by_cases hyk : m / 2 + 1 ≤ y
      · by_cases hzk : z < m / 2 + 1
        · simp [hyk, hzk]
          omega
        · have hzk' : m / 2 + 1 ≤ z := by omega
          simp [hyk, hzk, hzk']
          by_cases hcorner : y = m - 1 ∧ z = m - 1
          · simp [hcorner]
            omega
          · simp [hcorner]
            by_cases hyz : y ≤ z <;> simp [hyz] <;> omega
      · simp [hyk]
        by_cases hy1 : y = 1
        · subst hy1
          simp
          by_cases hzlast : z = m - 1
          · simp [hzlast]; try omega
          · simp [hzlast]
            by_cases hzhi : m / 2 ≤ z <;> simp [hzhi] <;> omega
        · simp [hy1]
          by_cases hzlast : z = m - 1
          · subst hzlast
            simp
            by_cases hyend : y = m / 2
            · simp [hyend]; try omega
            · try simp [hyend]
              try (by_cases h2y : 2 < y <;> simp [h2y] <;> try omega)
              -- simp may already close the positivity goal
          · simp [hzlast]
            by_cases hzk1 : z = m / 2
            · simp [hzk1]; try omega
            · simp [hzk1]
              by_cases hzk : m / 2 + 1 ≤ z
              · simp [hzk]
                by_cases hyend : y = m / 2
                · simp [hyend]; try omega
                · try simp [hyend]
                  try
                    by_cases hry : m - z + 1 < y
                    · simp [hry]; try omega
                    · simp [hry]
                      by_cases hre : m - z + 1 = y <;> simp [hre] <;> omega
              · simp [hzk]
                by_cases hyz : y < z
                · simp [hyz]; omega
                · simp [hyz]
                  by_cases hyze : y = z <;> simp [hyze] <;> omega

theorem evenRank_zero (m y z : Nat) (hm12 : 12 ≤ m) (hy : y < m) (hz : z < m) :
    evenRank m y z = 0 ↔ y = 0 := by
  constructor
  · intro h
    by_cases hy0 : y = 0
    · exact hy0
    · have := evenRank_pos m y z hm12 hy hz hy0
      omega
  · intro hy0
    subst hy0
    simp [evenRank]

end KnuthEx225

