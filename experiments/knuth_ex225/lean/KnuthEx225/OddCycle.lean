/-
  The odd slice `y = 0` is a single cycle.
-/
import KnuthEx225.OddY0End

namespace KnuthEx225

theorem y0_induced_odd (m z : Nat) (hm11 : 11 ≤ m) (hodd : m % 2 = 1) (hz : z < m) :
    ∃ n, 1 ≤ n ∧ oddIter m n (0, z) = (0, oddSucc m z) := by
  by_cases hz0 : z = 0
  · subst hz0
    refine ⟨1, by omega, ?_⟩
    simp [oddSucc, odd_y0_step_zero]
  · by_cases hz1 : z = 1
    · subst hz1
      refine ⟨4, by omega, ?_⟩
      simp [oddSucc, y0_step_one m hm11]
    · by_cases hz2 : z = 2
      · subst hz2
        rcases y0_step_two m hm11 hodd with ⟨n, hn, h⟩
        refine ⟨n, hn, ?_⟩
        simpa [oddSucc] using h
      · by_cases hz3 : z = 3
        · subst hz3
          rcases y0_step_three m hm11 hodd with ⟨n, hn, h⟩
          refine ⟨n, hn, ?_⟩
          simpa [oddSucc] using h
        · by_cases hzhalf : z = m / 2
          · subst hzhalf
            refine ⟨3 + 5 + (m - (m / 2 + 1)), by omega, ?_⟩
            have h := y0_step_half m hm11 hodd
            have hs : oddSucc m (m / 2) = m / 2 + 1 := by
              have h0 : m / 2 ≠ 0 := by omega
              have h1 : m / 2 ≠ 1 := by omega
              have h2 : m / 2 ≠ 2 := by omega
              have h3 : m / 2 ≠ 3 := by omega
              have hlast : ¬ m / 2 + 1 = m := by omega
              unfold oddSucc
              rw [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg hlast, if_pos rfl]
            simpa [hs] using h
          · by_cases hzmid : z ≤ m / 2 - 1
            · have hz4 : 4 ≤ z := by omega
              rcases y0_step_mid m z hm11 hodd hz4 hzmid with ⟨n, hn, h⟩
              refine ⟨n, hn, ?_⟩
              have hs : oddSucc m z = z - 1 := by
                have hlast : ¬ z + 1 = m := by omega
                have hlt : z < m / 2 := by omega
                unfold oddSucc
                rw [if_neg hz0, if_neg hz1, if_neg hz2, if_neg hz3, if_neg hlast, if_neg hzhalf, if_pos hlt]
              simpa [hs] using h
            · have hzk : m / 2 + 1 ≤ z := by omega
              refine ⟨2, by omega, ?_⟩
              have h := odd_y0_step_high m z hm11 hzk hz
              by_cases hlast : z + 1 < m
              · have hs : oddSucc m z = z + 1 := by
                  have hlast : ¬ z + 1 = m := by omega
                  have hnlt : ¬ z < m / 2 := by omega
                  unfold oddSucc
                  rw [if_neg hz0, if_neg hz1, if_neg hz2, if_neg hz3, if_neg hlast, if_neg hzhalf, if_neg hnlt]
                simpa [hlast, hs] using h
              · have hzend : z = m - 1 := by omega
                subst hzend
                have hs : oddSucc m (m - 1) = 0 := by
                  have h0 : m - 1 ≠ 0 := by omega
                  have h1 : m - 1 ≠ 1 := by omega
                  have h2 : m - 1 ≠ 2 := by omega
                  have h3 : m - 1 ≠ 3 := by omega
                  have hlast : m - 1 + 1 = m := by omega
                  unfold oddSucc
                  rw [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_pos hlast]
                have : ¬ m - 1 + 1 < m := by omega
                simpa [this, hs] using h

/-- The slice value at position `i` of the odd cycle. -/
def oddCycleAt (m i : Nat) : Nat :=
  if i = 0 then 0
  else if i = 1 then 1
  else if i = 2 then 2
  else if i < m / 2 then m / 2 + 2 - i
  else i

theorem oddCycleAt_lt (m i : Nat) (hm11 : 11 ≤ m) (hi : i < m) :
    oddCycleAt m i < m := by
  unfold oddCycleAt
  by_cases h0 : i = 0
  · simp [h0]; omega
  · by_cases h1 : i = 1
    · simp [h0, h1]; omega
    · by_cases h2 : i = 2
      · simp [h0, h1, h2]; omega
      · by_cases hmid : i < m / 2
        · simp [h0, h1, h2, hmid]; omega
        · simp [h0, h1, h2, hmid]; omega

theorem oddSucc_eval_small (m : Nat) :
    oddSucc m 0 = 1 ∧ oddSucc m 1 = 2 ∧ oddSucc m 2 = m / 2 - 1 := by
  simp [oddSucc]

theorem oddCycleAt_succ (m i : Nat) (hm11 : 11 ≤ m) (hodd : m % 2 = 1) (hi : i < m) :
    oddSucc m (oddCycleAt m i) = oddCycleAt m ((i + 1) % m) := by
  have hs := oddSucc_eval_small m
  by_cases h0 : i = 0
  · subst h0
    have hmod : (0 + 1) % m = 1 := Nat.mod_eq_of_lt (by omega)
    simp [oddCycleAt, hs.1, hmod]
  · by_cases h1 : i = 1
    · subst h1
      have hmod : (1 + 1) % m = 2 := Nat.mod_eq_of_lt (by omega)
      simp [oddCycleAt, hs.2.1, hmod]
    · by_cases h2 : i = 2
      · subst h2
        have hnext : oddCycleAt m 3 = m / 2 - 1 := by
          have : 3 < m / 2 := by omega
          have hne0 : (3 : Nat) ≠ 0 := by omega
          have hne1 : (3 : Nat) ≠ 1 := by omega
          have hne2 : (3 : Nat) ≠ 2 := by omega
          simp [oddCycleAt, hne0, hne1, hne2, this]
        have hmod : (2 + 1) % m = 3 := Nat.mod_eq_of_lt (by omega)
        rw [show oddCycleAt m 2 = 2 by simp [oddCycleAt], hs.2.2, hmod, hnext]
      · by_cases hlasti : i + 1 = m
        · have hi' : i = m - 1 := by omega
          subst hi'
          have hat : oddCycleAt m (m - 1) = m - 1 := by
            have : ¬ m - 1 < m / 2 := by omega
            have hm1 : m - 1 ≠ 0 := by omega
            have hm2 : m ≠ 2 := by omega
            have hm3 : m ≠ 3 := by omega
            have hn : ¬ m - 1 < m / 2 := by omega
            simp [oddCycleAt, hm1, hm2, hm3, hn]
          have hsucc : oddSucc m (m - 1) = 0 := by
            have h0' : m - 1 ≠ 0 := by omega
            have h1' : m - 1 ≠ 1 := by omega
            have h2' : m - 1 ≠ 2 := by omega
            have h3' : m - 1 ≠ 3 := by omega
            have hl : m - 1 + 1 = m := by omega
            unfold oddSucc
            rw [if_neg h0', if_neg h1', if_neg h2', if_neg h3', if_pos hl]
          have hmod : (m - 1 + 1) % m = 0 := by
            have : m - 1 + 1 = m := by omega
            simp [this]
          rw [hat, hsucc, hmod]
          simp [oddCycleAt]
        · by_cases hmid : i < m / 2
          · have hat : oddCycleAt m i = m / 2 + 2 - i := by
              simp [oddCycleAt, h0, h1, h2, hmid]
            have hmod : (i + 1) % m = i + 1 := Nat.mod_eq_of_lt (by omega)
            by_cases hnext : i + 1 = m / 2
            · have hval : m / 2 + 2 - i = 3 := by omega
              have hsucc : oddSucc m 3 = m / 2 := by simp [oddSucc]
              have hatn : oddCycleAt m (m / 2) = m / 2 := by
                have : ¬ m / 2 < m / 2 := by omega
                have hne0 : m / 2 ≠ 0 := by omega
                have hne1 : m / 2 ≠ 1 := by omega
                have hne2 : m / 2 ≠ 2 := by omega
                simp [oddCycleAt, hne0, hne1, hne2, this]
              rw [hat, hval, hsucc, hmod, hnext, hatn]
            · have hsucc : oddSucc m (m / 2 + 2 - i) = m / 2 + 2 - i - 1 := by
                have hv0 : m / 2 + 2 - i ≠ 0 := by omega
                have hv1 : m / 2 + 2 - i ≠ 1 := by omega
                have hv2 : m / 2 + 2 - i ≠ 2 := by omega
                have hv3 : m / 2 + 2 - i ≠ 3 := by omega
                have hl : ¬ m / 2 + 2 - i + 1 = m := by omega
                have hh : m / 2 + 2 - i ≠ m / 2 := by omega
                have hlt : m / 2 + 2 - i < m / 2 := by omega
                unfold oddSucc
                rw [if_neg hv0, if_neg hv1, if_neg hv2, if_neg hv3, if_neg hl, if_neg hh, if_pos hlt]
              have hatn : oddCycleAt m (i + 1) = m / 2 + 2 - i - 1 := by
                have hn0 : i + 1 ≠ 0 := by omega
                have hn1 : i + 1 ≠ 1 := by omega
                have hn2 : i + 1 ≠ 2 := by omega
                have hnlt : i + 1 < m / 2 := by omega
                have : m / 2 + 2 - (i + 1) = m / 2 + 2 - i - 1 := by omega
                simp [oddCycleAt, hn0, hn1, hn2, hnlt, this]
                omega
              rw [hat, hsucc, hmod, hatn]
          · by_cases hhalfi : i = m / 2
            · subst hhalfi
              have hat : oddCycleAt m (m / 2) = m / 2 := by
                have hn : ¬ m / 2 < m / 2 := by omega
                have hne0 : m / 2 ≠ 0 := by omega
                have hne1 : m / 2 ≠ 1 := by omega
                have hne2 : m / 2 ≠ 2 := by omega
                simp [oddCycleAt, hne0, hne1, hne2, hn]
              have hsucc : oddSucc m (m / 2) = m / 2 + 1 := by
                have hv0 : m / 2 ≠ 0 := by omega
                have hv1 : m / 2 ≠ 1 := by omega
                have hv2 : m / 2 ≠ 2 := by omega
                have hv3 : m / 2 ≠ 3 := by omega
                have hl : ¬ m / 2 + 1 = m := by omega
                unfold oddSucc
                rw [if_neg hv0, if_neg hv1, if_neg hv2, if_neg hv3, if_neg hl, if_pos rfl]
              have hmod : (m / 2 + 1) % m = m / 2 + 1 := Nat.mod_eq_of_lt (by omega)
              have hatn : oddCycleAt m (m / 2 + 1) = m / 2 + 1 := by
                have hn0 : m / 2 + 1 ≠ 0 := by omega
                have hn1 : m / 2 + 1 ≠ 1 := by omega
                have hn2 : m / 2 + 1 ≠ 2 := by omega
                have hnlt : ¬ m / 2 + 1 < m / 2 := by omega
                simp [oddCycleAt, hn0, hn1, hn2, hnlt]
              rw [hat, hsucc, hmod, hatn]
            · have hat : oddCycleAt m i = i := by
                have hn : ¬ i < m / 2 := hmid
                simp [oddCycleAt, h0, h1, h2, hn]
              have hmod : (i + 1) % m = i + 1 := Nat.mod_eq_of_lt (by omega)
              have hsucc : oddSucc m i = i + 1 := by
                have hv0 : i ≠ 0 := h0
                have hv1 : i ≠ 1 := h1
                have hv2 : i ≠ 2 := h2
                have hv3 : i ≠ 3 := by
                  intro h
                  subst h
                  omega
                have hl : ¬ i + 1 = m := hlasti
                have hh : i ≠ m / 2 := hhalfi
                have hnlt : ¬ i < m / 2 := hmid
                unfold oddSucc
                rw [if_neg hv0, if_neg hv1, if_neg hv2, if_neg hv3, if_neg hl, if_neg hh, if_neg hnlt]
              have hatn : oddCycleAt m (i + 1) = i + 1 := by
                have hn0 : i + 1 ≠ 0 := by omega
                have hn1 : i + 1 ≠ 1 := by omega
                have hn2 : i + 1 ≠ 2 := by omega
                have hnlt : ¬ i + 1 < m / 2 := by omega
                simp [oddCycleAt, hn0, hn1, hn2, hnlt]
              rw [hat, hsucc, hmod, hatn]

theorem y0_single_cycle_odd (m z : Nat) (hm11 : 11 ≤ m) (hodd : m % 2 = 1) (hz : z < m) :
    ∃ n, 1 ≤ n ∧ oddIter m n (0, z) = (0, oddSucc m z) :=
  y0_induced_odd m z hm11 hodd hz

theorem oddCycleAt_hits (m z : Nat) (hm11 : 11 ≤ m) (hz : z < m) :
    ∃ i, i < m ∧ oddCycleAt m i = z := by
  by_cases hz0 : z = 0
  · exact ⟨0, by omega, by simp [oddCycleAt, hz0]⟩
  · by_cases hz1 : z = 1
    · exact ⟨1, by omega, by simp [oddCycleAt, hz1]⟩
    · by_cases hz2 : z = 2
      · exact ⟨2, by omega, by simp [oddCycleAt, hz2]⟩
      · by_cases hzmid : z ≤ m / 2 - 1
        · refine ⟨m / 2 + 2 - z, by omega, ?_⟩
          have hi0 : m / 2 + 2 - z ≠ 0 := by omega
          have hi1 : m / 2 + 2 - z ≠ 1 := by omega
          have hi2 : m / 2 + 2 - z ≠ 2 := by omega
          have hilt : m / 2 + 2 - z < m / 2 := by omega
          have : m / 2 + 2 - (m / 2 + 2 - z) = z := by omega
          simp [oddCycleAt, hi0, hi1, hi2, hilt, this]
        · refine ⟨z, hz, ?_⟩
          have hz0' : z ≠ 0 := hz0
          have hz1' : z ≠ 1 := hz1
          have hz2' : z ≠ 2 := hz2
          have hn : ¬ z < m / 2 := by omega
          simp [oddCycleAt, hz0', hz1', hz2', hn]

end KnuthEx225
