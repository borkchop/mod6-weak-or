/-
  Every vertex of SB(m, 3) reaches the section x = 0.
-/
import KnuthEx225.Basic

namespace KnuthEx225

theorem k_ge_two (m : Nat) (hm : m > 1) : m / 2 + 1 ≥ 2 := by
  omega

theorem bump_of_y_one (m z : Nat) (hm : m > 1) : bump m 1 z = true := by
  have hk : m / 2 + 1 ≥ 2 := k_ge_two m hm
  unfold bump
  simp
  omega

theorem save_imp (m y z : Nat) (h : save m y z = true) :
    (y ≥ m / 2 + 1 ∧ z < m / 2 + 1) ∨ (y = 0 ∧ z ≠ 0) ∨ (z = 1 ∧ y ≥ 2) := by
  simp [save, bump] at h
  rcases h with ⟨_, hs⟩
  rcases hs with (h | h) | h
  · exact Or.inl ⟨h.1, h.2⟩
  · exact Or.inr (Or.inl ⟨h.1, h.2⟩)
  · exact Or.inr (Or.inr ⟨h.1, h.2⟩)

theorem no_three_saves (m : Nat) (hm : m > 1) (x y z : Nat)
    (hx : x < m) (hy : y < m) (hz : z < m)
    (h1 : save m y z = true) (h2 : save m z x = true) (h3 : save m x y = true) : False := by
  have hk : m / 2 + 1 ≥ 2 := k_ge_two m hm
  have s1 := save_imp m y z h1
  have s2 := save_imp m z x h2
  have s3 := save_imp m x y h3
  -- If any coordinate is zero, derive a contradiction.
  by_cases hy0 : y = 0
  · -- y = 0
    have hz0 : z ≠ 0 := by
      rcases s1 with h | h | h
      · omega
      · exact h.2
      · omega
    have hxk : x ≥ m / 2 + 1 := by
      rcases s3 with h | h | h
      · exact h.1
      · omega
      · -- y = 1, but y = 0
        omega
    rcases s2 with h | h | h
    · omega
    · -- z = 0 and x ≠ 0
      have : z = 0 := h.1
      -- then s1 required z ≠ 0
      exact hz0 this
    · -- x = 1 and z ≥ 2, but x ≥ k ≥ 2
      omega
  · by_cases hz0 : z = 0
    · have hyk : y ≥ m / 2 + 1 := by
        rcases s1 with h | h | h
        · exact h.1
        · omega
        · omega
      have hx0 : x ≠ 0 := by
        rcases s2 with h | h | h
        · omega
        · exact h.2
        · omega
      rcases s3 with h | h | h
      · omega
      · omega
      · omega
    · by_cases hx0 : x = 0
      · have hy0' : y ≠ 0 := by
          rcases s3 with h | h | h
          · omega
          · exact h.2
          · omega
        have hzk : z ≥ m / 2 + 1 := by
          rcases s2 with h | h | h
          · exact h.1
          · omega
          · omega
        rcases s1 with h | h | h
        · omega
        · omega
        · omega
      · -- all nonzero
        have hnot1 : ¬ (z = 1 ∧ y ≥ 2) := by
          intro hz1
          -- then suffix (z, x) = (1, x) cannot be saved
          have : bump m 1 x = true := bump_of_y_one m x hm
          have : save m z x = false := by
            simp [save, hz1.1, this]
          simp [this] at h2
        have hnot2 : ¬ (x = 1 ∧ z ≥ 2) := by
          intro hx1
          have : bump m 1 y = true := bump_of_y_one m y hm
          have : save m x y = false := by
            simp [save, hx1.1, this]
          simp [this] at h3
        have hnot3 : ¬ (y = 1 ∧ x ≥ 2) := by
          intro hy1
          have : bump m 1 z = true := bump_of_y_one m z hm
          have : save m y z = false := by
            simp [save, hy1.1, this]
          simp [this] at h1
        -- therefore each save uses the high-low clause
        have c1 : y ≥ m / 2 + 1 ∧ z < m / 2 + 1 := by
          rcases s1 with h | h | h
          · exact h
          · omega
          · exact False.elim (hnot1 h)
        have c2 : z ≥ m / 2 + 1 ∧ x < m / 2 + 1 := by
          rcases s2 with h | h | h
          · exact h
          · omega
          · exact False.elim (hnot2 h)
        have c3 : x ≥ m / 2 + 1 ∧ y < m / 2 + 1 := by
          rcases s3 with h | h | h
          · exact h
          · omega
          · exact False.elim (hnot3 h)
        omega

/-- From a vertex whose first coordinate is nonzero, either the section is reached
within three steps, or one of the first three steps is a bump and the walk stays
away from the section during those steps only if we record the bump. -/
theorem bump_within_three (m : Nat) (hm : m > 1) (v : Vertex m) (hx : v.x ≠ 0) :
    (next m hm v).x = 0 ∨
    (next m hm (next m hm v)).x = 0 ∨
    (next m hm (next m hm (next m hm v))).x = 0 ∨
    bump m v.y v.z = true ∨
    bump m (next m hm v).y (next m hm v).z = true ∨
    bump m (next m hm (next m hm v)).y (next m hm (next m hm v)).z = true := by
  by_cases h1 : bump m v.y v.z = true
  · exact Or.inr (Or.inr (Or.inr (Or.inl h1)))
  · -- first step saves
    have hs1 : save m v.y v.z = true := by
      simp [save, Bool.not_eq_true] at h1
      simp [save, h1]
    let v1 := next m hm v
    have hv1x : v1.x = v.y := next_x m hm v
    have hv1y : v1.y = v.z := next_y m hm v
    have h1f : bump m v.y v.z = false := by
      cases hb : bump m v.y v.z
      · rfl
      · simp [hb] at h1
    have hv1z : v1.z = v.x := next_z_save m hm v h1f
    by_cases hy0 : v.y = 0
    · -- after a save, first coordinate is y = 0
      exact Or.inl (by change v1.x = 0; simp [hv1x, hy0])
    · by_cases h2 : bump m v1.y v1.z = true
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h2))))
      · have hs2 : save m v1.y v1.z = true := by
          have h2f : bump m v1.y v1.z = false := by
            cases hb : bump m v1.y v1.z
            · rfl
            · simp [hb] at h2
          simp [save, h2f]
        let v2 := next m hm v1
        have hv2x : v2.x = v1.y := next_x m hm v1
        have hv2y : v2.y = v1.z := next_y m hm v1
        have h2f : bump m v1.y v1.z = false := by
          cases hb : bump m v1.y v1.z
          · rfl
          · simp [hb] at h2
        have hv2z : v2.z = v1.x := next_z_save m hm v1 h2f
        by_cases hz0 : v.z = 0
        · exact Or.inr (Or.inl (by change v2.x = 0; simp [hv2x, hv1y, hz0]))
        · by_cases h3 : bump m v2.y v2.z = true
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h3))))
          · have hs3 : save m v2.y v2.z = true := by
              have h3f : bump m v2.y v2.z = false := by
                cases hb : bump m v2.y v2.z
                · rfl
                · simp [hb] at h3
              simp [save, h3f]
            -- suffixes are (y,z), (z,x), (x,y)
            have hs2' : save m v.z v.x = true := by
              simpa [hv1y, hv1z] using hs2
            have hs3' : save m v.x v.y = true := by
              simpa [hv2y, hv2z, hv1x, hv1z] using hs3
            exact False.elim (no_three_saves m hm v.x v.y v.z v.hx v.hy v.hz hs1 hs2' hs3')

theorem reaches_of_zero (m : Nat) (hm : m > 1) (v : Vertex m)
    (hz : v.x = 0 ∨ v.y = 0 ∨ v.z = 0) :
    ∃ k, k ≤ 2 ∧ (iterate (next m hm) k v).x = 0 := by
  by_cases hx : v.x = 0
  · exact ⟨0, by omega, hx⟩
  · by_cases hy : v.y = 0
    · refine ⟨1, by omega, ?_⟩
      simp [iterate, next_x, hy]
    · have hz0 : v.z = 0 := by
        rcases hz with h | h | h
        · exact False.elim (hx h)
        · exact False.elim (hy h)
        · exact h
      refine ⟨2, by omega, ?_⟩
      -- first step: x becomes y ≠ 0, y becomes z = 0
      have h1 : (next m hm v).y = 0 := by simp [next_y, hz0]
      have h2 : (next m hm (next m hm v)).x = 0 := by
        simp [next_x, h1]
      simpa [iterate] using h2

theorem coordSum_le (m : Nat) (v : Vertex m) : coordSum v ≤ 3 * (m - 1) := by
  have hx : v.x ≤ m - 1 := Nat.le_pred_of_lt v.hx
  have hy : v.y ≤ m - 1 := Nat.le_pred_of_lt v.hy
  have hz : v.z ≤ m - 1 := Nat.le_pred_of_lt v.hz
  simp [coordSum]
  omega

theorem save_sum (m : Nat) (hm : m > 1) (v : Vertex m) (h : bump m v.y v.z = false) :
    coordSum (next m hm v) = coordSum v := by
  simp [coordSum, next_x, next_y, next_z_save m hm v h]
  omega

theorem bump_sum_nowrap (m : Nat) (hm : m > 1) (v : Vertex m)
    (hb : bump m v.y v.z = true) (hx : v.x + 1 < m) :
    coordSum (next m hm v) = coordSum v + 1 := by
  have hz : (next m hm v).z = v.x + 1 := by
    rw [next_z_bump m hm v hb, Nat.mod_eq_of_lt hx]
  simp [coordSum, next_x, next_y, hz]
  omega

theorem bump_wrap_zero (m : Nat) (hm : m > 1) (v : Vertex m)
    (hb : bump m v.y v.z = true) (hx : v.x + 1 = m) :
    (next m hm v).z = 0 := by
  rw [next_z_bump m hm v hb, hx, Nat.mod_self]

/-- A nonzero vertex produces a zero coordinate within a bounded walk. -/
theorem nonzero_hits_zero (m : Nat) (hm : m > 1) (v : Vertex m) (hn : nonzero v) :
    ∃ k, k ≤ 3 * (3 * (m - 1) + 1) ∧
      let w := iterate (next m hm) k v
      w.x = 0 ∨ w.y = 0 ∨ w.z = 0 := by
  -- Induction on the remaining room below the maximum nonzero sum.
  let rec go (v : Vertex m) (hn : nonzero v)
      (fuel : Nat) (hfuel : 3 * (m - 1) - coordSum v < fuel) :
      ∃ k, k ≤ 3 * fuel ∧
        let w := iterate (next m hm) k v
        w.x = 0 ∨ w.y = 0 ∨ w.z = 0 := by
    match fuel with
    | 0 =>
      have : coordSum v ≤ 3 * (m - 1) := coordSum_le m v
      omega
    | fuel + 1 =>
      -- Take up to three steps, using that some step bumps.
      have hx : v.x ≠ 0 := hn.1
      -- If any of the first three vertices is already in the section, a zero is present.
      by_cases h0 : v.x = 0
      · exact ⟨0, by omega, Or.inl h0⟩
      · -- Analyze the first bump among the next three steps.
        by_cases b1 : bump m v.y v.z = true
        · by_cases wrap : v.x + 1 = m
          · refine ⟨1, by omega, ?_⟩
            exact Or.inr (Or.inr (bump_wrap_zero m hm v b1 wrap))
          · have hlt : v.x + 1 < m := by
              have : v.x < m := v.hx
              omega
            let v1 := next m hm v
            have hsum : coordSum v1 = coordSum v + 1 := bump_sum_nowrap m hm v b1 hlt
            by_cases hz0 : v1.x = 0 ∨ v1.y = 0 ∨ v1.z = 0
            · exact ⟨1, by omega, hz0⟩
            · have hn1 : nonzero v1 := by
                simp [nonzero] at hz0
                exact ⟨hz0.1, hz0.2.1, hz0.2.2⟩
              have hdec : 3 * (m - 1) - coordSum v1 < fuel := by
                have hle : coordSum v1 ≤ 3 * (m - 1) := coordSum_le m v1
                omega
              rcases go v1 hn1 fuel hdec with ⟨k, hk, hw⟩
              refine ⟨k + 1, by omega, ?_⟩
              have heq : iterate (next m hm) (k + 1) v = iterate (next m hm) k v1 := by
                simpa [v1] using iterate_add_left (next m hm) k 1 v
              have hw' := hw
              simp at hw'
              rw [heq]
              exact hw'
        · -- first step saves; look at the second step
          let v1 := next m hm v
          have hs : coordSum v1 = coordSum v := by
            have hf : bump m v.y v.z = false := by
              cases hb : bump m v.y v.z
              · rfl
              · simp [hb] at b1
            exact save_sum m hm v hf
          by_cases hy0 : v.y = 0
          · exact ⟨1, by omega, Or.inl (by simp [v1, next_x, hy0])⟩
          · by_cases b2 : bump m v1.y v1.z = true
            · by_cases wrap : v1.x + 1 = m
              · refine ⟨2, by omega, ?_⟩
                exact Or.inr (Or.inr (bump_wrap_zero m hm v1 b2 wrap))
              · have hlt : v1.x + 1 < m := by
                  have : v1.x < m := v1.hx
                  omega
                let v2 := next m hm v1
                have hsum : coordSum v2 = coordSum v1 + 1 := bump_sum_nowrap m hm v1 b2 hlt
                by_cases hz0 : v2.x = 0 ∨ v2.y = 0 ∨ v2.z = 0
                · exact ⟨2, by omega, hz0⟩
                · have hn2 : nonzero v2 := by
                    simp [nonzero] at hz0
                    exact ⟨hz0.1, hz0.2.1, hz0.2.2⟩
                  have hdec : 3 * (m - 1) - coordSum v2 < fuel := by
                    have hle : coordSum v2 ≤ 3 * (m - 1) := coordSum_le m v2
                    omega
                  rcases go v2 hn2 fuel hdec with ⟨k, hk, hw⟩
                  refine ⟨k + 2, by omega, ?_⟩
                  -- iterate (k+2) v = iterate k v2
                  have heq : iterate (next m hm) (k + 2) v = iterate (next m hm) k v2 := by
                    simpa [v2, v1] using iterate_add_left (next m hm) k 2 v
                  have hw' := hw
                  simp at hw'
                  rw [heq]
                  exact hw'
            · -- second step saves; third step must bump or hit the section
              let v2 := next m hm v1
              have hs2 : coordSum v2 = coordSum v1 := by
                have hf : bump m v1.y v1.z = false := by
                  cases hb : bump m v1.y v1.z
                  · rfl
                  · simp [hb] at b2
                exact save_sum m hm v1 hf
              by_cases hz0 : v.z = 0
              · refine ⟨2, by omega, Or.inl ?_⟩
                change v2.x = 0
                have : v2.x = v.z := by simp [v2, v1, next_x, next_y]
                simp [this, hz0]
              · -- third suffix must bump, otherwise three saves
                have b3 : bump m v2.y v2.z = true := by
                  cases hb : bump m v2.y v2.z
                  · -- three saves contradict no_three_saves
                    have hsA : save m v.y v.z = true := by
                      have hf : bump m v.y v.z = false := by
                        cases hbb : bump m v.y v.z
                        · rfl
                        · simp [hbb] at b1
                      simp [save, hf]
                    have hsB : save m v1.y v1.z = true := by
                      have hf : bump m v1.y v1.z = false := by
                        cases hbb : bump m v1.y v1.z
                        · rfl
                        · simp [hbb] at b2
                      simp [save, hf]
                    have hsC : save m v2.y v2.z = true := by simp [save, hb]
                    have e1y : v1.y = v.z := next_y m hm v
                    have e1z : v1.z = v.x := by
                      have hf : bump m v.y v.z = false := by
                        cases hbb : bump m v.y v.z
                        · rfl
                        · simp [hbb] at b1
                      exact next_z_save m hm v hf
                    have e2y : v2.y = v1.z := next_y m hm v1
                    have e2z : v2.z = v1.x := by
                      have hf : bump m v1.y v1.z = false := by
                        cases hbb : bump m v1.y v1.z
                        · rfl
                        · simp [hbb] at b2
                      exact next_z_save m hm v1 hf
                    have e1x : v1.x = v.y := next_x m hm v
                    have hsB' : save m v.z v.x = true := by simpa [e1y, e1z] using hsB
                    have hsC' : save m v.x v.y = true := by simpa [e2y, e2z, e1x, e1z] using hsC
                    exact False.elim (no_three_saves m hm v.x v.y v.z v.hx v.hy v.hz hsA hsB' hsC')
                  · rfl
                by_cases wrap : v2.x + 1 = m
                · refine ⟨3, by omega, ?_⟩
                  exact Or.inr (Or.inr (bump_wrap_zero m hm v2 b3 wrap))
                · have hlt : v2.x + 1 < m := by
                    have : v2.x < m := v2.hx
                    omega
                  let v3 := next m hm v2
                  have hsum : coordSum v3 = coordSum v2 + 1 := bump_sum_nowrap m hm v2 b3 hlt
                  by_cases hz0 : v3.x = 0 ∨ v3.y = 0 ∨ v3.z = 0
                  · exact ⟨3, by omega, hz0⟩
                  · have hn3 : nonzero v3 := by
                      simp [nonzero] at hz0
                      exact ⟨hz0.1, hz0.2.1, hz0.2.2⟩
                    have hdec : 3 * (m - 1) - coordSum v3 < fuel := by
                      have hle : coordSum v3 ≤ 3 * (m - 1) := coordSum_le m v3
                      -- coordSum v3 = coordSum v + 1, and fuel+1 > remaining
                      omega
                    rcases go v3 hn3 fuel hdec with ⟨k, hk, hw⟩
                    refine ⟨k + 3, by omega, ?_⟩
                    have heq : iterate (next m hm) (k + 3) v = iterate (next m hm) k v3 := by
                      simpa [v3, v2, v1] using iterate_add_left (next m hm) k 3 v
                    have hw' := hw
                    simp at hw'
                    rw [heq]
                    exact hw'
  have hsum : coordSum v ≤ 3 * (m - 1) := coordSum_le m v
  have hfuel : 3 * (m - 1) - coordSum v < 3 * (m - 1) + 1 := by omega
  rcases go v hn (3 * (m - 1) + 1) hfuel with ⟨k, hk, hw⟩
  exact ⟨k, by omega, hw⟩

theorem reaches_section (m : Nat) (hm : m > 1) (v : Vertex m) :
    ∃ k, k ≤ 3 * (3 * (m - 1) + 1) + 2 ∧ (iterate (next m hm) k v).x = 0 := by
  by_cases hz : v.x = 0 ∨ v.y = 0 ∨ v.z = 0
  · rcases reaches_of_zero m hm v hz with ⟨k, hk, hx⟩
    exact ⟨k, by omega, hx⟩
  · have hn : nonzero v := by
      simp [nonzero]
      exact ⟨fun h => hz (Or.inl h), fun h => hz (Or.inr (Or.inl h)), fun h => hz (Or.inr (Or.inr h))⟩
    rcases nonzero_hits_zero m hm v hn with ⟨k, hk, hw⟩
    let w := iterate (next m hm) k v
    rcases reaches_of_zero m hm w hw with ⟨k2, hk2, hx⟩
    refine ⟨k + k2, by omega, ?_⟩
    simpa [iterate_add, w] using hx

end KnuthEx225


