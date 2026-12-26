/-
  Kernel checks of the section return orbit for `2 ≤ m ≤ 10`.
-/
import KnuthEx225.Induced

namespace KnuthEx225

def seenSection (m : Nat) (hm : m > 1) : Nat → Vertex m → List (Nat × Nat) → List (Nat × Nat)
  | 0, _, seen => seen
  | fuel + 1, v, seen =>
    let seen := if (v.y, v.z) ∈ seen then seen else (v.y, v.z) :: seen
    seenSection m hm fuel (secStep m hm v) seen

def sectionCoverCheck (m : Nat) (hm : m > 1) : Bool :=
  let seen := seenSection m hm (m * m) (origin m hm) []
  (List.range m).all fun y => (List.range m).all fun z => decide ((y, z) ∈ seen)

theorem mem_seenSection_start (m : Nat) (hm : m > 1) (fuel : Nat) (v : Vertex m)
    (seen : List (Nat × Nat)) (h : (v.y, v.z) ∈ seenSection m hm (fuel + 1) v seen) :
    True := trivial

theorem seenSection_mono (m : Nat) (hm : m > 1) (fuel : Nat) (v : Vertex m)
    (seen : List (Nat × Nat)) (p : Nat × Nat) (hp : p ∈ seen) :
    p ∈ seenSection m hm fuel v seen := by
  induction fuel generalizing v seen with
  | zero => exact hp
  | succ fuel ih =>
    unfold seenSection
    by_cases hmem : (v.y, v.z) ∈ seen
    · simp [hmem]
      exact ih _ _ hp
    · simp [hmem]
      exact ih _ _ (List.mem_cons.mpr (Or.inr hp))

theorem seenSection_hit (m : Nat) (hm : m > 1) (fuel n : Nat) (v : Vertex m)
    (seen : List (Nat × Nat)) (hn : n < fuel) :
    ((iterate (secStep m hm) n v).y, (iterate (secStep m hm) n v).z) ∈
      seenSection m hm fuel v seen := by
  induction n generalizing fuel v seen with
  | zero =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      unfold seenSection
      by_cases hmem : (v.y, v.z) ∈ seen
      · simp [hmem]
        exact seenSection_mono m hm fuel _ _ _ hmem
      · simp [hmem]
        exact seenSection_mono m hm fuel _ _ _ (by simp)
  | succ n ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      unfold seenSection
      have hn' : n < fuel := by omega
      by_cases hmem : (v.y, v.z) ∈ seen
      · simp [hmem]
        have := ih fuel (secStep m hm v) seen hn'
        -- iterate (n+1) v = iterate n (secStep v)
        have hcomm : secStep m hm (iterate (secStep m hm) n v) =
            iterate (secStep m hm) n (secStep m hm v) :=
          (iterate_succ (secStep m hm) n v).symm.trans (iterate_succ' (secStep m hm) n v)
        rw [hcomm]
        exact this
      · simp [hmem]
        have := ih fuel (secStep m hm v) ((v.y, v.z) :: seen) hn'
        have hcomm : secStep m hm (iterate (secStep m hm) n v) =
            iterate (secStep m hm) n (secStep m hm v) :=
          (iterate_succ (secStep m hm) n v).symm.trans (iterate_succ' (secStep m hm) n v)
        rw [hcomm]
        exact this

theorem sectionCoverCheck_sound (m : Nat) (hm : m > 1)
    (h : sectionCoverCheck m hm = true) :
    ∀ y z, (hy : y < m) → (hz : z < m) →
      ∃ n, secOrbit m hm n = sectionPoint m y z hy hz hm := by
  intro y z hy hz
  have hseen : (y, z) ∈ seenSection m hm (m * m) (origin m hm) [] := by
    unfold sectionCoverCheck at h
    have hy' : y ∈ List.range m := mem_range_of_lt hy
    have hz' : z ∈ List.range m := mem_range_of_lt hz
    have h1 := List.all_eq_true.mp h y hy'
    have h2 := List.all_eq_true.mp h1 z hz'
    exact of_decide_eq_true h2
  -- the seen list is built from the first `m*m` section-orbit points, starting from empty
  -- so membership means some orbit point has those coordinates
  have hextract : ∀ fuel v seen p,
      p ∈ seenSection m hm fuel v seen →
        p ∈ seen ∨ ∃ n, n < fuel ∧
          p = ((iterate (secStep m hm) n v).y, (iterate (secStep m hm) n v).z) := by
    intro fuel
    induction fuel with
    | zero =>
      intro v seen p hp
      exact Or.inl hp
    | succ fuel ih =>
      intro v seen p hp
      unfold seenSection at hp
      by_cases hmem : (v.y, v.z) ∈ seen
      · simp [hmem] at hp
        rcases ih (secStep m hm v) seen p hp with hseen | ⟨n, hn, heq⟩
        · exact Or.inl hseen
        · refine Or.inr ⟨n + 1, by omega, ?_⟩
          have hiter : iterate (secStep m hm) (n + 1) v =
              iterate (secStep m hm) n (secStep m hm v) :=
            iterate_succ' (secStep m hm) n v
          rw [hiter]
          exact heq
      · simp [hmem] at hp
        rcases ih (secStep m hm v) ((v.y, v.z) :: seen) p hp with hseen | ⟨n, hn, heq⟩
        · rcases List.mem_cons.mp hseen with hhead | htail
          · refine Or.inr ⟨0, by omega, ?_⟩
            exact hhead
          · exact Or.inl htail
        · refine Or.inr ⟨n + 1, by omega, ?_⟩
          have hiter : iterate (secStep m hm) (n + 1) v =
              iterate (secStep m hm) n (secStep m hm v) :=
            iterate_succ' (secStep m hm) n v
          rw [hiter]
          exact heq
  have hpoint : ∃ n, n < m * m ∧
      (secOrbit m hm n).y = y ∧ (secOrbit m hm n).z = z := by
    rcases hextract (m * m) (origin m hm) [] (y, z) hseen with hnil | ⟨n, hn, heq⟩
    · cases hnil
    · refine ⟨n, hn, ?_, ?_⟩
      · exact (Prod.mk.inj heq).1.symm
      · exact (Prod.mk.inj heq).2.symm
  rcases hpoint with ⟨n, _, hy', hz'⟩
  refine ⟨n, ?_⟩
  apply Vertex.ext
  · exact secOrbit_section m hm n
  · exact hy'
  · exact hz'

set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

theorem sectionCover_m2 : sectionCoverCheck 2 (by decide) = true := by decide
theorem sectionCover_m3 : sectionCoverCheck 3 (by decide) = true := by decide
theorem sectionCover_m4 : sectionCoverCheck 4 (by decide) = true := by decide
theorem sectionCover_m5 : sectionCoverCheck 5 (by decide) = true := by decide
theorem sectionCover_m6 : sectionCoverCheck 6 (by decide) = true := by decide
theorem sectionCover_m7 : sectionCoverCheck 7 (by decide) = true := by decide
theorem sectionCover_m8 : sectionCoverCheck 8 (by decide) = true := by decide
theorem sectionCover_m9 : sectionCoverCheck 9 (by decide) = true := by decide
theorem sectionCover_m10 : sectionCoverCheck 10 (by decide) = true := by decide

theorem small_hits (m : Nat) (hm : m > 1) (hm10 : m ≤ 10)
    (hcheck : sectionCoverCheck m hm = true) : ∀ v, OnOrbit m hm v :=
  hits_of_section_cover m hm (sectionCoverCheck_sound m hm hcheck)

end KnuthEx225

