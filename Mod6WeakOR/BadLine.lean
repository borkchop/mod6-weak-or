import Mod6WeakOR.CubicGate

open Finset

namespace Mod6Statements.Design.BadLine

/-! Explicit counterexample. Coordinates start at zero and the low bit
is coordinate zero. The three certificates are ordinary ternary ANFs. -/

abbrev X := Point 8

def pair (i j : Fin 8) (x : X) : ZMod 2 := x i * x j

def triple (i j k : Fin 8) (x : X) : ZMod 2 := x i * (x j * x k)

lemma pair_deg (i j : Fin 8) (h : i ≠ j) : DegLE 3 (pair i j) := by
  have he : pair i j = mono {i,j} := by funext x; simp [pair,mono,h]
  rw [he]
  exact degLE_mono 3 _ (by simp [h])

lemma triple_deg (i j k : Fin 8) (h : i ≠ j ∧ i ≠ k ∧ j ≠ k) :
    DegLE 3 (triple i j k) := by
  have he : triple i j k = mono {i,j,k} := by
    funext x
    simp [triple,mono,h.1,h.2.1,h.2.2]
  rw [he]
  exact degLE_mono 3 _ (by simp [h.1,h.2.1,h.2.2])

def g (x : X) : ZMod 2 :=
  pair 0 2 x +
  pair 1 2 x +
  pair 2 3 x +
  pair 2 4 x +
  triple 2 3 5 x +
  triple 2 4 5 x +
  pair 0 6 x +
  triple 0 1 6 x +
  pair 2 6 x +
  triple 0 2 6 x +
  pair 3 6 x +
  triple 0 3 6 x +
  triple 1 3 6 x +
  triple 2 3 6 x +
  pair 4 6 x +
  triple 0 4 6 x +
  triple 1 4 6 x +
  triple 2 4 6 x +
  pair 5 6 x +
  triple 0 5 6 x +
  triple 0 2 7 x +
  triple 2 3 7 x +
  triple 2 4 7 x +
  pair 6 7 x

theorem cubic : DegLE 3 g := by
  have h0 := pair_deg 0 2 (by decide)
  have h1 := degLE_add 3 _ _ h0 (pair_deg 1 2 (by decide))
  have h2 := degLE_add 3 _ _ h1 (pair_deg 2 3 (by decide))
  have h3 := degLE_add 3 _ _ h2 (pair_deg 2 4 (by decide))
  have h4 := degLE_add 3 _ _ h3 (triple_deg 2 3 5 (by decide))
  have h5 := degLE_add 3 _ _ h4 (triple_deg 2 4 5 (by decide))
  have h6 := degLE_add 3 _ _ h5 (pair_deg 0 6 (by decide))
  have h7 := degLE_add 3 _ _ h6 (triple_deg 0 1 6 (by decide))
  have h8 := degLE_add 3 _ _ h7 (pair_deg 2 6 (by decide))
  have h9 := degLE_add 3 _ _ h8 (triple_deg 0 2 6 (by decide))
  have h10 := degLE_add 3 _ _ h9 (pair_deg 3 6 (by decide))
  have h11 := degLE_add 3 _ _ h10 (triple_deg 0 3 6 (by decide))
  have h12 := degLE_add 3 _ _ h11 (triple_deg 1 3 6 (by decide))
  have h13 := degLE_add 3 _ _ h12 (triple_deg 2 3 6 (by decide))
  have h14 := degLE_add 3 _ _ h13 (pair_deg 4 6 (by decide))
  have h15 := degLE_add 3 _ _ h14 (triple_deg 0 4 6 (by decide))
  have h16 := degLE_add 3 _ _ h15 (triple_deg 1 4 6 (by decide))
  have h17 := degLE_add 3 _ _ h16 (triple_deg 2 4 6 (by decide))
  have h18 := degLE_add 3 _ _ h17 (pair_deg 5 6 (by decide))
  have h19 := degLE_add 3 _ _ h18 (triple_deg 0 5 6 (by decide))
  have h20 := degLE_add 3 _ _ h19 (triple_deg 0 2 7 (by decide))
  have h21 := degLE_add 3 _ _ h20 (triple_deg 2 3 7 (by decide))
  have h22 := degLE_add 3 _ _ h21 (triple_deg 2 4 7 (by decide))
  have h23 := degLE_add 3 _ _ h22 (pair_deg 6 7 (by decide))
  exact h23


lemma g_zero : g 0 = 0 := by decide

def atom (i j k : Fin 8) (x : X) : ZMod 3 :=
  if x i = 0 ∨ x j = 0 ∨ x k = 0 then 0 else 1

lemma atom_low (i j k : Fin 8) : atom i j k ∈ low 8 3 := by
  refine Submodule.subset_span ⟨{i,j,k},?_,?_⟩
  · have h := card_insert_le i {j,k}
    have h' := card_insert_le j {k}
    rw [card_singleton] at h'
    omega
  intro x y h
  simp [atom,h i (by simp),h j (by simp),h k (by simp)]

lemma one_low : (1 : X → ZMod 3) ∈ low 8 3 :=
  Submodule.subset_span ⟨∅,by simp,fun _ _ _ => rfl⟩

set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

lemma all_points {p : X → Prop}
    (h : ∀ a b c d e f g h : ZMod 2, p ![a,b,c,d,e,f,g,h]) (x : X) : p x := by
  have he : ![x 0,x 1,x 2,x 3,x 4,x 5,x 6,x 7] = x := by
    funext i; fin_cases i <;> rfl
  exact he ▸ h (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7)

def v12 : X := ![0,0,1,1,0,0,0,0]

def sep12 : X → ZMod 3 :=
  1
    - atom 0 0 0 - atom 1 1 1 - atom 2 2 2 - atom 3 3 3 - atom 4 4 4
    + atom 0 1 1 + atom 0 2 2 + atom 0 3 3 + atom 0 4 4 - atom 0 7 7
    + atom 1 2 2 + atom 1 3 3 + atom 1 4 4 - atom 1 6 6 + atom 2 3 3
    + atom 2 4 4 + atom 3 4 4 - atom 5 6 6 - atom 5 7 7 - atom 6 7 7
    + atom 0 1 5 + atom 0 1 6 + atom 0 1 7 - atom 0 2 7 - atom 0 3 7
    - atom 0 4 7 + atom 0 5 6 - atom 0 5 7 - atom 0 6 7 - atom 1 2 6
    - atom 1 3 6 - atom 1 4 6 - atom 1 5 6 + atom 1 5 7 - atom 1 6 7
    - atom 2 3 5 - atom 2 3 6 - atom 2 3 7 - atom 2 4 5 - atom 2 4 6
    - atom 2 4 7 - atom 3 4 5 - atom 3 4 6 - atom 3 4 7

lemma low12 : sep12 ∈ low 8 3 := by
  have h0 := one_low
  have h1 := (low 8 3).sub_mem h0 (atom_low 0 0 0)
  have h2 := (low 8 3).sub_mem h1 (atom_low 1 1 1)
  have h3 := (low 8 3).sub_mem h2 (atom_low 2 2 2)
  have h4 := (low 8 3).sub_mem h3 (atom_low 3 3 3)
  have h5 := (low 8 3).sub_mem h4 (atom_low 4 4 4)
  have h6 := (low 8 3).add_mem h5 (atom_low 0 1 1)
  have h7 := (low 8 3).add_mem h6 (atom_low 0 2 2)
  have h8 := (low 8 3).add_mem h7 (atom_low 0 3 3)
  have h9 := (low 8 3).add_mem h8 (atom_low 0 4 4)
  have h10 := (low 8 3).sub_mem h9 (atom_low 0 7 7)
  have h11 := (low 8 3).add_mem h10 (atom_low 1 2 2)
  have h12 := (low 8 3).add_mem h11 (atom_low 1 3 3)
  have h13 := (low 8 3).add_mem h12 (atom_low 1 4 4)
  have h14 := (low 8 3).sub_mem h13 (atom_low 1 6 6)
  have h15 := (low 8 3).add_mem h14 (atom_low 2 3 3)
  have h16 := (low 8 3).add_mem h15 (atom_low 2 4 4)
  have h17 := (low 8 3).add_mem h16 (atom_low 3 4 4)
  have h18 := (low 8 3).sub_mem h17 (atom_low 5 6 6)
  have h19 := (low 8 3).sub_mem h18 (atom_low 5 7 7)
  have h20 := (low 8 3).sub_mem h19 (atom_low 6 7 7)
  have h21 := (low 8 3).add_mem h20 (atom_low 0 1 5)
  have h22 := (low 8 3).add_mem h21 (atom_low 0 1 6)
  have h23 := (low 8 3).add_mem h22 (atom_low 0 1 7)
  have h24 := (low 8 3).sub_mem h23 (atom_low 0 2 7)
  have h25 := (low 8 3).sub_mem h24 (atom_low 0 3 7)
  have h26 := (low 8 3).sub_mem h25 (atom_low 0 4 7)
  have h27 := (low 8 3).add_mem h26 (atom_low 0 5 6)
  have h28 := (low 8 3).sub_mem h27 (atom_low 0 5 7)
  have h29 := (low 8 3).sub_mem h28 (atom_low 0 6 7)
  have h30 := (low 8 3).sub_mem h29 (atom_low 1 2 6)
  have h31 := (low 8 3).sub_mem h30 (atom_low 1 3 6)
  have h32 := (low 8 3).sub_mem h31 (atom_low 1 4 6)
  have h33 := (low 8 3).sub_mem h32 (atom_low 1 5 6)
  have h34 := (low 8 3).add_mem h33 (atom_low 1 5 7)
  have h35 := (low 8 3).sub_mem h34 (atom_low 1 6 7)
  have h36 := (low 8 3).sub_mem h35 (atom_low 2 3 5)
  have h37 := (low 8 3).sub_mem h36 (atom_low 2 3 6)
  have h38 := (low 8 3).sub_mem h37 (atom_low 2 3 7)
  have h39 := (low 8 3).sub_mem h38 (atom_low 2 4 5)
  have h40 := (low 8 3).sub_mem h39 (atom_low 2 4 6)
  have h41 := (low 8 3).sub_mem h40 (atom_low 2 4 7)
  have h42 := (low 8 3).sub_mem h41 (atom_low 3 4 5)
  have h43 := (low 8 3).sub_mem h42 (atom_low 3 4 6)
  have h44 := (low 8 3).sub_mem h43 (atom_low 3 4 7)
  exact h44

lemma vanish12 (x : X) : x ≠ 0 → polarD g v12 x = 0 → sep12 x = 0 := by
  apply all_points (p := fun x => x ≠ 0 → polarD g v12 x = 0 → sep12 x = 0) _ x
  decide +kernel

theorem expensive12 : Costly g v12 := by
  refine ⟨fun he => ?_,?_⟩
  · exact (by decide : v12 2 ≠ 0) (congrFun he _)
  apply (gate_duality (polarD_origin g_zero _) (k := gateBudget 8) (r := 3) (by decide)).mpr
  exact ⟨sep12,low12,polarD_origin g_zero _,by decide,fun x _ => vanish12 x⟩

def v68 : X := ![0,0,1,0,0,0,1,0]

def sep68 : X → ZMod 3 :=
  1
    - atom 1 2 2 - atom 1 5 5 - atom 1 6 6 - atom 1 7 7 - atom 2 5 5
    - atom 2 6 6 - atom 2 7 7 - atom 3 4 4 - atom 5 6 6 - atom 5 7 7
    - atom 6 7 7 - atom 0 1 3 - atom 0 1 4 - atom 0 1 7 - atom 0 2 3
    - atom 0 2 4 - atom 0 2 7 - atom 0 3 5 - atom 0 3 6 - atom 0 3 7
    - atom 0 4 5 - atom 0 4 6 - atom 0 4 7 - atom 0 5 7 - atom 0 6 7
    + atom 1 2 3 + atom 1 2 4 - atom 1 2 5 - atom 1 2 6 + atom 1 2 7
    + atom 1 3 4 + atom 1 3 5 + atom 1 3 6 + atom 1 3 7 + atom 1 4 5
    + atom 1 4 6 + atom 1 4 7 - atom 1 5 6 + atom 1 5 7 + atom 1 6 7
    + atom 2 3 4 + atom 2 3 5 + atom 2 3 6 + atom 2 3 7 + atom 2 4 5
    + atom 2 4 6 + atom 2 4 7 - atom 2 5 6 + atom 2 5 7 + atom 2 6 7
    + atom 3 4 5 + atom 3 4 6 + atom 3 4 7 + atom 3 5 6 + atom 3 5 7
    + atom 3 6 7 + atom 4 5 6 + atom 4 5 7 + atom 4 6 7 + atom 5 6 7

lemma low68 : sep68 ∈ low 8 3 := by
  have h0 := one_low
  have h1 := (low 8 3).sub_mem h0 (atom_low 1 2 2)
  have h2 := (low 8 3).sub_mem h1 (atom_low 1 5 5)
  have h3 := (low 8 3).sub_mem h2 (atom_low 1 6 6)
  have h4 := (low 8 3).sub_mem h3 (atom_low 1 7 7)
  have h5 := (low 8 3).sub_mem h4 (atom_low 2 5 5)
  have h6 := (low 8 3).sub_mem h5 (atom_low 2 6 6)
  have h7 := (low 8 3).sub_mem h6 (atom_low 2 7 7)
  have h8 := (low 8 3).sub_mem h7 (atom_low 3 4 4)
  have h9 := (low 8 3).sub_mem h8 (atom_low 5 6 6)
  have h10 := (low 8 3).sub_mem h9 (atom_low 5 7 7)
  have h11 := (low 8 3).sub_mem h10 (atom_low 6 7 7)
  have h12 := (low 8 3).sub_mem h11 (atom_low 0 1 3)
  have h13 := (low 8 3).sub_mem h12 (atom_low 0 1 4)
  have h14 := (low 8 3).sub_mem h13 (atom_low 0 1 7)
  have h15 := (low 8 3).sub_mem h14 (atom_low 0 2 3)
  have h16 := (low 8 3).sub_mem h15 (atom_low 0 2 4)
  have h17 := (low 8 3).sub_mem h16 (atom_low 0 2 7)
  have h18 := (low 8 3).sub_mem h17 (atom_low 0 3 5)
  have h19 := (low 8 3).sub_mem h18 (atom_low 0 3 6)
  have h20 := (low 8 3).sub_mem h19 (atom_low 0 3 7)
  have h21 := (low 8 3).sub_mem h20 (atom_low 0 4 5)
  have h22 := (low 8 3).sub_mem h21 (atom_low 0 4 6)
  have h23 := (low 8 3).sub_mem h22 (atom_low 0 4 7)
  have h24 := (low 8 3).sub_mem h23 (atom_low 0 5 7)
  have h25 := (low 8 3).sub_mem h24 (atom_low 0 6 7)
  have h26 := (low 8 3).add_mem h25 (atom_low 1 2 3)
  have h27 := (low 8 3).add_mem h26 (atom_low 1 2 4)
  have h28 := (low 8 3).sub_mem h27 (atom_low 1 2 5)
  have h29 := (low 8 3).sub_mem h28 (atom_low 1 2 6)
  have h30 := (low 8 3).add_mem h29 (atom_low 1 2 7)
  have h31 := (low 8 3).add_mem h30 (atom_low 1 3 4)
  have h32 := (low 8 3).add_mem h31 (atom_low 1 3 5)
  have h33 := (low 8 3).add_mem h32 (atom_low 1 3 6)
  have h34 := (low 8 3).add_mem h33 (atom_low 1 3 7)
  have h35 := (low 8 3).add_mem h34 (atom_low 1 4 5)
  have h36 := (low 8 3).add_mem h35 (atom_low 1 4 6)
  have h37 := (low 8 3).add_mem h36 (atom_low 1 4 7)
  have h38 := (low 8 3).sub_mem h37 (atom_low 1 5 6)
  have h39 := (low 8 3).add_mem h38 (atom_low 1 5 7)
  have h40 := (low 8 3).add_mem h39 (atom_low 1 6 7)
  have h41 := (low 8 3).add_mem h40 (atom_low 2 3 4)
  have h42 := (low 8 3).add_mem h41 (atom_low 2 3 5)
  have h43 := (low 8 3).add_mem h42 (atom_low 2 3 6)
  have h44 := (low 8 3).add_mem h43 (atom_low 2 3 7)
  have h45 := (low 8 3).add_mem h44 (atom_low 2 4 5)
  have h46 := (low 8 3).add_mem h45 (atom_low 2 4 6)
  have h47 := (low 8 3).add_mem h46 (atom_low 2 4 7)
  have h48 := (low 8 3).sub_mem h47 (atom_low 2 5 6)
  have h49 := (low 8 3).add_mem h48 (atom_low 2 5 7)
  have h50 := (low 8 3).add_mem h49 (atom_low 2 6 7)
  have h51 := (low 8 3).add_mem h50 (atom_low 3 4 5)
  have h52 := (low 8 3).add_mem h51 (atom_low 3 4 6)
  have h53 := (low 8 3).add_mem h52 (atom_low 3 4 7)
  have h54 := (low 8 3).add_mem h53 (atom_low 3 5 6)
  have h55 := (low 8 3).add_mem h54 (atom_low 3 5 7)
  have h56 := (low 8 3).add_mem h55 (atom_low 3 6 7)
  have h57 := (low 8 3).add_mem h56 (atom_low 4 5 6)
  have h58 := (low 8 3).add_mem h57 (atom_low 4 5 7)
  have h59 := (low 8 3).add_mem h58 (atom_low 4 6 7)
  have h60 := (low 8 3).add_mem h59 (atom_low 5 6 7)
  exact h60

lemma vanish68 (x : X) : x ≠ 0 → polarD g v68 x = 0 → sep68 x = 0 := by
  apply all_points (p := fun x => x ≠ 0 → polarD g v68 x = 0 → sep68 x = 0) _ x
  decide +kernel

theorem expensive68 : Costly g v68 := by
  refine ⟨fun he => ?_,?_⟩
  · exact (by decide : v68 2 ≠ 0) (congrFun he _)
  apply (gate_duality (polarD_origin g_zero _) (k := gateBudget 8) (r := 3) (by decide)).mpr
  exact ⟨sep68,low68,polarD_origin g_zero _,by decide,fun x _ => vanish68 x⟩

def v72 : X := ![0,0,0,1,0,0,1,0]

def sep72 : X → ZMod 3 :=
  1
    - atom 0 0 0 - atom 3 3 3 - atom 4 4 4 - atom 5 5 5 - atom 6 6 6
    - atom 7 7 7 + atom 0 3 3 + atom 0 4 4 + atom 0 5 5 + atom 0 6 6
    - atom 1 2 2 - atom 2 3 3 - atom 2 4 4 - atom 2 6 6 - atom 2 7 7
    + atom 3 4 4 + atom 3 5 5 + atom 3 6 6 + atom 3 7 7 + atom 4 5 5
    + atom 4 6 6 + atom 4 7 7 + atom 5 6 6 + atom 5 7 7 + atom 6 7 7
    + atom 0 1 2 - atom 0 1 3 - atom 0 1 4 - atom 0 1 6 + atom 0 1 7
    - atom 0 2 3 - atom 0 2 4 - atom 0 2 6 - atom 0 2 7 - atom 0 3 4
    - atom 0 3 5 - atom 0 3 6 - atom 0 4 5 - atom 0 4 6 - atom 0 5 6
    + atom 0 5 7 + atom 1 2 5 - atom 1 2 7 - atom 1 3 4 - atom 1 3 6
    - atom 1 4 6 + atom 1 5 7 + atom 2 3 4 - atom 2 3 5 + atom 2 3 6
    - atom 2 3 7 - atom 2 4 5 + atom 2 4 6 - atom 2 4 7 - atom 2 5 6
    + atom 2 5 7 - atom 2 6 7

lemma low72 : sep72 ∈ low 8 3 := by
  have h0 := one_low
  have h1 := (low 8 3).sub_mem h0 (atom_low 0 0 0)
  have h2 := (low 8 3).sub_mem h1 (atom_low 3 3 3)
  have h3 := (low 8 3).sub_mem h2 (atom_low 4 4 4)
  have h4 := (low 8 3).sub_mem h3 (atom_low 5 5 5)
  have h5 := (low 8 3).sub_mem h4 (atom_low 6 6 6)
  have h6 := (low 8 3).sub_mem h5 (atom_low 7 7 7)
  have h7 := (low 8 3).add_mem h6 (atom_low 0 3 3)
  have h8 := (low 8 3).add_mem h7 (atom_low 0 4 4)
  have h9 := (low 8 3).add_mem h8 (atom_low 0 5 5)
  have h10 := (low 8 3).add_mem h9 (atom_low 0 6 6)
  have h11 := (low 8 3).sub_mem h10 (atom_low 1 2 2)
  have h12 := (low 8 3).sub_mem h11 (atom_low 2 3 3)
  have h13 := (low 8 3).sub_mem h12 (atom_low 2 4 4)
  have h14 := (low 8 3).sub_mem h13 (atom_low 2 6 6)
  have h15 := (low 8 3).sub_mem h14 (atom_low 2 7 7)
  have h16 := (low 8 3).add_mem h15 (atom_low 3 4 4)
  have h17 := (low 8 3).add_mem h16 (atom_low 3 5 5)
  have h18 := (low 8 3).add_mem h17 (atom_low 3 6 6)
  have h19 := (low 8 3).add_mem h18 (atom_low 3 7 7)
  have h20 := (low 8 3).add_mem h19 (atom_low 4 5 5)
  have h21 := (low 8 3).add_mem h20 (atom_low 4 6 6)
  have h22 := (low 8 3).add_mem h21 (atom_low 4 7 7)
  have h23 := (low 8 3).add_mem h22 (atom_low 5 6 6)
  have h24 := (low 8 3).add_mem h23 (atom_low 5 7 7)
  have h25 := (low 8 3).add_mem h24 (atom_low 6 7 7)
  have h26 := (low 8 3).add_mem h25 (atom_low 0 1 2)
  have h27 := (low 8 3).sub_mem h26 (atom_low 0 1 3)
  have h28 := (low 8 3).sub_mem h27 (atom_low 0 1 4)
  have h29 := (low 8 3).sub_mem h28 (atom_low 0 1 6)
  have h30 := (low 8 3).add_mem h29 (atom_low 0 1 7)
  have h31 := (low 8 3).sub_mem h30 (atom_low 0 2 3)
  have h32 := (low 8 3).sub_mem h31 (atom_low 0 2 4)
  have h33 := (low 8 3).sub_mem h32 (atom_low 0 2 6)
  have h34 := (low 8 3).sub_mem h33 (atom_low 0 2 7)
  have h35 := (low 8 3).sub_mem h34 (atom_low 0 3 4)
  have h36 := (low 8 3).sub_mem h35 (atom_low 0 3 5)
  have h37 := (low 8 3).sub_mem h36 (atom_low 0 3 6)
  have h38 := (low 8 3).sub_mem h37 (atom_low 0 4 5)
  have h39 := (low 8 3).sub_mem h38 (atom_low 0 4 6)
  have h40 := (low 8 3).sub_mem h39 (atom_low 0 5 6)
  have h41 := (low 8 3).add_mem h40 (atom_low 0 5 7)
  have h42 := (low 8 3).add_mem h41 (atom_low 1 2 5)
  have h43 := (low 8 3).sub_mem h42 (atom_low 1 2 7)
  have h44 := (low 8 3).sub_mem h43 (atom_low 1 3 4)
  have h45 := (low 8 3).sub_mem h44 (atom_low 1 3 6)
  have h46 := (low 8 3).sub_mem h45 (atom_low 1 4 6)
  have h47 := (low 8 3).add_mem h46 (atom_low 1 5 7)
  have h48 := (low 8 3).add_mem h47 (atom_low 2 3 4)
  have h49 := (low 8 3).sub_mem h48 (atom_low 2 3 5)
  have h50 := (low 8 3).add_mem h49 (atom_low 2 3 6)
  have h51 := (low 8 3).sub_mem h50 (atom_low 2 3 7)
  have h52 := (low 8 3).sub_mem h51 (atom_low 2 4 5)
  have h53 := (low 8 3).add_mem h52 (atom_low 2 4 6)
  have h54 := (low 8 3).sub_mem h53 (atom_low 2 4 7)
  have h55 := (low 8 3).sub_mem h54 (atom_low 2 5 6)
  have h56 := (low 8 3).add_mem h55 (atom_low 2 5 7)
  have h57 := (low 8 3).sub_mem h56 (atom_low 2 6 7)
  exact h57

lemma vanish72 (x : X) : x ≠ 0 → polarD g v72 x = 0 → sep72 x = 0 := by
  apply all_points (p := fun x => x ≠ 0 → polarD g v72 x = 0 → sep72 x = 0) _ x
  decide +kernel

theorem expensive72 : Costly g v72 := by
  refine ⟨fun he => ?_,?_⟩
  · exact (by decide : v72 3 ≠ 0) (congrFun he _)
  apply (gate_duality (polarD_origin g_zero _) (k := gateBudget 8) (r := 3) (by decide)).mpr
  exact ⟨sep72,low72,polarD_origin g_zero _,by decide,fun x _ => vanish72 x⟩

lemma shift_sum : v12 + v72 = v68 := by funext i; fin_cases i <;> decide

theorem counterexample : DegLE 3 g ∧ g 0 = 0 ∧ ¬ NoCostlyLine g := by
  refine ⟨cubic,g_zero,fun h => h v12 v72 expensive12 expensive72 ?_⟩
  rw [shift_sum]
  exact expensive68

/-- A ternary linear factor enforcing equality of two bits. -/
def off (i : Fin 8) (x : X) : ZMod 3 := if x i = 0 then 1 else 0
def align (i j : Fin 8) := off i + off j - 1

lemma off_low (i : Fin 8) : off i ∈ low 8 1 := by
  refine Submodule.subset_span ⟨{i},by simp,fun x y h => ?_⟩
  simp [off,h i (by simp)]

lemma align_low (i j : Fin 8) : align i j ∈ low 8 1 := by
  have h1 : (1 : X → ZMod 3) ∈ low 8 1 :=
    Submodule.subset_span ⟨∅,by simp,fun _ _ _ => rfl⟩
  exact (low 8 1).sub_mem ((low 8 1).add_mem (off_low i) (off_low j)) h1

lemma five_low {a b c d e : X → ZMod 3}
    (ha : a ∈ low 8 1) (hb : b ∈ low 8 1) (hc : c ∈ low 8 1)
    (hd : d ∈ low 8 1) (he : e ∈ low 8 1) : a*b*c*d*e ∈ low 8 5 :=
  mixed_product (mixed_product (mixed_product (product ha hb) hc) hd) he

def gate12 := align 0 1 * align 2 3 * align 6 7 * off 4 * off 5
def gate68 := align 1 2 * align 3 4 * align 5 6 * off 0 * off 7
def gate72 := align 1 2 * align 3 4 * off 5 * off 6 * off 7

lemma upper12 : GateAt (polarD g v12) 5 := by
  refine ⟨gate12,five_low (align_low 0 1) (align_low 2 3) (align_low 6 7)
    (off_low 4) (off_low 5),by decide,?_⟩
  apply all_points (p := fun x => polarD g v12 x ≠ 0 → gate12 x = 0)
  decide +kernel

lemma upper68 : GateAt (polarD g v68) 5 := by
  refine ⟨gate68,five_low (align_low 1 2) (align_low 3 4) (align_low 5 6)
    (off_low 0) (off_low 7),by decide,?_⟩
  apply all_points (p := fun x => polarD g v68 x ≠ 0 → gate68 x = 0)
  decide +kernel

lemma upper72 : GateAt (polarD g v72) 5 := by
  refine ⟨gate72,five_low (align_low 1 2) (align_low 3 4) (off_low 5)
    (off_low 6) (off_low 7),by decide,?_⟩
  apply all_points (p := fun x => polarD g v72 x ≠ 0 → gate72 x = 0)
  decide +kernel

theorem exact_line :
    v12 + v72 = v68 ∧ ∀ a ∈ ({v12,v72,v68} : Finset X),
      g a = 1 ∧ GateAt (polarD g a) 5 ∧ ¬ GateAt (polarD g a) 4 := by
  refine ⟨shift_sum,?_⟩
  intro a ha
  simp only [mem_insert,mem_singleton] at ha
  rcases ha with rfl|rfl|rfl
  · exact ⟨by decide,upper12,expensive12.2⟩
  · exact ⟨by decide,upper72,expensive72.2⟩
  · exact ⟨by decide,upper68,expensive68.2⟩

end Mod6Statements.Design.BadLine
